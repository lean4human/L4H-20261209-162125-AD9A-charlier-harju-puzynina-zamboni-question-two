import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-- Number of occurrences of a letter in a finite word. -/
def WeakAbelianBorderQuestion.letterCount {k : ℕ} (u : List (Fin k)) (a : Fin k) : ℕ :=
  u.count a

/-- Equal letter frequencies in two nonempty finite words, expressed by cross multiplication. -/
def WeakAbelianBorderQuestion.WeakAbelianEquiv {k : ℕ} (u v : List (Fin k)) : Prop :=
  u ≠ [] ∧ v ≠ [] ∧
    ∀ a, v.length * WeakAbelianBorderQuestion.letterCount u a =
      u.length * WeakAbelianBorderQuestion.letterCount v a

/-- The prefix is nonempty and proper. The suffix may be any nonempty suffix. -/
def WeakAbelianBorderQuestion.WeakAbelianBordered {k : ℕ} (u : List (Fin k)) : Prop :=
  ∃ r s : ℕ, 1 ≤ r ∧ r < u.length ∧ 1 ≤ s ∧ s ≤ u.length ∧
    WeakAbelianBorderQuestion.WeakAbelianEquiv (u.take r) (u.drop (u.length - s))

/-- The contiguous factor of length n at position i. -/
def WeakAbelianBorderQuestion.factor {k : ℕ} (w : ℕ → Fin k) (i n : ℕ) : List (Fin k) :=
  (List.range n).map fun j => w (i + j)

/-- After a finite initial prefix, consecutive nonempty blocks have bounded lengths and
the same letter frequencies. -/
def WeakAbelianBorderQuestion.BoundedWeakAbelianPeriodic {k : ℕ} (w : ℕ → Fin k) : Prop :=
  ∃ (t : ℕ → ℕ) (C : ℕ), StrictMono t ∧ (∀ i, t (i + 1) - t i ≤ C) ∧
    ∀ i, WeakAbelianBorderQuestion.WeakAbelianEquiv
      (WeakAbelianBorderQuestion.factor w (t i) (t (i + 1) - t i))
      (WeakAbelianBorderQuestion.factor w (t 0) (t 1 - t 0))

/-- The letter counts of the length-n prefix as a point in Euclidean k-space. -/
noncomputable def WeakAbelianBorderQuestion.parikhPoint {k : ℕ} (w : ℕ → Fin k)
    (n : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun a =>
    (WeakAbelianBorderQuestion.letterCount (WeakAbelianBorderQuestion.factor w 0 n) a : ℝ)

/-- The polygonal path through consecutive prefix Parikh vectors. -/
def WeakAbelianBorderQuestion.graph {k : ℕ} (w : ℕ → Fin k) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  ⋃ n, segment ℝ (WeakAbelianBorderQuestion.parikhPoint w n)
    (WeakAbelianBorderQuestion.parikhPoint w (n + 1))

/-- The line through x₀ with direction a. -/
def WeakAbelianBorderQuestion.line {k : ℕ} (x₀ a : EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∃ t : ℝ, x = x₀ + t • a}

/-- A nonzero direction with rational coordinates. -/
def WeakAbelianBorderQuestion.RationalDirection {k : ℕ} (a : EuclideanSpace ℝ (Fin k)) : Prop :=
  a ≠ 0 ∧ ∀ i, ∃ q : ℚ, a i = q

/-- The line lies in an axis-parallel supporting hyperplane and contains every graph
point in that hyperplane. The supporting hyperplane meets the graph. -/
def WeakAbelianBorderQuestion.IsTangentialLine {k : ℕ} (w : ℕ → Fin k)
    (a y : EuclideanSpace ℝ (Fin k)) : Prop :=
  ∃ (b : EuclideanSpace ℝ (Fin k)) (d : ℝ), b ≠ 0 ∧ inner ℝ b a = 0 ∧
    (∀ x ∈ WeakAbelianBorderQuestion.graph w, d ≤ inner ℝ b x) ∧
    (∃ x ∈ WeakAbelianBorderQuestion.graph w, inner ℝ b x = d) ∧
    WeakAbelianBorderQuestion.line y a ⊆ {x | inner ℝ b x = d} ∧
    ∀ x ∈ WeakAbelianBorderQuestion.graph w, inner ℝ b x = d →
      x ∈ WeakAbelianBorderQuestion.line y a

/-- The graph lies in a cylinder with rational axis direction. Each tangential line
has a bound on gaps between prefix indices at which the graph visits it. -/
def WeakAbelianBorderQuestion.GeometricHypotheses {k : ℕ} (w : ℕ → Fin k) : Prop :=
  ∃ (x₀ a : EuclideanSpace ℝ (Fin k)) (M : ℝ), WeakAbelianBorderQuestion.RationalDirection a ∧
    (∀ x ∈ WeakAbelianBorderQuestion.graph w,
      Metric.infDist x (WeakAbelianBorderQuestion.line x₀ a) ≤ M) ∧
    ∀ y, WeakAbelianBorderQuestion.IsTangentialLine w a y →
      ∃ D : ℕ, ∀ n, ∃ m, n ≤ m ∧ m ≤ n + D ∧
        WeakAbelianBorderQuestion.parikhPoint w m ∈ WeakAbelianBorderQuestion.line y a

/-- The positive answer to Question 2 of Charlier, Harju, Puzynina and Zamboni,
arXiv:1501.07464v1, p. 13. -/
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (w : ℕ → Fin k),
    WeakAbelianBorderQuestion.BoundedWeakAbelianPeriodic w →
    WeakAbelianBorderQuestion.GeometricHypotheses w →
    {u : List (Fin k) | (∃ i n, u = WeakAbelianBorderQuestion.factor w i n) ∧
      u ≠ [] ∧ ¬ WeakAbelianBorderQuestion.WeakAbelianBordered u}.Finite
