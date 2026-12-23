/-
The part of a manifold with a Heegaard plug in which the fields that follow a disc do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField

/-!
# The set in which nothing moves

A field that follows a holomorphic disc moves only in thin strips behind the pages. The zeros lie in
a connected open set that meets neither the pages nor these strips. There are as many zeros of one
sign as of the other, so off this set the direction of the field is that of a global unit field.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField.IsFilled`: global unit fields along a field with zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.IsOutside`: open sets in which nothing moves.
-/

open Complex HeegaardFloer Manifold Set
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- Off the closed set `V` the field `G` is `m` times the unit field `n`. -/
structure ExactField.IsFilled (G : ExactField o) (V : Set M) (n : M → Fin 3 → ℝ) (m : M → ℝ) :
    Prop where
  isClosed : IsClosed V
  contMDiff_unit : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n
  contMDiff_length : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ m
  dotProduct_self (x : M) : n x ⬝ᵥ n x = 1
  pos (x : M) : 0 < m x
  field_eq (x : M) (hx : x ∉ V) : G.field x = m x • n x

/-- The open set `V` contains boxes about the zeros and the parts of length `r` of the axes of the
handles. Its closure meets neither the axes from the distance `r'` on, nor the lines behind the
pages up to the distance `η` from the curves of the diagram, nor a tube about the short orbit. It
meets the pages on the lines through `U` only. -/
structure AlignedField.IsOutside {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) (κ η r r' : ℝ) (V : Set M) (U : Set S := ∅) : Prop where
  isOpen : IsOpen V
  box_mem (j : Fin g ⊕ Fin g) (p : ℂ × ℝ)
    (hp : p.1.re ∈ Ioo (-3 / 4) r ∧ |p.1.im| < 1 / 3 ∧ |p.2| < 1 / 3) :
    N.handle j (spacePoint p) ∈ V
  axis_notMem (j : Fin g ⊕ Fin g) (s : ℝ) (hs : s ∈ Icc r' (H.radius 1)) :
    N.handle j (spacePoint (s, 0)) ∉ closure V
  line_notMem (j : Fin g ⊕ Fin g) (p : ℂ × ℝ) (ht : p.2 ∈ Icc (μ / 32) (N.delay j - μ))
    (hp : |p.1.im| ≤ η * N.height j p.2) : N.line j p ∉ closure V
  lt_norm_winding (x : M) (hx : x ∈ closure V) : κ < ‖F.winding x‖
  exists_page_eq (x : M) (hx : x ∈ closure V) (z : ℂ) (hz : F.winding x = exp (2 * π / T * z))
    (hzt : z.im ∈ Icc (1 + ε - μ / 32) (2 - ε + μ / 32)) :
    ∃ q ∈ F.page.source, q.1 ∈ U ∧ F.page q = x

/-- The closure of `V` does not meet the pages. -/
theorem AlignedField.IsOutside.im_notMem {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} {κ η r r' : ℝ} {V : Set M} (h : N.IsOutside κ η r r' V)
    (x : M) (hx : x ∈ closure V) (z : ℂ) (hz : F.winding x = exp (2 * π / T * z)) :
    z.im ∉ Icc (1 + ε - μ / 32) (2 - ε + μ / 32) := fun ht => by
  obtain ⟨q, -, hq, -⟩ := h.exists_page_eq x hx z hz ht
  exact hq

end SeibergWitten.HeegaardPlug
