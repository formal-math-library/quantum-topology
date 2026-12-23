/-
Values of two-forms on the product of the line with a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PathCurrent

/-!
# Values of two-forms

The two-forms on `ℝ × Y` are given by their components in a frame of `Y`. Here are their values on
pairs of tangent vectors.

## Main definitions

* `SeibergWitten.MovingPath.PathForm.apply`: the value on two vectors.
* `SeibergWitten.MovingPath.PathForm.closedSupport`: the closed support.
-/

open Manifold Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath.PathForm

variable {Y : Type*} [TopologicalSpace Y]

/-- The points where the two-form is not zero, and their limits. -/
def closedSupport (θ : PathForm Y) : Set (ℝ × Y) := tsupport fun p => (θ.1 p.1 p.2, θ.2 p.1 p.2)

theorem eq_zero_of_notMem_closedSupport {θ : PathForm Y} {p : ℝ × Y} (hp : p ∉ θ.closedSupport) :
    θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0 :=
  Prod.mk_eq_zero.1 (image_eq_zero_of_notMem_tsupport
    (f := fun p : ℝ × Y => (θ.1 p.1 p.2, θ.2 p.1 p.2)) hp)

theorem wedge_eq_zero {θ : PathForm Y} (τ : PathForm Y) {p : ℝ × Y} (hp : p ∉ θ.closedSupport) :
    θ.wedge τ p.1 p.2 = 0 := by
  simp [wedge, eq_zero_of_notMem_closedSupport hp]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The closed support of a two-form that vanishes for large times is compact. -/
theorem IsTest.isCompact_closedSupport [CompactSpace Y] {θ : PathForm Y} (hθ : θ.IsTest) :
    IsCompact θ.closedSupport := by
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  refine ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun p hp => ⟨?_, mem_univ _⟩)
      (isClosed_Icc.prod isClosed_univ))
  by_contra h
  obtain ⟨h1, h2⟩ := hR p.1 (not_lt.1 fun h1 => h (abs_le.1 h1.le))
  exact hp (Prod.ext (congrFun h1 p.2) (congrFun h2 p.2))

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The value of the two-form at the point `p` on the vectors `u` and `v`. -/
def apply (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (θ : PathForm Y)
    (p : ℝ × Y) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let c (w : ℝ × EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := (he.toBasisAt (mem_univ p.2)).equivFun w.2
  u.1 * (θ.1 p.1 p.2 ⬝ᵥ c v) - v.1 * (θ.1 p.1 p.2 ⬝ᵥ c u) + θ.2 p.1 p.2 ⬝ᵥ (c u ⨯₃ c v)

theorem apply_eq_zero (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {θ : PathForm Y} {p : ℝ × Y} (hp : p ∉ θ.closedSupport) (u v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    θ.apply he p u v = 0 := by
  simp [apply, eq_zero_of_notMem_closedSupport hp]

end SeibergWitten.MovingPath.PathForm
