import Canon.Lemmas.EilenbergMacLane.Represented
import Canon.Lemmas.Manifold.P1Lift.Classifier
import Canon.Lemmas.Manifold.P1Lift.SymmetricUnitary
import Canon.Lemmas.Manifold.P1Lift.UnitaryRetract
import Canon.Lemmas.Manifold.P1Lift.Vanishing
import Canon.Lemmas.Topology.HomotopyFiberProjection

/-!
# Framed planes over the homotopy fibre of the first Pontryagin class

Let `p : BSO(3) → K(ℤ, 4)` represent the first Pontryagin class.  The space of the oriented planes
with a complex frame maps to the homotopy fibre of `p` over `BSO(3)`.

## Main result

* `Manifold.P1Fibre.exists_over`
-/

open AlgebraicTopology TopCat Topology EilenbergMacLane
open ContinuousMap.HomotopyFiberOver (proj)

noncomputable section

/-- A null-homotopy of the composite with `p` gives a map to the homotopy fibre of `p`. -/
theorem ContinuousMap.HomotopyFiberOver.exists_proj_comp_eq {X B K : Type*} [TopologicalSpace X]
    [TopologicalSpace B] [TopologicalSpace K] {π : C(X, B)} {p : C(B, K)} {k₀ : K}
    (h : (ContinuousMap.const X k₀).Homotopic (p.comp π)) :
    ∃ Θ : C(X, p.HomotopyFiberOver k₀), (proj p k₀).comp Θ = π := by
  obtain ⟨H⟩ := h
  exact ⟨⟨fun x => ⟨((H.toContinuousMap.comp ContinuousMap.prodSwap).curry x, π x),
    H.apply_zero x, H.apply_one x⟩,
      ((ContinuousMap.continuous _).prodMk π.continuous).subtype_mk _⟩, rfl⟩

namespace Manifold.P1Fibre

variable {K : Type} [TopologicalSpace K] {ι : singularCohomologyB ℤ K ℤ 4}
  {p : C(infiniteOrientedGrassmannian 3, K)}

/-- The map `p` is null-homotopic on a family of framed planes over a compact space. -/
theorem homotopic_const (hι : IsFundamentalClass ι) (hp : RepresentsPontryagin ι p)
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (hY : HasCWHomotopyType Y) (x : C(Y, FramedPlane)) (k₀ : K) :
    (ContinuousMap.const Y k₀).Homotopic (p.comp (plane.comp x)) := by
  refine hι.homotopic_of_cw (by norm_num) hY ?_
  rw [firstPontryaginClass_eq_zero x (hp Y (plane.comp x)),
    singularCohomologyB.map_const ℤ ℤ four_ne_zero, LinearMap.zero_apply]

/-- **The framed planes lie over the homotopy fibre** of the first Pontryagin class. -/
theorem exists_over (hι : IsFundamentalClass ι) (hp : RepresentsPontryagin ι p) (k₀ : K) :
    ∃ Θ : C(FramedPlane, p.HomotopyFiberOver k₀), (proj p k₀).comp Θ = plane := by
  obtain ⟨r, i, h⟩ := exists_homotopic_id
  have : Nonempty symmetricUnitary := ⟨1, by simp [symmetricUnitary]⟩
  exact ContinuousMap.HomotopyFiberOver.exists_proj_comp_eq
    (((homotopic_const hι hp hasCWHomotopyType_symmetricUnitary i k₀).comp (.refl r)).trans
      ((ContinuousMap.Homotopic.refl (p.comp plane)).comp h))

end Manifold.P1Fibre
