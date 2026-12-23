/-
The side of a band from the annuli in which it meets the boundary.
-/
import Canon.Lemmas.Topology.SideOfComponents
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Component
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc

/-!
# The side of a band

If every component of the part of the boundary over an arc between regular values is an annulus
with one circle over each end, there are finitely many, as a regular fibre meets the boundary in
finitely many pieces, so together they make a product from the lower end to the upper one.

## Main results

* `Circle.exists_side_of_annuli`
-/

open Set Topology Real Function
open scoped unitInterval Manifold ContDiff

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {F : C(N, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b)
  (hreg : ∀ x, F x = Circle.exp (2 * π * a) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)

include hF hab hreg in
/-- **The side of a band.**  Annuli over an arc, each with one circle over each end, make a product
from the lower end of the part of the boundary over the arc to the upper one. -/
theorem exists_side_of_annuli
    (hΦ : ∀ y ∈ (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b),
      ∃ Φ : Circle × I ≃ₜ ↥(connectedComponentIn
          ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y),
        (∀ p, F (Φ p) = Circle.exp (2 * π * a) ↔ p.2 = 0) ∧
        ∀ p, F (Φ p) = Circle.exp (2 * π * b) ↔ p.2 = 1) :
    ∃ side : C(↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N) × I, N), Injective side ∧
      range side = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∩
        (𝓡∂ 3).boundary N ∧
      (∀ x, side (x, 0) = x) ∧
      range (fun x => side (x, 1)) =
        F ⁻¹' {Circle.exp (2 * π * b)} ∩ (𝓡∂ 3).boundary N := by
  set B : Set N := (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  let 𝒞 := {C : Set N // ∃ y ∈ B, connectedComponentIn B y = C}
  have hex : ∀ C : 𝒞, ∃ Φ : Circle × I ≃ₜ ↥C.1,
      (∀ p, F (Φ p) = Circle.exp (2 * π * a) ↔ p.2 = 0) ∧
      ∀ p, F (Φ p) = Circle.exp (2 * π * b) ↔ p.2 = 1 := by
    rintro ⟨_, y, hy, rfl⟩
    exact hΦ y hy
  choose Φ hΦa hΦb using hex
  have hsub : ∀ C : 𝒞, C.1 ⊆ B := by
    rintro ⟨_, y, hy, rfl⟩
    exact connectedComponentIn_subset B y
  have huniq : ∀ (C : 𝒞) (z : N), z ∈ C.1 → connectedComponentIn B z = C.1 := by
    rintro ⟨_, y, hy, rfl⟩ z hz
    exact (connectedComponentIn_eq hz).symm
  -- finitely many annuli
  have hfin : Finite 𝒞 := by
    set K : Set ↥(Canon.manifoldBoundary 3 N) :=
      Subtype.val ⁻¹' (F ⁻¹' {Circle.exp (2 * π * a)})
    have hbd : Canon.manifoldBoundary 3 N = (𝓡∂ 3).boundary N := Canon.manifoldBoundary_eq_boundary
    let z : 𝒞 → ↥(Canon.manifoldBoundary 3 N) := fun C =>
      ⟨Φ C (1, 0), hbd.symm ▸ (hsub C (Φ C (1, 0)).2).1⟩
    have hzK : ∀ C, z C ∈ K := fun C => (hΦa C (1, 0)).2 rfl
    have := ((isSmoothTwoSidedSurface_fibre hF _ hreg).finite_boundaryComponents).to_subtype
    refine Finite.of_injective (fun C => (⟨connectedComponentIn K (z C), z C, hzK C, rfl⟩ :
      ↥(connectedComponentIn K '' K))) fun C D h => Subtype.ext ?_
    have h' : connectedComponentIn K (z C) = connectedComponentIn K (z D) := congrArg Subtype.val h
    have hDC : z D ∈ connectedComponentIn K (z C) := h' ▸ mem_connectedComponentIn (hzK D)
    have hsub' : Subtype.val '' connectedComponentIn K (z C) ⊆ B := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hbd ▸ w.2, a, ⟨le_rfl, hab.le⟩, (connectedComponentIn_subset K _ hw).symm⟩
    have hmem := ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn (hzK C))) hsub') (mem_image_of_mem _ hDC)
    exact (huniq C _ (Φ C (1, 0)).2).symm.trans
      ((connectedComponentIn_eq hmem).trans (huniq D _ (Φ D (1, 0)).2))
  obtain ⟨side, hinj, hran, hid, hone⟩ := exists_side_of_components
    (L₀ := F ⁻¹' {Circle.exp (2 * π * a)}) (L₁ := F ⁻¹' {Circle.exp (2 * π * b)})
    ((by rw [← Canon.manifoldBoundary_eq_boundary]; exact Canon.isClosed_manifoldBoundary :
      IsClosed ((𝓡∂ 3).boundary N)).inter isClosed_band) hfin hΦ
  have hA : F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N =
      F ⁻¹' {Circle.exp (2 * π * a)} ∩ B :=
    Subset.antisymm (fun z hz => ⟨hz.1, hz.2, a, ⟨le_rfl, hab.le⟩, hz.1.symm⟩)
      fun z hz => ⟨hz.1, hz.2.1⟩
  rw [hA]
  refine ⟨side, hinj, hran.trans (inter_comm _ _), hid, hone.trans ?_⟩
  exact Subset.antisymm (fun z hz => ⟨hz.1, hz.2.1⟩)
    fun z hz => ⟨hz.1, hz.2, b, ⟨hab.le, le_rfl⟩, hz.1.symm⟩

end Circle
