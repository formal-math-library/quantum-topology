/-
Discs with essential rims among the surfaces of a level.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Lifts
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.NormalCopy

/-!
# Copies of essential discs

A copy of a disc with essential rim leaves the cusp part, as that is injective on fundamental
groups; so it is hyperbolic and has no product beside it.  A deck transformation that keeps a
lifted disc is the identity.

## Main results

* `Manifold3.Hyperbolisation.eq_one_of_smul_disc`
* `Manifold3.Hyperbolisation.not_boundsDiscIn_of_isEssentialRim`
* `Manifold3.Hyperbolisation.IsCopy.disc_not_rim_subset`
-/

noncomputable section

open Set Function Topology
open NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff Pointwise

namespace Manifold3.Hyperbolisation

/-- A deck transformation that keeps a lifted simply connected part is the identity. -/
theorem eq_one_of_smul_disc {A W : Type} [TopologicalSpace A] [TopologicalSpace W] {p : W → A}
    (hp : Canon.IsUniversalCover p) {S : Set A} [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] {e : W} (he : p e ∈ S) {g : Canon.deckTransformations p}
    (hg : g • connectedComponentIn (p ⁻¹' S) e = connectedComponentIn (p ⁻¹' S) e) : g = 1 := by
  have := hp.simplyConnectedSpace
  obtain ⟨σ, hσp, hσe, hσr⟩ := exists_section_component hp.isCoveringMap he
  have hge : g • e ∈ connectedComponentIn (p ⁻¹' S) e :=
    hg ▸ smul_mem_smul_set (mem_connectedComponentIn (F := p ⁻¹' S) he)
  obtain ⟨x, hx⟩ := hσr.ge hge
  have hgp : ∀ y, p (g • y) = p y := fun y => g.2 y
  have hfix : g • e = e := by
    have hxe : x = ⟨p e, he⟩ := Subtype.ext (by rw [← hσp x, hx, hgp])
    rw [← hx, hxe, hσe]
  exact Subtype.ext (Homeomorph.ext fun y => congrFun (hp.isCoveringMap.eq_of_comp_eq
    g.1.continuous continuous_id (funext hgp) e hfix) y)

variable {N : Type} [TopologicalSpace N]

/-- An essential rim bounds no disc in the boundary of the side. -/
theorem not_boundsDiscIn_of_isEssentialRim [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {k : N → ℝ} {S : Set {x // 0 ≤ k x}}
    (hbd : TopManifold.boundary 3 {x // 0 ≤ k x} = {x : {x // 0 ≤ k x} | k x = 0})
    (h : IsEssentialRim k (Subtype.val '' (S ∩ TopManifold.boundary 3 {x // 0 ≤ k x}))) :
    ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 {x // 0 ≤ k x})
      (S ∩ TopManifold.boundary 3 {x // 0 ≤ k x}) := by
  rintro ⟨f, hf, hfb, hfr⟩
  obtain ⟨e, -, -, hno⟩ := h
  exact hno ⟨Subtype.val ∘ f, IsEmbedding.subtypeVal.comp hf,
    range_subset_iff.2 fun z => hbd.le (hfb ⟨z, rfl⟩), by rw [image_comp, hfr]⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  {d : LevelDatum towerInvariant X} {S₀ : Set X} {S H : Set d.E}

omit [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A copy of a disc is a disc. -/
theorem IsCopy.nonempty_disc (h : IsCopy d S₀ S H) (hsub : S₀ ⊆ connectedComponent d.point)
    (hdisc : Nonempty (S₀ ≃ₜ Metric.closedBall (0 : ℂ) 1)) :
    Nonempty ((Subtype.val ⁻¹' S : Set d.carrier) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨g, hg⟩ := h.exists_homeomorph
  obtain ⟨ψ⟩ := hdisc
  let a : S₀ ≃ₜ (Subtype.val ⁻¹' S₀ : Set (connectedComponent d.point)) :=
    { toFun := fun z => ⟨⟨z, hsub z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(((g.image _).trans (Homeomorph.setCongr hg)).symm.trans a.symm).trans ψ⟩

/-- A copy of a disc with essential rim leaves the cusp part. -/
theorem IsCopy.disc_not_rim_subset (h : IsCopy d S₀ S H)
    (hsub : S₀ ⊆ connectedComponent d.point)
    (hdisc : Nonempty (S₀ ≃ₜ Metric.closedBall (0 : ℂ) 1))
    (hess : ¬ Canon.BoundsDiscIn (TopManifold.boundary 3 X)
      (S₀ ∩ TopManifold.boundary 3 X)) : ¬ S ∩ setBoundary d.carrier ⊆ d.cusp := fun hc => by
  obtain ⟨ψ⟩ := h.nonempty_disc hsub hdisc
  exact h.not_boundsDiscIn hsub hess (boundsDiscIn_of_rim_subset d.level.isManifold h.band.witness ψ
    d.level.cusp_subset d.property.1.injective hc)

end Manifold3.Hyperbolisation

end
