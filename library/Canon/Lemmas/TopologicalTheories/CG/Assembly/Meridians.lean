/-
Loops of value one near every point of a connected flat surface.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Meridian

/-!
# Meridians of value one

Let a cocycle of the complement of a connected flat surface take the value `1` or `-1` on one
chart meridian.  Then near every point of the surface it takes the value `1` on some loop, and so
does every cochain with values modulo `L` that agrees with it on loops.

## Main results

* `FarTopology.CG.exists_loop_value_one`.
-/

open Set Topology Filter TopManifold unitInterval SingularSimplex AlgebraicTopology
open Knot.CassonGordon
open scoped Real

noncomputable section

namespace FarTopology.CG

variable {M F : Type} [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set M}

/-- **A unit meridian gives loops of value one everywhere.**  In a space modelled on convex sets
let a closed connected set have flat charts of codimension two, and let a cocycle of its
complement be `1` or `-1` on one chart meridian.  Then every neighbourhood of every point of the
set contains a loop of the complement with value `1`. -/
theorem exists_loop_value_one
    (hM : ∀ x : M, ∃ C : Set F, Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph M C, x ∈ Φ.source)
    (hS : IsClosed S) (hSc : IsPreconnected S) (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {aS : singularCochain ↥Sᶜ ℤ 1} (ha : aS ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ S) = Φ.target ∩ coordPlane 4 2) (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b, z) ∈ Φ.target)
    {x₀ : ↥Sᶜ} (c : Path x₀ x₀)
    (hc : ∀ s : I, ((c s : ↥Sᶜ) : M) =
      Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ))))
    (hdeg : aS (ofPath c) = 1 ∨ aS (ofPath c) = -1) {x : M} (hx : x ∈ S) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ (y : ↥Sᶜ) (γ : Path y y), (∀ t, (γ t : M) ∈ U) ∧ aS (ofPath γ) = 1 := by
  have hSm := convexModel_of_isLocalHomeomorph hM
    hS.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hSm
  obtain ⟨E, _, _, p, g, hq, hp, hgt⟩ := exists_isCocycleCover ha (exists_primitive_near hSm ha)
  have := hq.toContinuousConstVAdd
  obtain ⟨y, rfl⟩ := hq.surjective x₀
  obtain ⟨e', he', hg', Γ, hΓ⟩ := hp.exists_pathLift hq.isCoveringMap y c
  have hlift : hq.isCoveringMap.liftPath c y c.source = Γ :=
    ((hq.isCoveringMap.eq_liftPath_iff' _).2 ⟨funext hΓ, Γ.source⟩).symm
  have hend : ∀ k : ℤ, aS (ofPath c) = k →
      hq.isCoveringMap.liftPath c y c.source 1 = k +ᵥ y := fun k hk => by
    rw [hlift]
    refine Γ.target.trans (hp.eq_of_eq ?_ ?_)
    · exact he'.trans (hq.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩).symm
    · rw [hg', hgt, hk, add_comm]
  let T : E ≃ₜ E := Homeomorph.vadd (1 : ℤ)
  have hT : ∀ a, p (T a) = p a := fun a => hq.apply_eq_iff_mem_orbit.2 ⟨1, rfl⟩
  obtain ⟨z₀, hz₀, hgood⟩ := Anchor.exists_joinedIn_of_meridian hq hΦ b ζ hdisc y c hc
    (hdeg.imp (hend 1) (hend (-1)))
  have hbr : IsTotallyBranched p T := isTotallyBranched_of_isPreconnected hq.isCoveringMap hT
    (fun a a' h => by
      obtain ⟨k, hk⟩ := hq.apply_eq_iff_mem_orbit.1 h.symm
      exact ⟨k, (Anchor.zpow_vadd_apply k a).trans hk⟩)
    (fun z hz => Or.inl (hflat z hz)) hSc hz₀ hgood
  obtain ⟨e, Γ₁, hΓ₁⟩ := hbr.2.2 x hx U hU
  refine ⟨p e, (Γ₁.map p.continuous).cast rfl (hT e).symm, hΓ₁, ?_⟩
  have h := hp.value_add Γ₁
  rw [show g (T e) = 1 + g e from hgt 1 e, add_comm 1 (g e)] at h
  exact add_left_cancel h

end FarTopology.CG
