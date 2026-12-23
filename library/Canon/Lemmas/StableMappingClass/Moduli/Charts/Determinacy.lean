/-
Maps of model curves that respect the functions are rigid.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Inner
import Canon.Lemmas.StableMappingClass.Moduli.Charts.LocalInjective
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity

/-!
# Determinacy of maps of model curves

A biholomorphic map of model curves that respects the functions and is near the identity of the
core is the identity of the outer core; a holomorphic self-map of a model curve fixing a
neighbourhood of the outer core is the identity.

## Main results

* `CoverDiscs.eventually_fix_outerCore`: near the identity means equal to it on the outer core.
* `CoverDiscs.eq_self_of_fix`: a self-map fixing a neighbourhood of the outer core.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- **Maps near the identity that respect the functions fix the outer core**, eventually. -/
theorem eventually_fix_outerCore (hF : F.Normalises f P r) {α : Type*} {l : Filter α}
    {w w' : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8} {hw' : ∀ a, ‖w' a‖ < 1 / 8}
    {e : ∀ a, F.Carrier (w a) (hw a) → F.Carrier (w' a) (hw' a)}
    (hcomm : ∀ a x, F.coverFun f r (w' a) (hw' a) (e a x) = F.coverFun f r (w a) (hw a) x)
    (hnear : ∀ x : F.core, ∀ V ∈ 𝓝 (x : C.carrier), ∃ N ∈ 𝓝 (x : C.carrier), ∀ᶠ a in l,
      ∀ y : F.core, (y : C.carrier) ∈ N → ∃ y' : F.core, (y' : C.carrier) ∈ V ∧
        e a (F.ofCore _ (hw a) y) = F.ofCore _ (hw' a) y') :
    ∀ᶠ a in l, ∃ U : Set C.carrier, IsOpen U ∧ F.outerCore ⊆ U ∧
      ∀ x : F.core, (x : C.carrier) ∈ U → e a (F.ofCore _ (hw a) x) = F.ofCore _ (hw' a) x := by
  have hloc : ∀ x ∈ F.outerCore, ∃ W : Set C.carrier, IsOpen W ∧ x ∈ W ∧ ∀ᶠ a in l,
      ∀ y : F.core, (y : C.carrier) ∈ W → e a (F.ofCore _ (hw a) y) = F.ofCore _ (hw' a) y := by
    intro x hx
    obtain ⟨V, hV, hinj⟩ := hF.exists_nhds_injOn ⟨x, F.outerCore_subset_core hx⟩
    obtain ⟨N, hN, hev⟩ := hnear ⟨x, F.outerCore_subset_core hx⟩ V hV
    obtain ⟨W, hW, hWo, hxW⟩ := _root_.mem_nhds_iff.1 (inter_mem hN hV)
    refine ⟨W, hWo, hxW, hev.mono fun a ha y hy => ?_⟩
    obtain ⟨y', hy', he⟩ := ha y (hW hy).1
    have h := hcomm a (F.ofCore _ (hw a) y)
    rw [he, coverFun_ofCore, coverFun_ofCore] at h
    rw [he, show y' = y from Subtype.ext (hinj hy' (hW hy).2 h)]
  choose! W hWo hxW hev using hloc
  obtain ⟨T, hT, hTf, hcov⟩ := F.isCompact_outerCore.elim_finite_subcover_image (b := F.outerCore)
    (c := W) hWo fun x hx => mem_iUnion₂.2 ⟨x, hx, hxW x hx⟩
  filter_upwards [hTf.eventually_all.2 fun x hx => hev x (hT hx)] with a ha
  refine ⟨_, isOpen_biUnion fun x hx => hWo x (hT hx), hcov, fun y hy => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
  exact ha x hx y hxy

variable {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}

/-- **A map fixing a neighbourhood of the outer core is the identity.** -/
theorem eq_self_of_fix {e : F.Carrier w hw → F.Carrier w hw}
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) {U : Set C.carrier} (hU : IsOpen U)
    (hsub : F.outerCore ⊆ U)
    (hfix : ∀ x : F.core, (x : C.carrier) ∈ U → e (F.ofCore w hw x) = F.ofCore w hw x)
    (q : F.Carrier w hw) : e q = q := by
  have := F.riemannSurface_carrier w hw
  have := F.t2Space_carrier w hw
  have hUS : ∀ x : F.core, (x : C.carrier) ∈ U → e =ᶠ[𝓝 (F.ofCore w hw x)] id := fun x hx =>
    eventually_of_mem (((F.isOpenMap_ofCore_ofPiece w hw).1 _
      (hU.preimage continuous_subtype_val)).mem_nhds (mem_image_of_mem _ hx)) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hfix y hy)
  obtain ⟨Φ, hΦ, hΦcore, -⟩ := F.exists_componentMap w hw
  obtain ⟨v, hv⟩ := hΦ (ConnectedComponents.mk q)
  obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe v
  obtain ⟨x, hx⟩ := (F.isConnected_component_inter_core a).nonempty
  obtain ⟨x', hx', hxU⟩ : ∃ x' : F.core,
      (x' : C.carrier) ∈ connectedComponent a ∧ (x' : C.carrier) ∈ U := by
    by_cases hxo : (x : C.carrier) ∈ F.outerCore
    · exact ⟨x, hx, hsub hxo⟩
    · simp only [outerCore, mem_ofPred_eq, not_forall, not_not] at hxo
      obtain ⟨s, z, hz, he'⟩ := hxo
      refine ⟨F.collarPoint s, ?_, hsub (F.symm_mem_outerCore (by norm_num) (by norm_num))⟩
      rw [connectedComponent_eq hx]
      refine ((convex_closedBall (0 : ℂ) 2).isPreconnected.image _
        ((F.coord (.inl s)).continuousOn_symm.mono (F.closedBall_subset _)))
        |>.subset_connectedComponent ⟨z, ?_, he'⟩ ⟨3 / 2, ?_, rfl⟩
      · exact ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hz
      · simp only [mem_closedBall_zero_iff]; norm_num
  have hq : q ∈ connectedComponent (F.ofCore w hw x') := by
    rw [← ConnectedComponents.coe_eq_coe', ← hv, hΦcore,
      ConnectedComponents.coe_eq_coe'.2 hx']
  exact apply_eq_of_eventuallyEq he mdifferentiable_id (hUS x' hxU) hq

end CoverDiscs

end StableMappingClass.Moduli
