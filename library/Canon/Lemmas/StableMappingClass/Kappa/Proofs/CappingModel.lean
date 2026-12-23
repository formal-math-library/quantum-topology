/-
Capping with a marked point, read in the stabiliser of the surface word.
-/
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryTwist
import Canon.Lemmas.StableMappingClass.Closing.Bridge.Proofs.CappedAction
import Canon.Lemmas.StableMappingClass.Closing.Proofs.TwistKernel
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.StableMappingClass.Gluing.PointedHom
import Canon.Lemmas.StableMappingClass.Kappa.PointedModel
import Canon.Lemmas.StableMappingClass.Kappa.Proofs.PointedAction
import Canon.Lemmas.Surface.DiscClassification

/-!
# Capping with a marked point in the model

Let `S` have genus at least two and one boundary circle and let `e : S → S'` glue a disc with a
point `x` off `S`.  Let a marking identify `Mod(S)` with the stabiliser of the surface word.  Then
the loops at `x` have a marking in which capping is the passage from automorphisms of the free
group to automorphisms of the surface group.  So capping is onto `Mod(S', x)` and kills exactly
the powers of the twist.

## Main results

* `StableMappingClass.isExtensionHom_forgetMarked_comp`: forgetting the point after capping.
* `StableMappingClass.exists_pointedMarking`: the marking at the point.
* `StableMappingClass.exists_capModel`: `Mod(S', x)` is the pointed group of the model.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup (circleLoop fromPath mapOfEq fundamentalGroupMulEquivOfPath)
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa (pointedAct pointedGroup pointedProj wordTwist)

noncomputable section

namespace StableMappingClass

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {x : S'}
  {g : ℕ} {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}

/-- Capping with a marked point and then forgetting it is extension by the identity. -/
theorem isExtensionHom_forgetMarked_comp [CompactSpace S'] [Nonempty S]
    (hge : IsGluingOn o o' e 0 1) (hcap : IsPointedExtensionHom o o' x cap e) :
    IsExtensionHom o o' e ((forgetMarked o' ({x} : Set S')).comp cap) := by
  obtain ⟨φ₀, hφ₀, -⟩ := hge.existsUnique_isExtensionHom
  suffices h : (forgetMarked o' ({x} : Set S')).comp cap = φ₀ by rwa [h]
  refine MonoidHom.ext fun a => ?_
  obtain ⟨f, f', hf, hf', hff', hoff⟩ := (hcap a (cap a)).1 rfl
  rw [← hf, hφ₀.apply_mk_of_extends (disjoint_range_boundary_of_boundaryless _) f
    ⟨f', diffeoGroup_le_empty o' _ f'.2⟩ hff' hoff, hf]
  change forgetMarked o' ({x} : Set S') (cap a) = _
  rw [← hf']
  rfl

/-- **The marking at the marked point.**  Capping is the action of the stabiliser on the closed
surface group. -/
theorem exists_pointedMarking (hS : Surface.IsOfType S g 1 0) (hge : IsGluingOn o o' e 0 1)
    (hxe : x ∉ range e) (hcap : IsPointedExtensionHom o o' x cap e)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ) :
    ∃ ν : FundamentalGroup S' x ≃* surfaceGroup g,
      ∀ φ, pointedAction ν (cap φ) = pointedAct g (E φ) := by
  obtain ⟨μ₀, hμ₀⟩ := exists_closedMarking hS hge hci hcr μ hμ
  -- a path in the glued disc from the point to the boundary
  have : PathConnectedSpace ↥(closure (range e)ᶜ) := by
    obtain ⟨ψ⟩ := hge.isOfType.nonempty_homeomorph_closedBall
    have := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
        (nonempty_closedBall.2 zero_le_one))
    exact ψ.symm.surjective.pathConnectedSpace ψ.symm.continuous
  let δ : Path x (e (c 1)) :=
    ((PathConnectedSpace.somePath (⟨x, subset_closure hxe⟩ : ↥(closure (range e)ᶜ))
      ⟨e (c 1), (apply_mem_closure_compl_iff hge.1 _).2 hx⟩).map continuous_subtype_val)
  refine ⟨(fundamentalGroupMulEquivOfPath δ).trans μ₀, fun φ => MulEquiv.ext fun y => ?_⟩
  obtain ⟨k, rfl⟩ := exists_mem_nearFixing_mk_eq φ
  set F := extendHomPointed hge.2.1 hge.1.injective (bijective_mfderiv_of_preserves hge.preserves)
    hge.preserves hxe k with hF
  have hcapk : cap (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) = QuotientGroup.mk F :=
    (hcap _ _).2 ⟨⟨k, nearFixing_le k.2⟩, F, rfl, rfl,
      fun p => extendMap_apply hge.1.injective (k : S ≃ₜ S) p,
      fun _ hq => extendMap_of_notMem e _ hq⟩
  obtain ⟨a, rfl⟩ := ((fundamentalGroupMulEquivOfPath δ).trans μ₀).surjective y
  rw [hcapk, pointedAction_mk_apply]
  simp only [MulEquiv.trans_apply]
  have hfix : ∀ q ∈ closure (range e)ᶜ, (F : S' ≃ₜ S') q = q := fun q hq =>
    closure_minimal (fun q hq => extendMap_of_notMem e _ hq)
      (isClosed_eq (F : S' ≃ₜ S').continuous continuous_id) hq
  have hkx : (k : S ≃ₜ S) (c 1) = c 1 := (nearFixing_le k.2).1.2 _ hx
  have hFe : (F : S' ≃ₜ S') (e (c 1)) = e (c 1) :=
    (extendMap_apply hge.1.injective (k : S ≃ₜ S) (c 1)).trans (congrArg e hkx)
  rw [mulEquivOfPath_mapOfEq _ δ _ hFe fun t => hfix _ (Subtype.prop _)]
  generalize fundamentalGroupMulEquivOfPath δ a = b
  obtain ⟨b, rfl⟩ : ∃ d, FundamentalGroup.map ⟨e, hge.1.continuous⟩ (c 1) d = b := by
    obtain ⟨y, hy⟩ := PresentedGroup.mk_surjective _ (μ₀ b)
    exact ⟨μ.symm y, μ₀.injective ((hμ₀ _).trans (by rw [μ.apply_symm_apply, hy]))⟩
  rw [hμ₀, Kappa.pointedAct_mk, hE, markedAction_mk_apply hx μ ⟨k, nearFixing_le k.2⟩ b, ← hμ₀]
  exact congrArg μ₀ (map_mapOfEq_of_semiconj ⟨e, hge.1.continuous⟩ ((k : S ≃ₜ S) : C(S, S))
    ((F : S' ≃ₜ S') : C(S', S'))
    (fun p => (extendMap_apply hge.1.injective (k : S ≃ₜ S) p).symm) hkx hFe b).symm

omit [T2Space S] [CompactSpace S] in
/-- A marked isomorphism with the stabiliser gives the twist kernel. -/
theorem twistKernel_of_mulEquiv (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {c : C(Circle, S)} (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ) : Closing.TwistKernel g := by
  refine Closing.twistKernel_of_le_range_markedAction (o := o) hS hg hx μ
    (γ := circleLoop c) (fun t => hcr ▸ mem_range_self _) hμ fun θ hθ =>
      ⟨E.symm ⟨θ, hθ⟩, ?_⟩
  rw [← hE, E.apply_symm_apply]

/-- **Capping in the model.**  The classes keeping the point form the pointed group of the model,
compatibly with capping and with forgetting the point. -/
theorem exists_capModel (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 2 ≤ g) (hge : IsGluingOn o o' e 0 1) (hxe : x ∉ range e)
    (hcap : IsPointedExtensionHom o o' x cap e)
    {c : C(Circle, S)} (hci : Injective c) (hcr : range c = (𝓡∂ 2).boundary S)
    (hx : c 1 ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = surfaceRelator g)
    (E : Surface.Mod o (∅ : Set S) ≃* wordStabilizer g)
    (hE : ∀ φ, (E φ : MulAut _) = markedAction hx μ φ) :
    ∃ Q : Surface.Mod o' ({x} : Set S') ≃* pointedGroup g,
      (∀ φ, Q (cap φ) = (pointedAct g).rangeRestrict (E φ)) ∧
      ∀ y z, forgetMarked o' ({x} : Set S') y = forgetMarked o' ({x} : Set S') z ↔
        pointedProj g (Q y) = pointedProj g (Q z) := by
  have := hS'.compactSpace
  have := hS'.connectedSpace
  have : Nonempty S := ⟨c 1⟩
  have : LocallyPathConnectedSpace S' :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S'
  have : PathConnectedSpace S' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨ν, hν⟩ := exists_pointedMarking hS hge hxe hcap hci hcr hx μ hμ E hE
  have hT := twistKernel_of_mulEquiv hS hg hcr hx μ hμ E hE
  have hinj := injective_pointedAction (o := o') hS' hg ν
  obtain ⟨κ, hκ, -⟩ := exists_basedCapping o hS hx
  have hsurj := surjective_of_isExtensionHom_disc hS' (by omega) hge _ κ hκ
    (isExtensionHom_forgetMarked_comp hge hcap)
  have hrange : (pointedAction (o := o') ν).range = pointedGroup g := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨φ, hφ⟩ := hsurj (forgetMarked o' ({x} : Set S') y)
      have h := congrArg (closedAction ν) hφ
      rw [MonoidHom.comp_apply, closedAction_forgetMarked, closedAction_forgetMarked,
        eq_comm, QuotientGroup.eq_iff_div_mem] at h
      obtain ⟨w, hw⟩ := h
      rw [hν, eq_div_iff_mul_eq'] at hw
      exact hw ▸ mul_mem (Kappa.conj_mem_pointedGroup hT w) ⟨E φ, rfl⟩
    · rintro _ ⟨θ, rfl⟩
      exact ⟨cap (E.symm θ), by rw [hν, E.apply_symm_apply]⟩
  refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange),
    fun φ => Subtype.ext (hν φ), fun y z => ?_⟩
  rw [← (injective_closedAction hS' (by omega) ν).eq_iff, closedAction_forgetMarked,
    closedAction_forgetMarked]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end StableMappingClass
