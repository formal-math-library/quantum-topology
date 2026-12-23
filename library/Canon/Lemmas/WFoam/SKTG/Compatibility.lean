import Canon.Lemmas.WFoam.SKTG.Agreement
import Canon.Lemmas.WFoam.SKTG.AlphaRelators
import Canon.Lemmas.WFoam.SKTG.OpenedClose
import Canon.Lemmas.WFoam.SKTG.StandardValue

/-!
# Compatibility from the values with the closed components cut open

An expansion of the foams is compatible with an expansion of knotted graphs as soon as the
opened value of the foam of every diagram is `α` of the value of the graph, because gluing the
pairs of ends again gives back the arrow diagrams.

## Main results

* `WFoamB.SKTG.isCompatible_of_openedValue_eq`.
-/

namespace WFoamB

open Diagram

namespace SKTG

open ArrowSpace ArrowAlgebra FoamValue StrandsPush IsFoamOf

variable {K : Type*} [Field K]

/-- A value of an expansion of knotted graphs is represented by chord diagrams on its skeleton,
so with the ends and closed components of each of its diagrams. -/
theorem exists_representative {α : sKTGSig.Kind} {m : ℕ} {z : ChordSpace.Raw K}
    (hz : z ∈ ChordSpace K α m) :
    ∃ c : ChordRel.Diag →₀ K, ChordSpace.mk K c = z ∧ ∀ D ∈ c.support,
      (Quot.mk _ (D.1.skeleton : Diagram Unit) : Skeleton) = α.1 := by
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, map_zero _, by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨c, rfl, hc⟩ := ha
    obtain ⟨c', rfl, hc'⟩ := hb
    classical
    exact ⟨c + c', map_add _ _ _, fun D hD =>
      (Finset.mem_union.1 (Finsupp.support_add hD)).elim (hc D) (hc' D)⟩
  | smul r _ _ ha =>
    obtain ⟨c, rfl, hc⟩ := ha
    exact ⟨r • c, map_smul _ _ _, fun D hD => hc D (Finsupp.support_smul hD)⟩
  | mem z hz =>
    obtain ⟨D, ⟨hD, hs⟩, -, rfl⟩ := hz
    refine ⟨Finsupp.single ⟨D, hD⟩ 1, ?_, fun E hE => ?_⟩
    · exact congrArg (ChordSpace.mk K) (ChordRel.chordSum_singleton ⟨D, hD⟩).symm
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE)]
      exact hs

variable [CharZero K] {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
  {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
  (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Zw)
  (hg : ∀ α x, IsGroupLike K true (Zw α x)) {V : Series K 2} (hV : IsVertexValue K true Zw V)
  {C : Series K 1}
  (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Zw))

include hZ hg hV hC in
/-- **Compatibility** follows from equal values with the closed components cut open. -/
theorem isCompatible_of_openedValue_eq
    (heq : ∀ {d : Diagram Bool}, IsDiagram d → ∀ {α : sKTGSig.Kind} (x : sKTG.Obj α),
      x.1 = Quot.mk _ d → ∀ m,
        openedValue K (BoxValues.standard (fun _ => V) C) d m = alphaFamily Zu α x m) :
    IsCompatible K Zu Zw := by
  rintro ⟨α, x⟩ ⟨β, y⟩ ⟨d, hx, hy⟩ m
  obtain ⟨d₀, hd₀, e⟩ := x.2.1
  have hd : IsDiagram d := (Class.mk_eq_mk_iff.1 (e.trans hx)).isDiagram_iff.1 hd₀
  have hv := hd.1
  have hs : skeletonOf d = α.1 := (congrArg Class.skeleton hx.symm).trans x.2.2
  have hw : d.WenFree :=
    (ChordRel.of_skeleton_isChordSkeleton hv (hs ▸ ChordRel.exists_on_kind α)).2.1
  obtain ⟨c, hc, hcs⟩ := exists_representative (Zu α x m).2
  refine ⟨c, hc, ?_⟩
  have hshape : ∀ D ∈ c.support, SameEdges d D.1 := fun D hD => by
    have h := hcs D hD
    rw [← hs] at h
    unfold skeletonOf at h
    rw [proper_eq hv] at h
    exact ((sameEdges_skeleton (τ := Unit) D.1).trans (sameEdges_of_skeleton_eq h)).symm
  have hn : d.ends ≤ 2 := by
    rcases (ChordRel.of_skeleton_isChordSkeleton hv (hs ▸ ChordRel.exists_on_kind α)).2.2 with
      e | e <;> omega
  have hval : HasValueO Zw (toFoam d) fun m => (Zw β y m).1 := hasValue_of_eq y hy
  have hstd : HasValueO Zw (toFoam d)
      (value K true (BoxValues.standard (fun _ => V) C) (toFoam d)) :=
    IsHomomorphicExpansionOn.hasValue_standard hZ hg hV hC
      (toFoam_eq_relabel d ▸ valid_relabel _ hv) (wenFree_toFoam hw)
  rw [congrFun (hval.unique hstd) m]
  refine mk_alphaLin_eq_value hv hw hn hshape ?_
  rw [heq hd x hx m, ← openedAlphaMap_mk K c, hc]
  rfl

end SKTG

end WFoamB
