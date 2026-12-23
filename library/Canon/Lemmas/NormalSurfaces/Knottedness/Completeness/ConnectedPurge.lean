/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedPlate
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedTruncate
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedUnglue
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Good
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeProduct

/-!
# A purge keeps the boundary connected

A region that is unglued in a purge has a product cell on one side of it. The end of that cell is a
lake beside the region, and steady bridges carry it to the other side, so every new lake reaches an
old one along the boundary. Hence a purge keeps the boundary connected when plating does, and
plating does: so a step from a good stage has connected boundary when every point of the surface
is joined to a lake.

## Main results

* `PatternedComplex.exists_lake_of_mem_productDarts`: a glued region of a product cell meets an
  end.
* `PatternedComplex.IsPurgedBy.hasConnectedBoundary`.
* `PatternedComplex.IsGoodStage.hasConnectedBoundary_of_isPurgedBy`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- **A glued region of a product cell has no cap across its edge and a lake across one of its
edges.** -/
theorem exists_lake_of_mem_productDarts {V : Finset (Fin C.size)}
    (hflip : ∀ v ∈ V, C.flip v ∈ V) (hnn : ∀ v ∈ V, C.next (C.next v) ∈ V)
    (hrim : ∀ v ∈ V, C.next (C.next (C.next (C.next v))) = v)
    (hend : ∀ v ∈ V, C.kind (C.flip (C.next v)) = .lake) (hcap : ∀ v ∈ V, C.kind v ≠ .cap)
    {d : Fin C.size} (hd : d ∈ C.productDarts V) (hk : C.kind d = .glued) :
    C.kind (C.flip d) ≠ .cap ∧ ∃ e, C.SameRegion d e ∧ C.kind (C.flip e) = .lake := by
  simp only [productDarts, Finset.mem_union, Finset.mem_image] at hd
  rcases hd with (hd | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact ⟨hcap _ (hflip d hd), C.next d, ⟨1, by simp⟩, hend d hd⟩
  · have h := hend _ (hflip v hv)
    rw [next_flip] at h
    exact ⟨by rw [h]; decide, _, ⟨0, rfl⟩, h⟩
  · have e : C.flip (C.rot (C.rot v)) = C.next (C.next (C.next v)) := C.next.injective <| by
      rw [hrim v hv, next_flip, C.rot_rot_rot]
    have h := hend _ (hnn v hv)
    rw [← e, C.flip_flip, hk] at h
    cases h

namespace PlateData

variable {D : C.PlateData} {V P : Finset (Fin C.size)}

/-- A product cell among plates: its verticals come in the sides and end at lakes. -/
theorem verticals_spec (h : C.IsProductSet V) {z : Fin (C.plated D).size}
    (hz : z ∈ (D.verticals V P).map D.dartNumber.toEmbedding) :
    (C.plated D).flip z ∈ (D.verticals V P).map D.dartNumber.toEmbedding ∧
      (C.plated D).next ((C.plated D).next z) ∈ (D.verticals V P).map D.dartNumber.toEmbedding ∧
      (C.plated D).next ((C.plated D).next ((C.plated D).next ((C.plated D).next z))) = z ∧
      (C.plated D).kind ((C.plated D).flip ((C.plated D).next z)) = .lake := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hz
  simp only [verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  simp only [Equiv.coe_toEmbedding, plated_next_apply, plated_flip_apply, plated_kind_apply,
    Finset.mem_map_equiv, Equiv.symm_apply_apply, verticals, Finset.mem_filter, Finset.mem_univ,
    true_and, EmbeddingLike.apply_eq_iff_eq]
  rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
  · exact ⟨h.flip_mem _ hu, h.next_next_mem _ hu,
      congrArg PlateDart.old (Subtype.ext (h.rim _ hu)), h.kind_end _ hu⟩
  · obtain ⟨hj, k, hk, hd⟩ := hu
    rcases hj with rfl | rfl
    · exact ⟨⟨Or.inr rfl, k, Perm.sameCycle_apply_left.2 hk, hd⟩, ⟨Or.inr rfl, k, hk, hd⟩,
        congrArg (fun j => PlateDart.side (i, j)) (by decide), rfl⟩
    · exact ⟨⟨Or.inl rfl, k, Perm.sameCycle_symm_apply_left.2 hk, hd⟩, ⟨Or.inl rfl, k, hk, hd⟩,
        congrArg (fun j => PlateDart.side (i, j)) (by decide), rfl⟩
  · exact hu.elim

end PlateData

/-- **A purge keeps the boundary connected**, when plating keeps it and the plated complex is
exact. -/
theorem IsPurgedBy.hasConnectedBoundary {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    {C' : PatternedComplex} (h : C.IsPurgedBy V rs C') (hsph : C.IsSpherical)
    (hc : C.IsVertexCapped) (hb : C.IsBridgeless) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) (hV : ∀ d ∈ V, C.kind d ≠ .cap)
    (hfit : ∀ D : C.PlateData, D.IsPlateOf (C.keptDarts rs)
      (C.receivedPlates rs) →
        D.IsFitting ∧ ∀ i, D.succ i ≠ i)
    (hexact : ∀ D : C.PlateData, D.IsPlateOf (C.keptDarts rs)
      (C.receivedPlates rs) →
        D.IsFitting → (C.plated D).IsExact (ZMod 2))
    (hplated : ∀ D : C.PlateData, D.IsPlateOf (C.keptDarts rs)
      (C.receivedPlates rs) →
        D.IsFitting → (C.plated D).HasConnectedBoundary) :
    C'.HasConnectedBoundary := by
  classical
  obtain ⟨hV', -, D, W, hW, L, hL, hE, hplates, hWmem, -, -, htable⟩ := h
  obtain rfl := table_injective htable
  obtain ⟨hD, hsucc⟩ := hfit D hplates
  have hs' := hD.hasSteadyBridges_plated hs
  have hsep' := hD.hasSeparateCaps_plated hs hsep
  set Vt := (D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding
  have hspec : ∀ z ∈ Vt, _ := fun z hz => PlateData.verticals_spec hV' hz
  have side : ∀ d ∈ W, (C.plated D).kind ((C.plated D).flip d) ≠ .cap ∧
      ∃ e, (C.plated D).SameRegion d e ∧ (C.plated D).kind ((C.plated D).flip e) = .lake := by
    intro d hd
    obtain ⟨hk, hne⟩ := (hWmem d).1 hd
    have key : ∀ p, (C.plated D).kind p = .glued → p ∈ (C.plated D).productDarts Vt → _ :=
      fun p hkp hp => exists_lake_of_mem_productDarts (fun v hv => (hspec v hv).1)
        (fun v hv => (hspec v hv).2.1) (fun v hv => (hspec v hv).2.2.1)
        (fun v hv => (hspec v hv).2.2.2) (kind_verticals_ne_cap hV) hp hkp
    by_cases hp : d ∈ (C.plated D).productDarts Vt
    · exact key d hk hp
    · have hg : (C.plated D).glue d ∈ (C.plated D).productDarts Vt := by
        by_contra hg
        exact hne (iff_of_false hp hg)
      obtain ⟨h₁, e, he, hlake⟩ := key _ (((C.plated D).kind_glue d).trans hk) hg
      refine ⟨(hs' d hk) ▸ h₁, (C.plated D).glue e, ?_, ?_⟩
      · have := sameRegion_glue (((C.plated D).kind_glue d).trans hk) he
        rwa [(C.plated D).glue_glue] at this
      · have hke : (C.plated D).kind e = .glued := ((C.plated D).kind_eq_of_sameRegion he).trans
          (((C.plated D).kind_glue d).trans hk)
        rw [hs' e hke, hlake]
  have hopen := (hW.isOpenedStage (fun d hd => (side d hd).1) (PlateData.isSpherical_plated hsph)
    (PlateData.isVertexCapped_plated hc) (PlateData.isBridgeless_plated hb hsucc) hs' hsep'
    (PlateData.marksOnSeams_plated hseam)
    (hD.hasClosedMarks_plated hs hseam hsep hm)).restrict hL
  refine hE.hasConnectedBoundary hopen.kind_third (hL.hasConnectedBoundary ?_)
  exact hW.hasConnectedBoundary hs' (PlateData.isVertexCapped_plated hc)
    (fun d hd => hsep'.kind_flip_ne_cap hd) (fun d hd => (side d hd).1) (hexact D hplates hD)
    (hplated D hplates hD)
    fun d hd => hW.exists_lake_boundarySetoid (fun d hd => (side d hd).2) hd

/-- **A step from a good stage has connected boundary**, when every point of the surface is joined
to a lake. -/
theorem IsGoodStage.hasConnectedBoundary_of_isPurgedBy {C' : PatternedComplex}
    (hG : C.IsGoodStage) {P : C.Pattern}
    {V : Finset (Fin (C.cut P).size)} {rs : List (C.cut P).CapRecord}
    (h : (C.cut P).IsPurgedBy V rs C')
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q) :
    C'.HasConnectedBoundary := by
  have hs := hG.steady.cut P
  have hcap := hG.capped.cut P
  have hsep := hG.separateCaps.cut hG.steady P
  have hseam := marksOnSeams_cut hG.marksOnSeams P
  have hm := hG.closedMarks.cut hG.separateCaps hG.steady P
  have hV : ∀ d ∈ V, (C.cut P).kind d ≠ .cap := fun _ hd => h.1.kind_ne_cap hsep hd
  have hcut := hasConnectedBoundary_cut hG.spherical hG.exact hG.connectedBoundary
    (hs.hasRegularVertices hcap) hsep hP
  refine h.hasConnectedBoundary (hG.spherical.cut (P := P)) hcap (hG.bridgeless.cut P) hs hsep
    hseam hm hV (fun D hD => ⟨h.2.1.isFitting hs hsep hseam hm h.1 hD, hD.succ_ne fun p hp => ?_⟩)
    (fun D hD _ => h.2.1.isExact_plated hs hcap hseam h.1 hD (hG.exact.cut hG.spherical P))
    fun D hD hfit => h.2.1.hasConnectedBoundary_plated hD hs hcap hsep hseam h.1 hcut hfit
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  simpa using h.2.1.two_le (hG.embedded.cut P) r hr

end NormalSurfaces.Knottedness.PatternedComplex
