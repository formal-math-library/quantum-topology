/-
The invariants of the stages pass through a purge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Unglue

/-!
# Purging keeps the invariants

A purge plates, unglues the product part that is left, restricts to the rest and truncates the
opened bridges with marked seams. When no vertical of the product part is at a cap, the regions
unglued meet no cap, so the invariants of a stage hold for the result.

## Main results

* `PatternedComplex.IsPurgedBy.invariants`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The darts of a base component are verticals. -/
theorem baseComponent_subset (V : Finset (Fin C.size)) (d : Fin C.size) :
    C.baseComponent V d ⊆ V := by
  classical
  exact Finset.filter_subset _ _

/-- A vertical is in its component. -/
theorem self_mem_baseComponent {V : Finset (Fin C.size)} {d : Fin C.size} (hd : d ∈ V) :
    d ∈ C.baseComponent V d := by
  classical
  exact Finset.mem_filter.2 ⟨hd, Relation.EqvGen.refl d⟩

/-- The regions unglued round product components away from caps meet no cap. -/
theorem kind_flip_ne_cap_of_product {W V : Finset (Fin C.size)} (hW : C.IsUngluable W)
    (hs : C.HasSteadyBridges) (hV : ∀ d ∈ V, C.kind d ≠ .cap)
    (hmem : ∀ d ∈ W, d ∈ C.productDarts V ∨ C.glue d ∈ C.productDarts V)
    (hprod : ∀ d ∈ V, (C.unglue hW).IsProductSet (baseComponent (C := C.unglue hW) V d)) :
    ∀ d ∈ W, C.kind (C.flip d) ≠ .cap := by
  classical
  have hfm : ∀ v ∈ V, C.flip v ∈ V := fun v hv => baseComponent_subset (C := C.unglue hW) V v
    ((hprod v hv).flip_mem v (self_mem_baseComponent (C := C.unglue hW) hv))
  have hend : ∀ v ∈ V, C.kind (C.flip (C.next v)) ≠ .cap := fun v hv h => by
    have hk : C.unglueKind W (C.flip (C.next v)) = .lake :=
      (hprod v hv).kind_end v (self_mem_baseComponent (C := C.unglue hW) hv)
    by_cases hm : C.flip (C.next v) ∈ W
    · rw [hW.kind _ hm] at h
      cases h
    · rw [next_apply] at hm h
      simp [unglueKind, hm, h] at hk
  have key : ∀ p ∈ C.productDarts V, C.kind (C.flip p) ≠ .cap := fun p hp => by
    simp only [productDarts, Finset.mem_union, Finset.mem_image] at hp
    rcases hp with (hp | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
    · exact hV _ (hfm p hp)
    · rw [← next_flip]
      exact hend _ (hfm v hv)
    · set u := C.next (C.next v) with hu
      have hu' : u ∈ V := baseComponent_subset (C := C.unglue hW) V v
        ((hprod v hv).next_next_mem v (self_mem_baseComponent (C := C.unglue hW) hv))
      have hrim : C.next (C.next u) = v :=
        (hprod v hv).rim v (self_mem_baseComponent (C := C.unglue hW) hv)
      have hflip : C.flip (C.rot (C.rot v)) = C.next u := C.next.injective <| by
        rw [hrim, next_flip, C.rot_rot_rot]
      rw [hflip, next_apply, C.kind_next]
      exact hV u hu'
  intro d hd
  rcases hmem d hd with h | h
  · exact key d h
  · rw [← hs d (hW.kind d hd)]
    exact key _ h

/-- Verticals of a plated product part are no caps. -/
theorem kind_verticals_ne_cap {D : C.PlateData} {V P : Finset (Fin C.size)}
    (hV : ∀ d ∈ V, C.kind d ≠ .cap) :
    ∀ d ∈ (D.verticals V P).map D.dartNumber.toEmbedding, (C.plated D).kind d ≠ .cap := by
  intro d hd
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hd
  rw [Equiv.coe_toEmbedding, PlateData.plated_kind_apply]
  simp only [PlateData.verticals, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  rcases u with x | ⟨i, j⟩ | ⟨i, b⟩
  · exact hV _ hu
  · simp only [PlateData.plateKind]
    split_ifs <;> decide
  · simp [PlateData.plateKind]

/-- A purge is the seamed truncation of an opened stage: the plated complex, unglued along
regions that meet no cap and restricted to a closed list. -/
theorem IsPurgedBy.exists_openedStage {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    {C' : PatternedComplex} (h : C.IsPurgedBy V rs C') (hsph : C.IsSpherical)
    (hc : C.IsVertexCapped) (hb : C.IsBridgeless) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) (hV : ∀ d ∈ V, C.kind d ≠ .cap)
    (hfit : ∀ D : C.PlateData, D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs) →
      D.IsFitting ∧ ∀ i, D.succ i ≠ i) :
    ∃ (D : C.PlateData) (W : Finset (Fin (C.plated D).size)) (hW : (C.plated D).IsUngluable W)
      (L : List (Fin ((C.plated D).unglue hW).size))
      (hL : ((C.plated D).unglue hW).IsClosedList L)
      (hE : (((C.plated D).unglue hW).restrict L hL).IsTruncatable
        (openBridge (((C.plated D).unglue hW).restrict L hL))),
      D.IsFitting ∧ (C.plated D).HasSteadyBridges ∧
        (∀ d ∈ W, (C.plated D).kind ((C.plated D).flip d) ≠ .cap) ∧
        (((C.plated D).unglue hW).restrict L hL).IsOpenedStage ∧
        C' = (((C.plated D).unglue hW).restrict L hL).truncateSeamed hE := by
  classical
  obtain ⟨-, -, D, W, hW, L, hL, hE, hplates, hWmem, -, hdrop, htable⟩ := h
  obtain ⟨hD, hsucc⟩ := hfit D hplates
  have hs' := hD.hasSteadyBridges_plated hs
  have hcap := kind_flip_ne_cap_of_product hW hs' (kind_verticals_ne_cap hV)
    (fun d hd => by
      have h' := ((hWmem d).1 hd).2
      by_contra hne
      push Not at hne
      exact h' ⟨fun a => absurd a hne.1, fun a => absurd a hne.2⟩)
    fun d hd => (hdrop d hd).2.1
  exact ⟨D, W, hW, L, hL, hE, hD, hs', hcap, (hW.isOpenedStage hcap
    (PlateData.isSpherical_plated hsph) (PlateData.isVertexCapped_plated hc)
    (PlateData.isBridgeless_plated hb hsucc) hs' (hD.hasSeparateCaps_plated hs hsep)
    (PlateData.marksOnSeams_plated hseam) (hD.hasClosedMarks_plated hs hseam hsep hm)).restrict hL,
    table_injective htable⟩

/-- **A purge keeps the invariants of the stages**, when the plates fit and no vertical of the
product part is at a cap. -/
theorem IsPurgedBy.invariants {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    {C' : PatternedComplex} (h : C.IsPurgedBy V rs C') (hsph : C.IsSpherical)
    (hc : C.IsVertexCapped) (hb : C.IsBridgeless) (hs : C.HasSteadyBridges)
    (hsep : C.HasSeparateCaps)
    (hseam : ∀ d, C.mark d = true → C.kind d = .lake ∧ C.kind (C.flip d) = .lake)
    (hm : C.HasClosedMarks) (hV : ∀ d ∈ V, C.kind d ≠ .cap)
    (hfit : ∀ D : C.PlateData, D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs) →
      D.IsFitting ∧ ∀ i, D.succ i ≠ i) :
    C'.IsSpherical ∧ C'.IsVertexCapped ∧ C'.IsBridgeless ∧ C'.HasSteadyBridges ∧
      C'.HasSeparateCaps ∧ C'.HasRegularVertices ∧ C'.HasDiscLinks ∧
      (∀ d, C'.mark d = true → C'.kind d = .lake ∧ C'.kind (C'.flip d) = .lake) ∧
      C'.HasClosedMarks := by
  obtain ⟨D, W, hW, L, hL, hE, -, -, -, hO, rfl⟩ :=
    h.exists_openedStage hsph hc hb hs hsep hseam hm hV hfit
  exact hO.invariants_truncateSeamed hE

end NormalSurfaces.Knottedness.PatternedComplex
