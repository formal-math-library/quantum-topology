/-
Where the darts of a purged complex come from.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PurgeCells
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PieceRank
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PlateOrigins
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting

/-!
# The darts of a purged complex

A dart of a purged complex comes from a kept dart outside the product part or from a plate.  On
glued darts this is one to one and commutes with the maps of the complex, save that a dart may lead
into a plate where it led into the group collapsed there.  The glued sides of a plate follow one
another as long as no bridge beyond them is lost.

## Main definitions

* `PatternedComplex.HasRankedOrigins`.
* `PatternedComplex.plateName`: what a dart with plates stands for.

## Main results

* `PatternedComplex.IsPurgedBy.exists_rankedOrigins`.
* `PatternedComplex.HasRankedOrigins.sameRegion_of_origin`,
  `PatternedComplex.HasRankedOrigins.sameRegion_of_plate`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function Finset StateCircles

open scoped Classical

variable {X C' : PatternedComplex}

/-- The darts of `C'` come by `φ` from kept darts of `X` outside the product part or from plates
of records, as in a purge. -/
structure HasRankedOrigins (V : Finset (Fin X.size)) (rs : List X.CapRecord)
    (φ : Fin C'.size → Fin X.size ⊕ X.CapRecord) : Prop where
  /-- A dart from a dart. -/
  kept : ∀ e u, φ e = .inl u → u ∈ X.keptDarts rs ∧ u ∉ X.productDarts V
  /-- A dart from a record is that of a prism into which no product cell receives. -/
  plate : ∀ e r, φ e = .inr r → r ∈ rs ∧ ¬ C'.IsCore e ∧
    ∀ o ∈ r.out, X.glue o ∉ X.productDarts V
  /-- The weight of a plate. -/
  plate_weight : ∀ e r, φ e = .inr r → weight (cellDarts e) ≤ 12 * (r.out.length + 1) ∧
    (r.out.length = 1 → weight (cellDarts e) < 24)
  /-- The darts from darts of one cell make one cell. -/
  cell_old : ∀ e e' u u', φ e = .inl u → φ e' = .inl u' →
    (C'.cellSetoid e e' ↔ X.cellSetoid u u')
  /-- The darts from one record make one cell. -/
  cell_plate : ∀ e e' r, φ e = .inr r → φ e' = .inr r → C'.cellSetoid e e'
  /-- A cell from a record is that record's alone. -/
  plate_congr : ∀ e e' r, φ e = .inr r → C'.cellSetoid e e' → φ e' = .inr r
  /-- A cell is no heavier than the one it comes from. -/
  weight_le : ∀ e u, φ e = .inl u → weight (cellDarts e) ≤ weight (cellDarts u)
  /-- It has no more bridge darts. -/
  bridge_le : ∀ e u, φ e = .inl u →
    (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (cellDarts u)).card
  /-- Core darts come from core darts. -/
  core : ∀ e, C'.IsCore e → ∃ u, φ e = .inl u ∧ X.IsCore u
  /-- Core cells gain no rank. -/
  rank : ∀ e u, φ e = .inl u → C'.IsCore e → weight (cellDarts u) ≤ 120 →
    C'.cellRank e ≤ X.cellRank u
  /-- Glued darts come from glued darts. -/
  kind : ∀ e u, φ e = .inl u → C'.kind e = .glued → X.kind u = .glued
  /-- Glued darts come one to one. -/
  injective : ∀ e e' u, φ e = .inl u → φ e' = .inl u → C'.kind e = .glued → C'.kind e' = .glued →
    e = e'
  /-- The rims are kept. -/
  next : ∀ e u, φ e = .inl u → C'.kind e = .glued → φ (C'.next e) = .inl (X.next u)
  /-- The edges between glued regions are kept. -/
  flip : ∀ e u, φ e = .inl u → C'.kind e = .glued → C'.kind (C'.flip e) = .glued →
    φ (C'.flip e) = .inl (X.flip u)
  /-- The gluing is kept, or leads into the plate of the group beyond. -/
  glue : ∀ e u, φ e = .inl u → C'.kind e = .glued → φ (C'.glue e) = .inl (X.glue u) ∨
    ∃ r, φ (C'.glue e) = .inr r ∧ ∃ o ∈ r.out, X.SameRegion (X.glue o) u
  /-- A plate is glued to darts from darts. -/
  plate_glue : ∀ e r, φ e = .inr r → C'.kind e = .glued → ∃ u, φ (C'.glue e) = .inl u
  /-- The glued sides of a plate follow one another when no bridge beyond it is lost. -/
  plate_linked : ∀ e e' r, φ e = .inr r → φ e' = .inr r → C'.kind e = .glued →
    C'.kind e' = .glued →
    (∀ x u, φ x = .inl u → C'.kind x = .glued → φ (C'.glue x) = .inr r → X.IsBridge u →
      C'.kind (C'.flip x) = .glued) →
    Relation.EqvGen C'.GluedStep e e'

namespace HasRankedOrigins

variable {V : Finset (Fin X.size)} {rs : List X.CapRecord}
  {φ : Fin C'.size → Fin X.size ⊕ X.CapRecord} (h : HasRankedOrigins V rs φ)
include h

/-- A cell gains no excess. -/
theorem chordExcess_le {e : Fin C'.size} {u : Fin X.size} (he : φ e = .inl u) :
    chordExcess e ≤ chordExcess u := by
  have := h.weight_le e u he
  have := h.bridge_le e u he
  simp only [chordExcess]
  omega

/-- A glued dart goes along its rim with the dart it comes from. -/
theorem iterate_next {e : Fin C'.size} {u : Fin X.size} (he : φ e = .inl u)
    (hk : C'.kind e = .glued) (n : ℕ) :
    φ (C'.next^[n] e) = .inl (X.next^[n] u) ∧ C'.kind (C'.next^[n] e) = .glued := by
  induction n with
  | zero => exact ⟨he, hk⟩
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact ⟨h.next _ _ ih.1 ih.2, (C'.kind_next _).trans ih.2⟩

/-- Glued darts from one region are in one region. -/
theorem sameRegion_of_origin {e e' : Fin C'.size} {u u' : Fin X.size} (he : φ e = .inl u)
    (he' : φ e' = .inl u') (hk : C'.kind e = .glued) (hk' : C'.kind e' = .glued)
    (hu : X.SameRegion u u') : C'.SameRegion e e' := by
  obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hu
  obtain ⟨h₁, h₂⟩ := h.iterate_next he hk n
  exact h.injective _ _ _ h₁ he' h₂ hk' ▸ sameRegion_iterate_next n e

/-- Beyond a glued dart of a plate is the region of a receiver of its record. -/
theorem exists_glue_plate {x : Fin C'.size} {r : X.CapRecord} (hx : φ x = .inr r)
    (hkx : C'.kind x = .glued) :
    ∃ u, φ (C'.glue x) = .inl u ∧ ∃ o ∈ r.out, X.SameRegion (X.glue o) u := by
  obtain ⟨u, hu⟩ := h.plate_glue x r hx hkx
  refine ⟨u, hu, ?_⟩
  rcases h.glue _ u hu ((C'.kind_glue x).trans hkx) with h' | ⟨r', hr', o, ho, hreg⟩ <;>
    rw [C'.glue_glue] at *
  · rw [hx] at h'
    cases h'
  · obtain rfl : r = r' := Sum.inr.inj (hx.symm.trans hr')
    exact ⟨o, ho, hreg⟩

/-- A plate with one receiving region has one glued region. -/
theorem sameRegion_of_plate {e e' : Fin C'.size} {r : X.CapRecord} (he : φ e = .inr r)
    (hlen : r.out.length = 1) (hk : C'.kind e = .glued) (hk' : C'.kind e' = .glued)
    (hcell : C'.cellSetoid e e') : C'.SameRegion e e' := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
  obtain ⟨u, hu, o, ho, hou⟩ := h.exists_glue_plate he hk
  obtain ⟨u', hu', o', ho', hou'⟩ := h.exists_glue_plate (h.plate_congr e e' r he hcell) hk'
  rw [ha, List.mem_singleton] at ho ho'
  subst ho ho'
  have hg := h.sameRegion_of_origin hu hu' ((C'.kind_glue e).trans hk)
    ((C'.kind_glue e').trans hk') (hou.symm.trans hou')
  exact C'.glue_glue e ▸ C'.glue_glue e' ▸ sameRegion_glue ((C'.kind_glue e).trans hk) hg

end HasRankedOrigins

/-- The dart of `X` or the record that a dart with plates stands for. -/
def plateName {D : X.PlateData} (rec : Fin D.sides → X.CapRecord) :
    D.PlateDart → Fin X.size ⊕ X.CapRecord
  | .old x => .inl x.1
  | .side (i, _) => .inr (rec i)
  | .cover i _ => .inr (rec i)

/-- Only kept darts stand for darts. -/
theorem plateName_eq_inl {D : X.PlateData} {rec : Fin D.sides → X.CapRecord} {v : D.PlateDart}
    {u : Fin X.size} (he : plateName rec v = .inl u) :
    ∃ hu : u ∈ D.kept, v = .old ⟨u, hu⟩ := by
  rcases v with x | ⟨i, j⟩ | ⟨i, b⟩ <;> cases he
  exact ⟨x.2, rfl⟩

/-- A dart standing for a record is one of the plate. -/
theorem plateName_eq_inr {D : X.PlateData} {rec : Fin D.sides → X.CapRecord} {v : D.PlateDart}
    {r : X.CapRecord} (he : plateName rec v = .inr r) :
    ∃ i, r = rec i ∧ D.dartNumber v ∈ D.plateDarts i ∧
      ((∃ j, v = .side (i, j)) ∨ ∃ b, v = .cover i b) := by
  rcases v with x | ⟨i, j⟩ | ⟨i, b⟩ <;> cases he
  · exact ⟨i, rfl, D.mem_plateDarts_iff.2 (.inl ⟨i, j, Perm.SameCycle.refl _ _, rfl⟩), by simp⟩
  · exact ⟨i, rfl, D.mem_plateDarts_iff.2 (.inr ⟨i, b, Perm.SameCycle.refl _ _, rfl⟩), by simp⟩

/-- A dart of a plate is in the cell of its covers. -/
theorem cellSetoid_cover {D : X.PlateData} {i : Fin D.sides} {v : D.PlateDart}
    (hv : D.dartNumber v ∈ D.plateDarts i) :
    (X.plated D).cellSetoid (D.dartNumber (.cover i false)) (D.dartNumber v) :=
  mem_cellDarts.1 ((D.cellDarts_plate i).symm ▸ hv)

/-- Kept darts are in one cell with plates exactly when they are in one cell. -/
theorem cellSetoid_old_iff {D : X.PlateData} {u u' : Fin X.size} (hu : u ∈ D.kept)
    (hu' : u' ∈ D.kept) :
    (X.plated D).cellSetoid (D.dartNumber (.old ⟨u, hu⟩)) (D.dartNumber (.old ⟨u', hu'⟩)) ↔
      X.cellSetoid u u' := by
  obtain ⟨g, hg, hmapg⟩ := D.exists_isCellMap_old ⟨u, hu⟩
  rw [← hg u hu, ← hg u' hu', ← mem_cellDarts, hmapg.cellDarts_eq]
  refine ⟨fun hh => ?_, fun hh => mem_image_of_mem g (mem_cellDarts.2 hh)⟩
  obtain ⟨z, hz, hzu⟩ := mem_image.1 hh
  have hzk := D.cellDarts_subset_kept hu hz
  rw [hg z hzk, hg u' hu'] at hzu
  have hzu' : z = u' := by simpa using hzu
  exact hzu' ▸ mem_cellDarts.1 hz

/-- The weight of the plate of a record. -/
theorem IsCollapseList.weight_plateDarts_le {V : Finset (Fin X.size)} {rs : List X.CapRecord}
    (hrs : X.IsCollapseList V rs) {D : X.PlateData}
    (hplates : D.IsPlateOf (X.keptDarts rs) (X.receivedPlates rs))
    {rec : Fin D.sides → X.CapRecord} (hrecmem : ∀ i, rec i ∈ rs)
    (hrecof : ∀ i k c, D.succ.SameCycle i k → D.side k = some c →
      ∃ o ∈ (rec i).out, c = X.glue o) (i : Fin D.sides) :
    weight (C := X.plated D) (D.plateDarts i) ≤ 12 * ((rec i).out.length + 1) ∧
      ((rec i).out.length = 1 → weight (C := X.plated D) (D.plateDarts i) < 24) := by
  have hne : ∀ r ∈ rs, r.out ≠ [] := fun r hr e => by
    have := hrs.receiver r hr
    simp [CapRecord.isInto, CapRecord.receiver, e] at this
  obtain ⟨p, hp, ⟨k, hk, hsk⟩, hw₁, hw₂⟩ := hplates.weight_plate_le (fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact ⟨fun e => hne r hr (List.map_eq_nil_iff.1 e), Nat.le_of_lt_succ r.lakes.2⟩) i
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
  obtain ⟨o, l, hol⟩ := List.exists_cons_of_ne_nil (hne r hr)
  rw [show (r.out.map X.glue)[0]? = some (X.glue o) by simp [hol]] at hsk
  obtain ⟨o', ho', e'⟩ := hrecof i k _ hk hsk
  obtain rfl : r = rec i := by
    by_contra hne'
    have : Std.Symm fun r s : X.CapRecord => Disjoint r.node s.node := ⟨fun _ _ h => h.symm⟩
    exact disjoint_left.1 (hrs.disjoint.forall hr (hrecmem i) hne')
      (hrs.out_mem r hr o (by simp [hol])).1
      (X.glue.injective e' ▸ (hrs.out_mem _ (hrecmem i) o' ho').1)
  simpa only [List.length_map] using And.intro hw₁ hw₂

/-- Sides with one record are in one plate. -/
theorem sameCycle_of_record_eq {D : X.PlateData} {rec : Fin D.sides → X.CapRecord}
    {f : ∀ i, Fin ((rec i).out.length + (rec i).lakes.1) → Fin D.sides}
    (hside : ∀ i k, D.side (f i k) = ((rec i).out.map X.glue)[(k : ℕ)]?)
    (hcyc : ∀ i j, D.succ.SameCycle i j ↔ ∃ k, f i k = j)
    (hone : ∀ i, ∃ k, D.succ.SameCycle i k ∧ ∃ o ∈ (rec i).out, D.side k = some (X.glue o))
    {i i' : Fin D.sides} (hii : rec i = rec i') : D.succ.SameCycle i i' := by
  obtain ⟨k, hk, o, ho, hsk⟩ := hone i
  obtain ⟨m, hm', hom⟩ := List.mem_iff_getElem.1 (hii ▸ ho)
  have hk' : D.succ.SameCycle i' (f i' ⟨m, by omega⟩) := (hcyc i' _).2 ⟨_, rfl⟩
  have hkk : k = f i' ⟨m, by omega⟩ := congrArg Prod.fst
    (D.corner_injective (k, 0) (f i' ⟨m, by omega⟩, 0) (X.glue o) (X.glue o) hsk
      (by rw [hside]; simp [hm', hom]) rfl)
  exact hk.trans (hkk ▸ hk'.symm)

section Fields

variable {D : X.PlateData} {W : Finset (Fin (X.plated D).size)}
  {hW : (X.plated D).IsUngluable W} {L : List (Fin ((X.plated D).unglue hW).size)}
  (hL : ((X.plated D).unglue hW).IsClosedList L)
  (hE : (((X.plated D).unglue hW).restrict L hL).IsTruncatable
    (openBridge (((X.plated D).unglue hW).restrict L hL)))

/-- Darts are in one cell exactly when their darts with plates are. -/
theorem cellSetoid_plateOrigin_iff (e e' : Fin (truncateSeamed hE).size) :
    (truncateSeamed hE).cellSetoid e e' ↔ (X.plated D).cellSetoid
      (D.dartNumber (plateOrigin hL hE e)) (D.dartNumber (plateOrigin hL hE e')) := by
  rw [dartNumber_plateOrigin, dartNumber_plateOrigin]
  exact cellSetoid_truncateSeamed_iff hW hL hE e e'

/-- The gluing of a kept dart is kept, or leads into the plate of a group it was glued to. -/
theorem plateName_glue {rec : Fin D.sides → X.CapRecord}
    (hrecof : ∀ i k c, D.succ.SameCycle i k → D.side k = some c →
      ∃ o ∈ (rec i).out, c = X.glue o)
    {e : Fin (truncateSeamed hE).size} (hk : (truncateSeamed hE).kind e = .glued)
    {u : Fin X.size} (hu : u ∈ D.kept) (hv : plateOrigin hL hE e = .old ⟨u, hu⟩) :
    plateName rec (plateOrigin hL hE ((truncateSeamed hE).glue e)) = .inl (X.glue u) ∨
      ∃ r, plateName rec (plateOrigin hL hE ((truncateSeamed hE).glue e)) = .inr r ∧
        ∃ o ∈ r.out, X.SameRegion (X.glue o) u := by
  rw [plateOrigin_glue hL hE hk, hv]
  by_cases hq : ∃ z, D.IsCorner z u
  · obtain ⟨⟨i, j⟩, hz⟩ := hq
    rw [D.plateGlue_corner hz]
    obtain ⟨d, hd, hdu⟩ := id hz
    obtain ⟨o, ho, rfl⟩ := hrecof i i d (Perm.SameCycle.refl _ _) hd
    exact .inr ⟨rec i, rfl, o, ho, hdu ▸ sameRegion_iterate_next _ _⟩
  · rw [D.plateGlue_old hu hq]
    exact .inl rfl

/-- A glued dart of a plate is glued to a kept one. -/
theorem exists_plateName_glue_of_plate {rec : Fin D.sides → X.CapRecord}
    {e : Fin (truncateSeamed hE).size} (hk : (truncateSeamed hE).kind e = .glued)
    {i : Fin D.sides} (hv : (∃ j, plateOrigin hL hE e = .side (i, j)) ∨
      ∃ b, plateOrigin hL hE e = .cover i b) :
    ∃ u, plateName rec (plateOrigin hL hE ((truncateSeamed hE).glue e)) = .inl u := by
  have hkp : D.plateKind (plateOrigin hL hE e) = .glued := plateKind_plateOrigin hL hE hk
  rw [plateOrigin_glue hL hE hk]
  rcases hv with ⟨j, hv⟩ | ⟨b, hv⟩
  · rcases D.exists_isCorner_or_none (i, j) with ⟨c, hc'⟩ | hnone
    · exact ⟨c, by rw [hv, D.plateGlue_side hc']; rfl⟩
    · simp [hv, PlateData.plateKind, hnone] at hkp
  · simp [hv, PlateData.plateKind] at hkp

/-- A cell gains neither weight nor bridge darts over the kept one it comes from. -/
theorem weight_le_of_plateOrigin_old {e : Fin (truncateSeamed hE).size} {x : D.kept}
    (hv : plateOrigin hL hE e = .old x) :
    weight (cellDarts e) ≤ weight (cellDarts x.1) ∧
      (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (cellDarts x.1)).card := by
  obtain ⟨g, hg, hmapg⟩ := D.exists_isCellMap_old x
  obtain ⟨h₁, h₂, -⟩ := truncateSeamed_cell_le hW hL hE e
  rw [← dartNumber_plateOrigin hL hE, hv, ← hg x.1 x.2] at h₁ h₂
  exact ⟨h₁.trans hmapg.weight_le, h₂.trans hmapg.card_bridgeDarts_le⟩

/-- A core dart comes from a kept core dart. -/
theorem exists_old_of_isCore_purged (hR : (((X.plated D).unglue hW).restrict L hL).IsSpherical)
    {e : Fin (truncateSeamed hE).size} (he : (truncateSeamed hE).IsCore e) :
    ∃ x : D.kept, plateOrigin hL hE e = .old x ∧ X.IsCore x.1 := by
  have hpc := (truncateSeamed_cell_le hW hL hE e).2.2 hR he
  rw [← dartNumber_plateOrigin hL hE] at hpc
  obtain ⟨x, hx⟩ := D.exists_old_of_isCore hpc
  have hx' : plateOrigin hL hE e = .old x := (D.dartNumber.injective hx).symm
  refine ⟨x, hx', fun hp => hpc ?_⟩
  obtain ⟨g, hg, hmapg⟩ := D.exists_isCellMap_old x
  rw [hx', ← hg x.1 x.2]
  exact hmapg.isPrismCell hp

/-- A core cell gains no rank over the kept one it comes from. -/
theorem cellRank_le_of_plateOrigin_old (hR : (((X.plated D).unglue hW).restrict L hL).IsSpherical)
    {e : Fin (truncateSeamed hE).size} {x : D.kept} (hv : plateOrigin hL hE e = .old x)
    (hk : (truncateSeamed hE).IsCore e) (hw : weight (cellDarts x.1) ≤ 120) :
    (truncateSeamed hE).cellRank e ≤ X.cellRank x.1 := by
  have hall := (D.isShrinking_plated.trans (isShrinking_unglue hW)).trans
    ((isShrinking_restrict hL).trans (isShrinking_truncateSeamed hR hE))
  have hf : ∀ z : {z // (X.plated D).IsCore z},
      z.1 = L.get (truncOrigin ((truncEquiv _).symm e)) → D.coreOrigin z = x.1 := by
    rintro z hz
    obtain ⟨hx, hxz⟩ := D.dartNumber_coreOrigin z
    rw [hz, ← dartNumber_plateOrigin hL hE, hv] at hxz
    exact congrArg Subtype.val (PlateData.PlateDart.old.inj (D.dartNumber.injective hxz))
  have hle := hall.le ⟨e, hk⟩
  rw [hf _ rfl] at hle
  exact (hle hw).2

/-- The plate of a record is not core and weighs as little as the record allows. -/
theorem not_isCore_and_weight_le_of_plate
    (hR : (((X.plated D).unglue hW).restrict L hL).IsSpherical)
    {e : Fin (truncateSeamed hE).size} {i : Fin D.sides}
    (hi : D.dartNumber (plateOrigin hL hE e) ∈ D.plateDarts i) :
    ¬ (truncateSeamed hE).IsCore e ∧
      weight (cellDarts e) ≤ weight (C := X.plated D) (D.plateDarts i) := by
  obtain ⟨h₁, -, h₃⟩ := truncateSeamed_cell_le hW hL hE e
  rw [← dartNumber_plateOrigin hL hE] at h₁ h₃
  refine ⟨fun hcore => h₃ hR hcore ((D.isPrismCell_plate i).congr (cellSetoid_cover hi)), ?_⟩
  rwa [(cellDarts_eq_of_cellSetoid (cellSetoid_cover hi)).symm.trans (D.cellDarts_plate i)] at h₁

/-- A cell from a record is that record's alone, and is one cell. -/
theorem plateName_congr {rec : Fin D.sides → X.CapRecord}
    (hreccycle : ∀ i k, D.succ.SameCycle i k → rec i = rec k)
    (hsame : ∀ i i', rec i = rec i' → D.succ.SameCycle i i')
    {e : Fin (truncateSeamed hE).size} {r : X.CapRecord}
    (he : plateName rec (plateOrigin hL hE e) = .inr r) (e' : Fin (truncateSeamed hE).size) :
    (truncateSeamed hE).cellSetoid e e' ↔ plateName rec (plateOrigin hL hE e') = .inr r := by
  obtain ⟨i, rfl, hi, -⟩ := plateName_eq_inr he
  rw [cellSetoid_plateOrigin_iff]
  refine ⟨fun hee' => ?_, fun he' => ?_⟩
  · have hm' : D.dartNumber (plateOrigin hL hE e') ∈ D.plateDarts i := by
      rw [← D.cellDarts_plate i, mem_cellDarts]
      exact Setoid.trans' _ (cellSetoid_cover hi) hee'
    rcases D.mem_plateDarts_iff.1 hm' with ⟨k, j, hk, hkv⟩ | ⟨k, b, hk, hkv⟩
    all_goals
      rw [hkv]
      exact congrArg Sum.inr (hreccycle i k hk).symm
  · obtain ⟨i', hii, hi', -⟩ := plateName_eq_inr he'
    refine Setoid.trans' _ (Setoid.symm' _ (cellSetoid_cover hi))
      (Setoid.trans' _ (cellSetoid_cover (i := i) ?_) (cellSetoid_cover hi'))
    exact D.mem_plateDarts_iff.2 (.inr ⟨i', false, hsame i i' hii, rfl⟩)

end Fields

/-- **The darts of a purged complex.** -/
theorem IsPurgedBy.exists_rankedOrigins {V : Finset (Fin X.size)} {rs : List X.CapRecord}
    (h : X.IsPurgedBy V rs C') (hsph : X.IsSpherical) (hs : X.HasSteadyBridges)
    (hsc : X.HasSeparateCaps)
    (hm : ∀ d, X.mark d = true → X.kind d = .lake ∧ X.kind (X.flip d) = .lake)
    (hc : X.HasClosedMarks) : ∃ φ, HasRankedOrigins (C' := C') V rs φ := by
  obtain ⟨hV, hrs, D, W, hW, L, hL, hE, hplates, hWmem, hLmem, -, htable⟩ := h
  obtain rfl := table_injective htable
  have hfit : D.IsFitting := hrs.isFitting hs hsc hm hc hV hplates
  have hR : (((X.plated D).unglue hW).restrict L hL).IsSpherical :=
    IsSpherical.restrict hL (PlateData.isSpherical_plated hsph : (X.plated D).IsSpherical)
  let at' : Fin (truncateSeamed hE).size → D.PlateDart := plateOrigin hL hE
  have hnot : ∀ e, D.dartNumber (at' e) ∉ (X.plated D).productDarts
      ((D.verticals V (X.productDarts V)).map D.dartNumber.toEmbedding) := fun e => by
    rw [show D.dartNumber (at' e) = _ from dartNumber_plateOrigin hL hE e]
    exact (hLmem _).1 (List.get_mem L _)
  obtain ⟨rec, f, hrecmem, hside, hsucc, hcyc, hone, hrecof, hreccycle⟩ :=
    hrs.exists_recordBlocks hplates
  have hsame : ∀ i i', rec i = rec i' → D.succ.SameCycle i i' := fun i i' hii =>
    sameCycle_of_record_eq hside hcyc hone hii
  -- no receiving cell of a plate that is left is in the product part
  have hrecout : ∀ e i, ((∃ j, at' e = .side (i, j)) ∨ ∃ b, at' e = .cover i b) →
      ∀ k d, D.succ.SameCycle i k → D.side k = some d → d ∉ X.productDarts V := by
    intro e i hv k d hik hd hp
    exact hnot e ((D.mem_productDarts_side _ i hv).2 ⟨k, hik, d, hd, hp⟩)
  refine ⟨fun e => plateName rec (at' e), fun e u he => ?_, fun e r he => ?_, fun e r he => ?_,
    fun e e' u u' he he' => ?_, fun e e' r he he' => ?_, fun e e' r he hee' => ?_,
    fun e u he => ?_, fun e u he => ?_, fun e he => ?_, fun e u he hk => ?_, fun e u he hk => ?_,
    fun e e' u he he' hk hk' => ?_, fun e u he hk => ?_, fun e u he hk hk' => ?_,
    fun e u he hk => ?_, fun e r he hk => ?_, fun e e' r he he' hk hk' hlost => ?_⟩
  · -- a dart from a dart
    obtain ⟨hu, hv⟩ := plateName_eq_inl he
    have := hnot e
    rw [hv] at this
    exact ⟨hplates.kept_eq ▸ hu, fun hp => this ((D.mem_productDarts_old _).2 hp)⟩
  · -- a dart from a record
    obtain ⟨i, rfl, hi, hv⟩ := plateName_eq_inr he
    refine ⟨hrecmem i, (not_isCore_and_weight_le_of_plate hL hE hR hi).1, fun o ho => ?_⟩
    obtain ⟨m, hm', rfl⟩ := List.mem_iff_getElem.1 ho
    exact hrecout e i hv _ _ ((hcyc i (f i ⟨m, by omega⟩)).2 ⟨_, rfl⟩)
      (by rw [hside]; simp [hm'])
  · -- its weight
    obtain ⟨i, rfl, hi, -⟩ := plateName_eq_inr he
    obtain ⟨hw₁, hw₂⟩ := hrs.weight_plateDarts_le hplates hrecmem hrecof i
    have h₁ := (not_isCore_and_weight_le_of_plate hL hE hR hi).2
    exact ⟨h₁.trans hw₁, fun h1 => h₁.trans_lt (hw₂ h1)⟩
  · -- one cell from one cell
    obtain ⟨hu, hv⟩ := plateName_eq_inl he
    obtain ⟨hu', hv'⟩ := plateName_eq_inl he'
    rw [cellSetoid_plateOrigin_iff, show plateOrigin hL hE e = _ from hv,
      show plateOrigin hL hE e' = _ from hv', cellSetoid_old_iff]
  · -- one cell from one record
    exact (plateName_congr hL hE hreccycle hsame he e').2 he'
  · -- a cell from a record is that of its record alone
    exact (plateName_congr hL hE hreccycle hsame he e').1 hee'
  · -- the weight
    exact (weight_le_of_plateOrigin_old hL hE (plateName_eq_inl he).2).1
  · -- the bridge darts
    exact (weight_le_of_plateOrigin_old hL hE (plateName_eq_inl he).2).2
  · -- core darts
    obtain ⟨x, hx, hcore⟩ := exists_old_of_isCore_purged hL hE hR he
    exact ⟨x.1, congrArg (plateName rec) hx, hcore⟩
  · -- the rank
    exact cellRank_le_of_plateOrigin_old hL hE hR (plateName_eq_inl he).2 hk
  · -- glued darts
    obtain ⟨hu, hv⟩ := plateName_eq_inl he
    have : D.plateKind (at' e) = .glued := plateKind_plateOrigin hL hE hk
    rwa [hv] at this
  · -- one to one
    exact plateOrigin_inj hL hE hk hk'
      ((plateName_eq_inl he).2.trans (plateName_eq_inl he').2.symm)
  · -- rims
    obtain ⟨hu, hv⟩ := plateName_eq_inl he
    show plateName rec _ = _
    rw [show at' ((truncateSeamed hE).next e) = D.plateNext (at' e)
      from plateOrigin_next hL hE hk, hv]
    rfl
  · -- edges
    obtain ⟨hu, hv⟩ := plateName_eq_inl he
    show plateName rec _ = _
    rw [show at' ((truncateSeamed hE).flip e) = D.plateFlip (at' e)
      from plateOrigin_flip hL hE hk hk', hv]
    rfl
  · -- gluing
    exact plateName_glue hL hE hrecof hk _ (plateName_eq_inl he).2
  · -- gluing at plates
    obtain ⟨i, rfl, -, hv⟩ := plateName_eq_inr he
    exact exists_plateName_glue_of_plate hL hE hk hv
  · -- glued sides follow one another
    obtain ⟨i, rfl, hi, hv⟩ := plateName_eq_inr he
    obtain ⟨i', hii, hi', hv'⟩ := plateName_eq_inr he'
    refine eqvGen_gluedStep_of_plate hL hE hV hfit hWmem hLmem (List.length_pos_iff.2 fun e => by
      have := hrs.receiver _ (hrecmem i)
      simp [CapRecord.isInto, CapRecord.receiver, e] at this)
      (hside i) (hsucc i) (hcyc i) (hrecout e i hv) ?_ hk hk'
      ⟨i, Perm.SameCycle.refl _ _, hv⟩ ⟨i', hsame i i' hii, hv'⟩
    rintro x u hx hkx ⟨k, j, hik, hgl⟩ hbr
    refine hlost x u.1 (congrArg (plateName rec) hx) hkx ?_ hbr
    show plateName rec _ = _
    rw [show at' _ = _ from hgl]
    exact congrArg Sum.inr (hreccycle i k hik).symm

end NormalSurfaces.Knottedness.PatternedComplex
