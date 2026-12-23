/-
The cells of a purged complex in the complex with the plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.PurgeDescent
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Truncation
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Restrict

/-!
# The cells of a purged complex in the plated complex

A purge leaves cells of the plated complex outside the product part, each once.  A cell gains no
weight and no bridge, and its glued darts come one to one from glued darts.  After ungluing,
leaving out and truncating a core cell comes from a core cell.

## Main definitions

* `PatternedComplex.HasPlatedOrigins`.

## Main results

* `PatternedComplex.HasPlatedOrigins.card_glued_le`.
* `PatternedComplex.truncateSeamed_cell_le`, `PatternedComplex.cellSetoid_truncateSeamed_iff`.
* `PatternedComplex.PlateData.exists_isCellMap_old`.
* `PatternedComplex.IsPurgedBy.exists_platedOrigins`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

open scoped Classical

variable {C C' : PatternedComplex}

/-- The cells of `C'` are cells of `C` outside `T` by `g`, each once, no heavier and with no more
bridges, and glued darts one to one from glued darts. -/
structure HasPlatedOrigins (T : Finset (Fin C.size)) (g : Fin C'.size → Fin C.size) : Prop where
  /-- A cell goes to a cell, and two cells go to two. -/
  cell_iff : ∀ x y, C.cellSetoid (g x) (g y) ↔ C'.cellSetoid x y
  /-- No weight is gained. -/
  weight_le : ∀ x, weight (cellDarts x) ≤ weight (cellDarts (g x))
  /-- No bridge is gained. -/
  card_bridgeDarts_le : ∀ x,
    (bridgeDarts (cellDarts x)).card ≤ (bridgeDarts (cellDarts (g x))).card
  /-- Glued darts come from glued darts. -/
  glued : ∀ x, C'.kind x = .glued → C.kind (g x) = .glued
  /-- Glued darts come one to one. -/
  injective : ∀ x y, C'.kind x = .glued → C'.kind y = .glued → g x = g y → x = y
  /-- Nothing comes from `T`. -/
  not_mem : ∀ x, g x ∉ T

namespace HasPlatedOrigins

variable {T : Finset (Fin C.size)} {g : Fin C'.size → Fin C.size} (h : HasPlatedOrigins T g)
include h

/-- The glued darts are no more. -/
theorem card_glued_le (x : Fin C'.size) :
    ({y ∈ cellDarts x | C'.kind y = .glued} : Finset (Fin C'.size)).card ≤
      ({y ∈ cellDarts (g x) | C.kind y = .glued} : Finset (Fin C.size)).card :=
  Finset.card_le_card_of_injOn g (fun y hy => by
    obtain ⟨hy, hk⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨mem_cellDarts.2 ((h.cell_iff _ _).2 (mem_cellDarts.1 hy)),
      h.glued y hk⟩) fun a ha b hb =>
    h.injective a b (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2

end HasPlatedOrigins

namespace IsCellMap

variable {g : Fin C.size → Fin C'.size} {d : Fin C.size} (h : IsCellMap g d)
include h

/-- The glued darts are no more. -/
theorem card_glued_le :
    ({x ∈ cellDarts (g d) | C'.kind x = .glued} : Finset (Fin C'.size)).card ≤
      ({x ∈ cellDarts d | C.kind x = .glued} : Finset (Fin C.size)).card := by
  refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_image_le (f := g))
  obtain ⟨hv, hk⟩ := Finset.mem_filter.1 hv
  rw [h.cellDarts_eq] at hv
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
  exact Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hx, h.kind_eq_glued hx hk⟩)

/-- The bridge darts are no more. -/
theorem card_bridgeDarts_le :
    (bridgeDarts (cellDarts (g d))).card ≤ (bridgeDarts (cellDarts d)).card :=
  (Finset.card_le_card h.bridgeDarts_subset).trans Finset.card_image_le

end IsCellMap

/-- **A kept cell goes onto its cell in the plated complex.** -/
theorem PlateData.exists_isCellMap_old (D : C.PlateData) (x : D.kept) :
    ∃ g : Fin C.size → Fin (C.plated D).size,
      (∀ y (hy : y ∈ D.kept), g y = D.dartNumber (.old ⟨y, hy⟩)) ∧ IsCellMap g x.1 := by
  let g : Fin C.size → Fin (C.plated D).size := fun y =>
    if hy : y ∈ D.kept then D.dartNumber (.old ⟨y, hy⟩) else D.dartNumber (.old x)
  have hg : ∀ y (hy : y ∈ D.kept), g y = D.dartNumber (.old ⟨y, hy⟩) := fun y hy => dif_pos hy
  have hK := D.cellDarts_subset_kept x.2
  refine ⟨g, hg, fun a ha b hb e => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy => Or.inl ?_⟩
  · rw [hg a (hK ha), hg b (hK hb)] at e
    simpa using D.dartNumber.injective e
  · rw [hg y (hK hy), hg _ (D.rot_mem _ (hK hy)), PlateData.plated_rot_apply]
    simp [PlateData.plateFlip, PlateData.plateNext, C.flip_flip]
  · rw [hg y (hK hy), hg _ (D.flip_mem _ (hK hy)), PlateData.plated_flip_apply]
    rfl
  · rw [hg y (hK hy), PlateData.plated_kind_apply]
    rfl

/-- A glued dart of a truncated complex is an old one, with the maps of the old complex on it. -/
theorem exists_old_of_glued_truncate {E : Fin C.size → Bool} (hE : C.IsTruncatable E)
    {e : Fin (truncateSeamed hE).size} (he : (truncateSeamed hE).kind e = .glued) :
    ∃ x, e = truncEquiv E (.old x) ∧ C.kind x = .glued ∧
      (truncateSeamed hE).next e = truncEquiv E (.old (C.next x)) ∧
      (truncateSeamed hE).glue e = truncEquiv E (.old (C.glue x)) ∧
      ((truncateSeamed hE).kind ((truncateSeamed hE).flip e) = .glued ↔
        ¬ E x = true ∧ C.kind (C.flip x) = .glued) ∧
      (¬ E x = true → (truncateSeamed hE).flip e = truncEquiv E (.old (C.flip x))) := by
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
  replace he : truncKind u = .glued := (truncate_kind hE u).symm.trans he
  rcases u with x | w | w | w
  · have hf : (truncateSeamed hE).flip (truncEquiv E (.old x)) =
        truncEquiv E (truncFlip (.old x)) := truncate_flip hE _
    refine ⟨x, rfl, he, (truncate_next hE _).trans (congrArg _ (truncNext_old_of_glued hE he)),
      truncate_glue hE _, ?_, fun h => by rw [hf, truncFlip, dif_neg h]⟩
    rw [hf, show (truncateSeamed hE).kind (truncEquiv E (truncFlip (.old x))) =
      truncKind (truncFlip (.old x)) from truncate_kind hE _, truncFlip]
    by_cases h : E x = true <;> simp [truncKind, h]
  · cases he
  · cases he
  · exact absurd he (hE.third w.1 w.2)

section

variable {W : Finset (Fin C.size)} (hW : C.IsUngluable W) {L : List (Fin (C.unglue hW).size)}
  (hL : (C.unglue hW).IsClosedList L) {E : Fin ((C.unglue hW).restrict L hL).size → Bool}
  (hE : ((C.unglue hW).restrict L hL).IsTruncatable E)

/-- After ungluing, leaving out and truncating two darts are in one cell when they were. -/
theorem cellSetoid_truncateSeamed_iff (e e' : Fin (truncateSeamed hE).size) :
    (truncateSeamed hE).cellSetoid e e' ↔ C.cellSetoid (L.get (truncOrigin ((truncEquiv E).symm e)))
      (L.get (truncOrigin ((truncEquiv E).symm e'))) := by
  refine Iff.trans ?_ (hL.circleSetoid_placePerm_iff hL.rot_mem_iff hL.flip_mem_iff _ _)
  obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
  obtain ⟨w, rfl⟩ := (truncEquiv E).surjective e'
  simp only [symm_apply_apply]
  exact ⟨fun h => cellSetoid_origins hE h, fun h => Setoid.trans' _ (cellSetoid_truncOrigin hE u)
    (Setoid.trans' _ (cellSetoid_old hE h) (Setoid.symm' _ (cellSetoid_truncOrigin hE w)))⟩

/-- After ungluing, leaving out and truncating a cell gains no weight and no bridge, and a core
cell comes from one. -/
theorem truncateSeamed_cell_le (e : Fin (truncateSeamed hE).size) :
    let o := L.get (truncOrigin ((truncEquiv E).symm e))
    weight (cellDarts e) ≤ weight (C := C) (cellDarts o) ∧
      (bridgeDarts (cellDarts e)).card ≤ (bridgeDarts (C := C) (cellDarts o)).card ∧
      (((C.unglue hW).restrict L hL).IsSpherical → (truncateSeamed hE).IsCore e →
        C.IsCore o) := by
  intro o
  let Y := (C.unglue hW).restrict L hL
  let i : Fin Y.size := truncOrigin ((truncEquiv E).symm e)
  let g : Fin C.size → Fin L.length := fun x =>
    if hx : x ∈ L then hL.placeEquiv ⟨x, hx⟩ else i
  have hget : ∀ x ∈ cellDarts o, L.get (g x) = x := fun x hx => by
    have hmem : x ∈ L.toFinset := cellDarts_subset_of_closed (S := L.toFinset)
      (fun e he => List.mem_toFinset.2 (hL.rot_mem e (List.mem_toFinset.1 he)))
      (fun e he => List.mem_toFinset.2 (hL.flip_mem e (List.mem_toFinset.1 he)))
      (List.mem_toFinset.2 (List.get_mem L i)) hx
    rw [show g x = hL.placeEquiv ⟨x, List.mem_toFinset.1 hmem⟩ from
      dif_pos (List.mem_toFinset.1 hmem), ← hL.placeEquiv_symm, Equiv.symm_apply_apply]
  have hgi : g o = i := hL.get_injective (hget _ (mem_cellDarts.2 (Setoid.refl' _ _)))
  have hg : IsCellMap (C := C) (C' := Y) g o := by
    refine ⟨fun a ha b hb h => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [← hget a ha, ← hget b hb, h]
    · exact hL.get_injective (((get_restrict_rot hL _).trans
        (congrArg C.rot (hget x hx))).trans (hget _ (rot_mem_cellDarts hx)).symm).symm
    · exact hL.get_injective (((get_restrict_flip hL _).trans
        (congrArg C.flip (hget x hx))).trans (hget _ (flip_mem_cellDarts hx)).symm).symm
    · have hk : Y.kind (g x) = (C.unglue hW).kind x :=
        congrArg (C.unglue hW).kind (hget x hx)
      by_cases hx' : x ∈ W
      · exact .inr ⟨hW.kind x hx', hk.trans (kind_unglue_of_mem hW hx')⟩
      · exact .inl (hk.trans (kind_unglue_of_not_mem hW hx'))
  have heq : (truncate hE).cellSetoid e (truncEquiv E (.old i)) := by
    obtain ⟨u, rfl⟩ := (truncEquiv E).surjective e
    simp only [i, symm_apply_apply]
    exact cellSetoid_truncOrigin hE u
  have hcd := cellDarts_eq_of_cellSetoid heq
  have h₁ := hg.weight_le
  have h₂ := hg.card_bridgeDarts_le
  rw [hgi] at h₁ h₂
  refine ⟨((congrArg weight hcd).trans (weight_truncate hE _)).le.trans h₁,
    (((congrArg (fun K => (bridgeDarts K).card) hcd).trans
      (card_bridgeDarts_truncate hE _)).le.trans (Finset.card_filter_le _ _)).trans h₂,
    fun hR he hp => he ?_⟩
  exact (show IsCellMap (C := truncate hE) (C' := truncateSeamed hE) (fun z => z) e from
    ⟨fun _ _ _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Or.inl rfl⟩).isPrismCell
    ((isPrismCell_truncate hE hR (hgi ▸ hg.isPrismCell hp)).congr (Setoid.symm' _ heq))

end

/-- **The cells of a purged complex in the plated complex.** -/
theorem IsPurgedBy.exists_platedOrigins {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsPurgedBy V rs C') :
    ∃ D : C.PlateData, D.IsPlateOf (C.keptDarts rs) (C.receivedPlates rs) ∧
      ∃ g : Fin C'.size → Fin (C.plated D).size,
        HasPlatedOrigins ((C.plated D).productDarts
          ((D.verticals V (C.productDarts V)).map D.dartNumber.toEmbedding)) g := by
  obtain ⟨-, -, D, W, hW, L, hL, hE, hplates, -, hLmem, -, htable⟩ := h
  obtain rfl := table_injective htable
  let Y := ((C.plated D).unglue hW).restrict L hL
  let low : Fin (truncateSeamed hE).size → Fin Y.size := fun e =>
    truncOrigin ((truncEquiv _).symm e)
  have hkindY : ∀ d : Fin Y.size, Y.kind d = .glued → L.get d ∉ W ∧
      (C.plated D).kind (L.get d) = .glued := fun d hd => by
    change ((C.plated D).unglue hW).kind (L.get d) = .glued at hd
    have hW' : L.get d ∉ W := fun h' => by
      rw [kind_unglue_of_mem hW h'] at hd
      cases hd
    exact ⟨hW', (kind_unglue_of_not_mem hW hW').symm.trans hd⟩
  refine ⟨D, hplates, fun e => L.get (low e), ⟨fun x y =>
    (cellSetoid_truncateSeamed_iff hW hL hE x y).symm,
    fun x => (truncateSeamed_cell_le hW hL hE x).1,
    fun x => (truncateSeamed_cell_le hW hL hE x).2.1, fun x hx => ?_,
    fun x y hx hy hxy => ?_, fun x => (hLmem _).1 (List.get_mem L _)⟩⟩
  · obtain ⟨d, rfl, hd, -⟩ := exists_old_of_glued_truncate hE hx
    simpa [low, truncOrigin] using (hkindY d hd).2
  · obtain ⟨d, rfl, -⟩ := exists_old_of_glued_truncate hE hx
    obtain ⟨d', rfl, -⟩ := exists_old_of_glued_truncate hE hy
    simp only [low, symm_apply_apply, truncOrigin] at hxy
    rw [hL.get_injective hxy]

end NormalSurfaces.Knottedness.PatternedComplex
