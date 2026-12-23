/-
Plates given by rows of codes, and the tables that they give.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTests
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel

/-!
# Plates given by rows of codes

When maps on codes are those of a complex, so are the maps after ungluing and after gluing plates,
and the table written on the codes of a closed list is that of the complex on the list.  Rows of
sides that pass the tests of platings give plate data.

## Main definitions

* `CodeMaps.IsMapsOf`: maps on codes are those of a complex with coded darts.

## Main results

* `CodeMaps.IsMapsOf.unglued`, `CodeMaps.IsMapsOf.plated`: the derived maps.
* `CodeMaps.IsMapsOf.exists_plateData`: tested rows give plate data.
* `CodeMaps.IsMapsOf.ofCodes_eq`: the tables.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- Plates of mapped chains have the mapped rows. -/
theorem plateRows_map {α β : Type*} (f : α → β) (plates : List (List α × ℕ)) :
    ∀ start, plateRows start (plates.map fun p => (p.1.map f, p.2)) =
      (plateRows start plates).map fun r => (r.1.map f, r.2) := by
  induction plates with
  | nil => intro; rfl
  | cons p l ih =>
    intro start
    simp only [List.map_cons, plateRows, List.map_append, List.length_map, ih]
    congr 1
    simp only [capRows, List.length_map, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp

/-- The rows of the sides of one plate step within it, to different sides, and its line is between
two sides in lakes. -/
theorem capRows_spec {α : Type*} (start : ℕ) (glued : List α) (lakes : ℕ) :
    (∀ r ∈ capRows start glued lakes, start ≤ r.2.1 ∧ r.2.1 < start + (glued.length + lakes)) ∧
    (capRows start glued lakes).Pairwise (fun r s => r.2.1 ≠ s.2.1) ∧
    ∀ r ∈ capRows start glued lakes, r.2.2 = true → r.1 = none ∧
      (capRows start glued lakes)[r.2.1 - start]?.bind Prod.fst = none := by
  refine ⟨fun r hr => ?_, ?_, fun r hr hline => ?_⟩
  · simp only [capRows, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    have := Nat.mod_lt (i + 1) (show glued.length + lakes > 0 by omega)
    simp only
    omega
  · rw [capRows, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_
    rw [List.mem_range] at hi hj
    simp only [ne_eq, Nat.add_left_cancel_iff]
    rw [Nat.mod_eq_of_lt (a := i + 1) (by omega)]
    rcases (show j + 1 ≤ glued.length + lakes by omega).eq_or_lt with h | h
    · rw [h, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt h]
      omega
  · simp only [capRows, List.mem_map, List.mem_range] at hr
    obtain ⟨i, -, rfl⟩ := hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hline
    obtain ⟨rfl, rfl⟩ := hline
    refine ⟨List.getElem?_eq_none le_rfl, ?_⟩
    simp [capRows]

/-- The rows of listed plates step within the list, to different sides, and lines are between
sides in lakes. -/
theorem plateRows_spec {α : Type*} : ∀ (start : ℕ) (plates : List (List α × ℕ)),
    (∀ r ∈ plateRows start plates,
      start ≤ r.2.1 ∧ r.2.1 < start + (plateRows start plates).length) ∧
    (plateRows start plates).Pairwise (fun r s => r.2.1 ≠ s.2.1) ∧
    ∀ r ∈ plateRows start plates, r.2.2 = true → r.1 = none ∧
      (plateRows start plates)[r.2.1 - start]?.bind Prod.fst = none := by
  intro start plates
  induction plates generalizing start with
  | nil => simp [plateRows]
  | cons p l ih =>
    obtain ⟨a₁, a₂, a₃⟩ := capRows_spec start p.1 p.2
    obtain ⟨b₁, b₂, b₃⟩ := ih (start + (p.1.length + p.2))
    have hlen : (capRows start p.1 p.2).length = p.1.length + p.2 := by simp [capRows]
    simp only [plateRows, List.length_append, hlen, List.mem_append]
    refine ⟨?_, List.pairwise_append.2 ⟨a₂, b₂, fun r hr s hs => ?_⟩, ?_⟩
    · rintro r (hr | hr)
      · have := a₁ r hr
        omega
      · have := b₁ r hr
        omega
    · have := a₁ r hr
      have := b₁ s hs
      omega
    · rintro r (hr | hr) hline
      · have := a₁ r hr
        obtain ⟨h₁, h₂⟩ := a₃ r hr hline
        exact ⟨h₁, by rwa [List.getElem?_append_left (by omega)]⟩
      · have := b₁ r hr
        obtain ⟨h₁, h₂⟩ := b₃ r hr hline
        refine ⟨h₁, ?_⟩
        rw [List.getElem?_append_right (by omega), hlen]
        rwa [show r.2.1 - start - (p.1.length + p.2) =
          r.2.1 - (start + (p.1.length + p.2)) by omega]

/-- The darts of the regions at the sides are the regions of the glued ones. -/
theorem CodeMaps.corners_eq {α : Type*} (M : CodeMaps α) (rows : List (Option α × ℕ × Bool)) :
    M.corners rows = (rows.filterMap Prod.fst).flatMap M.quad := by
  induction rows with
  | nil => rfl
  | cons r l ih =>
    simp only [CodeMaps.corners, PlateMaps.cornerList, List.map_cons, List.flatMap_cons,
      List.filterMap_append, List.filterMap_cons] at ih ⊢
    rw [ih]
    rcases r.1 with _ | a <;> simp [CodeMaps.quad]

/-- Rows that step to different sides permute the sides. -/
private theorem injective_rowSucc {α : Type*} {R : List (Option α × ℕ × Bool)}
    (hb : ∀ r ∈ R, 0 ≤ r.2.1 ∧ r.2.1 < 0 + R.length)
    (hp : R.Pairwise fun r s => r.2.1 ≠ s.2.1) :
    Function.Injective fun i : Fin R.length =>
      (⟨R[i.1].2.1, by simpa using (hb _ (List.getElem_mem i.2)).2⟩ : Fin R.length) := by
  intro i j hij
  have hij := congrArg Fin.val hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hlt
  · exact absurd hij (List.pairwise_iff_getElem.1 hp _ _ i.2 j.2 hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (List.pairwise_iff_getElem.1 hp _ _ j.2 i.2 hlt)

namespace CodeMaps

/-- The maps on codes are those of the complex, its darts coded by an injection. -/
structure IsMapsOf {α : Type*} (M : CodeMaps α) (C : PatternedComplex)
    (code : Fin C.size → α) : Prop where
  /-- Different darts have different codes. -/
  injective : Function.Injective code
  /-- The rotation. -/
  rot : ∀ d, M.rot (code d) = code (C.rot d)
  /-- The flip. -/
  flip : ∀ d, M.flip (code d) = code (C.flip d)
  /-- The gluing. -/
  glue : ∀ d, M.glue (code d) = code (C.glue d)
  /-- The kinds. -/
  kind : ∀ d, M.kind (code d) = (C.kind d).code
  /-- The marks. -/
  mark : ∀ d, M.mark (code d) = C.mark d

namespace IsMapsOf

variable {α : Type*} {M : CodeMaps α} {C : PatternedComplex} {code : Fin C.size → α}
variable (h : M.IsMapsOf C code)
include h

/-- The map along rims. -/
theorem next (d : Fin C.size) : M.next (code d) = code (C.next d) := by
  rw [CodeMaps.next, h.flip, h.rot, PatternedComplex.next_apply]

/-- The map along rims, repeated. -/
theorem next_iterate (d : Fin C.size) (n : ℕ) : M.next^[n] (code d) = code (C.next^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.next]

/-- The four edges of a region. -/
theorem quad (d : Fin C.size) :
    M.quad (code d) = [d, C.next d, C.next (C.next d), C.next (C.next (C.next d))].map code := by
  simp [CodeMaps.quad, h.next, -PatternedComplex.next_apply]

variable [DecidableEq α]

/-- The test of four-sided regions. -/
theorem isQuad_iff (d : Fin C.size) :
    M.isQuad (code d) = true ↔ C.next (C.next (C.next (C.next d))) = d := by
  simp [CodeMaps.isQuad, h.next, h.injective.eq_iff, -PatternedComplex.next_apply]

/-- **The maps after ungluing**, when the edges have short lists. -/
theorem unglued {W : Finset (Fin C.size)} (hW : C.IsUngluable W) {inW : α → Bool} {bound : ℕ}
    (hin : ∀ d, inW (code d) = decide (d ∈ W))
    (hedge : ∀ d, ∃ L : List (Fin C.size), L.length ≤ bound ∧ d ∈ L ∧
      (∀ x ∈ L, C.flip x ∈ L) ∧ ∀ x ∈ L, C.glue x ∈ L) :
    (M.unglued inW bound).IsMapsOf (C.unglue hW) code where
  injective := h.injective
  rot := h.rot
  flip := h.flip
  glue d := hW.glueCode_code (L := [d]) (fun x _ => hin x) (fun x _ => h.glue x)
    (List.mem_singleton_self d)
  kind d := hW.kindCode_code (L := [d]) (fun x _ => hin x) (fun x _ => h.kind x)
    (List.mem_singleton_self d)
  mark d := by
    obtain ⟨L, hlen, hd, hf, hg⟩ := hedge d
    exact hW.markCode_code hlen hf hg (fun x _ => hin x) (fun x _ => h.flip x)
      (fun x _ => h.glue x) (fun x _ => h.kind x) (fun x _ => h.mark x) hd

/-- **The maps after gluing plates.** -/
theorem plated {D : C.PlateData} {rows : List (Option α × ℕ × Bool)}
    (hrows : rows = List.ofFn fun i => ((D.side i).map code, (D.succ i : ℕ), D.line i)) :
    (M.plated rows).IsMapsOf (C.plated D) (fun u => D.plateCode code (D.dartNumber.symm u)) := by
  have hc : D.IsCodedBy code M.next (rows.map Prod.fst) (rows.map fun r => r.2.1) :=
    ⟨h.injective, fun d _ => h.next d, by simp [hrows, List.map_ofFn, Function.comp_def],
      by simp [hrows, List.map_ofFn, Function.comp_def]⟩
  have e : ∀ v, D.plateCode code (D.dartNumber.symm (D.dartNumber v)) = D.plateCode code v :=
    fun v => congrArg _ (D.dartNumber.symm_apply_apply v)
  have hperm : ∀ (σ : Perm D.PlateDart) (v : D.PlateDart),
      D.plateCode code (D.dartNumber.symm
        ((Fintype.equivFin D.PlateDart).permCongr σ (Fintype.equivFin D.PlateDart v))) =
      D.plateCode code (σ v) := fun σ v => (e _).trans
    (congrArg (fun w => D.plateCode code (σ w)) (Equiv.symm_apply_apply _ v))
  refine ⟨(D.plateCode_injective code h.injective).comp D.dartNumber.symm.injective,
    fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩ <;>
    obtain ⟨u, rfl⟩ := D.dartNumber.surjective u <;>
    rw [e]
  · exact (hc.rotCode_code (fun d _ => h.flip d) u).trans (hperm D.plateRotPerm u).symm
  · exact (hc.flipCode_code (fun d _ => h.flip d) u).trans (hperm D.plateFlipPerm u).symm
  · exact (hc.glueCode_code (fun d _ => h.glue d) u).trans (hperm D.plateGluePerm u).symm
  · exact (hc.kindCode_code (fun d _ => h.kind d) u).trans
      (congrArg (fun w => (D.plateKind w).code) (D.dartNumber.symm_apply_apply u).symm)
  · exact (hc.markCode_code (by simp [hrows, List.map_ofFn, Function.comp_def])
      (fun d _ => h.mark d) u).trans
      (congrArg D.plateMark (D.dartNumber.symm_apply_apply u).symm)

/-- **The table on the codes of a closed list.** -/
theorem ofCodes_eq {L : List (Fin C.size)} (hL : C.IsClosedList L) :
    DartTable.ofCodes (L.map code) M.rot M.flip M.glue M.kind M.mark =
      (C.restrict L hL).table :=
  DartTable.ofCodes_map hL h.injective (fun d _ => h.rot d) (fun d _ => h.flip d)
    (fun d _ => h.glue d) (fun d _ => h.kind d) (fun d _ => h.mark d)

omit [DecidableEq α] in
/-- The corners at a side of mapped rows. -/
private theorem cornerList_getElem? {R : List (Option (Fin C.size) × ℕ × Bool)} {i : Fin R.length}
    {j : Fin 4} {d : Fin C.size} (hd : R[i.1].1 = some d) :
    (PlateMaps.cornerList M.next ((R.map fun r => (r.1.map code, r.2)).map Prod.fst))[
      4 * i.1 + j.1]? = some (some (code (C.next^[j] d))) := by
  have hlt : 4 * i.1 + j.1 <
      (PlateMaps.cornerList M.next
        ((R.map fun r => (r.1.map code, r.2)).map Prod.fst)).length := by
    simp only [PlateMaps.length_cornerList, List.length_map]
    omega
  have := PlateMaps.getD_cornerList M.next ((R.map fun r => (r.1.map code, r.2)).map Prod.fst)
    i.1 j
  rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by simp)] at this
  rw [List.getElem?_eq_getElem hlt, this]
  simp [hd, h.next_iterate]

/-- **Tested rows give plate data** with the kept darts and the plates that they describe. -/
theorem exists_plateData {K : List (Fin C.size)} {inKept : α → Bool}
    (hin : ∀ d, inKept (code d) = decide (d ∈ K)) {plates : List (List (Fin C.size) × ℕ)}
    {rows : List (Option α × ℕ × Bool)}
    (hrows : rows = plateRows 0 (plates.map fun p => (p.1.map code, p.2)))
    (hplating : M.isPlating rows inKept = true)
    (hclosed : M.isClosedOn (K.map code) inKept (M.corners rows) = true) :
    ∃ D : C.PlateData, D.IsPlateOf K.toFinset plates ∧
      rows = List.ofFn fun i => ((D.side i).map code, (D.succ i : ℕ), D.line i) := by
  rw [plateRows_map] at hrows
  obtain ⟨hb, hp, hl⟩ := plateRows_spec 0 plates
  generalize hR : plateRows 0 plates = R at hrows hb hp hl
  subst hrows
  simp only [CodeMaps.isPlating, CodeMaps.isClosedOn, List.all_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.mem_filterMap,
    List.forall_mem_map] at hplating hclosed
  simp only [CodeMaps.corners, List.mem_filterMap] at hplating hclosed
  obtain ⟨⟨hnd, hrim⟩, hcor⟩ := hplating
  have hrim' : ∀ i : Fin R.length, ∀ d, R[i.1].1 = some d → C.next (C.next (C.next (C.next d))) = d
      ∧ C.kind d = .glued ∧ d ∈ K := fun i d hd => by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hrim (code d) ⟨_, List.mem_map_of_mem (List.getElem_mem i.2),
      by simp [hd]⟩
    rw [hin] at h₃
    refine ⟨(h.isQuad_iff d).1 h₁, RegionKind.code_injective ?_, by simpa using h₃⟩
    rw [← h.kind, h₂]
    rfl
  have hat := fun (i : Fin R.length) (j : Fin 4) (d : Fin C.size) (hd : R[i.1].1 = some d) =>
    h.cornerList_getElem? (R := R) (i := i) (j := j) hd
  have hmem : ∀ (i : Fin R.length) (j : Fin 4) d, R[i.1].1 = some d → ∃ a ∈
      PlateMaps.cornerList M.next ((R.map fun r => (r.1.map code, r.2)).map Prod.fst),
      id a = some (code (C.next^[j] d)) :=
    fun i j d hd => ⟨_, List.mem_of_getElem? (hat i j d hd), rfl⟩
  have hinj := injective_rowSucc hb hp
  refine ⟨{
    kept := K.toFinset
    sides := R.length
    succ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    side := fun i => R[i.1].1
    line := fun i => R[i.1].2.2
    rot_mem := fun d hd => ?_
    flip_mem := fun d hd => ?_
    rim := fun i d hd => (hrim' i d hd).1
    corner_injective := fun x y d e hd he hde => ?_
    side_mem := fun i d hd => List.mem_toFinset.2 (hrim' i d hd).2.2
    side_glued := fun i d hd => (hrim' i d hd).2.1
    glue_mem := fun d hd hno => ?_
    glue_side_not_mem := fun i d j hd => ?_
    mark_side := fun i d j hd => ?_
    line_spec := fun i hi => ?_ }, ⟨rfl, ?_⟩, ?_⟩
  · have := (hclosed d (List.mem_toFinset.1 hd)).1.1
    simpa [h.rot, hin] using this
  · have := (hclosed d (List.mem_toFinset.1 hd)).1.2
    simpa [h.flip, hin] using this
  · have hx := hat x.1 x.2 d hd
    have hy := hat y.1 y.2 e he
    rw [hde] at hx
    have hv : 4 * x.1.1 + x.2.1 = 4 * y.1.1 + y.2.1 := by
      obtain ⟨hx₁, hx⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨hy₁, hy⟩ := List.getElem?_eq_some_iff.1 hy
      rw [List.nodup_iff_pairwise_ne, List.pairwise_filterMap] at hnd
      rcases lt_trichotomy (4 * x.1.1 + x.2.1) (4 * y.1.1 + y.2.1) with hlt | heq | hlt
      · exact absurd rfl (List.pairwise_iff_getElem.1 hnd _ _ hx₁ hy₁ hlt _ hx _ hy)
      · exact heq
      · exact absurd rfl (List.pairwise_iff_getElem.1 hnd _ _ hy₁ hx₁ hlt _ hy _ hx)
    have := x.2.2
    have := y.2.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · rcases (hclosed d (List.mem_toFinset.1 hd)).2 with h' | h'
    · simpa [h.glue, hin] using h'
    · exfalso
      obtain ⟨a, ha, hac⟩ := h'
      obtain ⟨n, hn, hna⟩ := List.getElem_of_mem ha
      have hn4 : n < 4 * R.length := by simpa [PlateMaps.length_cornerList] using hn
      cases hside : R[(⟨n / 4, by omega⟩ : Fin R.length).1].1 with
      | none =>
        have := PlateMaps.getD_cornerList M.next
          ((R.map fun r => (r.1.map code, r.2)).map Prod.fst) (n / 4) (Fin.ofNat 4 n)
        rw [show 4 * (n / 4) + (Fin.ofNat 4 n).1 = n by simp [Fin.ofNat, Nat.div_add_mod],
          List.getD_eq_getElem _ _ hn, hna, List.getD_eq_getElem _ _ (by simp; omega)] at this
        simp [hside, show a = some (code d) from hac] at this
      | some e =>
        have := hat ⟨n / 4, by omega⟩ (Fin.ofNat 4 n) e hside
        rw [show 4 * (n / 4) + (Fin.ofNat 4 n).1 = n by simp [Fin.ofNat, Nat.div_add_mod],
          List.getElem?_eq_getElem hn, hna, show a = some (code d) from hac] at this
        exact hno _ _ _ hside (h.injective (Option.some.inj (Option.some.inj this))).symm
  · obtain ⟨-, h₂⟩ := hcor _ (hmem i j d hd)
    simpa [h.glue, hin, List.mem_toFinset] using h₂
  · obtain ⟨h₁, -⟩ := hcor _ (hmem i j d hd)
    simpa [h.mark] using h₁
  · obtain ⟨h₁, h₂⟩ := hl _ (List.getElem_mem i.2) hi
    refine ⟨h₁, ?_⟩
    simpa [List.getElem?_eq_getElem (by simpa using (hb _ (List.getElem_mem i.2)).2)] using h₂
  · rw [hR]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  · exact List.ext_getElem (by simp) fun i _ _ => by simp

end IsMapsOf

end CodeMaps

end NormalSurfaces.Knottedness
