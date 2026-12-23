/-
A group inside the parallelity bundle with the plates glued into it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CutCodes
import Canon.Lemmas.NormalSurfaces.Knottedness.GroupCounts
import Canon.Lemmas.NormalSurfaces.Knottedness.PlateEdges

/-!
# A group inside the bundle

A group is made of components of the parallelity bundle and of the plates glued into their ports.
Its verticals are those of the gaps and the two at each side of a plate. Each class of verticals
that differs from its class in the bundle meets one of the seeds, so it lies among the few touched
verticals.

## Main definitions

* `CompressedPattern.bundleCode`, `CompressedPattern.plateVertical`: the codes of the verticals.
* `IsGroupPart`: the hypotheses under which a group is counted.
* `IsGroupPart.vertical`, `IsGroupPart.touchedSet`: its old verticals and the touched ones.

## Main results

* `IsGroupPart.endPerm_vertical` and the like: the maps on the verticals.
* `IsGroupPart.mem_touchedSet_of_off`: every vertical of a plate is touched.
-/

namespace NormalSurfaces.Knottedness

open Function Relation StateCircles Finset
open PatternedComplex (Place cutEquiv)
open PatternedComplex.Pattern (gapPair)

namespace CompressedPattern

/-- The code of the vertical at a gap. -/
def bundleCode (g : ℕ × ℕ) : PlateCode CutCode :=
  (some ((0 : Fin 3), g), 0, 0)

/-- The code of a vertical of a side of a plate, at the second or the first end of the side. -/
def plateVertical (i : ℕ) (far : Bool) : PlateCode CutCode :=
  (none, i, bif far then 3 else 1)

/-- Different gaps have different codes. -/
theorem bundleCode_injective : Injective bundleCode := fun g g' e => by
  simpa [bundleCode] using e

/-- A gap and a side have different codes. -/
theorem bundleCode_ne_plateVertical (g : ℕ × ℕ) (i : ℕ) (b : Bool) :
    bundleCode g ≠ plateVertical i b := by
  simp [bundleCode, plateVertical]

/-- Different sides and ends have different codes. -/
theorem plateVertical_inj {i k : ℕ} {b c : Bool} :
    plateVertical i b = plateVertical k c ↔ i = k ∧ b = c := by
  cases b <;> cases c <;> simp [plateVertical]

end CompressedPattern

open CompressedPattern (bundleCode plateVertical)

/-- A group inside the bundle with the plates glued into it, as a product part of a complex `Q`
given on codes by `M`: `s` are its gaps and `V` its verticals. -/
structure IsGroupPart {C : PatternedComplex} (P : C.Pattern) (m : CompressedPattern)
    (Q : PatternedComplex) (M : CodeMaps (PlateCode CutCode))
    (code : Fin Q.size → PlateCode CutCode) (rows : List (Option CutCode × ℕ × Bool))
    (σ : Equiv.Perm (Fin rows.length)) (group : List ℕ) (s : Finset (Place P.count))
    (V : Finset (Fin Q.size)) : Prop where
  /-- The maps on codes are those of the complex. -/
  maps : M.IsMapsOf Q code
  /-- The turn at tails is that of plates on the cut. -/
  rot_eq : M.rot = (m.cutMaps.plated rows).rot
  /-- The flip is that of plates on the cut. -/
  flip_eq : M.flip = (m.cutMaps.plated rows).flip
  /-- The rows list the next sides. -/
  succ_eq : ∀ i : Fin rows.length, rows[(i : ℕ)].2.1 = σ i
  /-- The gaps are those of components of the bundle. -/
  closed : P.IsBundleClosed s
  /-- Each component has a port. -/
  covered : ∀ x ∈ s, ∃ y ∈ s, PatternedComplex.Pattern.gapPair y ∈ m.portGaps ∧
    P.bundleSetoid x y
  /-- The group lists the ports among the gaps. -/
  mem_group : ∀ j, j ∈ group ↔
    ∃ x ∈ s, m.portGaps[j]? = some (PatternedComplex.Pattern.gapPair x)
  /-- The verticals are those of the gaps and two at each side of the plates. -/
  mem_iff : ∀ d, d ∈ V ↔ (∃ x ∈ s, code d = bundleCode (PatternedComplex.Pattern.gapPair x)) ∨
    ∃ i ∈ sidesInto rows (m.isInGroup group), ∃ b, code d = plateVertical i b
  /-- The gaps are darts. -/
  exists_gap : ∀ x ∈ s, ∃ d, code d = bundleCode (PatternedComplex.Pattern.gapPair x)
  /-- The sides are darts. -/
  exists_side : ∀ i ∈ sidesInto rows (m.isInGroup group), ∀ b, ∃ d, code d = plateVertical i b
  /-- Inside the bundle the gluing is the old one. -/
  glue_gap : ∀ x ∈ s, P.glueIn x ≠ x →
    M.glue (bundleCode (PatternedComplex.Pattern.gapPair x)) =
      bundleCode (PatternedComplex.Pattern.gapPair (P.glueIn x))
  /-- A gap not glued within the bundle is glued to a plate of the group or not at all. -/
  glue_port : ∀ x ∈ s, P.glueIn x = x →
    M.glue (bundleCode (PatternedComplex.Pattern.gapPair x)) =
        bundleCode (PatternedComplex.Pattern.gapPair x) ∨
      ∃ i ∈ sidesInto rows (m.isInGroup group), ∃ b,
        M.glue (bundleCode (PatternedComplex.Pattern.gapPair x)) = plateVertical i b
  /-- A side is glued to the group or not at all. -/
  glue_side : ∀ i ∈ sidesInto rows (m.isInGroup group), ∀ b,
    M.glue (plateVertical i b) = plateVertical i b ∨
      ∃ x ∈ s, M.glue (plateVertical i b) = bundleCode (PatternedComplex.Pattern.gapPair x)
  /-- The sides that are not glued are those that are lakes. -/
  glue_lake : ∀ (i : Fin rows.length), (i : ℕ) ∈ sidesInto rows (m.isInGroup group) →
    (M.glue (plateVertical i false) = plateVertical i false ↔ rows[(i : ℕ)].1 = none)
  /-- The edges at the verticals are short. -/
  short : ∀ d ∈ V, ∃ L : List (Fin Q.size), L.length ≤ m.edgeBound rows ∧ d ∈ L ∧
    (∀ x ∈ L, Q.flip x ∈ L) ∧ ∀ x ∈ L, Q.glue x ∈ L
  /-- Away from the ports the kinds and the marks at the verticals and their rims are those of the
  cut. -/
  old : ∀ x ∈ s, (∀ y ∈ s, circleSetoid P.flipGap P.glueIn x y →
      PatternedComplex.Pattern.gapPair y ∉ m.portGaps) →
    M.kind (bundleCode (PatternedComplex.Pattern.gapPair x)) =
        m.kindCode ((0 : Fin 3), PatternedComplex.Pattern.gapPair x) ∧
      M.mark (bundleCode (PatternedComplex.Pattern.gapPair x)) =
        m.markCode ((0 : Fin 3), PatternedComplex.Pattern.gapPair x) ∧
      M.mark (M.next (bundleCode (PatternedComplex.Pattern.gapPair x))) =
        m.markCode (m.cutMaps.next ((0 : Fin 3), PatternedComplex.Pattern.gapPair x))

/-- The sides listed for a plate are those on the cycle of the side. -/
theorem mem_plateSides_iff {α : Type*} {rows : List (Option α × ℕ × Bool)}
    {σ : Equiv.Perm (Fin rows.length)} (hσ : ∀ i : Fin rows.length, rows[(i : ℕ)].2.1 = σ i)
    (i : Fin rows.length) (k : ℕ) :
    k ∈ plateSides rows i ↔ ∃ k' : Fin rows.length, σ.SameCycle i k' ∧ (k' : ℕ) = k := by
  let succs : ℕ → List ℕ := fun j => (rows[j]?).elim [] fun r => [r.2.1]
  have hreach : ∀ b, IsReached succs [(i : ℕ)] b →
      ∃ k' : Fin rows.length, σ.SameCycle i k' ∧ (k' : ℕ) = b := by
    rintro b ⟨a, ha, hr⟩
    obtain rfl := List.mem_singleton.1 ha
    induction hr with
    | refl => exact ⟨i, .refl _ _, rfl⟩
    | tail _ hs ih =>
      obtain ⟨k', hk', rfl⟩ := ih
      simp only [succs, List.getElem?_eq_getElem k'.2, Option.elim_some, List.mem_singleton,
        hσ] at hs
      exact ⟨σ k', hk'.apply_right, hs.symm⟩
  have hclosed : isClosedUnder succs (closeList succs rows.length [(i : ℕ)]) = true :=
    isClosedUnder_closeList fun T hT hTr => by
      refine (List.Nodup.subperm (l₂ := List.range rows.length) hT fun a ha => ?_).length_le.trans
        (List.length_range).le
      obtain ⟨k', -, rfl⟩ := hreach a (hTr a ha)
      exact List.mem_range.2 k'.2
  refine (mem_closeList_iff hclosed).trans ⟨hreach k, ?_⟩
  rintro ⟨k', hk, rfl⟩
  obtain ⟨n, rfl⟩ := hk.exists_nat_pow_eq
  refine ⟨i, List.mem_singleton_self _, ?_⟩
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine (ih ⟨n, rfl⟩).tail ?_
    simp only [succs, List.getElem?_eq_getElem ((σ ^ n) i).2, Option.elim_some,
      List.mem_singleton, hσ, pow_succ', Equiv.Perm.mul_apply]

/-- Sides are selected by whole plates. -/
theorem mem_sidesInto_iff_of_sameCycle {α : Type*} {rows : List (Option α × ℕ × Bool)}
    {σ : Equiv.Perm (Fin rows.length)} (hσ : ∀ i : Fin rows.length, rows[(i : ℕ)].2.1 = σ i)
    (sel : α → Bool) {i k : Fin rows.length} (hik : σ.SameCycle i k) :
    (i : ℕ) ∈ sidesInto rows sel ↔ (k : ℕ) ∈ sidesInto rows sel := by
  simp only [sidesInto, List.mem_filter, List.mem_range, i.2, k.2, true_and, List.any_eq_true,
    mem_plateSides_iff hσ]
  exact ⟨fun ⟨_, ⟨l, hl, e⟩, h⟩ => ⟨_, ⟨l, hik.symm.trans hl, e⟩, h⟩,
    fun ⟨_, ⟨l, hl, e⟩, h⟩ => ⟨_, ⟨l, hik.trans hl, e⟩, h⟩⟩

namespace IsGroupPart

open PatternedComplex (Place cutEquiv)
open PatternedComplex.Pattern (gapPair)

variable {C : PatternedComplex} {P : C.Pattern} {m : CompressedPattern} {Q : PatternedComplex}
  {M : CodeMaps (PlateCode CutCode)} {code : Fin Q.size → PlateCode CutCode}
  {rows : List (Option CutCode × ℕ × Bool)} {σ : Equiv.Perm (Fin rows.length)} {group : List ℕ}
  {s : Finset (Place P.count)} {V : Finset (Fin Q.size)}
  (hG : IsGroupPart P m Q M code rows σ group s V)

/-- The vertical at a gap of the group. -/
noncomputable def vertical (x : {x // x ∈ s}) : V :=
  ⟨(hG.exists_gap x.1 x.2).choose,
    (hG.mem_iff _).2 (.inl ⟨x.1, x.2, (hG.exists_gap x.1 x.2).choose_spec⟩)⟩

/-- Its code. -/
theorem code_vertical (x : {x // x ∈ s}) :
    code (hG.vertical x : V) = bundleCode (gapPair x.1) :=
  (hG.exists_gap x.1 x.2).choose_spec

include hG

/-- Different gaps have different verticals. -/
theorem vertical_injective : Injective hG.vertical := fun x y e =>
  Subtype.ext (PatternedComplex.Pattern.gapPair_injective (CompressedPattern.bundleCode_injective
    ((hG.code_vertical x).symm.trans ((congrArg (fun v : V => code v) e).trans
      (hG.code_vertical y)))))

/-- A vertical with the code of a gap is the vertical at it. -/
theorem eq_vertical {v : V} {x : {x // x ∈ s}} (e : code v = bundleCode (gapPair x.1)) :
    v = hG.vertical x :=
  Subtype.ext (hG.maps.injective (e.trans (hG.code_vertical x).symm))

/-- A vertical off the gaps is at a side of a plate. -/
theorem exists_plateVertical_of_off {v : V} (hv : v ∉ Set.range hG.vertical) :
    ∃ (i : Fin rows.length) (b : Bool), (i : ℕ) ∈ sidesInto rows (m.isInGroup group) ∧
      code v = plateVertical i b := by
  rcases (hG.mem_iff v).1 v.2 with ⟨x, hx, e⟩ | ⟨i, hi, b, e⟩
  · exact absurd ⟨⟨x, hx⟩, (hG.eq_vertical e).symm⟩ hv
  · have hlt : i < rows.length := List.mem_range.1 (List.mem_of_mem_filter hi)
    exact ⟨⟨i, hlt⟩, b, hi, e⟩

/-- A vertical of a side is off the gaps. -/
theorem off_of_code {v : V} {i : ℕ} {b : Bool} (e : code v = plateVertical i b) :
    v ∉ Set.range hG.vertical := by
  rintro ⟨x, rfl⟩
  exact CompressedPattern.bundleCode_ne_plateVertical _ _ _ ((hG.code_vertical x).symm.trans e)

/-- The gluing stays among the verticals. -/
theorem glue_mem_verticals {d : Fin Q.size} (hd : d ∈ V) : Q.glue d ∈ V := by
  have e := hG.maps.glue d
  rcases (hG.mem_iff d).1 hd with ⟨x, hx, ed⟩ | ⟨i, hi, b, ed⟩
  · rw [ed] at e
    by_cases hfix : P.glueIn x = x
    · rcases hG.glue_port x hx hfix with h | ⟨i, hi, b, h⟩
      · exact (hG.mem_iff _).2 (.inl ⟨x, hx, e.symm.trans h⟩)
      · exact (hG.mem_iff _).2 (.inr ⟨i, hi, b, e.symm.trans h⟩)
    · exact (hG.mem_iff _).2 (.inl ⟨_, (hG.closed.mem_glueIn_iff x).1 hx,
        e.symm.trans (hG.glue_gap x hx hfix)⟩)
  · rw [ed] at e
    rcases hG.glue_side i hi b with h | ⟨x, hx, h⟩
    · exact (hG.mem_iff _).2 (.inr ⟨i, hi, b, e.symm.trans h⟩)
    · exact (hG.mem_iff _).2 (.inl ⟨x, hx, e.symm.trans h⟩)

/-- The gluing of the part is that of the complex. -/
theorem gluePerm_apply (hV : Q.IsProductSet V) (v : V) : (hV.gluePerm v : Fin Q.size) =
    Q.glue v := by
  have hd := hG.glue_mem_verticals v.2
  exact congrArg Subtype.val (dif_pos hd)

/-- The successor list gives back the side before. -/
theorem predAt_succ (i : Fin rows.length) :
    PlateMaps.predAt (rows.map fun r => r.2.1) (σ i) = i := by
  have hl : (rows.map fun r => r.2.1) = List.ofFn fun k => (σ k : ℕ) := by
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    simpa using hG.succ_eq ⟨k, by simpa using h₁⟩
  have hnd : (List.ofFn fun k => (σ k : ℕ)).Nodup :=
    List.nodup_ofFn.2 (Fin.val_injective.comp σ.injective)
  have := hnd.idxOf_getElem i (by simp)
  simpa [PlateMaps.predAt, hl] using this

/-- The flip at a side: the other end is at the next side. -/
theorem flip_plateVertical (i : Fin rows.length) :
    M.flip (plateVertical i false) = plateVertical (σ i : ℕ) true ∧
      M.flip (plateVertical (σ i : ℕ) true) = plateVertical i false := by
  have hget : (rows.map fun r => r.2.1).getD (i : ℕ) 0 = σ i := by
    simp [List.getD_eq_getElem?_getD, hG.succ_eq]
  constructor
  · rw [hG.flip_eq]
    simp [CodeMaps.plated, PlateMaps.flipCode, plateVertical]
    simpa [List.getD_eq_getElem?_getD] using hget
  · rw [hG.flip_eq]
    simp [CodeMaps.plated, PlateMaps.flipCode, plateVertical, hG.predAt_succ i]

/-- The vertical across a side. -/
theorem next_next_plateVertical (i : Fin rows.length) (b : Bool) :
    M.next (M.next (plateVertical i b)) = plateVertical i (!b) := by
  have hflip : ∀ (k : Fin 4) (l : Fin rows.length),
      (m.cutMaps.plated rows).next (none, (l : ℕ), ![0, 1, 2, 3] k) =
        (none, (l : ℕ), ![0, 1, 2, 3] (k - 1)) := by
    intro k l
    have hget : (rows.map fun r => r.2.1).getD (l : ℕ) 0 = σ l := by
      simp [List.getD_eq_getElem?_getD, hG.succ_eq]
    have hp := hG.predAt_succ l
    have hp' : (rows.map fun r => r.2.1).getD
        (PlateMaps.predAt (rows.map fun r => r.2.1) l) 0 = l := by
      obtain ⟨l', rfl⟩ := σ.surjective l
      rw [hG.predAt_succ l']
      simp [List.getD_eq_getElem?_getD, hG.succ_eq]
    simp only [CodeMaps.next, CodeMaps.plated, PlateMaps.rotCode, PlateMaps.flipCode,
      PlateMaps.nextCode]
    fin_cases k <;> simp [hp, hG.succ_eq]
    all_goals
      first
        | rfl
        | simpa [List.getD_eq_getElem?_getD] using hp'
  have e : ∀ u, M.next u = (m.cutMaps.plated rows).next u := fun u => by
    rw [CodeMaps.next, CodeMaps.next, hG.rot_eq, hG.flip_eq]
  cases b
  · rw [e, e]
    exact (congrArg _ (hflip 1 i)).trans (hflip 0 i)
  · rw [e, e]
    exact (congrArg _ (hflip 3 i)).trans (hflip 2 i)

variable (h : P.IsCompressedBy m)
include h

/-- The flip at a gap. -/
theorem flip_bundleCode (x : Place P.count) :
    M.flip (bundleCode (gapPair x)) = bundleCode (gapPair (P.flipGap x)) := by
  rw [hG.flip_eq]
  exact congrArg (fun a => (some a, 0, 0)) (h.flipCode_code (.seg x))

/-- The gap across a strip. -/
theorem next_next_bundleCode {x : Place P.count} (hx : x ∈ s) :
    M.next (M.next (bundleCode (gapPair x))) = bundleCode (gapPair (P.mateIn x)) := by
  have hnext : ∀ u : P.CutDart, M.next (some (P.code u), 0, 0) =
      (some (P.code (P.cutNext u)), 0, 0) := by
    intro u
    rw [CodeMaps.next, hG.rot_eq, hG.flip_eq]
    show (some (m.cutMaps.next (m.flipCode (m.flipCode (P.code u)))), 0, 0) = _
    rw [h.flipCode_code, h.flipCode_code]
    have hff : P.cutFlip (P.cutFlip u) = u :=
      (cutEquiv P).injective (by rw [← PatternedComplex.cut_flip, ← PatternedComplex.cut_flip,
        (C.cut P).flip_flip])
    have := h.next_cutCode (cutEquiv P u)
    rw [P.cutCode_cutEquiv, PatternedComplex.cut_next, P.cutCode_cutEquiv] at this
    rw [hff, this]
  obtain ⟨q, -, h₁, h₂⟩ := (hG.closed.parallel x hx).isStrip.cutNext_cutNext
  rw [bundleCode, show ((0 : Fin 3), gapPair x) = P.code (.seg x) from rfl, hnext, h₁, hnext, h₂,
    PatternedComplex.Pattern.mateIn, if_pos (hG.closed.parallel x hx)]
  rfl

variable (hV : Q.IsProductSet V)

/-- **The flip on the verticals of the gaps.** -/
theorem endPerm_vertical (x : {x // x ∈ s}) : hV.endPerm (hG.vertical x) =
    hG.vertical ⟨P.flipGap x.1, (hG.closed.mem_flipGap_iff x.1).1 x.2⟩ := by
  refine hG.eq_vertical ?_
  show code (Q.flip _) = _
  rw [← hG.maps.flip, hG.code_vertical, hG.flip_bundleCode h]

/-- **The sides on the verticals of the gaps.** -/
theorem sidePerm_vertical (x : {x // x ∈ s}) : hV.sidePerm (hG.vertical x) =
    hG.vertical ⟨P.mateIn x.1, (hG.closed.mem_mateIn_iff x.1).1 x.2⟩ := by
  refine hG.eq_vertical ?_
  show code (Q.next (Q.next _)) = _
  rw [← hG.maps.next, ← hG.maps.next, hG.code_vertical, hG.next_next_bundleCode h x.2]

omit h

/-- **The gluing on the verticals of the gaps**, inside the bundle. -/
theorem gluePerm_vertical (x : {x // x ∈ s}) (hx : P.glueIn x.1 ≠ x.1) :
    hV.gluePerm (hG.vertical x) =
      hG.vertical ⟨P.glueIn x.1, (hG.closed.mem_glueIn_iff x.1).1 x.2⟩ := by
  refine hG.eq_vertical ?_
  rw [hG.gluePerm_apply, ← hG.maps.glue, hG.code_vertical, hG.glue_gap x.1 x.2 hx]

/-! ### The touched verticals -/

omit hG in
/-- The seeds of a group are its ports and its sides. -/
theorem mem_groupSeeds_iff {u : PlateCode CutCode} :
    u ∈ m.groupSeeds rows group ↔ (∃ j ∈ group, ∃ g, m.portGaps[j]? = some g ∧ u = bundleCode g) ∨
      ∃ i ∈ sidesInto rows (m.isInGroup group), ∃ b, u = plateVertical i b := by
  simp only [CompressedPattern.groupSeeds, List.mem_append, List.mem_map, List.mem_filterMap,
    List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine or_congr ⟨?_, ?_⟩ (exists_congr fun i => and_congr_right fun _ => ?_)
  · rintro ⟨g, ⟨j, hj, e⟩, rfl⟩
    exact ⟨j, hj, g, e, rfl⟩
  · rintro ⟨j, hj, g, e, rfl⟩
    exact ⟨g, ⟨j, hj, e⟩, rfl⟩
  · simp [Bool.exists_bool, plateVertical]

/-- Each seed is a vertical. -/
theorem exists_of_mem_groupSeeds {u : PlateCode CutCode} (hu : u ∈ m.groupSeeds rows group) :
    ∃ d ∈ V, code d = u := by
  rcases mem_groupSeeds_iff.1 hu with ⟨j, hj, g, hg, rfl⟩ | ⟨i, hi, b, rfl⟩
  · obtain ⟨x, hx, e⟩ := (hG.mem_group j).1 hj
    obtain rfl := Option.some.inj (hg.symm.trans e)
    exact ⟨_, (hG.vertical ⟨x, hx⟩).2, hG.code_vertical ⟨x, hx⟩⟩
  · obtain ⟨d, e⟩ := hG.exists_side i hi b
    exact ⟨d, (hG.mem_iff d).2 (.inr ⟨i, hi, b, e⟩), e⟩

/-- **What is touched**: the verticals joined to seeds by flips and the gluing. -/
theorem mem_touched_iff (hV : Q.IsProductSet V) {u : PlateCode CutCode} :
    u ∈ m.touched M rows group ↔ ∃ d ∈ V, code d = u ∧
      ∃ e, code e ∈ m.groupSeeds rows group ∧ circleSetoid Q.flip Q.glue e d := by
  classical
  let succs : PlateCode CutCode → List (PlateCode CutCode) := fun u => [M.flip u, M.glue u]
  have hreach : ∀ u, IsReached succs (m.groupSeeds rows group) u → ∃ d ∈ V, code d = u ∧
      ∃ e ∈ V, code e ∈ m.groupSeeds rows group ∧ circleSetoid Q.flip Q.glue e d := by
    rintro u ⟨a, ha, hr⟩
    induction hr with
    | refl =>
      obtain ⟨d, hd, rfl⟩ := hG.exists_of_mem_groupSeeds ha
      exact ⟨d, hd, rfl, d, hd, ha, Setoid.refl' _ _⟩
    | tail _ hs ih =>
      obtain ⟨d, hd, rfl, e, heV, he, hed⟩ := ih
      simp only [succs, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨_, hV.flip_mem d hd, (hG.maps.flip d).symm, e, heV, he,
          Setoid.trans' _ hed (circleSetoid_left _ _ d)⟩
      · exact ⟨_, hG.glue_mem_verticals hd, (hG.maps.glue d).symm, e, heV, he,
          Setoid.trans' _ hed (circleSetoid_right _ _ d)⟩
  have hclosed : isClosedUnder succs (closeList succs ((m.groupSeeds rows group).length *
      m.edgeBound rows) (m.groupSeeds rows group)) = true := by
    refine isClosedUnder_closeList fun T hT hTr => ?_
    let cell : PlateCode CutCode → Finset (PlateCode CutCode) := fun a =>
      ((Finset.univ : Finset (Fin Q.size)).filter fun d =>
        ∃ e ∈ V, code e = a ∧ circleSetoid Q.flip Q.glue e d).image code
    have hcell : ∀ a, (cell a).card ≤ m.edgeBound rows := by
      intro a
      rcases (cell a).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · simp [h0]
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hb
      obtain ⟨e, he, rfl, -⟩ := (mem_filter.1 hd).2
      obtain ⟨L, hlen, heL, hf, hg⟩ := hG.short e he
      refine (card_le_card (t := (L.map code).toFinset) fun c hc => ?_).trans
        ((List.toFinset_card_le _).trans ((List.length_map code).le.trans hlen))
      obtain ⟨d', hd', rfl⟩ := mem_image.1 hc
      obtain ⟨e', he', ee, hee⟩ := (mem_filter.1 hd').2
      obtain rfl := hG.maps.injective ee
      have hiff : ∀ x, (x ∈ L ↔ Q.flip x ∈ L) ∧ (x ∈ L ↔ Q.glue x ∈ L) := fun x =>
        ⟨⟨hf x, fun h' => Q.flip_flip x ▸ hf _ h'⟩, ⟨hg x, fun h' => Q.glue_glue x ▸ hg _ h'⟩⟩
      exact List.mem_toFinset.2 (List.mem_map_of_mem (cast ((circleSetoid_le
        (r := Setoid.ker fun x => x ∈ L) (fun x => propext (hiff x).1)
        (fun x => propext (hiff x).2)) hee) heL))
    rw [← List.toFinset_card_of_nodup hT]
    refine (card_le_card (t := (m.groupSeeds rows group).toFinset.biUnion cell)
      fun u hu => ?_).trans
      ((card_biUnion_le_card_mul _ _ _ fun a _ => hcell a).trans
        (Nat.mul_le_mul_right _ (List.toFinset_card_le _)))
    obtain ⟨d, -, rfl, e, heV, he, hed⟩ := hreach u (hTr u (List.mem_toFinset.1 hu))
    exact mem_biUnion.2 ⟨_, List.mem_toFinset.2 he,
      mem_image.2 ⟨d, mem_filter.2 ⟨mem_univ _, e, heV, rfl, hed⟩, rfl⟩⟩
  refine (mem_closeList_iff hclosed).trans ⟨fun hu => ?_, ?_⟩
  · obtain ⟨d, hd, e, e', -, h'⟩ := hreach u hu
    exact ⟨d, hd, e, e', h'⟩
  rintro ⟨d, -, rfl, e, he, hed⟩
  have key : ∀ x y, circleSetoid Q.flip Q.glue x y →
      (IsReached succs (m.groupSeeds rows group) (code x) ↔
        IsReached succs (m.groupSeeds rows group) (code y)) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      have hstep : ∀ z w, (w = Q.flip z ∨ w = Q.glue z) →
          IsReached succs (m.groupSeeds rows group) (code z) →
          IsReached succs (m.groupSeeds rows group) (code w) := fun z w hzw ⟨a, ha, hr⟩ =>
        ⟨a, ha, hr.tail (by rcases hzw with rfl | rfl <;>
          simp [succs, ← hG.maps.flip, ← hG.maps.glue])⟩
      refine ⟨hstep x y hxy, hstep y x ?_⟩
      rcases hxy with rfl | rfl
      exacts [.inl (Q.flip_flip x).symm, .inr (Q.glue_glue x).symm]
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact (key e d hed).1 ⟨_, he, .refl⟩

omit hG in
/-- The touched verticals. -/
def touchedSet (_ : IsGroupPart P m Q M code rows σ group s V) : Set V :=
  {v | code v ∈ m.touched M rows group}

/-- A vertical of a plate is touched. -/
theorem mem_touchedSet_of_off (hV : Q.IsProductSet V) {v : V}
    (hv : v ∉ Set.range hG.vertical) : v ∈ hG.touchedSet := by
  obtain ⟨i, b, hi, e⟩ := hG.exists_plateVertical_of_off hv
  exact (hG.mem_touched_iff hV).2 ⟨v, v.2, rfl, v,
    mem_groupSeeds_iff.2 (.inr ⟨i, hi, b, e⟩), Setoid.refl' _ _⟩

/-- The vertical at a port is touched. -/
theorem mem_touchedSet_of_port (hV : Q.IsProductSet V) (x : {x // x ∈ s})
    (hx : gapPair x.1 ∈ m.portGaps) : hG.vertical x ∈ hG.touchedSet := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 hx
  refine (hG.mem_touched_iff hV).2 ⟨_, (hG.vertical x).2, rfl, _,
    mem_groupSeeds_iff.2 (.inl ⟨j, (hG.mem_group j).2 ⟨x.1, x.2, ?_⟩, gapPair x.1, ?_,
      hG.code_vertical x⟩), Setoid.refl' _ _⟩ <;> rw [List.getElem?_eq_getElem hj, e]

/-- The touched verticals are closed under flips. -/
theorem endPerm_mem_touchedSet (hV : Q.IsProductSet V) (v : V) :
    hV.endPerm v ∈ hG.touchedSet ↔ v ∈ hG.touchedSet := by
  have key : ∀ w : V, w ∈ hG.touchedSet → hV.endPerm w ∈ hG.touchedSet := fun w hw => by
    obtain ⟨d, hd, e, e', he', hed⟩ := (hG.mem_touched_iff hV).1 hw
    obtain rfl := hG.maps.injective e
    exact (hG.mem_touched_iff hV).2 ⟨_, (hV.endPerm w).2, rfl, e', he',
      Setoid.trans' _ hed (circleSetoid_left _ _ _)⟩
  exact ⟨fun hv => (Subtype.ext (Q.flip_flip v.1) : hV.endPerm (hV.endPerm v) = v) ▸ key _ hv,
    key v⟩

/-- The touched verticals are closed under the gluing. -/
theorem gluePerm_mem_touchedSet (hV : Q.IsProductSet V) (v : V) :
    hV.gluePerm v ∈ hG.touchedSet ↔ v ∈ hG.touchedSet := by
  have key : ∀ w : V, w ∈ hG.touchedSet → hV.gluePerm w ∈ hG.touchedSet := fun w hw => by
    obtain ⟨d, hd, e, e', he', hed⟩ := (hG.mem_touched_iff hV).1 hw
    obtain rfl := hG.maps.injective e
    refine (hG.mem_touched_iff hV).2 ⟨_, (hV.gluePerm w).2, rfl, e', he', ?_⟩
    rw [hG.gluePerm_apply hV w]
    exact Setoid.trans' _ hed (circleSetoid_right _ _ _)
  refine ⟨fun hv => ?_, key v⟩
  have e : hV.gluePerm (hV.gluePerm v) = v := Subtype.ext (by
    rw [hG.gluePerm_apply, hG.gluePerm_apply, Q.glue_glue])
  exact e ▸ key _ hv

end IsGroupPart

end NormalSurfaces.Knottedness
