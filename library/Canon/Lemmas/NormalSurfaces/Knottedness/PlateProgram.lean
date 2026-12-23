/-
The plated complex evaluated on codes of darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Plate
import Canon.Lemmas.NormalSurfaces.Knottedness.TableProgram
import Canon.Lemmas.Complexity.PolyTime.NatDiv

/-!
# Plates on codes

When the darts of a complex are named by codes on which its maps are computed, the darts of the
complex with plates are named by codes too, and its maps are computed from the listed first darts
of the regions at the sides and the listed next sides.

## Main definitions

* `Knottedness.PlateCode`: codes of kept darts, of sides and of covers.
* `PlateMaps.cornerList`, `PlateMaps.rotCode` and the like: the maps on codes.
* `PatternedComplex.PlateData.IsCodedBy`: such lists describe plate data.

## Main results

* `IsCodedBy.rotCode_code` and the like: the maps on codes are those of the plated complex.
* `PlateMaps.polyTime_rotCode` and the like.
-/

namespace NormalSurfaces.Knottedness

open Equiv Complexity Complexity.PCode

/-- Codes of darts with plates: a kept dart, or a side and its place `0, …, 3` on it, or a side and
one of the two covers `4, 5`. -/
abbrev PlateCode (α : Type*) : Type _ := Option α × ℕ × Fin 6

namespace PlateMaps

variable {α : Type*} (next : α → α) (sides : List (Option α)) (succ : List ℕ) (lines : List Bool)

/-- The codes of the regions at the sides, four for each; `none` at a lake. -/
def cornerList : List (Option α) :=
  sides.flatMap fun a => [a, a.map next, a.map (next ∘ next), a.map (next ∘ next ∘ next)]

/-- The side before a side. -/
def predAt (i : ℕ) : ℕ := succ.idxOf i

/-- The next dart along a rim. -/
def nextCode (u : PlateCode α) : PlateCode α :=
  u.1.elim
    (none, bif decide (u.2.2 = 4) then succ.getD u.2.1 0
        else bif decide (u.2.2 = 5) then predAt succ u.2.1 else u.2.1,
      ![3, 0, 1, 2, 4, 5] u.2.2)
    fun a => (some (next a), 0, 0)

/-- The same edge from the other end. -/
def flipCode (flip : α → α) (u : PlateCode α) : PlateCode α :=
  u.1.elim
    (none, bif decide (u.2.2 = 1) then succ.getD u.2.1 0
        else bif decide (u.2.2 = 3) then predAt succ u.2.1 else u.2.1,
      ![4, 3, 5, 1, 0, 2] u.2.2)
    fun a => (some (flip a), 0, 0)

/-- The next dart at a tail. -/
def rotCode (flip : α → α) (u : PlateCode α) : PlateCode α :=
  nextCode next succ (flipCode succ flip u)

/-- The glued dart. -/
def glueCode [DecidableEq α] (glue : α → α) (u : PlateCode α) : PlateCode α :=
  u.1.elim
    (bif decide (u.2.2 = 4) || decide (u.2.2 = 5) then u
      else ((cornerList next sides).getD (4 * u.2.1 + u.2.2.val) none).elim u
        fun b => (some b, 0, 0))
    fun a =>
      bif decide ((cornerList next sides).idxOf (some a) < (cornerList next sides).length) then
        (none, (cornerList next sides).idxOf (some a) / 4,
          (![0, 1, 2, 3] : Fin 4 → Fin 6) (Fin.ofNat 4 ((cornerList next sides).idxOf (some a))))
      else (some (glue a), 0, 0)

/-- The code of a kind. -/
def kindCode (kind : α → Fin 3) (u : PlateCode α) : Fin 3 :=
  u.1.elim
    (bif decide (u.2.2 = 4) || decide (u.2.2 = 5) then 1
      else bif (sides.getD u.2.1 none).isNone then 1 else 0) kind

/-- The mark. -/
def markCode (mark : α → Bool) (u : PlateCode α) : Bool :=
  u.1.elim
    (bif decide (u.2.2 = 1) then lines.getD u.2.1 false
      else bif decide (u.2.2 = 3) then lines.getD (predAt succ u.2.1) false
      else (sides.getD u.2.1 none).isNone) mark

/-- The length of the list of the regions at the sides. -/
theorem length_cornerList : (cornerList next sides).length = 4 * sides.length := by
  induction sides with
  | nil => rfl
  | cons a l ih =>
    simp only [cornerList, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- The dart with a place in the list of the regions at the sides. -/
theorem getD_cornerList (i : ℕ) (j : Fin 4) :
    (cornerList next sides).getD (4 * i + j.val) none = (sides.getD i none).map next^[j] := by
  induction sides generalizing i with
  | nil => simp [cornerList]
  | cons a l ih =>
    cases i with
    | zero =>
      fin_cases j <;> simp [cornerList, Function.comp_assoc]
    | succ i =>
      rw [show 4 * (i + 1) + j.val = (4 * i + j.val) + 1 + 1 + 1 + 1 by omega]
      simpa [cornerList] using ih i

end PlateMaps

namespace PatternedComplex.PlateData

open PlateMaps

variable {C : PatternedComplex} (D : C.PlateData) {α : Type*} (code : Fin C.size → α)

/-- The code of a dart of the plated complex. -/
def plateCode : D.PlateDart → PlateCode α
  | .old d => (some (code d), 0, 0)
  | .side x => (none, x.1, (![0, 1, 2, 3] : Fin 4 → Fin 6) x.2)
  | .cover i far => (none, i, bif far then 5 else 4)

/-- Different darts have different codes. -/
theorem plateCode_injective (hcode : Function.Injective code) :
    Function.Injective (D.plateCode code) := by
  have h4 : ∀ j k : Fin 4,
      (![0, 1, 2, 3] : Fin 4 → Fin 6) j = (![0, 1, 2, 3] : Fin 4 → Fin 6) k → j = k := by
    decide
  have h5 : ∀ (j : Fin 4) (b : Bool),
      (![0, 1, 2, 3] : Fin 4 → Fin 6) j ≠ bif b then 5 else 4 := by decide
  rintro (d | ⟨i, j⟩ | ⟨i, b⟩) (d' | ⟨i', j'⟩ | ⟨i', b'⟩) h <;>
    simp only [plateCode, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, false_and, true_and,
      and_true] at h
  · exact congrArg _ (Subtype.ext (hcode h))
  · rw [Fin.ext h.1, h4 _ _ h.2]
  · exact absurd h.2 (h5 _ _)
  · exact absurd h.2.symm (h5 _ _)
  · rw [Fin.ext h.1, show b = b' by revert h; cases b <;> cases b' <;> simp]

/-- The lists are those of the plate data, seen through the codes. -/
structure IsCodedBy (next : α → α) (sides : List (Option α)) (succ : List ℕ) : Prop where
  /-- Different darts have different codes. -/
  injective : Function.Injective code
  /-- The map along rims is that of the complex. -/
  next_eq : ∀ d ∈ D.kept, next (code d) = code (C.next d)
  /-- The sides are listed by their first darts. -/
  sides_eq : sides = List.ofFn fun i => (D.side i).map code
  /-- The next sides are listed. -/
  succ_eq : succ = List.ofFn fun i => (D.succ i : ℕ)

namespace IsCodedBy

variable {D code} {next : α → α} {sides : List (Option α)} {succ : List ℕ}
variable (h : D.IsCodedBy code next sides succ)
include h

/-- The next side is read from the list. -/
theorem getD_succ (i : Fin D.sides) : succ[i.val]?.getD 0 = (D.succ i : ℕ) := by
  simp [h.succ_eq]

/-- The side before is read from the list. -/
theorem predAt_succ (i : Fin D.sides) : predAt succ i = (D.succ.symm i : ℕ) := by
  have hnd : succ.Nodup := by
    rw [h.succ_eq]
    exact List.nodup_ofFn.2 (Fin.val_injective.comp D.succ.injective)
  have hlt : (D.succ.symm i : ℕ) < succ.length := by simp [h.succ_eq]
  have := hnd.idxOf_getElem _ hlt
  simpa [predAt, h.succ_eq] using this

/-- The sides are read from the list. -/
theorem getD_sides (i : Fin D.sides) : sides[i.val]?.getD none = (D.side i).map code := by
  simp [h.sides_eq]

/-- The darts of the regions at the sides are listed. -/
theorem getD_cornerList (x : Fin D.sides × Fin 4) :
    (cornerList next sides).getD (4 * x.1.val + x.2.val) none =
      (D.side x.1).map fun d => code (C.next^[x.2] d) := by
  rw [PlateMaps.getD_cornerList, List.getD_eq_getElem?_getD, h.getD_sides]
  obtain ⟨i, j⟩ := x
  cases e : D.side i with
  | none => rfl
  | some d =>
    have h₁ := h.next_eq _ (D.side_mem i d e)
    have h₂ := h.next_eq _ (D.next_mem (D.side_mem i d e))
    have h₃ := h.next_eq _ (D.next_mem (D.next_mem (D.side_mem i d e)))
    fin_cases j
    · rfl
    · exact congrArg some h₁
    · exact congrArg some ((congrArg next h₁).trans h₂)
    · exact congrArg some (((congrArg next (congrArg next h₁)).trans (congrArg next h₂)).trans h₃)

/-- A code in the list is that of a corner with that place. -/
theorem exists_isCorner_of_getElem {n : ℕ} (hn : n < (cornerList next sides).length)
    {c : Fin C.size} (e : (cornerList next sides)[n] = some (code c)) :
    ∃ x, D.IsCorner x c ∧ n = 4 * x.1.val + x.2.val := by
  have hn' : n < 4 * D.sides := by
    rwa [length_cornerList, h.sides_eq, List.length_ofFn] at hn
  let x : Fin D.sides × Fin 4 := (⟨n / 4, by omega⟩, ⟨n % 4, by omega⟩)
  have hx : n = 4 * x.1.val + x.2.val := by simp [x, Nat.div_add_mod]
  have := h.getD_cornerList x
  rw [← hx, List.getD_eq_getElem _ _ hn, e, eq_comm, Option.map_eq_some_iff] at this
  obtain ⟨d, hd, hc⟩ := this
  exact ⟨x, ⟨d, hd, h.injective hc⟩, hx⟩

/-- The place of a kept dart among the regions at sides. -/
theorem idxOf_cornerList [DecidableEq α] {x : Fin D.sides × Fin 4} {c : Fin C.size}
    (hx : D.IsCorner x c) :
    (cornerList next sides).idxOf (some (code c)) = 4 * x.1.val + x.2.val := by
  have hlt : 4 * x.1.val + x.2.val < (cornerList next sides).length := by
    rw [length_cornerList, h.sides_eq, List.length_ofFn]
    have := x.1.isLt
    have := x.2.isLt
    omega
  have hmem : some (code c) ∈ cornerList next sides := by
    obtain ⟨d, hd, hc⟩ := id hx
    have hv := h.getD_cornerList x
    rw [List.getD_eq_getElem _ _ hlt, hd, Option.map_some, hc] at hv
    rw [← hv]
    exact List.getElem_mem hlt
  have hidx := List.idxOf_lt_length_iff.2 hmem
  obtain ⟨y, hy, e⟩ := h.exists_isCorner_of_getElem hidx (List.getElem_idxOf hidx)
  rw [e, hy.unique hx]

/-- The map along rims on codes. -/
theorem nextCode_code (u : D.PlateDart) :
    nextCode next succ (D.plateCode code u) = D.plateCode code (D.plateNext u) := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [nextCode, plateCode, plateNext, h.next_eq _ d.2]
  · fin_cases j <;> simp [nextCode, plateCode, plateNext]
  · simp [nextCode, plateCode, plateNext, h.getD_succ]
  · simp [nextCode, plateCode, plateNext, h.predAt_succ]

/-- The flip on codes. -/
theorem flipCode_code {flip : α → α} (hflip : ∀ d ∈ D.kept, flip (code d) = code (C.flip d))
    (u : D.PlateDart) :
    flipCode succ flip (D.plateCode code u) = D.plateCode code (D.plateFlip u) := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [flipCode, plateCode, plateFlip, hflip _ d.2]
  · fin_cases j <;> simp [flipCode, plateCode, plateFlip, h.getD_succ, h.predAt_succ]
  · simp [flipCode, plateCode, plateFlip]
  · simp [flipCode, plateCode, plateFlip]

/-- The turn at tails on codes. -/
theorem rotCode_code {flip : α → α} (hflip : ∀ d ∈ D.kept, flip (code d) = code (C.flip d))
    (u : D.PlateDart) :
    rotCode next succ flip (D.plateCode code u) =
      D.plateCode code (D.plateNext (D.plateFlip u)) := by
  rw [rotCode, h.flipCode_code hflip, h.nextCode_code]

/-- The gluing on codes. -/
theorem glueCode_code [DecidableEq α] {glue : α → α}
    (hglue : ∀ d ∈ D.kept, glue (code d) = code (C.glue d)) (u : D.PlateDart) :
    glueCode next sides glue (D.plateCode code u) = D.plateCode code (D.plateGlue u) := by
  rcases u with ⟨d, hd⟩ | ⟨i, j⟩ | ⟨i, b⟩
  · simp only [glueCode, plateCode, Option.elim_some]
    by_cases hx : ∃ x, D.IsCorner x d
    · obtain ⟨⟨i, j⟩, hc⟩ := hx
      have hlt : 4 * i.val + j.val < (cornerList next sides).length := by
        rw [length_cornerList, h.sides_eq, List.length_ofFn]
        have := i.isLt
        have := j.isLt
        omega
      rw [h.idxOf_cornerList hc, decide_eq_true hlt, cond_true, D.plateGlue_corner hc]
      simp only [Prod.mk.injEq, true_and]
      refine ⟨by omega, congrArg _ (Fin.ext ?_)⟩
      simp [Fin.ofNat]
    · rw [D.plateGlue_old hd hx, decide_eq_false]
      · simp [hglue _ hd]
      · intro hlt
        obtain ⟨x, hc, -⟩ := h.exists_isCorner_of_getElem hlt (List.getElem_idxOf hlt)
        exact hx ⟨x, hc⟩
  · have hv := h.getD_cornerList (i, j)
    simp only [List.getD_eq_getElem?_getD] at hv
    cases e : D.side i with
    | none =>
      rw [D.plateGlue_side_none (x := (i, j)) e]
      simp only [e, Option.map_none] at hv
      fin_cases j <;> simp at hv <;> simp [glueCode, plateCode, hv]
    | some d =>
      rw [D.plateGlue_side (x := (i, j)) ⟨d, e, rfl⟩]
      simp only [e, Option.map_some] at hv
      fin_cases j <;> simp at hv <;> simp [glueCode, plateCode, hv]
  · cases b <;> rfl

/-- The kinds on codes. -/
theorem kindCode_code {kind : α → Fin 3} (hkind : ∀ d ∈ D.kept, kind (code d) = (C.kind d).code)
    (u : D.PlateDart) : kindCode sides kind (D.plateCode code u) = (D.plateKind u).code := by
  rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
  · simp [kindCode, plateCode, plateKind, hkind _ d.2]
  · cases e : D.side i <;> fin_cases j <;>
      simp [kindCode, plateCode, plateKind, RegionKind.code, h.getD_sides, e]
  · simp [kindCode, plateCode, plateKind, RegionKind.code]
  · simp [kindCode, plateCode, plateKind, RegionKind.code]

/-- The marks on codes. -/
theorem markCode_code {lines : List Bool} (hlines : lines = List.ofFn D.line) {mark : α → Bool}
    (hmark : ∀ d ∈ D.kept, mark (code d) = C.mark d) (u : D.PlateDart) :
    markCode sides succ lines mark (D.plateCode code u) = D.plateMark u := by
  have hl : ∀ i : Fin D.sides, lines[i.val]?.getD false = D.line i := fun i => by simp [hlines]
  rcases u with d | ⟨i, j⟩ | ⟨i, b⟩
  · simp [markCode, plateCode, plateMark, hmark _ d.2]
  · fin_cases j <;>
      simp [markCode, plateCode, plateMark, h.getD_sides, h.predAt_succ, hl]
  · cases b <;> simp [markCode, plateCode, plateMark, h.getD_sides]

end IsCodedBy

end PatternedComplex.PlateData

namespace PlateMaps

variable {γ α : Type} [PCode γ] [PCode α]
variable {next flip glue : γ → α → α} {sides : γ → List (Option α)} {succ : γ → List ℕ}
variable {u : γ → PlateCode α}

/-- Sides and places of plate codes are compared in polynomial time. -/
theorem polyTime_isPlace (k : Fin 6) (hu : PolyTime u) :
    PolyTime fun c => decide ((u c).2.2 = k) :=
  (PolyTime.of_finite fun j : Fin 6 => decide (j = k)).comp hu.snd.snd

/-- A map of the six places is computed in polynomial time. -/
theorem polyTime_place (f : Fin 6 → Fin 6) (hu : PolyTime u) :
    PolyTime fun c => f (u c).2.2 :=
  (PolyTime.of_finite f).comp hu.snd.snd

/-- A step to a neighbouring side is computed in polynomial time. -/
theorem polyTime_step (j k : Fin 6) (hsucc : PolyTime succ) (hu : PolyTime u) :
    PolyTime fun c => bif decide ((u c).2.2 = j) then (succ c).getD (u c).2.1 0
      else bif decide ((u c).2.2 = k) then predAt (succ c) (u c).2.1 else (u c).2.1 :=
  PolyTime.bif (polyTime_isPlace j hu) (PolyTime.listGetD_nat hsucc hu.snd.fst (polyTime_const 0))
    (PolyTime.bif (polyTime_isPlace k hu)
      (polyTime_idxOf (PolyTime.natEq PolyTime.fst' PolyTime.snd') hsucc hu.snd.fst) hu.snd.fst)

/-- A map on codes of kept darts is computed in polynomial time. -/
theorem polyTime_old {f : γ → α → α} (hf : PolyTime fun p : γ × α => f p.1 p.2) :
    PolyTime fun p : γ × α => (some (f p.1 p.2), (0 : ℕ), (0 : Fin 6)) :=
  ((hf.cons (polyTime_const [])).head?).prodMk ((polyTime_const 0).prodMk (polyTime_const 0))

/-- The map along rims on plate codes is computed in polynomial time. -/
theorem polyTime_nextCode (hnext : PolyTime fun p : γ × α => next p.1 p.2)
    (hsucc : PolyTime succ) (hu : PolyTime u) :
    PolyTime fun c => nextCode (next c) (succ c) (u c) :=
  polyTime_optionElim (g := fun c a => (some (next c a), (0 : ℕ), (0 : Fin 6))) (polyTime_old hnext)
    hu.fst ((polyTime_const none).prodMk
      ((polyTime_step 4 5 hsucc hu).prodMk (polyTime_place ![3, 0, 1, 2, 4, 5] hu)))

/-- The flip on plate codes is computed in polynomial time. -/
theorem polyTime_flipCode (hflip : PolyTime fun p : γ × α => flip p.1 p.2)
    (hsucc : PolyTime succ) (hu : PolyTime u) :
    PolyTime fun c => flipCode (succ c) (flip c) (u c) :=
  polyTime_optionElim (g := fun c a => (some (flip c a), (0 : ℕ), (0 : Fin 6))) (polyTime_old hflip)
    hu.fst ((polyTime_const none).prodMk
      ((polyTime_step 1 3 hsucc hu).prodMk (polyTime_place ![4, 3, 5, 1, 0, 2] hu)))

/-- The turn at tails on plate codes is computed in polynomial time. -/
theorem polyTime_rotCode (hnext : PolyTime fun p : γ × α => next p.1 p.2)
    (hflip : PolyTime fun p : γ × α => flip p.1 p.2) (hsucc : PolyTime succ) (hu : PolyTime u) :
    PolyTime fun c => rotCode (next c) (succ c) (flip c) (u c) :=
  polyTime_nextCode hnext hsucc (polyTime_flipCode hflip hsucc hu)

/-- A map is applied under an option in polynomial time. -/
theorem polyTime_mapCode {f : γ → α → α} {o : γ → Option α}
    (hf : PolyTime fun p : γ × α => f p.1 p.2) (ho : PolyTime o) :
    PolyTime fun c => (o c).map (f c) :=
  polyTime_optionMap hf ho

/-- The regions at the sides are listed in polynomial time. -/
theorem polyTime_cornerList (hnext : PolyTime fun p : γ × α => next p.1 p.2)
    (hsides : PolyTime sides) : PolyTime fun c => cornerList (next c) (sides c) :=
  have h₁ : PolyTime fun p : γ × α => next p.1 p.2 := hnext
  have h₂ : PolyTime fun p : γ × α => next p.1 (next p.1 p.2) :=
    hnext.comp (PolyTime.fst'.prodMk h₁)
  have h₃ : PolyTime fun p : γ × α => next p.1 (next p.1 (next p.1 p.2)) :=
    hnext.comp (PolyTime.fst'.prodMk h₂)
  have hl : ∀ f : γ → α → α, PolyTime (fun p : γ × α => f p.1 p.2) →
      PolyTime fun p : γ × Option α => p.2.map (f p.1) := fun f hf =>
    polyTime_mapCode (f := fun p : γ × Option α => f p.1)
      (hf.comp (PolyTime.fst'.fst.prodMk PolyTime.snd')) PolyTime.snd'
  PolyTime.flatMap
    (g := fun c (a : Option α) => [a, a.map (next c), a.map (next c ∘ next c),
      a.map (next c ∘ next c ∘ next c)])
    (PolyTime.cons PolyTime.snd' ((hl next h₁).cons ((hl (fun c => next c ∘ next c) h₂).cons
      ((hl (fun c => next c ∘ next c ∘ next c) h₃).cons (polyTime_const []))))) hsides

/-- Equality of optional codes is decided in polynomial time, when that of codes is. -/
theorem polyTime_optionEq [DecidableEq α] (heq : PolyTime fun p : α × α => decide (p.1 = p.2)) :
    PolyTime fun p : Option α × Option α => decide (p.1 = p.2) := by
  have hsome : PolyTime fun q : (Option α × Option α) × α =>
      q.1.2.elim false fun b => decide (q.2 = b) :=
    polyTime_optionElim (g := fun q b => decide (q.2 = b))
      (heq.comp (PolyTime.fst'.snd.prodMk PolyTime.snd')) PolyTime.fst'.snd (polyTime_const false)
  exact (polyTime_optionElim (g := fun p a => p.2.elim false fun b => decide (a = b)) hsome
    PolyTime.fst' (polyTime_optionElim (g := fun _ _ => false) (polyTime_const false)
      PolyTime.snd' (polyTime_const true))).congr fun p => by
    rcases p with ⟨_ | a, _ | b⟩ <;> simp

/-- Whether an optional code is missing is told in polynomial time. -/
theorem polyTime_isNone {o : γ → Option α} (ho : PolyTime o) :
    PolyTime fun c => (o c).isNone :=
  (polyTime_optionElim (g := fun _ _ => false) (polyTime_const false) ho
    (polyTime_const true)).congr fun c => by cases o c <;> rfl

/-- The gluing on plate codes is computed in polynomial time. -/
theorem polyTime_glueCode [DecidableEq α] (heq : PolyTime fun p : α × α => decide (p.1 = p.2))
    (hnext : PolyTime fun p : γ × α => next p.1 p.2)
    (hglue : PolyTime fun p : γ × α => glue p.1 p.2) (hsides : PolyTime sides) (hu : PolyTime u) :
    PolyTime fun c => glueCode (next c) (sides c) (glue c) (u c) := by
  have hL := polyTime_cornerList hnext hsides
  have hidx : PolyTime fun p : γ × α =>
      (cornerList (next p.1) (sides p.1)).idxOf (some p.2) :=
    (polyTime_idxOf (polyTime_optionEq heq) (hL.comp PolyTime.fst')
      (((PolyTime.snd' (α := γ) (β := α)).cons (polyTime_const [])).head?)).congr fun p => by
      unfold List.idxOf
      congr 1
      funext x
      exact Bool.eq_iff_iff.2 (by simp)
  refine polyTime_optionElim
    (g := fun c a => bif decide ((cornerList (next c) (sides c)).idxOf (some a) <
        (cornerList (next c) (sides c)).length) then
        (none, (cornerList (next c) (sides c)).idxOf (some a) / 4,
          (![0, 1, 2, 3] : Fin 4 → Fin 6)
            (Fin.ofNat 4 ((cornerList (next c) (sides c)).idxOf (some a))))
      else (some (glue c a), 0, 0)) ?_ hu.fst ?_
  · refine PolyTime.bif (PolyTime.natLT hidx (hL.comp PolyTime.fst').natLength)
      ((polyTime_const none).prodMk ((hidx.natDiv (polyTime_const 4)).prodMk ?_))
      (polyTime_old hglue)
    exact ((PolyTime.listGetD_nat (polyTime_const ([0, 1, 2, 3] : List (Fin 6)))
      (hidx.natMod (polyTime_const 4)) (polyTime_const 0))).congr fun p => by
        have : ∀ k : Fin 4, ([0, 1, 2, 3] : List (Fin 6)).getD k.val 0 =
            (![0, 1, 2, 3] : Fin 4 → Fin 6) k := by decide
        exact this (Fin.ofNat 4 _)
  · exact PolyTime.bif ((PolyTime.of_finite fun k : Fin 6 => decide (k = 4) || decide (k = 5)).comp
      hu.snd.snd) hu
      (polyTime_optionElim (g := fun (_ : γ) b => (some b, (0 : ℕ), (0 : Fin 6)))
        (polyTime_old (f := fun (_ : γ) b => b) PolyTime.snd')
        (PolyTime.listGetD_nat hL (((polyTime_const 4).mul hu.snd.fst).add
          ((PolyTime.of_finite fun k : Fin 6 => k.val).comp hu.snd.snd)) (polyTime_const none)) hu)

/-- The kinds on plate codes are computed in polynomial time. -/
theorem polyTime_kindCode {kind : γ → α → Fin 3} (hkind : PolyTime fun p : γ × α => kind p.1 p.2)
    (hsides : PolyTime sides) (hu : PolyTime u) :
    PolyTime fun c => kindCode (sides c) (kind c) (u c) :=
  polyTime_optionElim hkind hu.fst
    (PolyTime.bif ((PolyTime.of_finite fun k : Fin 6 => decide (k = 4) || decide (k = 5)).comp
      hu.snd.snd) (polyTime_const 1)
      (PolyTime.bif (polyTime_isNone
        (PolyTime.listGetD_nat hsides hu.snd.fst (polyTime_const none)))
        (polyTime_const 1) (polyTime_const 0)))

/-- The marks on plate codes are computed in polynomial time. -/
theorem polyTime_markCode {mark : γ → α → Bool} {lines : γ → List Bool}
    (hmark : PolyTime fun p : γ × α => mark p.1 p.2) (hsides : PolyTime sides)
    (hsucc : PolyTime succ) (hlines : PolyTime lines) (hu : PolyTime u) :
    PolyTime fun c => markCode (sides c) (succ c) (lines c) (mark c) (u c) :=
  polyTime_optionElim hmark hu.fst
    (PolyTime.bif (polyTime_isPlace 1 hu)
      (PolyTime.listGetD_nat hlines hu.snd.fst (polyTime_const false))
      (PolyTime.bif (polyTime_isPlace 3 hu)
        (PolyTime.listGetD_nat hlines
          (polyTime_idxOf (PolyTime.natEq PolyTime.fst' PolyTime.snd') hsucc hu.snd.fst)
          (polyTime_const false))
        (polyTime_isNone (PolyTime.listGetD_nat hsides hu.snd.fst (polyTime_const none)))))

end PlateMaps

end NormalSurfaces.Knottedness
