import Canon.Other.Proofs.Lemmas.Complexity.ClassCount
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Recognising the codes of planar knot diagrams

The bit strings that code a planar knot diagram form a language in P: the entries of the code are
looked up in the table of the slot codes, the table of partners must be an involution without fixed
slots, and components and faces are counted as classes.

## Main results

* `Canon.Complexity.isPlanarKnotCode_iff`: the test is correct.
-/

namespace Canon.Complexity

open Function Computability UnorientedDiagram

/-- The entries of a coded list of words. -/
def splitWords (w : Word) : List Word :=
  ((fun s : Word × List Word =>
      bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2))^[
    (code w).length] (w, [])).2.reverse

/-- The codes of the slots of `n` crossings, in order. -/
def slotTable (n : ℕ) : List Word :=
  (List.range n).flatMap fun c =>
    [0, 1, 2, 3].map fun s => ⟨pairCode (encodeNat c) (encodeNat s)⟩

/-- The first place of a word in a list, or the length of the list. -/
def placeOf (l : List Word) (w : Word) : ℕ :=
  (((List.range l.length).filter fun i => decide (l[i]? = some w)).head?).getD l.length

/-- The places of the neighbours that a list of four offsets gives at each crossing. -/
def rotationList (n : ℕ) (r : List ℕ) : List ℕ :=
  (List.range n).flatMap fun c => r.map fun s => 4 * c + s

/-- Whether a list is the table of an involution of `m` places without fixed places. -/
def isPairing (m : ℕ) (L : List ℕ) : Bool :=
  decide (L.length = m) && (List.range m).all fun i =>
    decide ((L[i]?).getD m < m) && (decide ((L[(L[i]?).getD m]?).getD m = i) &&
      !decide ((L[i]?).getD m = i))

/-- Whether partners `L` of the slots of `n` crossings, with `k` free circles, make a knot
diagram in the plane. -/
def isPlanarKnotTable (k n : ℕ) (L : List ℕ) : Bool :=
  isPairing (4 * n) L &&
    (decide (classCount L (rotationList n [2, 3, 0, 1]) (4 * n) + k = 1) &&
      decide (classCount (L.map fun j => ((rotationList n [1, 2, 3, 0])[j]?).getD 0)
          (List.range (4 * n)) (4 * n) =
        n + 2 * classCount L (rotationList n [1, 2, 3, 0]) (4 * n)))

/-- The number of crossings that fit a list of so many slots. -/
def crossingsOf (m : ℕ) : ℕ :=
  ((List.range m).filter fun i => decide (4 * i < m)).length

/-- The partners read off a list of slot codes. -/
def partnerPlaces (items : List Word) : List ℕ :=
  items.map fun x => placeOf (slotTable (crossingsOf items.length)) x

/-- The test for the codes of planar knot diagrams. -/
def isPlanarKnotCode (w : Word) : Bool :=
  decide (w.bits = pairCode (unaryEncodeNat (pairFst w.bits).length)
      (listCode code (splitWords ⟨pairSnd w.bits⟩))) &&
    isPlanarKnotTable (pairFst w.bits).length
      (crossingsOf (splitWords ⟨pairSnd w.bits⟩).length)
      (partnerPlaces (splitWords ⟨pairSnd w.bits⟩))

section polyTime

open IsPolyTimeFun

variable {α : Type} [BitCoded α]

/-- The entries of a list are found in polynomial time. -/
theorem isPolyTimeFun_splitWords : IsPolyTimeFun splitWords := by
  have hFst : IsPolyTimeFun fun s : Word × List Word => (⟨pairFst s.1.bits⟩ : Word) :=
    comp (g := fun w : Word => (⟨pairFst w.bits⟩ : Word))
      (of_code programComputable_pairFst fun _ => rfl) IsPolyTimeFun.id.fst
  have hSnd : IsPolyTimeFun fun s : Word × List Word => (⟨pairSnd s.1.bits⟩ : Word) :=
    comp (g := fun w : Word => (⟨pairSnd w.bits⟩ : Word))
      (of_code programComputable_pairSnd fun _ => rfl) IsPolyTimeFun.id.fst
  have hEmp : IsPolyTimeFun fun s : Word × List Word => s.1.bits.isEmpty :=
    programComputableOn_isEmpty.comp (ProgramComputableOn.code IsPolyTimeFun.id.fst)
  have hstep : IsPolyTimeFun fun s : Word × List Word =>
      bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2) :=
    hEmp.bite IsPolyTimeFun.id (hSnd.pair (hFst.cons IsPolyTimeFun.id.snd))
  refine (iterateFrom hstep (IsPolyTimeFun.id.pair (const [])) (length_code IsPolyTimeFun.id)
    (4 * Polynomial.X + 2) fun w i hi => ?_).snd.reverse
  have key : ∀ j, ((fun s : Word × List Word =>
      bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2))^[j]
        (w, [])).1.bits.length + (code ((fun s : Word × List Word =>
      bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2))^[j]
        (w, [])).2).length ≤ w.bits.length + j := by
    intro j
    induction j with
    | zero => simp [code_nil]
    | succ j ih =>
      rw [iterate_succ_apply']
      generalize (fun s : Word × List Word =>
        bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2))^[j]
          (w, []) = s at ih ⊢
      cases h : s.1.bits.isEmpty
      · have := length_pairFst_add_pairSnd_le s.1.bits
        simp only [cond_false, code_cons, length_pairCode, code_word] at ih ⊢
        omega
      · simp only [cond_true]
        omega
  have h := key i
  generalize (fun s : Word × List Word =>
    bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2))^[i]
      (w, []) = s at h ⊢
  obtain ⟨s₁, s₂⟩ := s
  have hi' : i ≤ w.bits.length := hi
  simp only [length_code_prod, code_word, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat] at h ⊢
  omega

/-- The table of slot codes is built in polynomial time. -/
theorem isPolyTimeFun_slotTable : IsPolyTimeFun slotTable := by
  refine IsPolyTimeFun.id.listRange.flatMap (g := fun (_ : ℕ) c =>
    [0, 1, 2, 3].map fun s => (⟨pairCode (encodeNat c) (encodeNat s)⟩ : Word)) ?_
  have hbin : IsPolyTimeFun fun c : ℕ => (⟨encodeNat c⟩ : Word) :=
    ProgramComputableOn.code (ProgramComputableOn.unaryToBinary IsPolyTimeFun.id)
  have hslot : ∀ s : ℕ, IsPolyTimeFun fun p : ℕ × ℕ =>
      (⟨pairCode (encodeNat p.2) (encodeNat s)⟩ : Word) := fun s => by
    obtain ⟨g, hg, hg'⟩ := hbin.comp (IsPolyTimeFun.id (α := ℕ × ℕ)).snd
    exact ⟨_, hg.pair (.const (encodeNat s)), fun p => by rw [hg']; rfl⟩
  exact (hslot 0).cons ((hslot 1).cons ((hslot 2).cons ((hslot 3).cons (const []))))

/-- Looking up a word is polynomial-time. -/
theorem isPolyTimeFun_placeOf :
    IsPolyTimeFun fun p : List Word × Word => placeOf p.1 p.2 :=
  ((IsPolyTimeFun.id.fst.listLength.listRange.filter
    (p := fun (p : List Word × Word) i => decide (p.1[i]? = some p.2))
    ((IsPolyTimeFun.id.fst.fst.getElem? IsPolyTimeFun.id.snd).beq
      IsPolyTimeFun.id.fst.snd.some)).head?).getD IsPolyTimeFun.id.fst.listLength

/-- The tables of the rotations are built in polynomial time. -/
theorem isPolyTimeFun_rotationList (r : List ℕ) : IsPolyTimeFun fun n => rotationList n r :=
  IsPolyTimeFun.id.listRange.flatMap (g := fun (_ : ℕ) c => r.map fun s => 4 * c + s)
    ((const r).map (g := fun (p : ℕ × ℕ) s => 4 * p.2 + s)
      (((const 4).mul IsPolyTimeFun.id.fst.snd).add IsPolyTimeFun.id.snd))

/-- The test for pairings is polynomial-time. -/
theorem isPolyTimeFun_isPairing : IsPolyTimeFun fun p : ℕ × List ℕ => isPairing p.1 p.2 := by
  refine (IsPolyTimeFun.id.snd.listLength.beq IsPolyTimeFun.id.fst).and
    (IsPolyTimeFun.id.fst.listRange.all (p := fun (p : ℕ × List ℕ) i =>
      decide ((p.2[i]?).getD p.1 < p.1) && (decide ((p.2[(p.2[i]?).getD p.1]?).getD p.1 = i) &&
        !decide ((p.2[i]?).getD p.1 = i))) ?_)
  have hj : IsPolyTimeFun fun q : (ℕ × List ℕ) × ℕ => (q.1.2[q.2]?).getD q.1.1 :=
    (IsPolyTimeFun.id.fst.snd.getElem? IsPolyTimeFun.id.snd).getD IsPolyTimeFun.id.fst.fst
  exact (hj.decideLt IsPolyTimeFun.id.fst.fst).and
    ((((IsPolyTimeFun.id.fst.snd.getElem? hj).getD IsPolyTimeFun.id.fst.fst).beq
      IsPolyTimeFun.id.snd).and (hj.beq IsPolyTimeFun.id.snd).not)

/-- The test on tables is polynomial-time. -/
theorem isPolyTimeFun_isPlanarKnotTable :
    IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ => isPlanarKnotTable p.1.1 p.1.2 p.2 := by
  have hk : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ => p.1.1 := IsPolyTimeFun.id.fst.fst
  have hn : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ => p.1.2 := IsPolyTimeFun.id.fst.snd
  have hm : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ => 4 * p.1.2 := (const 4).mul hn
  have hL : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ => p.2 := IsPolyTimeFun.id.snd
  have hO := (isPolyTimeFun_rotationList [2, 3, 0, 1]).comp hn
  have hT := (isPolyTimeFun_rotationList [1, 2, 3, 0]).comp hn
  have hF : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ =>
      p.2.map fun j => ((rotationList p.1.2 [1, 2, 3, 0])[j]?).getD 0 :=
    hL.map (g := fun (p : (ℕ × ℕ) × List ℕ) j => ((rotationList p.1.2 [1, 2, 3, 0])[j]?).getD 0)
      (((hT.comp IsPolyTimeFun.id.fst).getElem? IsPolyTimeFun.id.snd).getD (const 0))
  have hknot : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ =>
      classCount p.2 (rotationList p.1.2 [2, 3, 0, 1]) (4 * p.1.2) + p.1.1 :=
    (IsPolyTimeFun.classCount hL hO hm).add hk
  have hfaces : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ =>
      classCount (p.2.map fun j => ((rotationList p.1.2 [1, 2, 3, 0])[j]?).getD 0)
        (List.range (4 * p.1.2)) (4 * p.1.2) :=
    IsPolyTimeFun.classCount hF hm.listRange hm
  have hpieces : IsPolyTimeFun fun p : (ℕ × ℕ) × List ℕ =>
      p.1.2 + 2 * classCount p.2 (rotationList p.1.2 [1, 2, 3, 0]) (4 * p.1.2) :=
    hn.add ((const 2).mul (IsPolyTimeFun.classCount hL hT hm))
  exact (isPolyTimeFun_isPairing.comp (hm.pair hL)).and
    ((hknot.beq (const 1)).and (hfaces.beq hpieces))

/-- The test for codes is polynomial-time. -/
theorem isPolyTimeFun_isPlanarKnotCode : IsPolyTimeFun isPlanarKnotCode := by
  have hA : IsPolyTimeFun fun w : Word => (⟨pairFst w.bits⟩ : Word) :=
    of_code programComputable_pairFst fun _ => rfl
  have hk : IsPolyTimeFun fun w : Word => (pairFst w.bits).length := hA.length_code
  have hitems : IsPolyTimeFun fun w : Word => splitWords ⟨pairSnd w.bits⟩ :=
    isPolyTimeFun_splitWords.comp (of_code (f := fun w : Word => (⟨pairSnd w.bits⟩ : Word))
      programComputable_pairSnd fun _ => rfl)
  have hn : IsPolyTimeFun fun w : Word => crossingsOf (splitWords ⟨pairSnd w.bits⟩).length :=
    (IsPolyTimeFun.id.listRange.filter (p := fun (m : ℕ) i => decide (4 * i < m))
      (((const 4).mul IsPolyTimeFun.id.snd).decideLt IsPolyTimeFun.id.fst)).listLength.comp
        hitems.listLength
  have hplaces : IsPolyTimeFun partnerPlaces :=
    IsPolyTimeFun.id.map (g := fun (items : List Word) x =>
      placeOf (slotTable (crossingsOf items.length)) x)
      (isPolyTimeFun_placeOf.comp ((isPolyTimeFun_slotTable.comp
        ((IsPolyTimeFun.id.listRange.filter (p := fun (m : ℕ) i => decide (4 * i < m))
          (((const 4).mul IsPolyTimeFun.id.snd).decideLt IsPolyTimeFun.id.fst)).listLength.comp
            IsPolyTimeFun.id.fst.listLength)).pair IsPolyTimeFun.id.snd))
  refine ((IsPolyTimeFun.id.beq (g := fun w : Word => (⟨pairCode (unaryEncodeNat
    (pairFst w.bits).length) (listCode code (splitWords ⟨pairSnd w.bits⟩))⟩ : Word)) ?_).and
    (isPolyTimeFun_isPlanarKnotTable.comp ((hk.pair hn).pair (hplaces.comp hitems)))).congr
      fun w => ?_
  · obtain ⟨g, hg, hg'⟩ := hk.pair hitems
    exact ⟨g, hg, fun w => (hg' w).trans rfl⟩
  · simp only [isPlanarKnotCode, Word.ext_iff]

end polyTime

section spec

/-- The slots of `n` crossings, crossing by crossing. -/
def slots (n : ℕ) : List (Fin n × Fin 4) :=
  (List.finRange n).flatMap fun c => (List.finRange 4).map fun s => (c, s)

variable {n : ℕ}

/-- The place of a slot in the list of slots: four times its crossing, plus its place there. -/
def slotIndex : Fin n × Fin 4 ≃ Fin (n * 4) :=
  finProdFinEquiv

theorem slotIndex_val (x : Fin n × Fin 4) : (slotIndex x : ℕ) = x.2 + 4 * x.1 :=
  finProdFinEquiv_apply_val x

theorem flatMap_range_four (n : ℕ) :
    ((List.range n).flatMap fun c => [0, 1, 2, 3].map fun s => 4 * c + s) = List.range (n * 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
    simp [List.range_succ, List.flatMap_cons, Nat.mul_comm 4 n]

theorem map_slots_val {β : Type} (n : ℕ) (h : ℕ → ℕ → β) :
    (slots n).map (fun x => h x.1 x.2) =
      (List.range n).flatMap fun c => [0, 1, 2, 3].map (h c) := by
  rw [slots, List.map_flatMap, ← List.map_coe_finRange_eq_range (n := n), List.flatMap_map]
  refine List.flatMap_congr fun c _ => ?_
  rw [List.map_map]
  rfl

theorem map_slots_place (n : ℕ) :
    (slots n).map (fun x => (slotIndex x : ℕ)) = List.range (n * 4) := by
  rw [← flatMap_range_four n, ← map_slots_val n (fun c s => 4 * c + s)]
  exact List.map_congr_left fun x _ => by simp [slotIndex_val, add_comm]

theorem length_slots (n : ℕ) : (slots n).length = n * 4 := by
  simpa using congrArg List.length (map_slots_place n)

theorem getElem?_slots (x : Fin n × Fin 4) :
    (slots n)[(slotIndex x : ℕ)]? = some x := by
  have hi : (slotIndex x : ℕ) < (slots n).length := by
    rw [length_slots]; exact (slotIndex x).isLt
  rw [List.getElem?_eq_getElem hi]
  congr 1
  apply slotIndex.injective
  apply Fin.ext
  have := List.getElem_map (fun y : Fin n × Fin 4 => (slotIndex y : ℕ)) (l := slots n)
    (i := (slotIndex x : ℕ)) (h := by simpa using hi)
  simp only [map_slots_place, List.getElem_range] at this
  exact this.symm

theorem getElem?_map_slots {β : Type} (h : Fin n × Fin 4 → β) (x : Fin n × Fin 4) :
    ((slots n).map h)[(slotIndex x : ℕ)]? = some (h x) := by
  simp [getElem?_slots]

theorem slotTable_eq (n : ℕ) :
    slotTable n = (slots n).map fun x => (⟨slotCode x⟩ : Word) := by
  rw [slotTable]
  exact (map_slots_val n fun c s => (⟨pairCode (encodeNat c) (encodeNat s)⟩ : Word)).symm

/-- The place tables of turning and of passing straight through. -/
theorem rotationList_eq (n : ℕ) (r : Fin 4) :
    rotationList n ((List.finRange 4).map fun s => ((s + r : Fin 4) : ℕ)) =
      (slots n).map fun x => (slotIndex (x.1, x.2 + r) : ℕ) := by
  rw [rotationList, slots, List.map_flatMap, ← List.map_coe_finRange_eq_range (n := n),
    List.flatMap_map]
  refine List.flatMap_congr fun c _ => ?_
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun s _ => by simp [slotIndex_val, add_comm]

theorem placeOf_slotTable (x : Fin n × Fin 4) :
    placeOf (slotTable n) ⟨slotCode x⟩ = (slotIndex x : ℕ) := by
  have hlen : (slotTable n).length = n * 4 := by rw [slotTable_eq]; simp [length_slots]
  have key : ∀ i, (slotTable n)[i]? = some ⟨slotCode x⟩ → i = (slotIndex x : ℕ) := by
    intro i h
    rw [slotTable_eq, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, e⟩ := h
    obtain rfl : y = x := slotCode_injective (congrArg Word.bits e)
    have hi := (List.getElem?_eq_some_iff.1 hy).1
    rw [length_slots] at hi
    have := getElem?_slots (slotIndex.symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply, hy, Option.some.injEq] at this
    rw [this]; simp
  have hmem : (slotIndex x : ℕ) ∈ (List.range (slotTable n).length).filter
      fun i => decide ((slotTable n)[i]? = some ⟨slotCode x⟩) := by
    simp only [List.mem_filter, List.mem_range, hlen, decide_eq_true_eq]
    exact ⟨(slotIndex x).isLt, by rw [slotTable_eq, getElem?_map_slots]⟩
  rw [placeOf]
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have ha : a ∈ (List.range (slotTable n).length).filter
      fun i => decide ((slotTable n)[i]? = some ⟨slotCode x⟩) := hal ▸ List.mem_cons_self
  simp only [List.mem_filter, decide_eq_true_eq] at ha
  simp [hal, key a ha.2]

theorem eq_of_placeOf_lt {l : List Word} {w : Word} (h : placeOf l w < l.length) :
    l[placeOf l w]? = some w := by
  rw [placeOf] at h ⊢
  cases hf : ((List.range l.length).filter fun i => decide (l[i]? = some w)).head? with
  | none => simp [hf] at h
  | some a =>
    have := List.mem_of_mem_head? hf
    simp only [List.mem_filter, decide_eq_true_eq] at this
    simpa using this.2

theorem crossingsOf_mul_four (n : ℕ) : crossingsOf (4 * n) = n := by
  have h : ((List.range (4 * n)).filter fun i => decide (4 * i < 4 * n)) =
      ((List.range (4 * n)).filter fun i => decide (i < n)) :=
    List.filter_congr fun i _ => by simp
  rw [crossingsOf, h, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rw [show (((List.range (4 * n)).filter fun i => decide (i < n)).toFinset) = Finset.range n by
    ext i; simp; omega]
  simp

/-- The table of the places of the partners of the slots of a diagram. -/
def edgeTable (D : UnorientedDiagram) : List ℕ :=
  (slots D.numCrossings).map fun x => (slotIndex (D.edge x) : ℕ)

/-- The partners read off the slot codes of a diagram are its table. -/
theorem partnerPlaces_partnerList (D : UnorientedDiagram) :
    partnerPlaces (D.partnerList.map fun x => (⟨slotCode x⟩ : Word)) = edgeTable D := by
  rw [partnerPlaces, List.length_map, length_partnerList, Nat.mul_comm, crossingsOf_mul_four]
  simp only [partnerList, List.map_map, edgeTable]
  exact List.map_congr_left fun x _ => placeOf_slotTable _

/-- The entry of the table at the place of a slot. -/
theorem getElem?_edgeTable (D : UnorientedDiagram) (x : Fin D.numCrossings × Fin 4) :
    (edgeTable D)[(slotIndex x : ℕ)]? = some (slotIndex (D.edge x) : ℕ) :=
  getElem?_map_slots _ x

theorem splitWords_listCode (l : List Word) : splitWords ⟨listCode code l⟩ = l := by
  let f : Word × List Word → Word × List Word := fun s =>
    bif s.1.bits.isEmpty then s else (⟨pairSnd s.1.bits⟩, ⟨pairFst s.1.bits⟩ :: s.2)
  have hfix : ∀ acc j, f^[j] (⟨[]⟩, acc) = (⟨[]⟩, acc) := fun acc j => iterate_fixed rfl j
  have key : ∀ (m : List Word) acc j, m.length ≤ j →
      f^[j] (⟨listCode code m⟩, acc) = (⟨[]⟩, m.reverse ++ acc) := by
    intro m
    induction m with
    | nil => exact fun acc j _ => hfix acc j
    | cons a m ih =>
      intro acc j hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hj.trans' (Nat.le_add_left 1 m.length))
      have : f (⟨listCode code (a :: m)⟩, acc) = (⟨listCode code m⟩, a :: acc) := by
        have hne : (listCode code (a :: m)).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff]; exact pairCode_ne_nil _ _
        simp only [f, hne, cond_false]
        simp [listCode, code_word]
      rw [iterate_succ_apply, this, ih _ _ (by simpa using hj)]
      simp
  rw [splitWords]
  have := key l [] (code (⟨listCode code l⟩ : Word)).length (length_le_code_list l)
  simp only [f] at this
  rw [this]
  simp

/-- A list of slot codes, entry by entry, is the code of the list. -/
theorem listCode_map_slotCode (l : List (Fin n × Fin 4)) :
    listCode code (l.map fun x => (⟨slotCode x⟩ : Word)) = listCode slotCode l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listCode, ih, code_word]

/-- A pairing table is the table of an involution of the slots without fixed slots. -/
theorem exists_edge_of_isPairing {L : List ℕ} (h : isPairing (4 * n) L = true) :
    ∃ edge : Equiv.Perm (Fin n × Fin 4), (∀ x, edge (edge x) = x) ∧ (∀ x, edge x ≠ x) ∧
      L = (slots n).map fun x => (slotIndex (edge x) : ℕ) := by
  simp only [isPairing, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨hlen, hpair⟩ := h
  let p : Fin (n * 4) → Fin (n * 4) := fun i =>
    ⟨(L[(i : ℕ)]?).getD (4 * n), by
      have := (hpair i (by have := i.isLt; omega)).1
      omega⟩
  have hpp : ∀ i, p (p i) = i := fun i =>
    Fin.ext (hpair i (by have := i.isLt; omega)).2.1
  have hpne : ∀ i, p i ≠ i := fun i e =>
    (hpair i (by have := i.isLt; omega)).2.2 (congrArg Fin.val e)
  have hinv : Function.Involutive fun x => slotIndex.symm (p (slotIndex x)) := fun x => by
    simp [hpp]
  refine ⟨hinv.toPerm _, hinv, fun x e => hpne (slotIndex x) ?_, ?_⟩
  · simp only [Function.Involutive.coe_toPerm, Equiv.symm_apply_eq] at e
    exact e
  · refine List.ext_getElem (by rw [hlen, List.length_map, length_slots, Nat.mul_comm])
      fun i h₁ h₂ => ?_
    have hi : i < n * 4 := by simpa [length_slots] using h₂
    have := getElem?_map_slots (fun x => (slotIndex (hinv.toPerm _ x) : ℕ))
      (slotIndex.symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply, List.getElem?_eq_getElem h₂, Option.some.injEq] at this
    rw [this]
    simp [p, h₁]

/-- The counts on the table of a diagram are those of the diagram. -/
theorem classCount_table (D : UnorientedDiagram) (L : List ℕ)
    (hL : L = (slots D.numCrossings).map fun x => (slotIndex (D.edge x) : ℕ)) :
    classCount L (rotationList D.numCrossings [2, 3, 0, 1]) (4 * D.numCrossings) =
        numClassesUnder D.edge D.opposite ∧
      classCount L (rotationList D.numCrossings [1, 2, 3, 0]) (4 * D.numCrossings) =
        numClassesUnder D.edge D.turn ∧
      classCount (L.map fun j => ((rotationList D.numCrossings [1, 2, 3, 0])[j]?).getD 0)
        (List.range (4 * D.numCrossings)) (4 * D.numCrossings) = D.numFaces := by
  have hT : rotationList D.numCrossings [1, 2, 3, 0] =
      (slots D.numCrossings).map fun x => (slotIndex (x.1, x.2 + 1) : ℕ) :=
    rotationList_eq _ 1
  have hO : rotationList D.numCrossings [2, 3, 0, 1] =
      (slots D.numCrossings).map fun x => (slotIndex (x.1, x.2 + 2) : ℕ) :=
    rotationList_eq _ 2
  rw [Nat.mul_comm 4 D.numCrossings]
  refine ⟨classCount_eq (e := slotIndex) ?_ ?_, classCount_eq (e := slotIndex) ?_ ?_,
    classCount_eq (e := slotIndex) ?_ ?_⟩ <;> intro x
  · rw [hL, getElem?_map_slots]
  · rw [hO, getElem?_map_slots]; rfl
  · rw [hL, getElem?_map_slots]
  · rw [hT, getElem?_map_slots]; rfl
  · rw [List.getElem?_map, hL, getElem?_map_slots, Option.map_some, hT, getElem?_map_slots]
    rfl
  · rw [List.getElem?_range (slotIndex x).isLt]; rfl

/-- Entries whose places are the partners of a diagram are the codes of those partners. -/
theorem eq_map_slotCode {items : List Word} {f : Fin n × Fin 4 → Fin n × Fin 4}
    (hlen : items.length = n * 4)
    (h : (items.map fun x => placeOf (slotTable n) x) =
      (slots n).map fun x => (slotIndex (f x) : ℕ)) :
    items = ((slots n).map f).map fun x => (⟨slotCode x⟩ : Word) := by
  refine List.ext_getElem (by simp [length_slots, hlen]) fun i h₁ h₂ => ?_
  have hi : i < n * 4 := hlen ▸ h₁
  set x := slotIndex.symm (⟨i, hi⟩ : Fin (n * 4)) with hx
  have hxi : (slotIndex x : ℕ) = i := by simp [hx]
  have hplace : placeOf (slotTable n) items[i] = (slotIndex (f x) : ℕ) := by
    have := getElem?_map_slots (fun x => (slotIndex (f x) : ℕ)) x
    rw [← h, hxi, List.getElem?_map, List.getElem?_eq_getElem h₁] at this
    simpa using this
  have hs := eq_of_placeOf_lt (l := slotTable n) (w := items[i]) (by
    rw [hplace, slotTable_eq, List.length_map, length_slots]
    exact (slotIndex (f x)).isLt)
  rw [hplace, slotTable_eq, getElem?_map_slots, Option.some.injEq] at hs
  have hD := getElem?_map_slots (fun x => (⟨slotCode (f x)⟩ : Word)) x
  rw [hxi, hs] at hD
  have hD' : (((slots n).map f).map fun x => (⟨slotCode x⟩ : Word))[i]? = some items[i] := by
    rw [List.map_map]; exact hD
  rw [List.getElem?_eq_getElem h₂, Option.some.injEq] at hD'
  exact hD'.symm

/-- The test accepts exactly the codes of planar knot diagrams. -/
theorem isPlanarKnotCode_iff (w : Word) :
    isPlanarKnotCode w = true ↔
      ∃ D : UnorientedDiagram, D.IsPlanar ∧ D.IsKnotDiagram ∧ D.code = w.bits := by
  constructor
  · intro h
    simp only [isPlanarKnotCode, isPlanarKnotTable, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hw, hpair, hknot, hplane⟩ := h
    generalize hitems : splitWords ⟨pairSnd w.bits⟩ = items at hw hpair hknot hplane
    generalize hk : (pairFst w.bits).length = k at hw hknot
    generalize hn : crossingsOf items.length = n at hpair hknot hplane
    obtain ⟨edge, hee, hne, hL⟩ := exists_edge_of_isPairing hpair
    let D : UnorientedDiagram := ⟨n, k, edge, hee, hne⟩
    obtain ⟨c₁, c₂, c₃⟩ := classCount_table D (partnerPlaces items) hL
    refine ⟨D, ?_, ?_, ?_⟩
    · rw [UnorientedDiagram.IsPlanar, ← c₃, ← c₂]
      exact hplane
    · rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents, ← c₁]
      exact hknot
    · have hitlen : items.length = n * 4 := by
        have := congrArg List.length hL
        simpa [partnerPlaces, length_slots] using this
      rw [partnerPlaces, hn] at hL
      have hit := eq_map_slotCode hitlen hL
      rw [hw, hit, listCode_map_slotCode]
      rfl
  · rintro ⟨D, hplane, hknot, hw⟩
    let ws : List Word := D.partnerList.map fun x => ⟨slotCode x⟩
    have hws : listCode code ws = listCode slotCode D.partnerList :=
      listCode_map_slotCode D.partnerList
    have hk : (pairFst w.bits).length = D.numFreeCircles := by
      simp [← hw, UnorientedDiagram.code, length_unaryEncodeNat]
    have hitems : splitWords ⟨pairSnd w.bits⟩ = ws := by
      rw [← hw, UnorientedDiagram.code, pairSnd_pairCode, ← hws, splitWords_listCode]
    have hwlen : ws.length = 4 * D.numCrossings := by
      simp [ws, length_partnerList, Nat.mul_comm]
    have hn : crossingsOf ws.length = D.numCrossings := by rw [hwlen, crossingsOf_mul_four]
    have hLD : partnerPlaces ws =
        (slots D.numCrossings).map fun x => (slotIndex (D.edge x) : ℕ) :=
      partnerPlaces_partnerList D
    obtain ⟨c₁, c₂, c₃⟩ := classCount_table D _ hLD
    simp only [isPlanarKnotCode, hk, hitems, hn, isPlanarKnotTable, isPairing, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not, c₁, c₂, c₃]
    refine ⟨by rw [hws, ← hw, UnorientedDiagram.code], ⟨?_, fun i hi => ?_⟩, hknot, hplane⟩
    · rw [hLD, List.length_map, length_slots, Nat.mul_comm]
    · obtain ⟨x, rfl⟩ : ∃ x, (slotIndex x : ℕ) = i :=
        ⟨slotIndex.symm (⟨i, by omega⟩ : Fin (D.numCrossings * 4)), by simp⟩
      simp only [hLD, getElem?_map_slots, Option.getD_some, D.edge_edge]
      refine ⟨by have := (slotIndex (D.edge x)).isLt; omega, trivial, fun e => ?_⟩
      exact D.edge_ne x (slotIndex.injective (Fin.ext e))

end spec

end Canon.Complexity
