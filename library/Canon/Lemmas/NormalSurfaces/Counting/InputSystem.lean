/-
The pairings and weights of a gluing with coordinates, computed on lists.
-/
import Canon.Lemmas.NormalSurface.Gluing.EdgeSearch
import Canon.Lemmas.NormalSurfaces.Counting.InputList
import Canon.Lemmas.NormalSurfaces.Decide.Decoder
import Canon.Lemmas.NormalSurfaces.OrbitCount.System

/-!
# The system of orbit counting, read from lists

The entries of the faces are padded to seven numbers each, a free face being recorded as glued to
itself by the identity and marked `0`, so that the readers for gluings of all faces apply.  From
this list and the list of the coordinates the pairings, the least edges and the Euler weights of
`OrbitCount` are computed by functions on numbers.

## Main results

* `NormalSurfaces.map_systemPairings`: the pairings of a gluing with coordinates, as tuples.
* `NormalSurfaces.map_blockWeights`: the jumps of the Euler weight, as differences.
-/

namespace NormalSurfaces

open NormalSurface OrbitCount Relation

/-- The seven numbers of the face with number `i`, from its entry `e`. -/
def padEntry (i : ℕ) (e : List ℕ) : List ℕ :=
  (List.range 7).map fun j =>
    if e.getD 0 0 = 0 then ([0, i / 4, i % 4, 0, 1, 2, 3] : List ℕ).getD j 0 else e.getD j 0

/-- The list with seven numbers for each face. -/
def paddedList (n : ℕ) (E : List (List ℕ)) : List ℕ :=
  n :: (List.range (4 * n)).flatMap fun i => padEntry i (E.getD i [])

/-- The first number of a block. -/
def startAt (xs : List ℕ) (t k : ℕ) : ℕ := (xs.take (10 * t + k)).sum

/-- The corner `b` is off the marked side of the type `k`, on numbers. -/
def offNat (k b : ℕ) : Bool :=
  !(k == b || (decide (4 ≤ k) && b == 0) || (decide (4 ≤ k) && decide (k < 7) && b == k - 3) ||
    (decide (7 ≤ k) && b == k - 6))

/-- A run of arcs: its first piece, its first arc, its size and whether it is reversed. -/
def runAt (xs : List ℕ) (t k b : ℕ) : ℕ × ℕ × ℕ × Bool :=
  (startAt xs t k, (if k = b then 0 else coordAt xs t b), coordAt xs t k,
    !(k == b) && decide (k < 7) && !(b == 0 || b == k - 3))

/-- The pairing of two runs as a tuple: the two intervals, their length, reversal and parity. -/
def pairTuple (r s : ℕ × ℕ × ℕ × Bool) (odd : Bool) : ℕ × ℕ × ℕ × Bool × Bool :=
  let lo := max r.2.1 s.2.1
  let hi := min (r.2.1 + r.2.2.1) (s.2.1 + s.2.2.1)
  (if r.2.2.2 then r.1 + (r.2.1 + r.2.2.1 - hi) else r.1 + (lo - r.2.1),
    if s.2.2.2 then s.1 + (s.2.1 + s.2.2.1 - hi) else s.1 + (lo - s.2.1),
    hi - lo, Bool.xor r.2.2.2 s.2.2.2, odd)

/-- Whether the gluing of the face `a` is an even permutation of the corners. -/
def evenAt (c : List ℕ) (t a : ℕ) : Bool :=
  !((decide (imageAt c t a 1 < imageAt c t a 0) ^^ decide (imageAt c t a 2 < imageAt c t a 0)) ^^
    (decide (imageAt c t a 3 < imageAt c t a 0) ^^ decide (imageAt c t a 2 < imageAt c t a 1)) ^^
    (decide (imageAt c t a 3 < imageAt c t a 1) ^^ decide (imageAt c t a 3 < imageAt c t a 2)))

/-- The pairings at one corner of a face, on numbers. -/
def cornerTuples (c xs : List ℕ) (t a b : ℕ) : List (ℕ × ℕ × ℕ × Bool × Bool) :=
  ((List.range 10).filter fun k => arcNat k a b == 1).flatMap fun k =>
    ((List.range 10).filter fun l =>
      arcNat l (partnerFaceAt c t a) (imageAt c t a b) == 1).map fun l =>
        pairTuple (runAt xs t k b) (runAt xs (partnerAt c t a) l (imageAt c t a b))
          ((evenAt c t a ^^ offNat k b) ^^ offNat l (imageAt c t a b))

/-- All pairings, on numbers. -/
def systemTuples (c xs : List ℕ) : List (ℕ × ℕ × ℕ × Bool × Bool) :=
  (List.range c.headI).flatMap fun t => (List.range 4).flatMap fun a =>
    if markAt c t a = 0 then [] else (List.range 4).flatMap fun b => cornerTuples c xs t a b

/-- The number `i` writes an edge from its smaller corner and no smaller number writes the same
edge. -/
def isLeastEdge (c : List ℕ) (i : ℕ) : Bool :=
  decide (i / 4 % 4 < i % 4) && allBelow i fun j =>
    !(decide (j / 4 % 4 < j % 4) &&
      (isSameClass c i j || isSameClass c i (pairCode (j / 16) (j % 4) (j / 4 % 4))))

/-- The positive part of the Euler weight of a type. -/
def weightPlus (c : List ℕ) (t k : ℕ) : ℕ :=
  1 + sumBelow 16 fun r =>
    if isLeastEdge c (16 * t + r) then
      arcNat k (thirdNat (r / 4) (r % 4)) (r / 4) + arcNat k (thirdNat (r / 4) (r % 4)) (r % 4)
    else 0

/-- The negative part of the Euler weight of a type. -/
def weightMinus (c : List ℕ) (t k : ℕ) : ℕ :=
  sumBelow 4 fun a =>
    if markAt c t a == 0 || decide (4 * t + a < 4 * partnerAt c t a + partnerFaceAt c t a) then
      sumBelow 4 fun b => arcNat k a b
    else 0

/-- The jumps of the Euler weight, each as a position and a difference of two numbers. -/
def weightTuples (c xs : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range c.headI).flatMap fun t => (List.range 10).flatMap fun k =>
    [(startAt xs t k, weightPlus c t k, weightMinus c t k),
      (startAt xs t k + coordAt xs t k, weightMinus c t k, weightPlus c t k)]

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ)

/-- The padded list of a gluing. -/
def gluingList : List ℕ := paddedList n ((faceList G).map PartialGluing.faceEntry)

/-- The fate of a face, a free face being glued to itself by the identity. -/
def fate (f : Fin n × Fin 4) : (Fin n × Fin 4) × Equiv.Perm (Fin 4) :=
  (G.pairing f).getD (f, 1)

/-- The number of tetrahedra of the padded list. -/
theorem headI_gluingList : (gluingList G).headI = n := rfl

/-- The length of the padded list. -/
theorem length_paddedList (n : ℕ) (E : List (List ℕ)) :
    (paddedList n E).length = 1 + 28 * n := by
  simp [paddedList, padEntry, List.length_flatMap]
  omega

/-- The padded list has at least `n` numbers. -/
theorem headI_le_length_paddedList (n : ℕ) (E : List (List ℕ)) :
    (paddedList n E).headI ≤ (paddedList n E).length := by
  rw [length_paddedList]
  change n ≤ _
  omega

/-- The numbers of one face in the padded list. -/
theorem getD_gluingList (t : Fin n) (a : Fin 4) {j : ℕ} (hj : j < 7) :
    (gluingList G).getD (1 + (7 * (4 * t.val + a.val) + j)) 0 =
      match G.pairing (t, a) with
      | none => ([0, t.val, a.val, 0, 1, 2, 3] : List ℕ).getD j 0
      | some e => (PartialGluing.faceEntry (some e)).getD j 0 := by
  rw [gluingList, paddedList, add_comm, List.getD_cons_succ,
    getD_flatMap_block _ 7 (fun i => by simp [padEntry]) _ _ (by simp; omega) j hj]
  simp only [List.getElem_range, padEntry]
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  have h := faceData_eq G t a
  simp only [faceData] at h
  simp only [h]
  rw [show (4 * t.val + a.val) / 4 = t.val by omega, show (4 * t.val + a.val) % 4 = a.val by omega]
  rcases G.pairing (t, a) with _ | ⟨g, σ⟩ <;> simp [PartialGluing.faceEntry]

/-- The mark of a face. -/
theorem markAt_gluingList (t : Fin n) (a : Fin 4) :
    markAt (gluingList G) t a = if (G.pairing (t, a)).isSome then 1 else 0 := by
  have h := getD_gluingList G t a (j := 0) (by norm_num)
  rw [markAt]
  refine h.trans ?_
  rcases G.pairing (t, a) with _ | e <;> simp [PartialGluing.faceEntry]

/-- The partner tetrahedron of a face. -/
theorem partnerAt_gluingList (t : Fin n) (a : Fin 4) :
    partnerAt (gluingList G) t a = (fate G (t, a)).1.1.val := by
  rw [partnerAt, getD_gluingList G t a (by norm_num), fate]
  rcases G.pairing (t, a) with _ | e <;> simp [PartialGluing.faceEntry]

/-- The partner face of a face. -/
theorem partnerFaceAt_gluingList (t : Fin n) (a : Fin 4) :
    partnerFaceAt (gluingList G) t a = (fate G (t, a)).1.2.val := by
  rw [partnerFaceAt, getD_gluingList G t a (by norm_num), fate]
  rcases G.pairing (t, a) with _ | e <;> simp [PartialGluing.faceEntry]

/-- The image of a corner. -/
theorem imageAt_gluingList (t : Fin n) (a b : Fin 4) :
    imageAt (gluingList G) t a b = ((fate G (t, a)).2 b).val := by
  rw [imageAt, getD_gluingList G t a (by omega), fate]
  rcases G.pairing (t, a) with _ | e <;> fin_cases b <;> simp [PartialGluing.faceEntry]

/-- The coordinates in the order of the blocks. -/
theorem coordinateList_eq_map_blocks : coordinateList x = (blocks n).map x := by
  rw [coordinateList, blocks, List.map_flatMap]
  refine List.flatMap_congr fun t _ => ?_
  rw [List.ofFn_eq_map, List.map_map]
  rfl

/-- The first number of a block, on numbers. -/
theorem startAt_coordinateList (t : Fin n) (k : Fin 10) :
    startAt (coordinateList x) t k = blockStart x (t, k) := by
  rw [coordinateList_eq_map_blocks, startAt, blockStart, blockIndex, List.map_take]

/-- The marked sides, on numbers. -/
theorem offNat_eq : ∀ (k : Fin 10) (b : Fin 4), offNat k b = offSide k b := by decide

/-- The sign of a permutation of the corners, from the order of the images. -/
theorem decide_sign_eq (σ : Equiv.Perm (Fin 4)) :
    (!((decide ((σ 1).val < (σ 0).val) ^^ decide ((σ 2).val < (σ 0).val)) ^^
      (decide ((σ 3).val < (σ 0).val) ^^ decide ((σ 2).val < (σ 1).val)) ^^
      (decide ((σ 3).val < (σ 1).val) ^^ decide ((σ 3).val < (σ 2).val)))) =
      decide (Equiv.Perm.sign σ = 1) := by
  revert σ
  decide

/-- A flat map over `finRange` on numbers. -/
theorem flatMap_finRange_eq {β : Type*} {m : ℕ} {f : Fin m → List β} {g : ℕ → List β}
    (h : ∀ i : Fin m, f i = g i) : (List.finRange m).flatMap f = (List.range m).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  exact List.flatMap_congr fun i _ => h i

/-- A filtered map over `finRange` on numbers. -/
theorem map_filter_finRange_eq {β : Type*} {m : ℕ} {p : Fin m → Bool} {q : ℕ → Bool}
    {f : Fin m → β} {g : ℕ → β} (hpq : ∀ i : Fin m, p i = q i) (h : ∀ i : Fin m, f i = g i) :
    ((List.finRange m).filter p).map f = ((List.range m).filter q).map g := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.map_map,
    List.filter_congr (q := q ∘ Fin.val) fun i _ => hpq i]
  exact List.map_congr_left fun i _ => h i

/-- **The pairings of a gluing with coordinates, as tuples.** -/
theorem map_systemPairings :
    (systemPairings G x).map (fun p : Pairing => (p.low, p.high, p.width, p.rev, p.odd)) =
      systemTuples (gluingList G) (coordinateList x) := by
  rw [systemPairings, systemTuples, headI_gluingList, List.map_flatMap]
  refine flatMap_finRange_eq fun t => ?_
  rw [List.map_flatMap]
  refine flatMap_finRange_eq fun a => ?_
  rw [facePairings, markAt_gluingList]
  rcases hf : G.pairing (t, a) with _ | ⟨f, σ⟩
  · simp
  simp only [Option.isSome_some, if_true, one_ne_zero, if_false, List.map_flatMap]
  refine flatMap_finRange_eq fun b => ?_
  have hfate : fate G (t, a) = (f, σ) := by simp [fate, hf]
  simp only [cornerTuples, cornerPairings, partnerAt_gluingList, partnerFaceAt_gluingList,
    imageAt_gluingList, hfate, List.map_flatMap]
  have houter : ∀ (p : Fin 10 → Bool) (q : ℕ → Bool)
      (F : Fin 10 → List (ℕ × ℕ × ℕ × Bool × Bool)) (H : ℕ → List (ℕ × ℕ × ℕ × Bool × Bool)),
      (∀ i, p i = q i.val) → (∀ i, F i = H i.val) →
        ((List.finRange 10).filter p).flatMap F = ((List.range 10).filter q).flatMap H := by
    intro p q F H hpq h
    rw [List.flatMap_def, List.flatMap_def, map_filter_finRange_eq hpq h]
  refine houter _ _ _ _ (fun k => by rw [arcNat_eq]; rfl) fun k => ?_
  rw [List.map_map]
  refine map_filter_finRange_eq (fun l => by rw [arcNat_eq]; rfl) fun l => ?_
  have hrun : ∀ (u : Fin n) (k : Fin 10) (b : Fin 4), runAt (coordinateList x) u k b =
      ((arcRun x u k b).start, (arcRun x u k b).base, (arcRun x u k b).size,
        (arcRun x u k b).rev) := by
    intro u k b
    have hb := coordAt_coordinateList x u (b.castLE (by norm_num))
    simp only [Fin.val_castLE] at hb
    simp only [runAt, arcRun, startAt_coordinateList, coordAt_coordinateList, hb, Prod.mk.injEq,
      true_and]
    simp [Bool.beq_eq_decide_eq]
  have heven : evenAt (gluingList G) t a = decide (Equiv.Perm.sign σ = 1) := by
    have h := fun b : Fin 4 => imageAt_gluingList G t a b
    simp only [hfate] at h
    rw [evenAt, show imageAt (gluingList G) t a 0 = _ from h 0,
      show imageAt (gluingList G) t a 1 = _ from h 1,
      show imageAt (gluingList G) t a 2 = _ from h 2,
      show imageAt (gluingList G) t a 3 = _ from h 3]
    exact decide_sign_eq σ
  simp only [Function.comp_apply, pairTuple, pairRuns, hrun, ArcRun.meetLow, ArcRun.meetHigh,
    heven, offNat_eq, flips]

/-- The rounds of the search find the classes of the numbers of end pairs. -/
theorem isSameClass_iff_eqvGen (c : List ℕ) {e j : ℕ} (he : e < 16 * c.headI)
    (hj : j < 16 * c.headI) :
    isSameClass c e j = true ↔ EqvGen (fun a b => a < 16 * c.headI ∧ b < 16 * c.headI ∧
      isGluedCode c a b = true) e j := by
  classical
  rw [isSameClass]
  generalize hm : 16 * c.headI = m at he hj
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Finset ℕ, ∀ k i, i ∈ R k ↔ i < m ∧
      ((classStep c)^[k] ((List.range m).map fun i => i == e)).getD i false = true :=
    ⟨fun k => (Finset.range m).filter fun i =>
      ((classStep c)^[k] ((List.range m).map fun i => i == e)).getD i false = true,
      fun k i => by simp⟩
  have hsucc : ∀ k i, i ∈ R (k + 1) ↔ i < m ∧ (i ∈ R k ∨ ∃ u ∈ R k,
      isGluedCode c u i = true ∨ isGluedCode c i u = true) := by
    intro k i
    rw [hR, Function.iterate_succ_apply', classStep, hm]
    constructor
    · rintro ⟨hi, h⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
        Bool.or_eq_true, anyBelow_iff] at h
      rcases h with h | ⟨u, hu, h⟩
      · exact ⟨hi, .inl ((hR k i).2 ⟨hi, h⟩)⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        exact ⟨hi, .inr ⟨u, (hR k u).2 ⟨hu, h.1⟩, h.2⟩⟩
    · rintro ⟨hi, h⟩
      refine ⟨hi, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
        Bool.or_eq_true, anyBelow_iff]
      rcases h with h | ⟨u, hu, h⟩
      · exact .inl ((hR k i).1 h).2
      · exact .inr ⟨u, ((hR k u).1 hu).1,
          Bool.and_eq_true_iff.2 ⟨((hR k u).1 hu).2, Bool.or_eq_true_iff.2 h⟩⟩
  have hzero : ∀ i, i ∈ R 0 ↔ i = e := by
    intro i
    rw [hR, Function.iterate_zero_apply]
    constructor
    · rintro ⟨hi, h⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hi)] at h
      simpa using h
    · rintro rfl
      exact ⟨he, by rw [List.getD_eq_getElem _ _ (by simpa using he)]; simp⟩
  have hmono : ∀ k, R k ⊆ R (k + 1) := fun k i hi =>
    (hsucc k i).2 ⟨((hR k i).1 hi).1, .inl hi⟩
  have hsub : ∀ k, R k ⊆ Finset.range m := fun k i hi => Finset.mem_range.2 ((hR k i).1 hi).1
  obtain ⟨k, hk, hstop⟩ : ∃ k ≤ m, R (k + 1) = R k := by
    by_contra! hne
    have hgrow : ∀ k ≤ m + 1, k ≤ (R k).card := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        exact (Nat.succ_le_succ (ih (by omega))).trans (Finset.card_lt_card
          ((hmono k).ssubset_of_ne (hne k (by omega)).symm))
    have h := (hgrow _ le_rfl).trans (Finset.card_le_card (hsub _))
    rw [Finset.card_range] at h
    omega
  have hlast : R m = R k := by
    suffices ∀ d, R (k + d) = R k by simpa [Nat.add_sub_cancel' hk] using this (m - k)
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      ext i
      rw [← add_assoc, hsucc, ih, ← hsucc, hstop]
  have hiff : ((classStep c)^[m] ((List.range m).map fun i => i == e)).getD j false = true ↔
      j ∈ R k := by
    rw [← hlast, hR]
    exact ⟨fun h => ⟨hj, h⟩, And.right⟩
  rw [hiff]
  constructor
  · have hsound : ∀ k i, i ∈ R k →
        EqvGen (fun a b => a < m ∧ b < m ∧ isGluedCode c a b = true) e i := by
      intro k
      induction k with
      | zero => intro i hi; rw [(hzero i).1 hi]; exact .refl _
      | succ k ih =>
        intro i hi
        rcases (hsucc k i).1 hi with ⟨-, h | ⟨u, hu, h | h⟩⟩
        · exact ih i h
        · exact .trans _ _ _ (ih u hu)
            (.rel _ _ ⟨((hR k u).1 hu).1, ((hR _ i).1 hi).1, h⟩)
        · exact .trans _ _ _ (ih u hu)
            (.symm _ _ (.rel _ _ ⟨((hR _ i).1 hi).1, ((hR k u).1 hu).1, h⟩))
    exact hsound k j
  · have key : ∀ u v, EqvGen (fun a b => a < m ∧ b < m ∧ isGluedCode c a b = true) u v →
        (u ∈ R k ↔ v ∈ R k) := by
      intro u v h
      induction h with
      | rel u v h =>
        constructor <;> intro hu <;> rw [← hstop]
        · exact (hsucc k v).2 ⟨h.2.1, .inr ⟨u, hu, .inl h.2.2⟩⟩
        · exact (hsucc k u).2 ⟨h.1, .inr ⟨v, hu, .inr h.2.2⟩⟩
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    intro h
    have he' : ∀ k, e ∈ R k := fun k => by
      induction k with
      | zero => exact (hzero e).2 rfl
      | succ k ih => exact hmono k ih
    exact (key e j h).1 (he' k)

/-- The numbers of edges are below `16 n`. -/
theorem edgeCode_lt (e : OrbitCount.Edge n) : edgeCode e < 16 * n := by
  simp only [edgeCode]
  omega

/-- Every number below `16 n` writes an edge. -/
theorem exists_edgeCode_eq {i : ℕ} (hi : i < 16 * n) :
    ∃ e : OrbitCount.Edge n, edgeCode e = i :=
  ⟨(⟨i / 16, by omega⟩, ⟨i / 4 % 4, by omega⟩, ⟨i % 4, by omega⟩), by simp [edgeCode]; omega⟩

/-- One step between numbers of edges is one gluing or no change. -/
theorem isGluedCode_gluingList {e e' : OrbitCount.Edge n} :
    isGluedCode (gluingList G) (edgeCode e) (edgeCode e') = true ↔
      EdgeGlued G e e' ∨ e = e' ∧ ∃ a, G.pairing (e.1, a) = none ∧ a ≠ e.2.1 ∧ a ≠ e.2.2 := by
  obtain ⟨t, b, c⟩ := e
  have h₁ : edgeCode (t, b, c) / 16 = t.val := by simp [edgeCode]; omega
  have h₂ : edgeCode (t, b, c) / 4 % 4 = b.val := by simp [edgeCode]; omega
  have h₃ : edgeCode (t, b, c) % 4 = c.val := by simp [edgeCode]; omega
  simp only [isGluedCode, anyBelow_iff, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq, h₁, h₂, h₃, EdgeGlued]
  have hcode : ∀ a : Fin 4, edgeCode e' = pairCode (partnerAt (gluingList G) t a)
      (imageAt (gluingList G) t a b) (imageAt (gluingList G) t a c) ↔
      e' = ((fate G (t, a)).1.1, (fate G (t, a)).2 b, (fate G (t, a)).2 c) := by
    intro a
    obtain ⟨t', b', c'⟩ := e'
    rw [partnerAt_gluingList, imageAt_gluingList, imageAt_gluingList]
    simp only [edgeCode, pairCode, Prod.mk.injEq, Fin.ext_iff]
    omega
  constructor
  · rintro ⟨d, hd, hb, hc, h⟩
    obtain ⟨a, rfl⟩ : ∃ a : Fin 4, a.val = d := ⟨⟨d, hd⟩, rfl⟩
    have hab : a ≠ b := fun h' => hb (congrArg Fin.val h')
    have hac : a ≠ c := fun h' => hc (congrArg Fin.val h')
    have h' := (hcode a).1 h
    rcases hf : G.pairing (t, a) with _ | ⟨f, σ⟩
    · exact .inr ⟨by simpa [fate, hf] using h'.symm, a, hf, hab, hac⟩
    · exact .inl ⟨a, f, σ, hf, hab, hac, by simpa [fate, hf] using h'⟩
  · rintro (⟨a, f, σ, hf, hab, hac, h⟩ | ⟨rfl, a, hf, hab, hac⟩) <;>
      exact ⟨a, a.isLt, fun h' => hab (Fin.ext h'), fun h' => hac (Fin.ext h'),
        (hcode a).2 (by simp [fate, *])⟩

/-- The classes of edge numbers are those of the edges. -/
theorem isSameClass_gluingList {e e' : OrbitCount.Edge n} :
    isSameClass (gluingList G) (edgeCode e) (edgeCode e') = true ↔
      EqvGen (EdgeGlued G) e e' := by
  rw [isSameClass_iff_eqvGen _ (by rw [headI_gluingList]; exact edgeCode_lt e)
    (by rw [headI_gluingList]; exact edgeCode_lt e'), headI_gluingList]
  constructor
  · intro h
    have key : ∀ i j, EqvGen (fun a b => a < 16 * n ∧ b < 16 * n ∧
        isGluedCode (gluingList G) a b = true) i j → i = j ∨
          ∃ e e' : OrbitCount.Edge n, edgeCode e = i ∧ edgeCode e' = j ∧
            EqvGen (EdgeGlued G) e e' := by
      intro i j hij
      induction hij with
      | rel i j hij =>
        obtain ⟨e, rfl⟩ := exists_edgeCode_eq hij.1
        obtain ⟨e', rfl⟩ := exists_edgeCode_eq hij.2.1
        rcases (isGluedCode_gluingList G).1 hij.2.2 with h | ⟨rfl, -⟩
        · exact .inr ⟨e, e', rfl, rfl, .rel _ _ h⟩
        · exact .inl rfl
      | refl i => exact .inl rfl
      | symm i j _ ih =>
        rcases ih with h | ⟨e, e', he, he', h⟩
        · exact .inl h.symm
        · exact .inr ⟨e', e, he', he, .symm _ _ h⟩
      | trans i j k _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨e, e', he, he', h⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨d, d', hd, hd', h'⟩
          · exact .inr ⟨e, e', he, he', h⟩
          · obtain rfl := edgeCode_injective (hd.trans he'.symm)
            exact .inr ⟨e, d', he, hd', .trans _ _ _ h h'⟩
    rcases key _ _ h with h | ⟨d, d', hd, hd', h⟩
    · rw [edgeCode_injective h]; exact .refl _
    · rwa [← edgeCode_injective hd, ← edgeCode_injective hd']
  · intro h
    induction h with
    | rel e e' h =>
      exact .rel _ _ ⟨edgeCode_lt e, edgeCode_lt e', (isGluedCode_gluingList G).2 (.inl h)⟩
    | refl e => exact .refl _
    | symm e e' _ ih => exact .symm _ _ ih
    | trans e e' e'' _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The least edges, on numbers. -/
theorem isLeastEdge_iff (e : OrbitCount.Edge n) :
    isLeastEdge (gluingList G) (edgeCode e) = true ↔ e ∈ leastEdges G := by
  have hflip : ∀ e : OrbitCount.Edge n,
      pairCode (edgeCode e / 16) (edgeCode e % 4) (edgeCode e / 4 % 4) = edgeCode e.flip := by
    intro e
    simp only [edgeCode, pairCode, OrbitCount.Edge.flip]
    omega
  have hlt : ∀ e : OrbitCount.Edge n, (edgeCode e / 4 % 4 < edgeCode e % 4) ↔ e.2.1 < e.2.2 := by
    intro e
    simp only [edgeCode, Fin.lt_def]
    omega
  simp only [isLeastEdge, leastEdges, Bool.and_eq_true, decide_eq_true_eq, allBelow_iff,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, hlt]
  refine and_congr_right fun _ => ⟨fun h e' he' hs => ?_, fun h j hj => ?_⟩
  · by_contra hlt'
    rw [not_le] at hlt'
    rcases h _ hlt' with h | ⟨h₁, h₂⟩
    · exact h ((hlt e').2 he')
    · rw [hflip, ← Bool.not_eq_true, isSameClass_gluingList] at h₂
      rw [← Bool.not_eq_true, isSameClass_gluingList] at h₁
      exact hs.elim h₁ h₂
  · have hjn : j < 16 * n := hj.trans (edgeCode_lt e)
    obtain ⟨e', rfl⟩ := exists_edgeCode_eq hjn
    rw [or_iff_not_imp_left, not_not, hlt, hflip, ← Bool.not_eq_true, ← Bool.not_eq_true,
      isSameClass_gluingList, isSameClass_gluingList, ← not_or]
    exact fun he' hs => absurd (h e' he' hs) (not_le.2 hj)

/-- The Euler weight, on numbers. -/
theorem eulerWeight_eq_sub (t : Fin n) (k : Fin 10) :
    eulerWeight G (leastEdges G) t k =
      (weightPlus (gluingList G) t k : ℤ) - weightMinus (gluingList G) t k := by
  classical
  have hcross : ∀ b c : Fin 4,
      crossings k b c = arcNat k (thirdNat b c) b + arcNat k (thirdNat b c) c := by
    intro b c
    have hfind : ∀ b c : Fin 4, ((List.finRange 4).find? fun a => decide (a ≠ b ∧ a ≠ c)) =
        some ⟨thirdNat b c % 4, Nat.mod_lt _ (by norm_num)⟩ ∧ thirdNat b c < 4 := by decide
    obtain ⟨h₁, h₂⟩ := hfind b c
    rw [crossings, h₁]
    simp only [← arcNat_eq, Nat.mod_eq_of_lt h₂]
  have hsum : (∑ e ∈ (leastEdges G).filter fun e => e.1 = t, crossings k e.2.1 e.2.2) =
      sumBelow 16 fun r => if isLeastEdge (gluingList G) (16 * t.val + r) then
        arcNat k (thirdNat (r / 4) (r % 4)) (r / 4) + arcNat k (thirdNat (r / 4) (r % 4)) (r % 4)
      else 0 := by
    rw [sumBelow_eq_univ, ← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun e _ => (⟨4 * e.2.1.val + e.2.2.val, by omega⟩ : Fin 16))
      (fun r _ => (t, (⟨r.val / 4, by omega⟩ : Fin 4), (⟨r.val % 4, by omega⟩ : Fin 4)))
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨he', rfl⟩ := Finset.mem_filter.1 he
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← (isLeastEdge_iff G e)] at he'
      simpa [edgeCode, Nat.add_assoc] using he'
    · intro r hr
      refine Finset.mem_filter.2 ⟨(isLeastEdge_iff G _).1 ?_, rfl⟩
      have h := (Finset.mem_filter.1 hr).2
      simp only [edgeCode]
      rwa [show 16 * t.val + 4 * (r.val / 4) + r.val % 4 = 16 * t.val + r.val by omega]
    · intro e he
      obtain ⟨-, rfl⟩ := Finset.mem_filter.1 he
      obtain ⟨t, b, c⟩ := e
      simp only [Prod.mk.injEq, Fin.ext_iff, true_and]
      omega
    · intro r _
      apply Fin.ext
      simp only
      omega
    · intro e _
      rw [hcross]
      simp only
      rw [show (4 * e.2.1.val + e.2.2.val) / 4 = e.2.1.val by omega,
        show (4 * e.2.1.val + e.2.2.val) % 4 = e.2.2.val by omega]
  have hminus : (∑ a : Fin 4, if ownsFace G t a then ∑ b : Fin 4, arcNumber k a b else 0) =
      weightMinus (gluingList G) t k := by
    rw [weightMinus, sumBelow_eq_univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sumBelow_eq_univ, markAt_gluingList, partnerAt_gluingList, partnerFaceAt_gluingList]
    simp only [arcNat_eq, ownsFace, fate]
    rcases Option.eq_none_or_eq_some (G.pairing (t, a)) with hf | ⟨e, hf⟩ <;> simp [hf]
  rw [eulerWeight, weightPlus, ← hsum, ← hminus]
  push_cast
  rfl

/-- **The jumps of the Euler weight, as differences.** -/
theorem map_blockWeights :
    blockWeights x (fun q => eulerWeight G (leastEdges G) q.1 q.2) =
      (weightTuples (gluingList G) (coordinateList x)).map
        fun e => (e.1, (e.2.1 : ℤ) - e.2.2) := by
  rw [blockWeights, blocks, List.flatMap_assoc, weightTuples, headI_gluingList, List.map_flatMap]
  refine flatMap_finRange_eq fun t => ?_
  rw [List.flatMap_map, List.map_flatMap]
  refine flatMap_finRange_eq fun k => ?_
  simp only [List.map_cons, List.map_nil, startAt_coordinateList, coordAt_coordinateList,
    eulerWeight_eq_sub, neg_sub]

end NormalSurfaces
