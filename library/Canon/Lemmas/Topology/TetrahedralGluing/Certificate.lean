/-
Checked sequences of moves between patches given by tables.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MoveEquivalence
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Certificates of equivalence of patches

A patch on numbered tetrahedra and ports is written as a table with one number for each face and
each port, which records the face or port paired with it and the bijection of the labels.  A
certificate lists, for each step of a sequence of moves, the two patches of the move in normal form
and the isomorphisms joining consecutive steps; it is checked by evaluation.
-/

open Equiv

namespace TetrahedralGluing.Patch

/-- The permutation with a given number from `0` to `23`, by three transpositions. -/
def decodePerm (c : ℕ) : Perm (Fin 4) :=
  swap 0 (Fin.ofNat 4 (c / 6)) * swap 1 (Fin.ofNat 4 (1 + c % 6 / 2)) *
    swap 2 (Fin.ofNat 4 (2 + c % 2))

/-- The number of a face or port in a table. -/
def tableIndex {n b : ℕ} : Fin n × Fin 4 ⊕ Fin b → ℕ
  | .inl f => 4 * f.1 + f.2
  | .inr p => 4 * n + p

/-- The face or port with a given number; numbers out of range give `x`. -/
def tableFace {n b : ℕ} (x : Fin n × Fin 4 ⊕ Fin b) (i : ℕ) : Fin n × Fin 4 ⊕ Fin b :=
  if h : i < 4 * n then .inl (⟨i / 4, by omega⟩, ⟨i % 4, by omega⟩)
  else if h' : i - 4 * n < b then .inr ⟨i - 4 * n, h'⟩ else x

/-- The face or port that a table pairs with `x`. -/
def tablePartner {n b : ℕ} (T : List ℕ) (x : Fin n × Fin 4 ⊕ Fin b) : Fin n × Fin 4 ⊕ Fin b :=
  tableFace x (T.getD (tableIndex x) 0 / 24)

/-- The bijection of labels that a table gives at `x`. -/
def tableMap {n b : ℕ} (T : List ℕ) (x : Fin n × Fin 4 ⊕ Fin b) : Perm (Fin 4) :=
  decodePerm (T.getD (tableIndex x) 0 % 24)

/-- The table defines a patch. -/
def IsTable (n b : ℕ) (T : List ℕ) : Prop :=
  (∀ x : Fin n × Fin 4 ⊕ Fin b, tablePartner T (tablePartner T x) = x ∧ tablePartner T x ≠ x ∧
    tableMap T x (portLabel x) = portLabel (tablePartner T x) ∧
    ∀ c, tableMap T (tablePartner T x) (tableMap T x c) = c) ∧
  ∀ p : Fin b, (tablePartner (n := n) T (.inr p)).isLeft = true

instance (n b : ℕ) (T : List ℕ) : Decidable (IsTable n b T) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The patch given by a table. -/
def ofTable (n b : ℕ) (T : List ℕ) (h : IsTable n b T) : Patch (Fin n) (Fin b) where
  partner := tablePartner T
  map := tableMap T
  partner_partner x := (h.1 x).1
  partner_ne x := (h.1 x).2.1
  map_self x := (h.1 x).2.2.1
  map_partner x := eq_inv_of_mul_eq_one_left (Equiv.ext fun c => (h.1 x).2.2.2 c)
  isLeft_port := h.2

variable {α α' : Type} {B : Type}

/-- The patch carried along a bijection of the tetrahedra. -/
def reindex (P : Patch α B) (e : α ≃ α') : Patch α' B where
  partner x := (P.partner (x.map (fun f => (e.symm f.1, f.2)) id)).map (fun f => (e f.1, f.2)) id
  map x := P.map (x.map (fun f => (e.symm f.1, f.2)) id)
  partner_partner x := by
    have key : ∀ y : α × Fin 4 ⊕ B,
        (y.map (fun f => (e f.1, f.2)) id).map (fun f => (e.symm f.1, f.2)) id = y := by
      rintro (g | q) <;> simp
    rw [key, P.partner_partner]
    rcases x with f | p <;> simp
  partner_ne x hx := by
    apply P.partner_ne (x.map (fun f => (e.symm f.1, f.2)) id)
    conv_rhs => rw [← hx]
    rcases P.partner _ with g | q <;> simp
  map_self x := by
    have h := P.map_self (x.map (fun f => (e.symm f.1, f.2)) id)
    generalize P.partner (x.map (fun f => (e.symm f.1, f.2)) id) = y at h ⊢
    rcases x with f | p <;> rcases y with g | q <;> simpa [portLabel] using h
  map_partner x := by
    rw [← P.map_partner]
    rcases P.partner _ with g | q <;> simp
  isLeft_port p := by simpa using P.isLeft_port p

/-- Carrying a patch along a bijection gives an isomorphic patch. -/
theorem isIso_reindex (P : Patch α B) (e : α ≃ α') : P.IsIso (P.reindex e) := by
  refine ⟨e, fun _ => 1, fun f => ?_⟩
  rcases h : P.partner (.inl f) with g | q <;> simp [reindex, h]

/-- The image of a face or port under a numbering and relabelling of the tetrahedra. -/
def mapFace {n m b : ℕ} (e : Fin n → Fin m) (π : Fin n → Perm (Fin 4)) :
    Fin n × Fin 4 ⊕ Fin b → (Fin m × Fin 4 ⊕ Fin b) × Perm (Fin 4)
  | .inl f => (.inl (e f.1, π f.1 f.2), π f.1)
  | .inr p => (.inr p, 1)

/-- The tetrahedron that an isomorphism code gives. -/
def codeTetra {m : ℕ} (h : 0 < m) (I : List ℕ) (t : ℕ) : Fin m :=
  ⟨I.getD t 0 / 24 % m, Nat.mod_lt _ h⟩

/-- The list `I` codes an isomorphism between the patches of two tables. -/
def IsIsoCode (b : ℕ) (n : ℕ) (T : List ℕ) (m : ℕ) (U : List ℕ) (I : List ℕ) : Prop :=
  ∃ h : 0 < m, n = m ∧
    (∀ s t : Fin n, codeTetra h I s = codeTetra h I t → s = t) ∧
    ∀ f : Fin n × Fin 4,
      let e : Fin n → Fin m := fun t => codeTetra h I t
      let π : Fin n → Perm (Fin 4) := fun t => decodePerm (I.getD t 0 % 24)
      tablePartner U (mapFace (b := b) e π (.inl f)).1 =
          (mapFace e π (tablePartner T (.inl f))).1 ∧
        ∀ c, tableMap U (mapFace (b := b) e π (.inl f)).1 (π f.1 c) =
          (mapFace e π (tablePartner (b := b) T (.inl f))).2 (tableMap (b := b) T (.inl f) c)

/-- A coded isomorphism is an isomorphism of patches. -/
theorem IsIsoCode.isIso {b n m : ℕ} {T U I : List ℕ} (h : IsIsoCode b n T m U I)
    (hT : IsTable n b T) (hU : IsTable m b U) : (ofTable n b T hT).IsIso (ofTable m b U hU) := by
  obtain ⟨hm, rfl, hinj, hf⟩ := h
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj),
    fun t => decodePerm (I.getD t 0 % 24), fun f => ?_⟩
  obtain ⟨h1, h2⟩ := hf f
  have key : ∀ x : Fin n × Fin 4 ⊕ Fin b,
      Sum.elim
          (fun f => (Sum.inl (codeTetra hm I f.1, decodePerm (I.getD f.1 0 % 24) f.2),
            decodePerm (I.getD f.1 0 % 24)))
          (fun p => (Sum.inr p, 1)) x =
        mapFace (fun t => codeTetra hm I t) (fun t => decodePerm (I.getD t 0 % 24)) x := by
    rintro (g | q) <;> rfl
  refine ⟨?_, ?_⟩
  · exact h1.trans (congrArg Prod.fst (key _)).symm
  · refine eq_mul_inv_iff_mul_eq.2 (Equiv.ext fun c => ?_)
    exact (h2 c).trans (congrArg (fun z : _ × Perm (Fin 4) => z.2 _) (key _)).symm

/-- The sharing of faces and the pairing around a 2–3 move, read on tables. -/
def IsMoveTable (b g : ℕ) (T U : List ℕ) : Prop :=
  let P : Fin (g + 2) × Fin 4 ⊕ Fin b → Fin (g + 2) × Fin 4 ⊕ Fin b := tablePartner T
  let e2 : Fin g ⊕ Fin 2 → Fin (g + 2) := finSumFinEquiv
  let e3 : Fin g ⊕ Fin 3 → Fin (g + 3) := finSumFinEquiv
  let mv : Fin (g + 2) × Fin 4 ⊕ Fin b → (Fin (g + 3) × Fin 4 ⊕ Fin b) × Perm (Fin 4) := fun x =>
    match x with
    | .inl f => (.inl (e3 (move23Face (finSumFinEquiv.symm f.1, f.2)).1.1,
        (move23Face (finSumFinEquiv.symm f.1, f.2)).1.2),
        (move23Face (finSumFinEquiv.symm f.1, f.2)).2)
    | .inr p => (.inr p, 1)
  P (.inl (e2 (.inr 0), 3)) = .inl (e2 (.inr 1), 3) ∧
    (∀ c, tableMap (b := b) T (.inl (e2 (.inr 0), 3)) c = c) ∧
    (∀ k l : Fin 3, k ≠ l →
      tablePartner (b := b) U (.inl (e3 (.inr k), l.castSucc)) =
          .inl (e3 (.inr l), k.castSucc) ∧
        ∀ c, tableMap (b := b) U (.inl (e3 (.inr k), l.castSucc)) c =
          swap k.castSucc l.castSucc c) ∧
    ∀ f : (Fin g ⊕ Fin 2) × Fin 4, (f.1.isRight → f.2 ≠ 3) →
      tablePartner U (mv (.inl (e2 f.1, f.2))).1 = (mv (P (.inl (e2 f.1, f.2)))).1 ∧
        ∀ c, tableMap U (mv (.inl (e2 f.1, f.2))).1 ((mv (.inl (e2 f.1, f.2))).2 c) =
          (mv (P (.inl (e2 f.1, f.2)))).2 (tableMap (b := b) T (.inl (e2 f.1, f.2)) c)

/-- A move of tables is a 2–3 move of patches. -/
theorem IsMoveTable.isTwoThreeMove {b g : ℕ} {T U : List ℕ} (h : IsMoveTable b g T U)
    (hT : IsTable (g + 2) b T) (hU : IsTable (g + 3) b U) :
    (ofTable (g + 2) b T hT).IsTwoThreeMove (ofTable (g + 3) b U hU) := by
  obtain ⟨h03, h03m, hkl, hout⟩ := h
  refine ⟨Fin g, (ofTable _ b T hT).reindex finSumFinEquiv.symm,
    (ofTable _ b U hU).reindex finSumFinEquiv.symm, ⟨?_, ?_, fun k l hne => ?_, fun f hf => ?_⟩,
    isIso_reindex _ _, isIso_reindex _ _⟩
  · simp only [reindex, Sum.map_inl, Equiv.symm_symm]
    show Sum.map _ id (tablePartner T _) = _
    rw [h03]
    simp
  · exact Equiv.ext h03m
  · obtain ⟨k1, k2⟩ := hkl k l hne
    refine ⟨?_, Equiv.ext k2⟩
    simp only [reindex, Sum.map_inl, Equiv.symm_symm]
    show Sum.map _ id (tablePartner U _) = _
    rw [k1]
    simp
  · obtain ⟨k1, k2⟩ := hout f hf
    simp only [Equiv.symm_apply_apply] at k1 k2
    constructor
    · simp only [reindex, moveFace, Sum.map_inl, Equiv.symm_symm]
      show Sum.map _ id (tablePartner U _) = _
      rw [k1]
      rcases hp : tablePartner (b := b) T (.inl (finSumFinEquiv f.1, f.2)) with p | p
      · simp [ofTable, hp]
      · simp [ofTable, hp]
    · simp only [reindex, moveFace, Sum.map_inl, Equiv.symm_symm]
      refine eq_mul_inv_iff_mul_eq.2 (Equiv.ext fun c => (k2 c).trans ?_)
      rcases hp : tablePartner (b := b) T (.inl (finSumFinEquiv f.1, f.2)) with p | p
      · simp [ofTable, hp]
      · simp [ofTable, hp]

/-! ### Checking on numbers -/

/-- The value of the permutation with number `c` at the label `x`, on numbers: the digit `4 c + x`
of one number in base `4`. -/
def permValue (c x : ℕ) : ℕ :=
  3613939929339245366627519869891651798563861642879539131620 / 4 ^ (4 * c + x) % 4

/-- The digits are the values of `decodePerm`. -/
theorem decodePerm_val (c : ℕ) (x : Fin 4) :
    (decodePerm (c % 24) x : ℕ) = permValue (c % 24) x :=
  (by decide +kernel : ∀ (c : Fin 24) (x : Fin 4), (decodePerm c x : ℕ) = permValue c x)
    ⟨c % 24, Nat.mod_lt _ (by norm_num)⟩ x

/-- The label of the face or port with a given number. -/
def labelValue (n i : ℕ) : ℕ := if i < 4 * n then i % 4 else 3

theorem labelValue_tableIndex {n b : ℕ} (x : Fin n × Fin 4 ⊕ Fin b) :
    labelValue n (tableIndex x) = (portLabel x : ℕ) := by
  rcases x with ⟨t, a⟩ | p
  · show labelValue n (4 * t + a) = a
    rw [labelValue, if_pos (show 4 * (t : ℕ) + a < 4 * n by omega)]
    omega
  · show labelValue n (4 * n + p) = 3
    rw [labelValue, if_neg (show ¬4 * n + (p : ℕ) < 4 * n by omega)]

theorem tableIndex_lt {n b : ℕ} (x : Fin n × Fin 4 ⊕ Fin b) : tableIndex x < 4 * n + b := by
  rcases x with ⟨t, a⟩ | p <;> simp only [tableIndex] <;> omega

theorem tableFace_tableIndex {n b : ℕ} (y x : Fin n × Fin 4 ⊕ Fin b) :
    tableFace y (tableIndex x) = x := by
  rcases x with ⟨t, a⟩ | p
  · show tableFace y (4 * t + a) = .inl (t, a)
    rw [tableFace, dif_pos (show 4 * (t : ℕ) + a < 4 * n by omega)]
    simp [Fin.ext_iff]
    omega
  · show tableFace y (4 * n + p) = .inr p
    rw [tableFace, dif_neg (show ¬4 * n + (p : ℕ) < 4 * n by omega),
      dif_pos (show 4 * n + (p : ℕ) - 4 * n < b by omega)]
    simp

theorem tableIndex_tableFace {n b i : ℕ} (y : Fin n × Fin 4 ⊕ Fin b) (h : i < 4 * n + b) :
    tableIndex (tableFace y i) = i := by
  unfold tableFace
  split_ifs <;> simp only [tableIndex] <;> omega

theorem tableIndex_tablePartner {n b : ℕ} {T : List ℕ} {x : Fin n × Fin 4 ⊕ Fin b}
    (h : T.getD (tableIndex x) 0 / 24 < 4 * n + b) :
    tableIndex (tablePartner T x) = T.getD (tableIndex x) 0 / 24 :=
  tableIndex_tableFace x h

/-- The table defines a patch, checked on numbers. -/
def checkTable (n b : ℕ) (T : List ℕ) : Bool :=
  (List.range (4 * n + b)).all fun i =>
    let v := T.getD i 0
    let j := v / 24
    let w := T.getD j 0
    decide (j < 4 * n + b) && (j != i) && (w / 24 == i) &&
      (permValue (v % 24) (labelValue n i) == labelValue n j) &&
      ((List.range 4).all fun c => permValue (w % 24) (permValue (v % 24) c) == c) &&
      (decide (i < 4 * n) || decide (j < 4 * n))

theorem isTable_of_checkTable {n b : ℕ} {T : List ℕ} (h : checkTable n b T = true) :
    IsTable n b T := by
  simp only [checkTable, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
  refine ⟨fun x => ?_, fun p => ?_⟩
  · obtain ⟨⟨⟨⟨⟨hj, hne⟩, hback⟩, hlab⟩, hinv⟩, -⟩ := h (tableIndex x) (tableIndex_lt x)
    have hidx := tableIndex_tablePartner hj
    refine ⟨?_, fun e => hne (by rw [← hidx, e]), Fin.ext ?_, fun c => Fin.ext ?_⟩
    · show tableFace _ (T.getD (tableIndex (tablePartner T x)) 0 / 24) = x
      rw [hidx, hback, tableFace_tableIndex]
    · rw [tableMap, decodePerm_val, ← labelValue_tableIndex, hlab, ← hidx, labelValue_tableIndex]
    · rw [tableMap, tableMap, decodePerm_val, decodePerm_val, hidx]
      exact hinv c c.2
  · obtain ⟨⟨⟨⟨⟨hj, -⟩, -⟩, -⟩, -⟩, hleft⟩ := h (tableIndex (n := n) (.inr p)) (tableIndex_lt _)
    replace hleft := hleft.resolve_left (by simp [tableIndex])
    simp only [tablePartner, tableFace, dif_pos hleft, Sum.isLeft_inl]

/-- The number of the image of a face or port under a coded numbering and relabelling. -/
def imageIndex (n : ℕ) (I : List ℕ) (j : ℕ) : ℕ :=
  if j < 4 * n then 4 * (I.getD (j / 4) 0 / 24 % n) + permValue (I.getD (j / 4) 0 % 24) (j % 4)
  else j

/-- The relabelling at a face or port under a code, on numbers. -/
def frameValue (n : ℕ) (I : List ℕ) (j c : ℕ) : ℕ :=
  if j < 4 * n then permValue (I.getD (j / 4) 0 % 24) c else c

theorem mapFace_value {n b : ℕ} (h : 0 < n) (I : List ℕ) (y : Fin n × Fin 4 ⊕ Fin b) :
    let z := mapFace (fun t : Fin n => codeTetra h I t)
      (fun t => decodePerm (I.getD t 0 % 24)) y
    tableIndex z.1 = imageIndex n I (tableIndex y) ∧
      ∀ c, (z.2 c : ℕ) = frameValue n I (tableIndex y) c := by
  rcases y with ⟨t, a⟩ | p
  · have ht : (4 * (t : ℕ) + a) / 4 = t := by omega
    have ha : (4 * (t : ℕ) + a) % 4 = a := by omega
    have hlt : 4 * (t : ℕ) + a < 4 * n := by omega
    refine ⟨?_, fun c => ?_⟩ <;>
      simp only [mapFace, tableIndex, imageIndex, frameValue, if_pos hlt, ht, ha, codeTetra,
        decodePerm_val]
  · refine ⟨?_, fun c => ?_⟩ <;> simp [mapFace, tableIndex, imageIndex, frameValue]

/-- The list `I` codes an isomorphism between the tables, checked on numbers. -/
def checkIso (b n : ℕ) (T : List ℕ) (m : ℕ) (U I : List ℕ) : Bool :=
  (m == n) && decide (0 < n) &&
    ((List.range n).all fun s => (List.range n).all fun t =>
      (I.getD s 0 / 24 % n != I.getD t 0 / 24 % n) || (s == t)) &&
    (List.range (4 * n)).all fun i =>
      let v := T.getD i 0
      let j := v / 24
      let w := U.getD (imageIndex n I i) 0
      decide (j < 4 * n + b) && (w / 24 == imageIndex n I j) &&
        (List.range 4).all fun c =>
          permValue (w % 24) (frameValue n I i c) == frameValue n I j (permValue (v % 24) c)

theorem isIsoCode_of_checkIso {b n m : ℕ} {T U I : List ℕ} (h : checkIso b n T m U I = true) :
    IsIsoCode b n T m U I := by
  simp only [checkIso, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, hm⟩, hinj⟩, hf⟩ := h
  refine ⟨hm, rfl, fun s t e => Fin.ext ((hinj s s.2 t t.2).resolve_left ?_), fun f => ?_⟩
  · exact not_not_intro (congrArg Fin.val e)
  · have hi : tableIndex (b := b) (.inl f) < 4 * m := by simp only [tableIndex]; omega
    obtain ⟨⟨hj, hpart⟩, hmap⟩ := hf _ hi
    obtain ⟨hz, hzp⟩ := mapFace_value (b := b) hm I (.inl f)
    obtain ⟨hy, hyp⟩ := mapFace_value hm I (tablePartner (b := b) T (.inl f))
    rw [tableIndex_tablePartner hj] at hy hyp
    refine ⟨?_, fun c => Fin.ext ?_⟩
    · rw [tablePartner, hz, hpart, ← hy, tableFace_tableIndex]
    · simp only [hyp, tableMap, decodePerm_val, hz]
      rw [← hmap c c.2]
      congr 1
      exact (decodePerm_val _ c).symm.trans (hzp c)

/-- The number of a face or port after a 2–3 move with `g` tetrahedra outside. -/
def moveIndex (g i : ℕ) : ℕ :=
  if i < 4 * g then i
  else if i < 4 * (g + 2) then
    4 * (g + i % 4 % 3) + if i < 4 * (g + 1) then i % 4 else 3
  else i + 4

/-- The relabelling at a face or port in a 2–3 move, on numbers. -/
def moveValue (g i c : ℕ) : ℕ :=
  if 4 * (g + 1) ≤ i ∧ i < 4 * (g + 2) then if c = i % 4 then 3 else if c = 3 then i % 4 else c
  else c

/-- The sharing of faces and the pairing around a 2–3 move, checked on numbers. -/
def checkMove (b g : ℕ) (T U : List ℕ) : Bool :=
  (T.getD (4 * g + 3) 0 / 24 == 4 * (g + 1) + 3) &&
    ((List.range 4).all fun c => permValue (T.getD (4 * g + 3) 0 % 24) c == c) &&
    ((List.range 3).all fun k => (List.range 3).all fun l =>
      (k == l) || ((U.getD (4 * (g + k) + l) 0 / 24 == 4 * (g + l) + k) &&
        (List.range 4).all fun c =>
          permValue (U.getD (4 * (g + k) + l) 0 % 24) c ==
            if c = k then l else if c = l then k else c)) &&
    (List.range (4 * (g + 2))).all fun i =>
      (decide (4 * g ≤ i) && (i % 4 == 3)) ||
        let v := T.getD i 0
        let j := v / 24
        let w := U.getD (moveIndex g i) 0
        decide (j < 4 * (g + 2) + b) && (w / 24 == moveIndex g j) &&
          (List.range 4).all fun c =>
            permValue (w % 24) (moveValue g i c) == moveValue g j (permValue (v % 24) c)

theorem isMoveTable_of_checkMove {b g : ℕ} {T U : List ℕ} (h : checkMove b g T U = true) :
    IsMoveTable b g T U := by
  simp only [checkMove, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h03, h03m⟩, hkl⟩, hout⟩ := h
  let mv : Fin (g + 2) × Fin 4 ⊕ Fin b → (Fin (g + 3) × Fin 4 ⊕ Fin b) × Perm (Fin 4) := fun x =>
    match x with
    | .inl f => (.inl (finSumFinEquiv (move23Face (finSumFinEquiv.symm f.1, f.2)).1.1,
        (move23Face (finSumFinEquiv.symm f.1, f.2)).1.2),
        (move23Face (finSumFinEquiv.symm f.1, f.2)).2)
    | .inr p => (.inr p, 1)
  have hmv : ∀ y, tableIndex (mv y).1 = moveIndex g (tableIndex y) ∧
      ∀ c, ((mv y).2 c : ℕ) = moveValue g (tableIndex y) c := by
    rintro (⟨u, a⟩ | p)
    · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
      have ha : (a : ℕ) < 4 := a.2
      rcases u with u | u
      · have h1 : 4 * (u : ℕ) + a < 4 * g := by omega
        have h2 : ¬4 * (g + 1) ≤ 4 * (u : ℕ) + a := by omega
        simp [mv, move23Face, tableIndex, moveIndex, moveValue, h1, h2]
      · obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
        · have h1 : ¬4 * g + (a : ℕ) < 4 * g := by omega
          have h2 : 4 * g + (a : ℕ) < 4 * (g + 2) := by omega
          have h3 : 4 * g + (a : ℕ) < 4 * (g + 1) := by omega
          have h4 : ¬4 * (g + 1) ≤ 4 * g + (a : ℕ) := by omega
          have h5 : (4 * g + (a : ℕ)) % 4 = a := by omega
          simp [mv, move23Face, tableIndex, moveIndex, moveValue, h1, h2, h3, h4, h5]
        · have h1 : ¬4 * (g + 1) + (a : ℕ) < 4 * g := by omega
          have h2 : 4 * (g + 1) + (a : ℕ) < 4 * (g + 2) := by omega
          have h5 : (4 * (g + 1) + (a : ℕ)) % 4 = a := by omega
          simp [mv, move23Face, tableIndex, moveIndex, moveValue, h1, h2, h5, swap_apply_def,
            Fin.ext_iff, apply_ite Fin.val]
    · have h1 : ¬4 * (g + 2) + (p : ℕ) < 4 * g := by omega
      simp [mv, tableIndex, moveIndex, moveValue, h1]
      omega
  refine ⟨?_, fun c => Fin.ext ?_, fun k l hne => ?_, fun f hf => ?_⟩
  · simp only [tablePartner, tableIndex, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_zero]
    rw [show 4 * (g + 0) + ((3 : Fin 4) : ℕ) = 4 * g + 3 from rfl, h03]
    exact tableFace_tableIndex _ (.inl (finSumFinEquiv (.inr 1), 3))
  · simp only [tableMap, tableIndex, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_zero,
      decodePerm_val]
    exact h03m c c.2
  · obtain ⟨k1, k2⟩ := (hkl k k.2 l l.2).resolve_left (fun e => hne (Fin.ext e))
    refine ⟨?_, fun c => Fin.ext ?_⟩
    · simp only [tablePartner, tableIndex, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_castSucc]
      rw [k1]
      exact tableFace_tableIndex _ (.inl (finSumFinEquiv (.inr l), k.castSucc))
    · simp only [tableMap, tableIndex, finSumFinEquiv_apply_right, Fin.val_natAdd,
        Fin.val_castSucc, decodePerm_val, k2 c c.2, swap_apply_def, Fin.ext_iff]
      split_ifs <;> simp_all
  · let x : Fin (g + 2) × Fin 4 ⊕ Fin b := .inl (finSumFinEquiv f.1, f.2)
    show tablePartner U (mv x).1 = (mv (tablePartner T x)).1 ∧
      ∀ c, tableMap U (mv x).1 ((mv x).2 c) = (mv (tablePartner T x)).2 (tableMap T x c)
    have hi : tableIndex (b := b) (.inl (finSumFinEquiv f.1, f.2)) < 4 * (g + 2) := by
      simp only [tableIndex]; omega
    obtain ⟨⟨hj, hpart⟩, hmap⟩ := (hout _ hi).resolve_left (by
      rintro ⟨h1, h2⟩
      rcases f with ⟨u | u, a⟩ <;> simp [tableIndex] at h1 h2
      · omega
      · exact hf rfl (Fin.ext (by simp; omega)))
    obtain ⟨hz, hzp⟩ := hmv (.inl (finSumFinEquiv f.1, f.2))
    obtain ⟨hy, hyp⟩ := hmv (tablePartner (b := b) T (.inl (finSumFinEquiv f.1, f.2)))
    rw [tableIndex_tablePartner hj] at hy hyp
    refine ⟨?_, fun c => Fin.ext ?_⟩
    · rw [tablePartner, hz, hpart, ← hy, tableFace_tableIndex]
    · simp only [x, hyp, tableMap, decodePerm_val, hz]
      rw [← hmap c c.2]
      congr 1
      exact hzp c

/-- One step of a certificate: an isomorphism code into one side of a move and the two tables of
the move; `up` says that the step passes from two tetrahedra to three. -/
structure MoveCode where
  /-- The direction of the step. -/
  up : Bool
  /-- The number of tetrahedra outside the move. -/
  rest : ℕ
  /-- The isomorphism into the side where the step starts. -/
  iso : List ℕ
  /-- The table with two tetrahedra at the move. -/
  two : List ℕ
  /-- The table with three tetrahedra at the move. -/
  three : List ℕ

/-- The certificate leads from the table `T` to the table `U`, checked on numbers. -/
def checkPath (b : ℕ) : ℕ → List ℕ → List MoveCode → ℕ → List ℕ → List ℕ → Bool
  | n, T, [], m, U, I => checkIso b n T m U I
  | n, T, s :: r, m, U, I =>
    checkTable (s.rest + 2) b s.two && checkTable (s.rest + 3) b s.three &&
      checkMove b s.rest s.two s.three &&
      bif s.up then checkIso b n T (s.rest + 2) s.two s.iso &&
          checkPath b (s.rest + 3) s.three r m U I
      else checkIso b n T (s.rest + 3) s.three s.iso && checkPath b (s.rest + 2) s.two r m U I

/-- The certificate leads from the table `T` to the table `U`. -/
def IsPath (b n : ℕ) (T : List ℕ) (r : List MoveCode) (m : ℕ) (U I : List ℕ) : Prop :=
  checkPath b n T r m U I = true

instance (b n : ℕ) (T : List ℕ) (r : List MoveCode) (m : ℕ) (U I : List ℕ) :
    Decidable (IsPath b n T r m U I) :=
  inferInstanceAs (Decidable (_ = true))

/-- A checked certificate gives an equivalence of patches. -/
theorem IsPath.moveEquivalent {b n m : ℕ} {T U I : List ℕ} {r : List MoveCode}
    (h : IsPath b n T r m U I) (hT : IsTable n b T) (hU : IsTable m b U) :
    (ofTable n b T hT).MoveEquivalent (ofTable m b U hU) := by
  induction r generalizing n T with
  | nil => exact .of_isIso ((isIsoCode_of_checkIso h).isIso hT hU)
  | cons s r ih =>
    simp only [IsPath, checkPath, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ht2, ht3⟩, hmove⟩, hstep⟩ := h
    have h2 := isTable_of_checkTable ht2
    have h3 := isTable_of_checkTable ht3
    have key := MoveEquivalent.of_move ((isMoveTable_of_checkMove hmove).isTwoThreeMove h2 h3)
    cases hup : s.up <;> simp only [hup, cond_true, cond_false, Bool.and_eq_true] at hstep
    · exact ((MoveEquivalent.of_isIso ((isIsoCode_of_checkIso hstep.1).isIso hT h3)).trans
        key.symm).trans (ih hstep.2 h2)
    · exact ((MoveEquivalent.of_isIso ((isIsoCode_of_checkIso hstep.1).isIso hT h2)).trans
        key).trans (ih hstep.2 h3)

end TetrahedralGluing.Patch
