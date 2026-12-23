/-
Classes of edges and weights computed from the lists of a gluing and of coordinates.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList
import Canon.Lemmas.NormalSurface.Gluing.CoordinateWeight

/-!
# The weight read from lists

The end pair `(t, a, b)` has the number `16 * t + 4 * a + b`.  Identifying numbers across faces
`16 * n` times gives the classes of end pairs, so the sum of the crossing numbers over the classes
of oriented edges, one number for each class, is primitive recursive in the two lists.  When no
edge is glued to itself reversed it is twice the weight.

## Main definitions and results

* `NormalSurface.isSameClass`: the classes, with `TetrahedralGluing.isSameClass_iff`.
* `NormalSurface.doubleWeightList`: twice the weight, with
  `TetrahedralGluing.HasPieceCoordinates.two_mul_surfaceWeight_eq_list`.
-/

namespace NormalSurface

/-- Whether a test holds somewhere below a number. -/
def anyBelow (n : ℕ) (p : ℕ → Bool) : Bool := !allBelow n fun i => !p i

theorem anyBelow_iff (n : ℕ) (p : ℕ → Bool) : anyBelow n p = true ↔ ∃ i < n, p i = true := by
  rw [anyBelow, Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff]
  simp

theorem primrec_anyBelow {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec fun a => anyBelow (n a) (p a) :=
  Primrec.not.comp (primrec_allBelow hn (Primrec.not.comp₂ hp))

/-- The number of an end pair. -/
def pairCode (t a b : ℕ) : ℕ := 16 * t + 4 * a + b

/-- One end pair is carried to another across some face. -/
def isGluedCode (c : List ℕ) (i j : ℕ) : Bool :=
  anyBelow 4 fun d => !(d == i / 4 % 4) && (!(d == i % 4) &&
    (j == pairCode (partnerAt c (i / 16) d) (imageAt c (i / 16) d (i / 4 % 4))
      (imageAt c (i / 16) d (i % 4))))

/-- One round: a number is added when it is glued to a number already there. -/
def classStep (c : List ℕ) (S : List Bool) : List Bool :=
  (List.range (16 * c.headI)).map fun j => S.getD j false ||
    anyBelow (16 * c.headI) fun i => S.getD i false && (isGluedCode c i j || isGluedCode c j i)

/-- Whether two numbers of end pairs give one class. -/
def isSameClass (c : List ℕ) (e j : ℕ) : Bool :=
  ((classStep c)^[16 * c.headI] ((List.range (16 * c.headI)).map fun i => i == e)).getD j false

/-- A corner different from two given ones, on numbers. -/
def thirdNat (a b : ℕ) : ℕ := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2

/-- The crossing number of the least oriented edge of every class, added up. -/
def doubleWeightList (c l : List ℕ) : ℕ :=
  sumBelow (16 * c.headI) fun e =>
    if e / 4 % 4 ≠ e % 4 ∧ allBelow e (fun j => !isSameClass c e j) = true then
      arcListSum l (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e / 4 % 4) +
        arcListSum l (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e % 4)
    else 0

section Primrec

variable {α : Type*} [Primcodable α] {c : α → List ℕ} {i j : α → ℕ}

theorem primrec_isGluedCode (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => isGluedCode (c x) (i x) (j x) := by
  have hc' : Primrec fun p : α × ℕ => c p.1 := hc.comp Primrec.fst
  have hd : Primrec fun p : α × ℕ => p.2 := Primrec.snd
  have hi' : Primrec fun p : α × ℕ => i p.1 := hi.comp Primrec.fst
  have ht : Primrec fun p : α × ℕ => i p.1 / 16 := Primrec.nat_div.comp hi' (Primrec.const 16)
  have ha : Primrec fun p : α × ℕ => i p.1 / 4 % 4 :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp hi' (Primrec.const 4)) (Primrec.const 4)
  have hb : Primrec fun p : α × ℕ => i p.1 % 4 := Primrec.nat_mod.comp hi' (Primrec.const 4)
  have himg : ∀ {u : α × ℕ → ℕ}, Primrec u →
      Primrec fun p : α × ℕ => imageAt (c p.1) (i p.1 / 16) p.2 (u p) := fun hu =>
    primrec_gluingEntry hc' ht hd (Primrec.nat_add.comp (Primrec.const 3) hu)
  have hcode : Primrec fun p : α × ℕ => pairCode (partnerAt (c p.1) (i p.1 / 16) p.2)
      (imageAt (c p.1) (i p.1 / 16) p.2 (i p.1 / 4 % 4))
      (imageAt (c p.1) (i p.1 / 16) p.2 (i p.1 % 4)) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 16) (primrec_gluingEntry hc' ht hd (Primrec.const 1)))
      (Primrec.nat_mul.comp (Primrec.const 4) (himg ha))) (himg hb)
  exact primrec_anyBelow (Primrec.const 4) (Primrec.and.comp
    (Primrec.not.comp (Primrec.beq.comp hd ha)) (Primrec.and.comp
      (Primrec.not.comp (Primrec.beq.comp hd hb))
      (Primrec.beq.comp (hj.comp Primrec.fst) hcode))).to₂

theorem primrec_numCodes (hc : Primrec c) : Primrec fun x => 16 * (c x).headI :=
  Primrec.nat_mul.comp (Primrec.const 16) (Primrec.list_headI.comp hc)

theorem primrec_isSameClass (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => isSameClass (c x) (i x) (j x) := by
  have hX : Primrec fun q : ((α × List Bool) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hS : Primrec fun q : ((α × List Bool) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec fun q : ((α × List Bool) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have hv : Primrec fun q : ((α × List Bool) × ℕ) × ℕ => q.2 := Primrec.snd
  have hinner : Primrec fun q : ((α × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false &&
      (isGluedCode (c q.1.1.1) q.2 q.1.2 || isGluedCode (c q.1.1.1) q.1.2 q.2) :=
    Primrec.and.comp ((Primrec.list_getD false).comp hS hv)
      (Primrec.or.comp (primrec_isGluedCode (hc.comp hX) hv hu)
        (primrec_isGluedCode (hc.comp hX) hu hv))
  have hany := primrec_anyBelow (α := (α × List Bool) × ℕ)
    (p := fun q u => q.1.2.getD u false &&
      (isGluedCode (c q.1.1) u q.2 || isGluedCode (c q.1.1) q.2 u))
    (primrec_numCodes (hc.comp (Primrec.fst.comp Primrec.fst))) hinner.to₂
  have hstep : Primrec₂ fun (x : α) (S : List Bool) => classStep (c x) S :=
    (Primrec.list_map (Primrec.list_range.comp (primrec_numCodes (hc.comp Primrec.fst)))
      (Primrec.or.comp ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        hany).to₂).to₂
  have hinit : Primrec fun x => (List.range (16 * (c x).headI)).map fun u => u == i x :=
    Primrec.list_map (Primrec.list_range.comp (primrec_numCodes hc))
      (Primrec.beq.comp Primrec.snd (hi.comp Primrec.fst)).to₂
  exact (Primrec.list_getD false).comp (Primrec.nat_iterate (primrec_numCodes hc) hinit hstep) hj

end Primrec

theorem primrec_doubleWeightList : Primrec₂ doubleWeightList := by
  have hc : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have he : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.2 := Primrec.snd
  have ht : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.2 / 16 :=
    Primrec.nat_div.comp he (Primrec.const 16)
  have ha : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.2 / 4 % 4 :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp he (Primrec.const 4)) (Primrec.const 4)
  have hb : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.2 % 4 :=
    Primrec.nat_mod.comp he (Primrec.const 4)
  have hthird : Primrec fun q : (List ℕ × List ℕ) × ℕ => thirdNat (q.2 / 4 % 4) (q.2 % 4) :=
    Primrec.ite (((Primrec.eq.comp ha (Primrec.const 0)).not).and
      ((Primrec.eq.comp hb (Primrec.const 0)).not)) (Primrec.const 0)
      (Primrec.ite (((Primrec.eq.comp ha (Primrec.const 1)).not).and
        ((Primrec.eq.comp hb (Primrec.const 1)).not)) (Primrec.const 1) (Primrec.const 2))
  have hleast : Primrec fun q : (List ℕ × List ℕ) × ℕ =>
      allBelow q.2 fun j => !isSameClass q.1.1 q.2 j :=
    primrec_allBelow he (Primrec.not.comp
      (primrec_isSameClass (hc.comp Primrec.fst) (he.comp Primrec.fst) Primrec.snd)).to₂
  have hbody : Primrec fun q : (List ℕ × List ℕ) × ℕ =>
      if q.2 / 4 % 4 ≠ q.2 % 4 ∧ allBelow q.2 (fun j => !isSameClass q.1.1 q.2 j) = true then
        arcListSum q.1.2 (q.2 / 16) (thirdNat (q.2 / 4 % 4) (q.2 % 4)) (q.2 / 4 % 4) +
          arcListSum q.1.2 (q.2 / 16) (thirdNat (q.2 / 4 % 4) (q.2 % 4)) (q.2 % 4)
      else 0 :=
    Primrec.ite ((Primrec.eq.comp ha hb).not.and (Primrec.eq.comp hleast (Primrec.const true)))
      (Primrec.nat_add.comp (primrec_arcListSum hl ht hthird ha)
        (primrec_arcListSum hl ht hthird hb)) (Primrec.const 0)
  exact (primrec_sumBelow (α := List ℕ × List ℕ) (primrec_numCodes Primrec.fst) hbody.to₂).to₂

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The end pair with a number. -/
def codePair (e : Fin (16 * n)) : Fin n × Fin 4 × Fin 4 :=
  (⟨e.val / 16, by omega⟩, ⟨e.val / 4 % 4, Nat.mod_lt _ (by norm_num)⟩,
    ⟨e.val % 4, Nat.mod_lt _ (by norm_num)⟩)

theorem pairCode_lt (x : Fin n × Fin 4 × Fin 4) : pairCode x.1 x.2.1 x.2.2 < 16 * n := by
  rw [pairCode]
  omega

/-- The number of an end pair, as an element of the finite range. -/
def pairIndex (x : Fin n × Fin 4 × Fin 4) : Fin (16 * n) :=
  ⟨pairCode x.1 x.2.1 x.2.2, pairCode_lt x⟩

theorem codePair_pairIndex (x : Fin n × Fin 4 × Fin 4) : codePair (pairIndex x) = x := by
  obtain ⟨t, a, b⟩ := x
  simp only [codePair, pairIndex, pairCode, Prod.mk.injEq, Fin.ext_iff]
  omega

theorem pairIndex_codePair (e : Fin (16 * n)) : pairIndex (codePair e) = e := by
  simp only [codePair, pairIndex, pairCode, Fin.ext_iff]
  omega

theorem isGluedCode_iff (i j : Fin (16 * n)) :
    isGluedCode g.numberList i j = true ↔ g.PairGlued (codePair i) (codePair j) := by
  have hcode : ∀ d : Fin 4, pairCode (partnerAt g.numberList (i / 16) d)
      (imageAt g.numberList (i / 16) d (i / 4 % 4)) (imageAt g.numberList (i / 16) d (i % 4)) =
      pairIndex ((g.partner ((codePair i).1, d)).1,
        g.vertexMap ((codePair i).1, d) (codePair i).2.1,
        g.vertexMap ((codePair i).1, d) (codePair i).2.2) := fun d => by
    have h1 := g.partnerAt_numberList (codePair i).1 d
    have h2 := g.imageAt_numberList (codePair i).1 d (codePair i).2.1
    have h3 := g.imageAt_numberList (codePair i).1 d (codePair i).2.2
    simp only [codePair] at h1 h2 h3 ⊢
    simp only [pairIndex, h1, h2, h3]
  simp only [isGluedCode, anyBelow_iff, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq, PairGlued]
  constructor
  · rintro ⟨d, hd, h1, h2, h3⟩
    refine ⟨⟨d, hd⟩, fun e => h1 (congrArg Fin.val e), fun e => h2 (congrArg Fin.val e), ?_⟩
    have h4 := (h3.trans (hcode ⟨d, hd⟩))
    rw [← codePair_pairIndex ((g.partner ((codePair i).1, ⟨d, hd⟩)).1, _, _)]
    exact congrArg codePair (Fin.ext h4.symm)
  · rintro ⟨a, ha, hb, h⟩
    refine ⟨a, a.isLt, fun e => ha (Fin.ext e), fun e => hb (Fin.ext e), ?_⟩
    rw [hcode, h, pairIndex_codePair]

/-- The numbers found after `k` rounds from `e`. -/
theorem isSameClass_aux (e : Fin (16 * n)) (k : ℕ) (j : Fin (16 * n)) :
    ((classStep g.numberList)^[k + 1]
        ((List.range (16 * g.numberList.headI)).map fun i => i == e.val)).getD j false = true ↔
      (((classStep g.numberList)^[k]
          ((List.range (16 * g.numberList.headI)).map fun i => i == e.val)).getD j false = true ∨
        ∃ i : Fin (16 * n), ((classStep g.numberList)^[k]
          ((List.range (16 * g.numberList.headI)).map fun i => i == e.val)).getD i false = true ∧
          (g.PairGlued (codePair i) (codePair j) ∨ g.PairGlued (codePair j) (codePair i))) := by
  rw [Function.iterate_succ_apply', classStep, headI_numberList,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [Bool.or_eq_true, anyBelow_iff, Bool.and_eq_true, ← isGluedCode_iff]
  exact or_congr Iff.rfl
    ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩

/-- **The classes of end pairs are found by `16 * n` rounds.** -/
theorem isSameClass_iff (e j : Fin (16 * n)) :
    isSameClass g.numberList e j = true ↔ g.endPair (codePair e) = g.endPair (codePair j) := by
  classical
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Finset (Fin (16 * n)), ∀ k j, j ∈ R k ↔
      ((classStep g.numberList)^[k]
        ((List.range (16 * g.numberList.headI)).map fun i => i == e.val)).getD j false = true :=
    ⟨fun k => Finset.univ.filter fun j => ((classStep g.numberList)^[k]
      ((List.range (16 * g.numberList.headI)).map fun i => i == e.val)).getD j false = true,
      fun k j => by simp⟩
  have hsucc : ∀ k j, j ∈ R (k + 1) ↔ j ∈ R k ∨ ∃ i ∈ R k,
      g.PairGlued (codePair i) (codePair j) ∨ g.PairGlued (codePair j) (codePair i) := by
    intro k j
    simp only [hR]
    exact g.isSameClass_aux e k j
  have hzero : ∀ j, j ∈ R 0 ↔ j = e := by
    intro j
    rw [hR, Function.iterate_zero_apply, headI_numberList, List.getD_eq_getElem _ _ (by simp)]
    simp [Fin.ext_iff]
  have hsound : ∀ k j, j ∈ R k → g.endPair (codePair e) = g.endPair (codePair j) := by
    intro k
    induction k with
    | zero => intro j hj; rw [(hzero j).1 hj]
    | succ k ih =>
      intro j hj
      rcases (hsucc k j).1 hj with h | ⟨i, hi, h | h⟩
      · exact ih j h
      · exact (ih i hi).trans (Quot.sound h)
      · exact (ih i hi).trans (Quot.sound h).symm
  have hmono : ∀ k, R k ⊆ R (k + 1) := fun k j hj => (hsucc k j).2 (Or.inl hj)
  -- the rounds stop growing after at most `16 * n` steps
  obtain ⟨k, hk, hstop⟩ : ∃ k ≤ 16 * n, R (k + 1) = R k := by
    by_contra! hne
    have hgrow : ∀ k ≤ 16 * n + 1, k ≤ (R k).card := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        exact (Nat.succ_le_succ (ih (by omega))).trans (Finset.card_lt_card
          ((hmono k).ssubset_of_ne (hne k (by omega)).symm))
    have := (hgrow _ le_rfl).trans (Finset.card_le_univ _)
    simp at this
  have hstable : ∀ m, k ≤ m → R m = R k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      ext j
      rw [hsucc, ih, ← hsucc, hstop]
  have hclosed : ∀ x y, g.PairGlued x y → (pairIndex x ∈ R k ↔ pairIndex y ∈ R k) := by
    intro x y hxy
    constructor <;> intro h <;> rw [← hstop] <;>
      refine (hsucc k _).2 (Or.inr ⟨_, h, ?_⟩) <;> simp only [codePair_pairIndex]
    · exact Or.inl hxy
    · exact Or.inr hxy
  rw [isSameClass, show (16 * g.numberList.headI) = 16 * n from rfl]
  have hfin := hR (16 * n) j
  rw [hstable _ hk, headI_numberList] at hfin
  rw [← hfin]
  constructor
  · exact hsound k j
  · intro h
    have h' := congrArg (Quot.lift (fun x => pairIndex x ∈ R k)
      fun x y hxy => propext (hclosed x y hxy)) h
    simp only [endPair, pairIndex_codePair] at h'
    rw [← h']
    have he : e ∈ R 0 := (hzero e).2 rfl
    clear h' hfin
    induction k with
    | zero => exact he
    | succ k _ =>
      have hle : ∀ m, R 0 ⊆ R m := fun m => by
        induction m with
        | zero => exact subset_rfl
        | succ m ih => exact ih.trans (hmono m)
      exact hle _ he

/-- **The sum over the classes from the lists**: for coordinates that solve the matching
equations the list sum takes the crossing number once for each class. -/
theorem sum_edgeCount_eq_list {x : Fin n × Fin 10 → ℕ}
    (hxe : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) [Fintype g.EdgeClass]
    (rep : g.EdgeClass → OrientedEdge (Fin n)) (hrep : ∀ C, g.edgeClass (rep C) = C) :
    ∑ C, edgeCount x (rep C) = doubleWeightList g.numberList (coordinateList x) ∧
      ∀ o, edgeCount x (rep (g.edgeClass o)) = edgeCount x o := by
  classical
  -- the crossing number is constant on a class
  have hconst : ∀ o o' : OrientedEdge (Fin n), g.edgeClass o = g.edgeClass o' →
      edgeCount x o = edgeCount x o' := by
    intro o o' e
    let F : Fin n × Fin 4 × Fin 4 → ℕ := fun p => if hp : p.2.1 ≠ p.2.2 then edgeCount x ⟨p, hp⟩
      else 0
    have hF : ∀ p p', g.PairGlued p p' → F p = F p' := by
      intro p p' hpp
      have hiff : p.2.1 = p.2.2 ↔ p'.2.1 = p'.2.2 :=
        g.isVertexPair_iff_of_eq (Quot.sound hpp)
      by_cases hp : p.2.1 = p.2.2
      · simp only [F, dif_neg (not_not.2 hp), dif_neg (not_not.2 (hiff.1 hp))]
      · simp only [F, dif_pos hp, dif_pos (mt hiff.2 hp)]
        exact g.edgeCount_eq_of_pairGlued hxe (o := ⟨p, hp⟩) (o' := ⟨p', mt hiff.2 hp⟩) hpp
    have := congrArg (Quot.lift F hF) (Subtype.ext_iff.1 e)
    simpa [F, endPair, edgeClass, o.2, o'.2] using this
  refine ⟨?_, fun o => hconst _ _ (hrep _)⟩
  have hcount : ∀ e : Fin (16 * n), ∀ he : (codePair e).2.1 ≠ (codePair e).2.2,
      arcListSum (coordinateList x) (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e / 4 % 4) +
        arcListSum (coordinateList x) (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e % 4) =
      edgeCount x ⟨codePair e, he⟩ := by
    intro e he
    have hth : ∀ a b : Fin 4, thirdNat a b = (thirdCorner a b).val := by decide
    have h3 := hth (codePair e).2.1 (codePair e).2.2
    have h1 := arcListSum_eq x ((codePair e).1, thirdCorner (codePair e).2.1 (codePair e).2.2)
    have h4 := h1 (codePair e).2.1
    have h5 := h1 (codePair e).2.2
    simp only [codePair] at h3 h4 h5 ⊢
    simp only [edgeCount, h3, h4, h5]
  rw [doubleWeightList, headI_numberList, sumBelow_eq_univ, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun C _ => (Finset.univ.filter fun e : Fin (16 * n) =>
      g.endPair (codePair e) = C.1).min' ⟨pairIndex (rep C).1, by
        simpa [codePair_pairIndex, edgeClass] using congrArg Subtype.val (hrep C)⟩)
    (fun e he => g.edgeClass ⟨codePair e, fun hee => (Finset.mem_filter.1 he).2.1
      (congrArg Fin.val hee)⟩) ?_ ?_ ?_ ?_ ?_
  · intro C _
    obtain ⟨-, hmem⟩ := Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter
      fun e : Fin (16 * n) => g.endPair (codePair e) = C.1) ⟨pairIndex (rep C).1, by
        simpa [codePair_pairIndex, edgeClass] using congrArg Subtype.val (hrep C)⟩)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hee => C.2 ?_, ?_⟩
    · rw [← hmem, tail_endPair]
      exact congrArg g.endPair (Prod.ext rfl (Prod.ext rfl (Fin.ext hee)))
    · rw [allBelow_iff]
      intro j hj
      rw [Bool.not_eq_true']
      by_contra hs
      rw [Bool.not_eq_false] at hs
      have hlt := lt_trans hj (Fin.isLt _)
      have := (g.isSameClass_iff _ ⟨j, hlt⟩).1 hs
      exact absurd hj (not_lt.2 (Fin.le_def.1 (Finset.min'_le _ ⟨j, hlt⟩ (by
        simpa using this.symm.trans hmem))))
  · intro e _
    exact Finset.mem_univ _
  · intro C _
    apply Subtype.ext
    exact (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter
      fun e : Fin (16 * n) => g.endPair (codePair e) = C.1) _)).2
  · intro e he
    obtain ⟨-, -, hleast⟩ := Finset.mem_filter.1 he
    refine le_antisymm (Finset.min'_le _ e ?_) (Finset.le_min' _ _ _ fun j hj => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1 := (allBelow_iff _ _).1 hleast j.val hlt
    rw [Bool.not_eq_true', ← Bool.not_eq_true, g.isSameClass_iff e j] at h1
    exact h1 (Finset.mem_filter.1 hj).2.symm
  · intro C _
    have key : ∀ e : Fin (16 * n), g.endPair (codePair e) = C.1 → edgeCount x (rep C) =
        arcListSum (coordinateList x) (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e / 4 % 4) +
          arcListSum (coordinateList x) (e / 16) (thirdNat (e / 4 % 4) (e % 4)) (e % 4) := by
      intro e he
      have hne : (codePair e).2.1 ≠ (codePair e).2.2 := fun hee => C.2 (by
        rw [← he, tail_endPair]
        exact congrArg g.endPair (Prod.ext rfl (Prod.ext rfl hee)))
      rw [hcount e hne]
      exact hconst _ _ ((hrep C).trans (Subtype.ext he.symm))
    exact key _ (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter
      fun e : Fin (16 * n) => g.endPair (codePair e) = C.1) _)).2

/-- **Twice the weight from the lists**, when no edge is glued to itself reversed. -/
theorem HasPieceCoordinates.two_mul_surfaceWeight_eq_list {S : Set g.space}
    {x : Fin n × Fin 10 → ℕ} (h : g.HasPieceCoordinates S x) (hrev : g.HasNoReversedEdge) :
    2 * g.surfaceWeight S =
      ((doubleWeightList g.numberList (coordinateList x) : ℕ) : ℕ∞) := by
  classical
  have : Fintype g.EdgeClass := Fintype.ofFinite _
  choose rep hrep using g.exists_edgeClass
  obtain ⟨hsum, hm⟩ := g.sum_edgeCount_eq_list (g.arcSum_eq_of_hasPieceCoordinates h) rep hrep
  rw [h.two_mul_surfaceWeight (fun C => edgeCount x (rep C)) hm, ← hsum]
  have hno : ∀ C, g.reverseClass C ≠ C := by
    intro C hC
    obtain ⟨⟨⟨t, i, j⟩, hij⟩, rfl⟩ := g.exists_edgeClass C
    exact hrev t i j hij (Subtype.ext_iff.1 hC).symm
  simp only [if_neg (hno _), add_zero]

end TetrahedralGluing
