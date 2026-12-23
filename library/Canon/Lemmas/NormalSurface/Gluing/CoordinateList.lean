/-
Piece coordinates and gluings read from lists of numbers.
-/
import Canon.Lemmas.NormalSurface.Gluing.MatchingEquations
import Mathlib.Computability.Primrec.List

/-!
# Piece coordinates and gluings read from lists

The list `TetrahedralGluing.numberList` of a gluing gives back the partner of every face and the
images of its corners, and a list of `10 * n` numbers gives back piece coordinates, ten entries
for each tetrahedron.  Read in this way the matching equations, and the conditions that there is
one octagon and at most one kind of square or octagon in each tetrahedron, are primitive recursive
in the two lists.

## Main definitions and results

* `NormalSurface.coordinateList`: the list of given coordinates; `NormalSurface.coordAt` reads it.
* `NormalSurface.boxList`: all lists of a given length with bounded entries.
* `NormalSurface.isMatchingList`, `NormalSurface.isOctagonalList`: the checks, with
  `TetrahedralGluing.isMatchingList_iff` and `TetrahedralGluing.isOctagonalList_iff`.
-/

namespace NormalSurface

/-- The sum of the values below a number. -/
def sumBelow (n : ℕ) (f : ℕ → ℕ) : ℕ := (List.range n).foldr (fun i s => f i + s) 0

theorem sumBelow_eq (n : ℕ) (f : ℕ → ℕ) : sumBelow n f = ∑ i ∈ Finset.range n, f i := by
  have h : ∀ L : List ℕ, L.foldr (fun i s => f i + s) 0 = (L.map f).sum := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => simp [ih]
  rw [sumBelow, h, ← List.sum_toFinset f List.nodup_range, List.toFinset_range]

theorem sumBelow_eq_univ (n : ℕ) (f : ℕ → ℕ) : sumBelow n f = ∑ i : Fin n, f i := by
  rw [sumBelow_eq, Finset.sum_range]

/-- Whether a test holds below a number. -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).foldr (fun i s => p i && s) true

theorem allBelow_iff (n : ℕ) (p : ℕ → Bool) : allBelow n p = true ↔ ∀ i < n, p i = true := by
  have h : ∀ L : List ℕ, L.foldr (fun i s => p i && s) true = true ↔ ∀ i ∈ L, p i = true :=
    fun L => by
      induction L with
      | nil => simp
      | cons a L ih => simp [ih]
  simp [allBelow, h]

theorem allBelow_iff_forall_fin (n : ℕ) (p : ℕ → Bool) :
    allBelow n p = true ↔ ∀ i : Fin n, p i = true :=
  (allBelow_iff n p).trans ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

section Primrec

variable {α : Type*} [Primcodable α]

theorem primrec_sumBelow {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => sumBelow (n a) (f a) :=
  Primrec.list_foldr (Primrec.list_range.comp hn) (Primrec.const 0)
    (Primrec.nat_add.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_allBelow {n : α → ℕ} {p : α → ℕ → Bool} (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec fun a => allBelow (n a) (p a) :=
  Primrec.list_foldr (Primrec.list_range.comp hn) (Primrec.const true)
    (Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

end Primrec

/-- The entry of the type `k` in the tetrahedron `t` of a list of coordinates. -/
def coordAt (l : List ℕ) (t k : ℕ) : ℕ := l.getD (10 * t + k) 0

/-- The list of coordinates, tetrahedron after tetrahedron. -/
def coordinateList {n : ℕ} (x : Fin n × Fin 10 → ℕ) : List ℕ :=
  (List.finRange n).flatMap fun i => List.ofFn fun k => x (i, k)

/-- Lists of equal length put one after the other, read by block and place. -/
theorem getD_flatMap_block {α : Type*} (f : α → List ℕ) (c : ℕ) (hc : ∀ a, (f a).length = c) :
    ∀ (L : List α) (t : ℕ) (ht : t < L.length) (k : ℕ), k < c →
      (L.flatMap f).getD (c * t + k) 0 = (f L[t]).getD k 0
  | [], t, ht, _, _ => absurd ht (Nat.not_lt_zero t)
  | a :: L, 0, _, k, hk => by
    rw [List.flatMap_cons, mul_zero, zero_add, List.getD_append _ _ _ _ (by rwa [hc])]
    rfl
  | a :: L, t + 1, ht, k, hk => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hc, mul_add]; omega), hc,
      show c * (t + 1) + k - c = c * t + k by rw [mul_add]; omega,
      getD_flatMap_block f c hc L t (by simpa using ht) k hk]
    rfl

theorem coordAt_coordinateList {n : ℕ} (x : Fin n × Fin 10 → ℕ) (t : Fin n) (k : Fin 10) :
    coordAt (coordinateList x) t k = x (t, k) := by
  rw [coordAt, coordinateList, getD_flatMap_block _ 10 (fun a => by simp) _ t (by simp) k k.isLt,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

theorem length_coordinateList {n : ℕ} (x : Fin n × Fin 10 → ℕ) :
    (coordinateList x).length = 10 * n := by
  simp [coordinateList, List.length_flatMap, mul_comm]

/-- Every list of the right length lists some coordinates. -/
theorem exists_coordinateList_eq {n : ℕ} {l : List ℕ} (h : l.length = 10 * n) :
    ∃ x : Fin n × Fin 10 → ℕ, coordinateList x = l := by
  refine ⟨fun p => coordAt l p.1 p.2, List.ext_getElem (by rw [length_coordinateList, h]) ?_⟩
  intro i h₁ h₂
  rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂]
  have hi : i / 10 < n := by omega
  have := coordAt_coordinateList (fun p : Fin n × Fin 10 => coordAt l p.1 p.2) ⟨i / 10, hi⟩
    ⟨i % 10, Nat.mod_lt _ (by norm_num)⟩
  simpa [coordAt, Nat.div_add_mod] using this

/-- All lists of length `N` with entries at most `B`. -/
def boxList (N B : ℕ) : List (List ℕ) :=
  (fun L => (List.range (B + 1)).flatMap fun v => L.map (List.cons v))^[N] [[]]

theorem mem_boxList {N B : ℕ} {l : List ℕ} :
    l ∈ boxList N B ↔ l.length = N ∧ ∀ v ∈ l, v ≤ B := by
  induction N generalizing l with
  | zero => cases l <;> simp [boxList]
  | succ N ih =>
    rw [boxList, Function.iterate_succ_apply']
    cases l with
    | nil => simp
    | cons v l =>
      simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨u, hu, l', hl', rfl, rfl⟩
        obtain ⟨h1, h2⟩ := ih.1 hl'
        exact ⟨by simp [h1], List.forall_mem_cons.2 ⟨by omega, h2⟩⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨hv, h3⟩ := List.forall_mem_cons.1 h2
        exact ⟨v, by omega, l, ih.2 ⟨by simpa using h1, h3⟩, rfl, rfl⟩

theorem primrec_boxList : Primrec₂ boxList := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (L : List (List ℕ)) =>
      (List.range (p.2 + 1)).flatMap fun v => L.map (List.cons v) :=
    (Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  exact (Primrec.nat_iterate Primrec.fst (Primrec.const [[]]) hstep).to₂

/-- The tetrahedron glued to the face `a` of the tetrahedron `t`, from the list of a gluing. -/
def partnerAt (c : List ℕ) (t a : ℕ) : ℕ := c.getD (1 + (7 * (4 * t + a) + 1)) 0

/-- The face glued to the face `a` of the tetrahedron `t`. -/
def partnerFaceAt (c : List ℕ) (t a : ℕ) : ℕ := c.getD (1 + (7 * (4 * t + a) + 2)) 0

/-- The image of the corner `b` under the gluing of the face `a` of the tetrahedron `t`. -/
def imageAt (c : List ℕ) (t a b : ℕ) : ℕ := c.getD (1 + (7 * (4 * t + a) + (3 + b))) 0

/-- `NormalSurface.arcNumber` on numbers, zero outside its domain. -/
def arcNat (k a b : ℕ) : ℕ :=
  if k < 10 ∧ a < 4 ∧ b < 4 then
    arcNumber (Fin.ofNat 10 k) (Fin.ofNat 4 a) (Fin.ofNat 4 b)
  else 0

theorem arcNat_eq (k : Fin 10) (a b : Fin 4) : arcNat k a b = arcNumber k a b := by
  simp [arcNat, Fin.ofNat, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt b.isLt]

theorem primrec_arcNat : Primrec fun p : ℕ × ℕ × ℕ => arcNat p.1 p.2.1 p.2.2 := by
  let tab : List ℕ := (List.range 160).map fun i => arcNat (i / 16) (i / 4 % 4) (i % 4)
  have htab : Primrec fun p : ℕ × ℕ × ℕ =>
      if p.1 < 10 ∧ p.2.1 < 4 ∧ p.2.2 < 4 then tab.getD (16 * p.1 + 4 * p.2.1 + p.2.2) 0
      else 0 :=
    Primrec.ite
      ((Primrec.nat_lt.comp Primrec.fst (Primrec.const 10)).and
        ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 4)).and
          (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 4))))
      ((Primrec.list_getD 0).comp (Primrec.const tab)
        (Primrec.nat_add.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 16) Primrec.fst)
          (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.fst.comp Primrec.snd)))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.const 0)
  refine htab.of_eq fun ⟨k, a, b⟩ => ?_
  dsimp only
  by_cases h : k < 10 ∧ a < 4 ∧ b < 4
  · obtain ⟨hk, ha, hb⟩ := h
    rw [if_pos ⟨hk, ha, hb⟩, List.getD_eq_getElem _ _ (by simp [tab]; omega)]
    simp only [tab, List.getElem_map, List.getElem_range,
      show (16 * k + 4 * a + b) / 16 = k by omega, show (16 * k + 4 * a + b) / 4 % 4 = a by omega,
      show (16 * k + 4 * a + b) % 4 = b by omega]
  · rw [if_neg h, arcNat, if_neg h]

/-- The number of arcs in the face `a` of the tetrahedron `t` around the corner `b`. -/
def arcListSum (l : List ℕ) (t a b : ℕ) : ℕ := sumBelow 10 fun k => arcNat k a b * coordAt l t k

theorem arcListSum_eq {n : ℕ} (x : Fin n × Fin 10 → ℕ) (f : Fin n × Fin 4) (b : Fin 4) :
    arcListSum (coordinateList x) f.1 f.2 b = TetrahedralGluing.arcSum x f b := by
  simp only [arcListSum, sumBelow_eq_univ, arcNat_eq, coordAt_coordinateList,
    TetrahedralGluing.arcSum]

/-- Glued faces have equally many arcs around glued corners. -/
def isMatchingList (c l : List ℕ) : Bool :=
  allBelow c.headI fun t => allBelow 4 fun a => allBelow 4 fun b =>
    arcListSum l t a b == arcListSum l (partnerAt c t a) (partnerFaceAt c t a) (imageAt c t a b)

/-- There is one octagon, and at most one kind of square or octagon in each tetrahedron. -/
def isOctagonalList (c l : List ℕ) : Bool :=
  (sumBelow c.headI (fun t => sumBelow 3 fun k => coordAt l t (7 + k)) == 1) &&
    allBelow c.headI fun t => allBelow 6 fun i => allBelow 6 fun j =>
      (i == j) || ((coordAt l t (4 + i) == 0) || (coordAt l t (4 + j) == 0))

section Primrec

variable {α : Type*} [Primcodable α] {c l : α → List ℕ} {t a b : α → ℕ}

theorem primrec_coordAt (hl : Primrec l) (ht : Primrec t) (ha : Primrec a) :
    Primrec fun x => coordAt (l x) (t x) (a x) :=
  (Primrec.list_getD 0).comp hl
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 10) ht) ha)

theorem primrec_gluingEntry (hc : Primrec c) (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => (c x).getD (1 + (7 * (4 * t x + a x) + b x)) 0 :=
  (Primrec.list_getD 0).comp hc (Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 7)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) ht) ha)) hb))

theorem primrec_arcListSum (hl : Primrec l) (ht : Primrec t) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => arcListSum (l x) (t x) (a x) (b x) :=
  primrec_sumBelow (Primrec.const 10) (Primrec.nat_mul.comp
    (primrec_arcNat.comp (Primrec.snd.pair
      ((ha.comp Primrec.fst).pair (hb.comp Primrec.fst))))
    (primrec_coordAt (hl.comp Primrec.fst) (ht.comp Primrec.fst) Primrec.snd)).to₂

end Primrec

theorem primrec_isMatchingList : Primrec₂ isMatchingList := by
  -- the variables are `(((c, l), t), a), b`
  have h3 : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1 := Primrec.fst.comp h3
  have hl : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2 := Primrec.snd.comp h3
  have ht : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ha : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hb : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have h := Primrec.beq.comp (primrec_arcListSum hl ht ha hb)
    (primrec_arcListSum hl (primrec_gluingEntry hc ht ha (Primrec.const 1))
      (primrec_gluingEntry hc ht ha (Primrec.const 2))
      (primrec_gluingEntry hc ht ha (Primrec.nat_add.comp (Primrec.const 3) hb)))
  have hB := primrec_allBelow (α := ((List ℕ × List ℕ) × ℕ) × ℕ)
    (p := fun x b => arcListSum x.1.1.2 x.1.2 x.2 b ==
      arcListSum x.1.1.2 (partnerAt x.1.1.1 x.1.2 x.2) (partnerFaceAt x.1.1.1 x.1.2 x.2)
        (imageAt x.1.1.1 x.1.2 x.2 b)) (Primrec.const 4) h.to₂
  have hA := primrec_allBelow (α := (List ℕ × List ℕ) × ℕ)
    (p := fun x a => allBelow 4 fun b => arcListSum x.1.2 x.2 a b ==
      arcListSum x.1.2 (partnerAt x.1.1 x.2 a) (partnerFaceAt x.1.1 x.2 a)
        (imageAt x.1.1 x.2 a b)) (Primrec.const 4) hB.to₂
  exact (primrec_allBelow (α := List ℕ × List ℕ)
    (p := fun x t => allBelow 4 fun a => allBelow 4 fun b => arcListSum x.2 t a b ==
      arcListSum x.2 (partnerAt x.1 t a) (partnerFaceAt x.1 t a) (imageAt x.1 t a b))
    (Primrec.list_headI.comp Primrec.fst) hA.to₂).to₂

theorem primrec_isOctagonalList : Primrec₂ isOctagonalList := by
  have h3 : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hl : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2 := Primrec.snd.comp h3
  have ht : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun x : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.2 := Primrec.snd
  have h := Primrec.or.comp (Primrec.beq.comp hi hj) (Primrec.or.comp
    (Primrec.beq.comp (primrec_coordAt hl ht
      (Primrec.nat_add.comp (Primrec.const 4) hi)) (Primrec.const 0))
    (Primrec.beq.comp (primrec_coordAt hl ht
      (Primrec.nat_add.comp (Primrec.const 4) hj)) (Primrec.const 0)))
  have hJ := primrec_allBelow (α := ((List ℕ × List ℕ) × ℕ) × ℕ)
    (p := fun x j => (x.2 == j) ||
      ((coordAt x.1.1.2 x.1.2 (4 + x.2) == 0) || (coordAt x.1.1.2 x.1.2 (4 + j) == 0)))
    (Primrec.const 6) h.to₂
  have hI := primrec_allBelow (α := (List ℕ × List ℕ) × ℕ)
    (p := fun x i => allBelow 6 fun j => (i == j) ||
      ((coordAt x.1.2 x.2 (4 + i) == 0) || (coordAt x.1.2 x.2 (4 + j) == 0)))
    (Primrec.const 6) hJ.to₂
  have hO := primrec_sumBelow (α := (List ℕ × List ℕ) × ℕ)
    (f := fun x k => coordAt x.1.2 x.2 (7 + k)) (Primrec.const 3)
    (primrec_coordAt (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) (Primrec.nat_add.comp (Primrec.const 7) Primrec.snd)).to₂
  exact (Primrec.and.comp
    (Primrec.beq.comp (primrec_sumBelow (α := List ℕ × List ℕ)
      (f := fun x t => sumBelow 3 fun k => coordAt x.2 t (7 + k))
      (Primrec.list_headI.comp Primrec.fst) hO.to₂) (Primrec.const 1))
    (primrec_allBelow (α := List ℕ × List ℕ)
      (p := fun x t => allBelow 6 fun i => allBelow 6 fun j => (i == j) ||
        ((coordAt x.2 t (4 + i) == 0) || (coordAt x.2 t (4 + j) == 0)))
      (Primrec.list_headI.comp Primrec.fst) hI.to₂)).to₂

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

theorem headI_numberList : g.numberList.headI = n := rfl

theorem getD_numberList (t : Fin n) (a : Fin 4) (k : ℕ) (hk : k < 7) :
    g.numberList.getD (1 + (7 * (4 * t.val + a.val) + k)) 0 =
      (PartialGluing.faceEntry (g.toPartialGluing.pairing (t, a))).getD k 0 := by
  rw [numberList, add_comm 1, List.getD_cons_succ,
    show 7 * (4 * t.val + a.val) + k = 28 * t.val + (7 * a.val + k) by ring,
    getD_flatMap_block _ 28
      (fun t => by simp [List.length_flatMap, PartialGluing.faceEntry, toPartialGluing])
      _ t (by simp) _ (by omega),
    getD_flatMap_block _ 7 (fun a => by simp [PartialGluing.faceEntry, toPartialGluing])
      _ a (by simp) _ hk]
  simp

theorem partnerAt_numberList (t : Fin n) (a : Fin 4) :
    partnerAt g.numberList t a = (g.partner (t, a)).1 := by
  rw [partnerAt, g.getD_numberList t a 1 (by norm_num)]
  rfl

theorem partnerFaceAt_numberList (t : Fin n) (a : Fin 4) :
    partnerFaceAt g.numberList t a = (g.partner (t, a)).2 := by
  rw [partnerFaceAt, g.getD_numberList t a 2 (by norm_num)]
  rfl

theorem imageAt_numberList (t : Fin n) (a b : Fin 4) :
    imageAt g.numberList t a b = g.vertexMap (t, a) b := by
  rw [imageAt, g.getD_numberList t a (3 + b) (by omega)]
  fin_cases b <;> rfl

/-- The check of the matching equations on lists is correct. -/
theorem isMatchingList_iff (x : Fin n × Fin 10 → ℕ) :
    isMatchingList g.numberList (coordinateList x) = true ↔
      SolvesAll g.matchingEquations x := by
  simp only [isMatchingList, headI_numberList, allBelow_iff_forall_fin, beq_iff_eq,
    partnerAt_numberList, partnerFaceAt_numberList, imageAt_numberList,
    solvesAll_matchingEquations_iff, Prod.forall]
  simp only [← arcListSum_eq]

/-- The check for a single octagon among compatible pieces is correct. -/
theorem isOctagonalList_iff (x : Fin n × Fin 10 → ℕ) :
    isOctagonalList g.numberList (coordinateList x) = true ↔
      ∑ t, (x (t, 7) + x (t, 8) + x (t, 9)) = 1 ∧
        ∀ t (i j : Fin 10), 4 ≤ i.val → 4 ≤ j.val → i ≠ j → x (t, i) = 0 ∨ x (t, j) = 0 := by
  have hk : ∀ (t : Fin n) (k : Fin 10), coordAt (coordinateList x) t k.val = x (t, k) :=
    fun t k => coordAt_coordinateList x t k
  simp only [isOctagonalList, headI_numberList, Bool.and_eq_true, beq_iff_eq,
    allBelow_iff_forall_fin, Bool.or_eq_true, sumBelow_eq_univ, Fin.sum_univ_three]
  refine and_congr ?_ (forall_congr' fun t => ⟨fun h i j hi hj hij => ?_, fun h i j => ?_⟩)
  · rw [← Finset.sum_congr rfl fun t _ => ?_]
    rw [← hk t 7, ← hk t 8, ← hk t 9]
    rfl
  · have := h ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩
    simp only [show 4 + (i.val - 4) = i.val by omega, show 4 + (j.val - 4) = j.val by omega, hk]
      at this
    exact this.resolve_left fun e => hij (Fin.ext (by omega))
  · rcases eq_or_ne (i : ℕ) j with e | e
    · exact Or.inl e
    · refine Or.inr ?_
      have hi := hk t ⟨4 + i.val, by omega⟩
      have hj := hk t ⟨4 + j.val, by omega⟩
      simp only at hi hj
      rw [hi, hj]
      exact h ⟨4 + i.val, by omega⟩ ⟨4 + j.val, by omega⟩ (by simp) (by simp)
        fun h' => e (by simpa [Fin.ext_iff] using h')

end TetrahedralGluing
