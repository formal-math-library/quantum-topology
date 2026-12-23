/-
Stacking of Temperley–Lieb diagrams and multiplication of their matrices on tensor powers.
-/
import Canon.Published3.TemperleyLieb.TensorMatrix
import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.Lemmas.TemperleyLieb.PairSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Matrices of stacked Temperley–Lieb diagrams

The matrices `Published3.TemperleyLieb.tensorMatrix` of crossingless diagrams multiply when the
diagrams are stacked, up to the value of the closed loops.

* `Published3.TemperleyLieb.diagram_induction`: every diagram is built from identity diagrams by
  single caps added below and single cups added above.
* `Published3.TemperleyLieb.tensorMatrix_capAt_mul_tensorMatrix`: the case of one cap above any
  diagram, where the cap joins two arcs or closes a loop.
* `Published3.TemperleyLieb.tensorMatrix_mul`: the general case.
* `Published3.TemperleyLieb.tensorMatrix_tensor`: diagrams side by side have the tensor product of
  their matrices.
-/

namespace Published3.TemperleyLieb

open TemperleyLiebB Sum

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {E : GL ι R} {m n p j : ℕ}

/-- A product over `n + 2` places, with the places `j` and `j + 1` taken out. -/
theorem prod_skipTwo {M : Type*} [CommMonoid M] (hj : j ≤ n) (F : Fin (n + 2) → M) :
    ∏ k, F k = F ⟨j, by omega⟩ * F ⟨j + 1, by omega⟩ * ∏ i, F (skipTwo j i) := by
  rw [Fin.prod_univ_succAbove F ⟨j, by omega⟩,
    Fin.prod_univ_succAbove (fun i => F (Fin.succAbove ⟨j, by omega⟩ i)) ⟨j, by omega⟩, ← mul_assoc]
  have h1 : Fin.succAbove (⟨j, by omega⟩ : Fin (n + 2)) ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
    simp [Fin.succAbove]
  have h2 : ∀ i : Fin n, Fin.succAbove (⟨j, by omega⟩ : Fin (n + 2))
      (Fin.succAbove (⟨j, by omega⟩ : Fin (n + 1)) i) = skipTwo j i := by
    intro i
    apply Fin.ext
    rw [skipTwo_val]
    by_cases h : (i : ℕ) < j
    · simp [Fin.succAbove, Fin.lt_def, h]
    · have h' : ¬ (i : ℕ) + 1 < j := by omega
      simp [Fin.succAbove, Fin.lt_def, h, h']
  rw [h1]
  simp only [h2]

/-- The word of length `n + 2` with the letters `x` and `y` at the places `j` and `j + 1` and the
letters of `t` at the others. -/
def insertTwo {C : Type*} (j : ℕ) (x y : C) (t : Fin n → C) : Fin (n + 2) → C := fun k =>
  if k.val = j then x else if k.val = j + 1 then y
  else if h : k.val < j ∧ k.val < n then t ⟨k, h.2⟩
  else if h : k.val - 2 < n then t ⟨k - 2, h⟩ else x

theorem insertTwo_left {C : Type*} (hj : j ≤ n) (x y : C) (t : Fin n → C) :
    insertTwo j x y t ⟨j, by omega⟩ = x := by
  simp [insertTwo]

theorem insertTwo_right {C : Type*} (hj : j ≤ n) (x y : C) (t : Fin n → C) :
    insertTwo j x y t ⟨j + 1, by omega⟩ = y := by
  simp [insertTwo]

theorem insertTwo_skipTwo {C : Type*} (x y : C) (t : Fin n → C) (i : Fin n) :
    insertTwo j x y t (skipTwo j i) = t i := by
  unfold insertTwo
  rw [if_neg (skipTwo_ne_left j i), if_neg (skipTwo_ne_right j i)]
  have h1 := skipTwo_val j i
  have hi := i.isLt
  by_cases h : (i : ℕ) < j
  · rw [if_pos h] at h1
    rw [dif_pos ⟨by omega, by omega⟩]
    exact congrArg t (Fin.ext h1)
  · rw [if_neg h] at h1
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg t (Fin.ext (by simp [h1]))

/-- A word of length `n + 2` as its letters at `j` and `j + 1` and the word of the others. -/
def splitTwo (C : Type*) (hj : j ≤ n) : (Fin (n + 2) → C) ≃ C × C × (Fin n → C) where
  toFun u := (u ⟨j, by omega⟩, u ⟨j + 1, by omega⟩, u ∘ skipTwo j)
  invFun v := insertTwo j v.1 v.2.1 v.2.2
  left_inv u := by
    funext k
    rcases eq_or_eq_or_exists_skipTwo hj k with rfl | rfl | ⟨i, rfl⟩
    · exact insertTwo_left hj _ _ _
    · exact insertTwo_right hj _ _ _
    · exact insertTwo_skipTwo _ _ _ _
  right_inv v := by
    obtain ⟨x, y, t⟩ := v
    refine Prod.ext (insertTwo_left hj _ _ _) (Prod.ext (insertTwo_right hj _ _ _) ?_)
    funext i
    exact insertTwo_skipTwo _ _ _ _

/-- The matrix of a cap: it evaluates the letters at `j`, `j + 1` and keeps the others. -/
theorem tensorMatrix_capAt (hj : j ≤ n) (u : Fin (n + 2) → ι) (t : Fin n → ι) :
    tensorMatrix E (Diagram.capAt j hj) t u =
      if u ∘ skipTwo j = t then E (u ⟨j, by omega⟩) (u ⟨j + 1, by omega⟩) else 0 := by
  have h : ∀ i, (Diagram.capAt j hj).1 (inr i) = inl (skipTwo j i) := fun i => rfl
  have h1 : (Diagram.capAt j hj).1 (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩ :=
    capAtPartner_inl_left hj
  have h2 : (Diagram.capAt j hj).1 (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ :=
    capAtPartner_inl_right hj
  have h3 : ∀ i, (Diagram.capAt j hj).1 (inl (skipTwo j i)) = inr i :=
    fun i => capAtPartner_inl_skipTwo hj i
  rw [tensorMatrix, Fintype.prod_sum_type, prod_skipTwo hj]
  simp only [h, h1, h2, h3, arcFactor]
  rw [if_pos (by simp [Fin.lt_def]), if_neg (by simp [Fin.lt_def]), mul_one]
  by_cases hu : u ∘ skipTwo j = t
  · have h4 : ∏ i, (if u (skipTwo j i) = t i then (1 : R) else 0) = 1 :=
      Finset.prod_eq_one fun i _ => if_pos (congrFun hu i)
    rw [if_pos hu, h4, mul_one, mul_one]
  · rw [if_neg hu]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]

/-- A cap after a matrix. -/
theorem tensorMatrix_capAt_mul (hj : j ≤ n) {κ : Type*} (M : Matrix (Fin (n + 2) → ι) κ R)
    (t : Fin n → ι) (s : κ) :
    (tensorMatrix E (Diagram.capAt j hj) * M) t s =
      ∑ x, ∑ y, E x y * M (insertTwo j x y t) s := by
  rw [Matrix.mul_apply, ← (splitTwo ι hj).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, tensorMatrix_capAt, splitTwo, Equiv.coe_fn_symm_mk,
    insertTwo_left hj, insertTwo_right hj]
  have h : ∀ (x y : ι) (t' : Fin n → ι), insertTwo j x y t' ∘ skipTwo j = t' :=
    fun x y t' => funext fun i => insertTwo_skipTwo x y t' i
  simp [h]

/-- A product over the points of a strip with `n + 2` top points, with the top points `j` and
`j + 1` taken out. -/
theorem prod_sumMap_skipTwo {M : Type*} [CommMonoid M] (hj : j ≤ n)
    (F : Fin m ⊕ Fin (n + 2) → M) :
    ∏ w, F w = F (inr ⟨j, by omega⟩) * F (inr ⟨j + 1, by omega⟩) *
      ∏ z : Fin m ⊕ Fin n, F (Sum.map id (skipTwo j) z) := by
  rw [Fintype.prod_sum_type, prod_skipTwo hj, Fintype.prod_sum_type]
  simp only [Sum.map_inl, Sum.map_inr, id]
  rw [mul_left_comm]

/-- A product with two different places taken out. -/
theorem prod_eq_mul_mul_prod_sdiff {M κ : Type*} [CommMonoid M] [Fintype κ] [DecidableEq κ]
    {x y : κ} (h : x ≠ y) (F : κ → M) :
    ∏ z, F z = F x * F y * ∏ z ∈ Finset.univ \ {x, y}, F z := by
  rw [← Finset.prod_sdiff (Finset.subset_univ {x, y}), Finset.prod_pair h, mul_comm]

/-- `skipTwo` keeps the order. -/
theorem skipTwo_lt_skipTwo_iff (i i' : Fin n) :
    (skipTwo j i : Fin (n + 2)) < skipTwo j i' ↔ i < i' := by
  rw [Fin.lt_def, Fin.lt_def, skipTwo_val, skipTwo_val]
  split_ifs <;> omega

/-- The factor of an arc does not see the two new letters. -/
theorem arcFactor_insertTwo (s : Fin m → ι) (t : Fin n → ι) (x y : ι) (z w : Fin m ⊕ Fin n) :
    arcFactor E s (insertTwo j x y t) (Sum.map id (skipTwo j) z) (Sum.map id (skipTwo j) w) =
      arcFactor E s t z w := by
  rcases z with z | z <;> rcases w with w | w <;>
    simp [arcFactor, insertTwo_skipTwo, skipTwo_lt_skipTwo_iff]

/-- The factors of an arc from the point `z` to a new top point at `j` or `j + 1` that carries the
letter `u`. -/
def endFactor (E : GL ι R) (j : ℕ) (s : Fin m → ι) (t : Fin n → ι) (u : ι) : Fin m ⊕ Fin n → R
  | inl i => if s i = u then 1 else 0
  | inr k => if (k : ℕ) < j then E⁻¹ (t k) u else E⁻¹ u (t k)

/-- The factors of an arc that ends at the place `j`. -/
theorem arcFactor_mul_left (hj : j ≤ n) (s : Fin m → ι) (t : Fin n → ι) (x y : ι)
    (z : Fin m ⊕ Fin n) :
    arcFactor E s (insertTwo j x y t) (inr ⟨j, by omega⟩) (Sum.map id (skipTwo j) z) *
      arcFactor E s (insertTwo j x y t) (Sum.map id (skipTwo j) z) (inr ⟨j, by omega⟩) =
      endFactor E j s t x z := by
  rcases z with i | k
  · simp only [arcFactor, Sum.map_inl, id, insertTwo_left hj, endFactor]
    split_ifs <;> simp
  · simp only [arcFactor, Sum.map_inr, insertTwo_left hj, insertTwo_skipTwo, endFactor, Fin.lt_def,
      skipTwo_val]
    split_ifs <;> first | omega | simp

/-- The factors of an arc that ends at the place `j + 1`. -/
theorem arcFactor_mul_right (hj : j ≤ n) (s : Fin m → ι) (t : Fin n → ι) (x y : ι)
    (z : Fin m ⊕ Fin n) :
    arcFactor E s (insertTwo j x y t) (inr ⟨j + 1, by omega⟩) (Sum.map id (skipTwo j) z) *
      arcFactor E s (insertTwo j x y t) (Sum.map id (skipTwo j) z) (inr ⟨j + 1, by omega⟩) =
      endFactor E j s t y z := by
  rcases z with i | k
  · simp only [arcFactor, Sum.map_inl, id, insertTwo_right hj, endFactor]
    split_ifs <;> simp
  · simp only [arcFactor, Sum.map_inr, insertTwo_right hj, insertTwo_skipTwo, endFactor, Fin.lt_def,
      skipTwo_val]
    split_ifs <;> first | omega | simp

/-- The zigzag relation. -/
theorem sum_mul_inv (x y : ι) : ∑ z, E x z * E⁻¹ z y = if x = y then 1 else 0 := by
  rw [← Matrix.one_apply, ← Matrix.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The other zigzag relation. -/
theorem sum_inv_mul (x y : ι) : ∑ z, E⁻¹ x z * E z y = if x = y then 1 else 0 := by
  rw [← Matrix.one_apply, ← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The form contracted with two columns, or two rows, of its inverse. -/
theorem sum_sum_mul_inv_inv (a b : ι) :
    ∑ x, ∑ y, E x y * (E⁻¹ x a * E⁻¹ y b) = E⁻¹ b a := by
  have h : ∀ x, ∑ y, E x y * (E⁻¹ x a * E⁻¹ y b) = E⁻¹ x a * if x = b then 1 else 0 := fun x => by
    rw [← sum_mul_inv (E := E) x b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [Finset.sum_congr rfl fun x _ => h x]
  simp

theorem sum_sum_mul_inv_inv' (a b : ι) :
    ∑ x, ∑ y, E x y * (E⁻¹ a x * E⁻¹ b y) = E⁻¹ b a := by
  have h : ∀ y, ∑ x, E x y * (E⁻¹ a x * E⁻¹ b y) = E⁻¹ b y * if a = y then 1 else 0 := fun y => by
    rw [← sum_inv_mul (E := E) a y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => h x]
  simp

theorem sum_sum_mul_inv_inv'' (a b : ι) :
    ∑ x, ∑ y, E x y * (E⁻¹ a x * E⁻¹ y b) = E⁻¹ a b := by
  have h : ∀ x, ∑ y, E x y * (E⁻¹ a x * E⁻¹ y b) = E⁻¹ a x * if x = b then 1 else 0 := fun x => by
    rw [← sum_mul_inv (E := E) x b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _
  rw [Finset.sum_congr rfl fun x _ => h x]
  simp

/-- Joining two arcs of a crossingless diagram at neighbouring top points `j`, `j + 1` by the form
gives the factors of the joined arc. -/
theorem sum_endFactor (hj : j ≤ n) {f : Fin m ⊕ Fin (n + 2) → Fin m ⊕ Fin (n + 2)}
    (hf : IsDiagram f) {x x' : Fin m ⊕ Fin n}
    (hx : f (inr ⟨j, by omega⟩) = Sum.map id (skipTwo j) x)
    (hx' : f (inr ⟨j + 1, by omega⟩) = Sum.map id (skipTwo j) x') (s : Fin m → ι) (t : Fin n → ι) :
    ∑ u, ∑ v, E u v * (endFactor E j s t u x * endFactor E j s t v x') =
      arcFactor E s t x x' * arcFactor E s t x' x := by
  have hy : f (Sum.map id (skipTwo j) x) = inr ⟨j, by omega⟩ := by rw [← hx, hf.1]
  have hy' : f (Sum.map id (skipTwo j) x') = inr ⟨j + 1, by omega⟩ := by rw [← hx', hf.1]
  have hne : x ≠ x' := fun e => by
    rw [e, hy'] at hy
    simpa using congrArg Fin.val (inr_injective hy)
  have key : ∀ v w, ¬ (boundaryPos v < boundaryPos w ∧ boundaryPos w < boundaryPos (f v) ∧
      boundaryPos (f v) < boundaryPos (f w)) := fun v w h => hf.2.2 v w h.1 h.2.1 h.2.2
  have p1 := key (Sum.map id (skipTwo j) x') (Sum.map id (skipTwo j) x)
  have p2 := key (inr ⟨j + 1, by omega⟩) (inr ⟨j, by omega⟩)
  have p3 := key (Sum.map id (skipTwo j) x) (inr ⟨j + 1, by omega⟩)
  have p4 := key (Sum.map id (skipTwo j) x') (inr ⟨j, by omega⟩)
  have p5 := key (Sum.map id (skipTwo j) x) (Sum.map id (skipTwo j) x')
  rw [hy, hy'] at p1
  rw [hx, hx'] at p2
  rw [hy, hx'] at p3
  rw [hy', hx] at p4
  rw [hy, hy'] at p5
  clear key hx hx' hy hy' hf
  rcases x with i | k <;> rcases x' with i' | k' <;>
    simp only [Sum.map_inl, Sum.map_inr, id, boundaryPos_inl, boundaryPos_inr, skipTwo_val]
      at p1 p2 p3 p4 p5
  · have h : i < i' := by
      have : (i : ℕ) ≠ i' := fun e => hne (congrArg inl (Fin.ext e))
      rw [Fin.lt_def]
      omega
    simp [endFactor, arcFactor, h, h.not_gt]
  · have h : ¬ (k' : ℕ) < j := by
      intro h
      rw [if_pos h] at p3
      omega
    have h1 : ∀ u, ∑ v, E u v * ((if s i = u then 1 else 0) * E⁻¹ v (t k')) =
        (if s i = u then 1 else 0) * if u = t k' then 1 else 0 := fun u => by
      rw [← sum_mul_inv (E := E) u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => mul_left_comm _ _ _
    simp only [endFactor, arcFactor, h, if_false]
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_eq_single (s i)
      (fun v _ hv => by rw [if_neg hv.symm, zero_mul]) fun hv => absurd (Finset.mem_univ _) hv,
      if_pos rfl, one_mul]
    split_ifs <;> simp
  · have h : (k : ℕ) < j := by
      by_contra h
      rw [if_neg h] at p1 p2 p3 p4 p5
      omega
    have h1 : ∀ u, ∑ v, E u v * (E⁻¹ (t k) u * if s i' = v then 1 else 0) =
        E⁻¹ (t k) u * E u (s i') := fun u => by
      rw [Finset.sum_eq_single (s i') (fun v _ hv => by rw [if_neg hv.symm, mul_zero, mul_zero])
        (fun hv => absurd (Finset.mem_univ _) hv), if_pos rfl, mul_one, mul_comm]
    simp only [endFactor, arcFactor, h, if_true]
    rw [Finset.sum_congr rfl fun u _ => h1 u, sum_inv_mul]
    simp only [eq_comm]
    split_ifs <;> simp
  · have hk : (k : ℕ) ≠ k' := fun e => hne (congrArg inr (Fin.ext e))
    have hk' := k'.isLt
    have hk'' := k.isLt
    by_cases h : (k : ℕ) < j <;> by_cases h' : (k' : ℕ) < j <;>
      simp only [h, h', if_true, if_false] at p1 p2 p3 p4 p5
    · have h1 : k' < k := by
        rw [Fin.lt_def]
        omega
      simp only [endFactor, arcFactor, h, h', h1, h1.not_gt, if_true, if_false, one_mul]
      exact sum_sum_mul_inv_inv' _ _
    · have h1 : k < k' := by
        rw [Fin.lt_def]
        omega
      simp only [endFactor, arcFactor, h, h', h1, h1.not_gt, if_true, if_false, mul_one]
      exact sum_sum_mul_inv_inv'' _ _
    · omega
    · have h1 : k' < k := by
        rw [Fin.lt_def]
        omega
      simp only [endFactor, arcFactor, h, h', h1, h1.not_gt, if_true, if_false, one_mul]
      exact sum_sum_mul_inv_inv _ _

/-- A cap stacked on a diagram. -/
theorem tensorMatrix_capAt_mul_tensorMatrix (hj : j ≤ n) (a : Diagram m (n + 2)) :
    tensorMatrix E (Diagram.capAt j hj) * tensorMatrix E a =
      loopValue E ^ a.loops (Diagram.capAt j hj) •
        tensorMatrix E (a.comp (Diagram.capAt j hj)) := by
  obtain ⟨g, hg, hstack⟩ := exists_stack_capAtPartner hj a.isPairing
  have e1 : (a.comp (Diagram.capAt j hj)).1 = g := congrArg Prod.fst hstack
  have e2 : a.loops (Diagram.capAt j hj) =
    if a.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩ then 1 else 0 := congrArg Prod.snd hstack
  have hinv := a.2.1
  have hne : (inr ⟨j, by omega⟩ : Fin m ⊕ Fin (n + 2)) ≠ inr ⟨j + 1, by omega⟩ := fun e => by
    simpa using congrArg Fin.val (inr_injective e)
  have hag : ∀ z : Fin m ⊕ Fin n, a.1 (Sum.map id (skipTwo j) z) ≠ inr ⟨j, by omega⟩ →
      a.1 (Sum.map id (skipTwo j) z) ≠ inr ⟨j + 1, by omega⟩ →
      a.1 (Sum.map id (skipTwo j) z) = Sum.map id (skipTwo j) (g z) := fun z h h' => by
    rw [hg, splice_of_ne (sumMap_skipTwo_ne_left hj z) (sumMap_skipTwo_ne_right hj z) h h']
  ext t s
  rw [tensorMatrix_capAt_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [tensorMatrix, e1, e2]
  by_cases hl : a.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩
  · have hl' : a.1 (inr ⟨j + 1, by omega⟩) = inr ⟨j, by omega⟩ := by rw [← hl, hinv]
    have hrest : ∀ (x y : ι) (z : Fin m ⊕ Fin n), arcFactor E s (insertTwo j x y t)
        (Sum.map id (skipTwo j) z) (a.1 (Sum.map id (skipTwo j) z)) =
          arcFactor E s t z (g z) := fun x y z => by
      rw [hag z, arcFactor_insertTwo]
      · intro h
        rw [← h, hinv] at hl
        exact sumMap_skipTwo_ne_right hj z hl
      · intro h
        rw [← h, hinv] at hl'
        exact sumMap_skipTwo_ne_left hj z hl'
    rw [if_pos hl, pow_one, loopValue, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [prod_sumMap_skipTwo hj, hl, hl', Finset.prod_congr rfl fun z _ => hrest x y z, mul_assoc,
      mul_assoc]
    congr 1
    simp only [arcFactor, insertTwo_left hj, insertTwo_right hj]
    rw [if_pos (by simp [Fin.lt_def]), if_neg (by simp [Fin.lt_def]), one_mul]
  · have hl' : a.1 (inr ⟨j + 1, by omega⟩) ≠ inr ⟨j, by omega⟩ := fun h => hl (by rw [← h, hinv])
    have hfix := a.2.2.1
    obtain ⟨x₀, hx⟩ : ∃ x₀, a.1 (inr ⟨j, by omega⟩) = Sum.map id (skipTwo j) x₀ := by
      rcases sumMap_skipTwo_cases hj (a.1 (inr ⟨j, by omega⟩)) with h | h | h
      · exact absurd h (hfix _)
      · exact absurd h hl
      · exact h
    obtain ⟨x₁, hx'⟩ : ∃ x₁, a.1 (inr ⟨j + 1, by omega⟩) = Sum.map id (skipTwo j) x₁ := by
      rcases sumMap_skipTwo_cases hj (a.1 (inr ⟨j + 1, by omega⟩)) with h | h | h
      · exact absurd h hl'
      · exact absurd h (hfix _)
      · exact h
    have hy : a.1 (Sum.map id (skipTwo j) x₀) = inr ⟨j, by omega⟩ := by rw [← hx, hinv]
    have hy' : a.1 (Sum.map id (skipTwo j) x₁) = inr ⟨j + 1, by omega⟩ := by rw [← hx', hinv]
    have h01 : x₀ ≠ x₁ := fun e => hne (by rw [← hy, ← hy', e])
    have hg0 : g x₀ = x₁ := sumMap_skipTwo_injective (j := j) (by
      rw [hg, ← hx', ← hx, splice_apply_left hinv (hfix _) hl])
    have hg1 : g x₁ = x₀ := sumMap_skipTwo_injective (j := j) (by
      rw [hg, ← hx', ← hx, splice_apply_right hinv (hfix _) hl' hne])
    rw [if_neg hl, pow_zero, one_mul, prod_eq_mul_mul_prod_sdiff h01, hg0, hg1,
      ← sum_endFactor hj a.2 hx hx', Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc]
    congr 1
    rw [prod_sumMap_skipTwo hj, prod_eq_mul_mul_prod_sdiff h01, hx, hx', hy, hy',
      ← arcFactor_mul_left hj s t x y x₀, ← arcFactor_mul_right hj s t x y x₁]
    have hrest : ∏ z ∈ Finset.univ \ {x₀, x₁}, arcFactor E s (insertTwo j x y t)
        (Sum.map id (skipTwo j) z) (a.1 (Sum.map id (skipTwo j) z)) =
          ∏ z ∈ Finset.univ \ {x₀, x₁}, arcFactor E s t z (g z) := by
      refine Finset.prod_congr rfl fun z hz => ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or] at hz
      rw [hag z, arcFactor_insertTwo]
      · intro h
        exact hz.1 (sumMap_skipTwo_injective (j := j) (by rw [← hx, ← h, hinv]))
      · intro h
        exact hz.2 (sumMap_skipTwo_injective (j := j) (by rw [← hx', ← h, hinv]))
    rw [hrest]
    ring

/-- The factor of an arc in the reflected diagram. -/
theorem arcFactor_swap (s : Fin n → ι) (t : Fin m → ι) (y z : Fin m ⊕ Fin n) :
    arcFactor E s t (Sum.swap y) (Sum.swap z) = arcFactor E⁻¹ t s y z := by
  rcases y with y | y <;> rcases z with z | z <;> simp [arcFactor, eq_comm]

/-- The matrix of the reflected diagram is the transpose, for the inverse form. -/
theorem tensorMatrix_flip (d : Diagram m n) :
    tensorMatrix E d.flip = (tensorMatrix E⁻¹ d).transpose := by
  ext t s
  refine Fintype.prod_equiv (Equiv.sumComm _ _) _ _ fun x => ?_
  rw [Equiv.sumComm_apply, ← arcFactor_swap, Sum.swap_swap]
  rfl

/-- The loop value of the inverse form. -/
theorem loopValue_inv : loopValue E⁻¹ = loopValue E := by
  simp only [loopValue, inv_inv, mul_comm]

/-- A diagram stacked on a cap. -/
theorem tensorMatrix_capAt_comp (hj : j ≤ n) (b : Diagram n p) :
    tensorMatrix E ((Diagram.capAt j hj).comp b) =
      tensorMatrix E b * tensorMatrix E (Diagram.capAt j hj) := by
  obtain ⟨h1, h2, -⟩ := capAtPartner_stack_spec hj b.isPairing
  have h1' : (stack (capAtPartner j hj) b.1).1 (inl ⟨j + 1, by omega⟩) = inl ⟨j, by omega⟩ := by
    rw [← h1]
    exact ((Diagram.capAt j hj).comp b).2.1 _
  ext t s
  have e : (tensorMatrix E b * tensorMatrix E (Diagram.capAt j hj)) t s =
      tensorMatrix E b t (s ∘ skipTwo j) * E (s ⟨j, by omega⟩) (s ⟨j + 1, by omega⟩) := by
    rw [Matrix.mul_apply]
    simp only [tensorMatrix_capAt]
    rw [Finset.sum_eq_single (s ∘ skipTwo j) (fun r _ hr => by rw [if_neg hr.symm, mul_zero])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  rw [e]
  simp only [tensorMatrix]
  have e3 : ((Diagram.capAt j hj).comp b).1 = (stack (capAtPartner j hj) b.1).1 := rfl
  rw [e3, Fintype.prod_sum_type, prod_skipTwo hj, h1, h1', mul_assoc]
  have h3 : ∀ z : Fin n ⊕ Fin p, arcFactor E s t (Sum.map (skipTwo j) id z)
      ((stack (capAtPartner j hj) b.1).1 (Sum.map (skipTwo j) id z)) =
        arcFactor E (s ∘ skipTwo j) t z (b.1 z) := fun z => by
    rw [h2]
    rcases z with z | z <;> rcases b.1 _ with w | w <;>
      simp [arcFactor, skipTwo_lt_skipTwo_iff]
  have h4 := Fintype.prod_congr _ _ h3
  rw [Fintype.prod_sum_type] at h4
  simp only [Sum.map_inl, Sum.map_inr, id] at h4
  rw [h4, mul_comm]
  congr 1
  simp only [arcFactor]
  rw [if_pos (by simp [Fin.lt_def]), if_neg (by simp [Fin.lt_def]), mul_one]

/-- A cup stacked on a diagram. -/
theorem tensorMatrix_comp_cupAt (hj : j ≤ n) (a : Diagram m n) :
    tensorMatrix E (a.comp (Diagram.cupAt j hj)) =
      tensorMatrix E (Diagram.cupAt j hj) * tensorMatrix E a := by
  have h := congrArg Matrix.transpose (tensorMatrix_capAt_comp (E := E⁻¹) hj a.flip)
  rw [Matrix.transpose_mul] at h
  have h1 := tensorMatrix_flip (E := E) ((Diagram.capAt j hj).comp a.flip)
  have h2 := tensorMatrix_flip (E := E) (Diagram.capAt j hj)
  have h3 := tensorMatrix_flip (E := E) a.flip
  rw [Diagram.flip_comp, Diagram.flip_flip] at h1
  rw [Diagram.flip_flip] at h3
  rw [← h1, ← h2, ← h3] at h
  exact h

/-- The identity diagram. -/
theorem tensorMatrix_id : tensorMatrix E (Diagram.id n) = 1 := by
  ext t s
  rw [tensorMatrix, Fintype.prod_sum_type, Matrix.one_apply]
  have h : ∀ i : Fin n, (Diagram.id n).1 (inl i) = inr i := fun _ => rfl
  have h' : ∀ i : Fin n, (Diagram.id n).1 (inr i) = inl i := fun _ => rfl
  simp only [h, h', arcFactor]
  by_cases hts : t = s
  · subst hts
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hts
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi.symm), zero_mul, if_neg hts]

/-- A diagram with an arc between the neighbouring bottom points `j`, `j + 1` is a diagram stacked
on a cap. -/
theorem exists_capAt_comp (hj : j ≤ n) (d : Diagram (n + 2) p)
    (h : d.1 (inl ⟨j, by omega⟩) = inl ⟨j + 1, by omega⟩) :
    ∃ b : Diagram n p, d = (Diagram.capAt j hj).comp b :=
  ⟨(Diagram.cupAt j hj).comp d, by
    rw [← Diagram.comp_assoc, (Diagram.capAt_comp_cupAt j hj).1,
      Diagram.cupCap_comp_of_bottom_arc j _ d h]⟩

/-- A diagram with an arc between the neighbouring top points `j`, `j + 1` is a cup stacked on a
diagram. -/
theorem exists_comp_cupAt (hj : j ≤ n) (d : Diagram m (n + 2))
    (h : d.1 (inr ⟨j, by omega⟩) = inr ⟨j + 1, by omega⟩) :
    ∃ b : Diagram m n, d = b.comp (Diagram.cupAt j hj) :=
  ⟨d.comp (Diagram.capAt j hj), by
    rw [Diagram.comp_assoc, (Diagram.capAt_comp_cupAt j hj).1,
      Diagram.comp_cupCap_of_top_arc j _ d h]⟩

/-- No loop is closed by a diagram above a cap. -/
theorem loops_capAt (hj : j ≤ n) (b : Diagram n p) : (Diagram.capAt j hj).loops b = 0 :=
  (capAtPartner_stack_spec hj b.isPairing).2.2

/-- No loop is closed by a cup above a diagram. -/
theorem loops_cupAt (hj : j ≤ n) (a : Diagram m n) : a.loops (Diagram.cupAt j hj) = 0 := by
  rw [← Diagram.loops_flip, Diagram.cupAt, Diagram.flip_flip, loops_capAt]

/-- Every diagram is built from the identities by caps below and cups above. -/
theorem diagram_induction {P : ∀ m n, Diagram m n → Prop} (id : ∀ n, P n n (Diagram.id n))
    (cap : ∀ (j n p : ℕ) (hj : j ≤ n) (b : Diagram n p), P n p b →
      P (n + 2) p ((Diagram.capAt j hj).comp b))
    (cup : ∀ (j m n : ℕ) (hj : j ≤ n) (a : Diagram m n), P m n a →
      P m (n + 2) (a.comp (Diagram.cupAt j hj))) {m n : ℕ} (d : Diagram m n) : P m n d := by
  induction h : m + n using Nat.strong_induction_on generalizing m n with
  | _ N ih =>
    by_cases h1 : ∃ a a', d.1 (inl a) = inl a'
    · obtain ⟨a, a', ha⟩ := h1
      obtain ⟨j, hj, hd⟩ := d.2.exists_inl_succ ha
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      obtain ⟨b, rfl⟩ := exists_capAt_comp (Nat.le_of_lt_succ (by omega)) d hd
      exact cap _ _ _ _ _ (ih (m + n) (by omega) b rfl)
    by_cases h2 : ∃ a a', d.1 (inr a) = inr a'
    · obtain ⟨a, a', ha⟩ := h2
      obtain ⟨j, hj, hd⟩ := d.2.exists_inr_succ ha
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      obtain ⟨b, rfl⟩ := exists_comp_cupAt (Nat.le_of_lt_succ (by omega)) d hd
      exact cup _ _ _ _ _ (ih (m + n) (by omega) b rfl)
    obtain rfl : m = n := le_antisymm
      (not_lt.1 fun hlt => h1 (exists_inl_inl_of_lt d.2.1 hlt))
      (not_lt.1 fun hlt => h2 (exists_inr_inr_of_lt d.2.1 hlt))
    obtain rfl : d = Diagram.id m :=
      Diagram.ext (d.2.eq_idPartner fun a a' e => h1 ⟨a, a', e⟩)
    exact id m

/-- Stacking diagrams multiplies their matrices, up to the value of the loops. -/
theorem tensorMatrix_mul (a : Diagram m n) (b : Diagram n p) :
    tensorMatrix E b * tensorMatrix E a =
      loopValue E ^ a.loops b • tensorMatrix E (a.comp b) := by
  induction b using diagram_induction generalizing m with
  | id n =>
    rw [tensorMatrix_id, Matrix.one_mul, Diagram.comp_id, Diagram.loops_id_right, pow_zero,
      one_smul]
  | cap j n p hj b ih =>
    have h := Diagram.loops_assoc a (Diagram.capAt j hj) b
    rw [loops_capAt, zero_add] at h
    rw [tensorMatrix_capAt_comp, Matrix.mul_assoc, tensorMatrix_capAt_mul_tensorMatrix,
      Matrix.mul_smul, ih, smul_smul, ← pow_add, h, Diagram.comp_assoc]
  | cup j n p hj b ih =>
    have h := Diagram.loops_assoc a b (Diagram.cupAt j hj)
    rw [loops_cupAt, loops_cupAt, zero_add, add_zero] at h
    rw [tensorMatrix_comp_cupAt, Matrix.mul_assoc, ih, Matrix.mul_smul, ← tensorMatrix_comp_cupAt,
      Diagram.comp_assoc, h]

/-- The matrix of a cup: its letters at `j`, `j + 1` carry the coefficients of the dual tensor. -/
theorem tensorMatrix_cupAt (hj : j ≤ n) (t : Fin (n + 2) → ι) (s : Fin n → ι) :
    tensorMatrix E (Diagram.cupAt j hj) t s =
      if t ∘ skipTwo j = s then E⁻¹ (t ⟨j, by omega⟩) (t ⟨j + 1, by omega⟩) else 0 := by
  rw [Diagram.cupAt, tensorMatrix_flip, Matrix.transpose_apply, tensorMatrix_capAt]

/-- The generator at `j` contracts the letters at `j`, `j + 1` with the form and puts the dual
tensor in their place. -/
theorem tensorMatrix_cupCap_mulVec (hj : j ≤ n) (f : (Fin (n + 2) → ι) → R) (t : Fin (n + 2) → ι) :
    (tensorMatrix E (Diagram.cupCap j (Nat.add_lt_add_right (Nat.lt_succ_of_le hj) 1))).mulVec f t =
      E⁻¹ (t ⟨j, by omega⟩) (t ⟨j + 1, by omega⟩) *
        ∑ x, ∑ y, E x y * f (insertTwo j x y (t ∘ skipTwo j)) := by
  have h := tensorMatrix_capAt_mul (E := E) hj (Matrix.of fun u (_ : Unit) => f u)
    (t ∘ skipTwo j) ()
  rw [← (Diagram.capAt_comp_cupAt j hj).1, tensorMatrix_comp_cupAt, ← Matrix.mulVec_mulVec]
  simp only [Matrix.of_apply] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, tensorMatrix_cupAt]
  rw [Finset.sum_eq_single (t ∘ skipTwo j) (fun r _ hr => by rw [if_neg hr.symm, zero_mul])
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
  rfl

/-- Diagrams side by side have the tensor product of their matrices: letters are read off on the
left and on the right separately. -/
theorem tensorMatrix_tensor {m' n' : ℕ} (a : Diagram m n) (b : Diagram m' n') (s : Fin m → ι)
    (s' : Fin m' → ι) (t : Fin n → ι) (t' : Fin n' → ι) :
    tensorMatrix E (a.tensor b) (Fin.append t t') (Fin.append s s') =
      tensorMatrix E a t s * tensorMatrix E b t' s' := by
  have h1 : ∀ x y : Fin m ⊕ Fin n, arcFactor E (Fin.append s s') (Fin.append t t')
      (tensorEquiv m n m' n' (inl x)) (tensorEquiv m n m' n' (inl y)) = arcFactor E s t x y := by
    rintro (x | x) (y | y) <;>
      simp [arcFactor, tensorEquiv_inl_inl, tensorEquiv_inl_inr, Fin.lt_def, -Fin.val_fin_lt]
  have h2 : ∀ x y : Fin m' ⊕ Fin n', arcFactor E (Fin.append s s') (Fin.append t t')
      (tensorEquiv m n m' n' (inr x)) (tensorEquiv m n m' n' (inr y)) = arcFactor E s' t' x y := by
    rintro (x | x) (y | y) <;> simp [arcFactor, tensorEquiv_inr_inl, tensorEquiv_inr_inr]
  rw [tensorMatrix, ← (tensorEquiv m n m' n').prod_comp, Fintype.prod_sum_type]
  have h3 : (a.tensor b).1 = tensorPartner a.1 b.1 := rfl
  simp only [h3, tensorPartner_apply, Sum.map_inl, Sum.map_inr, h1, h2]
  rfl

end Published3.TemperleyLieb
