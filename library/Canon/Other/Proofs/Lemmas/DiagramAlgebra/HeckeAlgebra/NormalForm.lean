import Canon.Other.Proofs.DiagramAlgebra.HeckeAlgebra
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Normal form in the Iwahori-Hecke algebra of type A

We show that `HeckeAlgebra a b (n + 1)` is, through the standard inclusion, a free right module
over `HeckeAlgebra a b n` with basis the `n + 1` descending coset words
`T k * T (k + 1) * ⋯ * T (n - 1)`, `k ≤ n`. The proof lets the generators act on
`Fin (n + 1) → HeckeAlgebra a b n` by the rewriting rules for these words. It follows that the
algebra on `n` strands is free of rank `n !` and that the inclusions of the tower are injective.
-/

namespace Canon.HeckeAlgebra

variable {R : Type*} [CommRing R] {a b : R} {n : ℕ}

/-- An element with a property holds of everything as soon as it holds of scalars and generators
and is preserved by sums and products. -/
theorem induction_on {P : HeckeAlgebra a b n → Prop} (x : HeckeAlgebra a b n)
    (scalar : ∀ r, P (algebraMap R _ r)) (gen : ∀ i, P (T a b n i))
    (mul : ∀ x y, P x → P y → P (x * y)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (Rel a b n) x
  induction y using FreeAlgebra.induction with
  | grade0 r => simpa using scalar r
  | grade1 i => exact gen i
  | mul u v hu hv => simpa using mul _ _ hu hv
  | add u v hu hv => simpa using add _ _ hu hv

variable (a b n) in
/-- The generator with index `i`, extended by zero to all natural numbers. -/
noncomputable def gen (i : ℕ) : HeckeAlgebra a b n :=
  if h : i + 1 < n then T a b n ⟨i, by omega⟩ else 0

/-- Below the number of strands `gen` is the generator. -/
theorem gen_eq_T {i : ℕ} (h : i + 1 < n) : gen a b n i = T a b n ⟨i, by omega⟩ := dif_pos h

/-- A generator is the value of `gen` at its index. -/
theorem T_eq_gen (i : Fin (n - 1)) : T a b n i = gen a b n i := (gen_eq_T (by omega)).symm

/-- The extended generators satisfy the quadratic relation. -/
theorem gen_mul_self {i : ℕ} (h : i + 1 < n) :
    gen a b n i * gen a b n i = a • gen a b n i + b • 1 := by
  rw [gen_eq_T h, T_mul_self]

/-- Distant extended generators commute. -/
theorem gen_comm {i j : ℕ} (h : i + 1 < j ∨ j + 1 < i) :
    gen a b n i * gen a b n j = gen a b n j * gen a b n i := by
  by_cases hi : i + 1 < n
  · by_cases hj : j + 1 < n
    · rw [gen_eq_T hi, gen_eq_T hj]
      rcases h with h | h
      · exact T_comm h
      · exact (T_comm h).symm
    · simp [gen, hj]
  · simp [gen, hi]

/-- Adjacent extended generators satisfy the braid relation. -/
theorem gen_braid {i : ℕ} (h : i + 2 < n) :
    gen a b n i * gen a b n (i + 1) * gen a b n i =
      gen a b n (i + 1) * gen a b n i * gen a b n (i + 1) := by
  rw [gen_eq_T (by omega : i + 1 < n), gen_eq_T (by omega : i + 1 + 1 < n)]
  exact T_braid rfl

/-- The inclusion keeps the index of a generator. -/
theorem ofLE_gen {m : ℕ} (h : n ≤ m) {i : ℕ} (hi : i + 1 < n) :
    ofLE (a := a) (b := b) h (gen a b n i) = gen a b m i := by
  rw [gen_eq_T hi, gen_eq_T (hi.trans_le h), ofLE_T]
  rfl

variable (a b n) in
/-- The descending coset word starting with the generator of index `k`. -/
noncomputable def cosetWord (k : ℕ) : HeckeAlgebra a b (n + 1) :=
  ((List.range' k (n - k)).map (gen a b (n + 1))).prod

/-- The last coset word is empty. -/
theorem cosetWord_self : cosetWord a b n n = 1 := by simp [cosetWord]

/-- A coset word is its first generator followed by the next coset word. -/
theorem cosetWord_succ {k : ℕ} (h : k < n) :
    cosetWord a b n k = gen a b (n + 1) k * cosetWord a b n (k + 1) := by
  rw [cosetWord, cosetWord, show n - k = (n - (k + 1)) + 1 by omega, List.range'_succ,
    List.map_cons, List.prod_cons]

/-- A generator well below the start of a coset word commutes with it. -/
theorem gen_mul_cosetWord_of_lt {i k : ℕ} (h : i + 1 < k) :
    gen a b (n + 1) i * cosetWord a b n k = cosetWord a b n k * gen a b (n + 1) i := by
  refine (Commute.list_prod_right _ _ fun x hx ↦ ?_).eq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
  exact gen_comm (Or.inl (h.trans_le (List.mem_range'_1.1 hj).1))

/-- A generator above the start of a coset word passes through it with its index lowered by one. -/
theorem gen_mul_cosetWord_of_gt {i k : ℕ} (hk : k < i) (hi : i < n) :
    gen a b (n + 1) i * cosetWord a b n k = cosetWord a b n k * gen a b (n + 1) (i - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, i = k + 1 + d := ⟨i - (k + 1), by omega⟩
  induction d generalizing k with
  | zero =>
    rw [cosetWord_succ (by omega : k < n), cosetWord_succ (by omega : k + 1 < n)]
    simp only [Nat.add_zero, Nat.add_sub_cancel, ← mul_assoc]
    rw [← gen_braid (by omega), mul_assoc,
      gen_mul_cosetWord_of_lt (i := k) (k := k + 1 + 1) (by omega)]
    simp only [mul_assoc]
  | succ d ih =>
    rw [cosetWord_succ (by omega : k < n), ← mul_assoc, gen_comm (Or.inr (by omega)), mul_assoc,
      show k + 1 + (d + 1) = k + 1 + 1 + d by omega, ih (k := k + 1) (by omega) (by omega),
      mul_assoc]

variable (a b) in
/-- The action of the generator with index `i` on coordinate vectors for the coset words. -/
noncomputable def genAction (i : ℕ) (hi : i < n) :
    Module.End R (Fin (n + 1) → HeckeAlgebra a b n) where
  toFun v j :=
    if j.val = i then a • v ⟨i, by omega⟩ + v ⟨i + 1, by omega⟩
    else if j.val = i + 1 then b • v ⟨i, by omega⟩
    else if i + 1 < j.val then gen a b n i * v j
    else gen a b n (i - 1) * v j
  map_add' v w := funext fun j ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · rw [smul_add, add_add_add_comm]
    all_goals simp only [smul_add, mul_add]
  map_smul' r v := funext fun j ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm r]

/-- The coordinates of the image of a vector under a generator. -/
theorem genAction_apply {i : ℕ} (hi : i < n) (v : Fin (n + 1) → HeckeAlgebra a b n)
    (j : Fin (n + 1)) : genAction a b i hi v j =
      if j.val = i then a • v ⟨i, by omega⟩ + v ⟨i + 1, by omega⟩
      else if j.val = i + 1 then b • v ⟨i, by omega⟩
      else if i + 1 < j.val then gen a b n i * v j
      else gen a b n (i - 1) * v j := rfl

/-- The coordinate at `i` after the action of the generator with index `i`. -/
theorem genAction_apply_self {i : ℕ} (hi : i < n) (v : Fin (n + 1) → HeckeAlgebra a b n)
    {j : Fin (n + 1)} (h : j.val = i) :
    genAction a b i hi v j = a • v ⟨i, by omega⟩ + v ⟨i + 1, by omega⟩ := by
  rw [genAction_apply, if_pos h]

/-- The coordinate at `i + 1` after the action of the generator with index `i`. -/
theorem genAction_apply_succ {i : ℕ} (hi : i < n) (v : Fin (n + 1) → HeckeAlgebra a b n)
    {j : Fin (n + 1)} (h : j.val = i + 1) :
    genAction a b i hi v j = b • v ⟨i, by omega⟩ := by
  rw [genAction_apply, if_neg (by omega), if_pos h]

/-- Above `i + 1` the generator with index `i` multiplies the coordinates by itself. -/
theorem genAction_apply_of_lt {i : ℕ} (hi : i < n) (v : Fin (n + 1) → HeckeAlgebra a b n)
    {j : Fin (n + 1)} (h : i + 1 < j.val) :
    genAction a b i hi v j = gen a b n i * v j := by
  rw [genAction_apply, if_neg (by omega), if_neg (by omega), if_pos h]

/-- Below `i` the generator with index `i` multiplies the coordinates by the previous generator. -/
theorem genAction_apply_of_gt {i : ℕ} (hi : i < n) (v : Fin (n + 1) → HeckeAlgebra a b n)
    {j : Fin (n + 1)} (h : j.val < i) :
    genAction a b i hi v j = gen a b n (i - 1) * v j := by
  rw [genAction_apply, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The actions of the generators satisfy the quadratic relation. -/
theorem genAction_mul_self {i : ℕ} (hi : i < n) :
    genAction a b i hi * genAction a b i hi = a • genAction a b i hi + b • 1 := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, Module.End.one_apply]
  obtain h | h | h | h : j.val = i ∨ j.val = i + 1 ∨ i + 1 < j.val ∨ j.val < i := by omega
  · rw [show j = ⟨i, by omega⟩ from Fin.ext h, genAction_apply_self hi _ rfl,
      genAction_apply_self hi v rfl,
      genAction_apply_succ hi v rfl]
  · rw [show j = ⟨i + 1, by omega⟩ from Fin.ext h, genAction_apply_succ hi _ rfl,
      genAction_apply_self hi v rfl,
      genAction_apply_succ hi v rfl]
    module
  · simp only [genAction_apply_of_lt hi _ h, ← mul_assoc]
    rw [gen_mul_self (by omega), add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  · simp only [genAction_apply_of_gt hi _ h, ← mul_assoc]
    rw [gen_mul_self (by omega), add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- The actions of distant generators commute. -/
theorem genAction_comm {i j : ℕ} (hi : i < n) (hj : j < n) (h : i + 1 < j) :
    genAction a b i hi * genAction a b j hj = genAction a b j hj * genAction a b i hi := by
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  simp only [Module.End.mul_apply]
  rw [genAction_apply hi _ k, genAction_apply hj (genAction a b i hi v) k]
  split_ifs
  all_goals try omega
  all_goals simp (discharger := first | rfl | omega | (dsimp only; omega)) only
    [genAction_apply_self, genAction_apply_succ, genAction_apply_of_lt, genAction_apply_of_gt]
  all_goals simp only [mul_add, mul_smul_comm, ← mul_assoc]
  all_goals
    first
      | module
      | rw [gen_comm (Or.inl (by omega))]

/-- The actions of adjacent generators satisfy the braid relation. -/
theorem genAction_braid {i : ℕ} (hi : i + 1 < n) :
    genAction a b i (by omega) * genAction a b (i + 1) hi * genAction a b i (by omega) =
      genAction a b (i + 1) hi * genAction a b i (by omega) * genAction a b (i + 1) hi := by
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  simp only [Module.End.mul_apply]
  obtain h | h | h | h | h : k.val < i ∨ k.val = i ∨ k.val = i + 1 ∨ k.val = i + 1 + 1 ∨
      i + 1 + 1 < k.val := by omega
  all_goals simp (discharger := first | rfl | omega | (dsimp only; omega)) only
    [genAction_apply_self, genAction_apply_succ, genAction_apply_of_lt, genAction_apply_of_gt]
  all_goals simp only [mul_add, mul_smul_comm, smul_add, ← mul_assoc, Nat.add_sub_cancel]
  all_goals
    first
      | module
      | rw [gen_braid (i := i) (by omega)]
      | (rw [gen_mul_self (by omega)]
         simp only [add_mul, smul_mul_assoc, one_mul, smul_add]
         module)
      | (obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
         simp only [Nat.add_sub_cancel]
         rw [gen_braid (i := m) (by omega)])

variable (a b n) in
/-- The representation on coordinate vectors for the coset words. -/
noncomputable def cosetAction :
    HeckeAlgebra a b (n + 1) →ₐ[R] Module.End R (Fin (n + 1) → HeckeAlgebra a b n) :=
  lift (fun i ↦ genAction a b i.val i.isLt) (fun _ ↦ genAction_mul_self _)
    (fun _ _ h ↦ genAction_comm _ _ h) fun i j h ↦ by
      obtain ⟨j, hj⟩ := j
      obtain rfl : i.val + 1 = j := h
      exact genAction_braid hj

/-- A generator acts by `genAction`. -/
theorem cosetAction_gen {i : ℕ} (hi : i < n) :
    cosetAction a b n (gen a b (n + 1) i) = genAction a b i hi := by
  rw [gen_eq_T (Nat.succ_lt_succ hi)]
  exact lift_T _ _ _ _ _

variable (a b n) in
/-- The element of the algebra with given coordinates for the coset words. -/
noncomputable def ofCoords :
    (Fin (n + 1) → HeckeAlgebra a b n) →ₗ[R] HeckeAlgebra a b (n + 1) :=
  ∑ k : Fin (n + 1), (LinearMap.mulLeft R (cosetWord a b n k.val)).comp
    ((ofLE n.le_succ).toLinearMap.comp (LinearMap.proj k))

/-- The element with given coordinates is the sum of the coset words times them. -/
theorem ofCoords_apply (v : Fin (n + 1) → HeckeAlgebra a b n) :
    ofCoords a b n v = ∑ k, cosetWord a b n k.val * ofLE n.le_succ (v k) := by
  simp [ofCoords]

/-- A single coordinate gives a multiple of one coset word. -/
theorem ofCoords_single (k : Fin (n + 1)) (x : HeckeAlgebra a b n) :
    ofCoords a b n (Pi.single k x) = cosetWord a b n k.val * ofLE n.le_succ x := by
  rw [ofCoords_apply, Finset.sum_eq_single k] <;> simp +contextual [Pi.single_eq_of_ne]

/-- The action of a generator on coordinates is left multiplication by it. -/
theorem ofCoords_genAction {i : ℕ} (hi : i < n) (v : Fin (n + 1) → HeckeAlgebra a b n) :
    ofCoords a b n (genAction a b i hi v) = gen a b (n + 1) i * ofCoords a b n v := by
  suffices h : ∀ k x, ofCoords a b n (genAction a b i hi (Pi.single k x)) =
      gen a b (n + 1) i * ofCoords a b n (Pi.single k x) by
    rw [← Finset.univ_sum_single v]
    simp only [map_sum, Finset.mul_sum, h]
  intro k x
  rw [ofCoords_single, ← mul_assoc]
  rcases lt_trichotomy (i + 1) k.val with hk | hk | hk
  · have : genAction a b i hi (Pi.single k x) = Pi.single k (gen a b n i * x) := by
      funext j
      simp only [genAction_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    rw [this, ofCoords_single, gen_mul_cosetWord_of_lt hk, map_mul,
      ofLE_gen _ (by omega), mul_assoc]
  · have : genAction a b i hi (Pi.single k x) = Pi.single ⟨i, by omega⟩ x := by
      funext j
      simp only [genAction_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> first | omega | simp
    rw [this, ofCoords_single, ← hk, ← cosetWord_succ hi]
  · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with he | he
    · have : genAction a b i hi (Pi.single k x) =
          Pi.single k (a • x) + Pi.single ⟨i + 1, by omega⟩ (b • x) := by
        funext j
        simp only [genAction_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      rw [this, map_add, ofCoords_single, ofCoords_single, he, cosetWord_succ hi, ← mul_assoc,
        gen_mul_self (by omega)]
      simp only [map_smul, add_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc]
    · have : genAction a b i hi (Pi.single k x) = Pi.single k (gen a b n (i - 1) * x) := by
        funext j
        simp only [genAction_apply, Pi.single_apply, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      rw [this, ofCoords_single, gen_mul_cosetWord_of_gt he hi, map_mul,
        ofLE_gen _ (by omega), mul_assoc]

/-- The action on coordinates is left multiplication. -/
theorem ofCoords_cosetAction (h : HeckeAlgebra a b (n + 1))
    (v : Fin (n + 1) → HeckeAlgebra a b n) :
    ofCoords a b n (cosetAction a b n h v) = h * ofCoords a b n v := by
  induction h using induction_on generalizing v with
  | scalar r => simp [Algebra.algebraMap_eq_smul_one]
  | gen i =>
    have hi : i.val < n := i.isLt
    rw [T_eq_gen, cosetAction_gen hi, ofCoords_genAction]
  | mul x y hx hy => rw [map_mul, Module.End.mul_apply, hx, hy, mul_assoc]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, add_mul]

variable (a b n) in
/-- The coordinates of an element for the coset words. -/
noncomputable def toCoords :
    HeckeAlgebra a b (n + 1) →ₗ[R] Fin (n + 1) → HeckeAlgebra a b n :=
  ((LinearMap.applyₗ (Pi.single (Fin.last n) 1)).comp (cosetAction a b n).toLinearMap)

/-- The coordinates of an element are its action on those of one. -/
theorem toCoords_apply (h : HeckeAlgebra a b (n + 1)) :
    toCoords a b n h = cosetAction a b n h (Pi.single (Fin.last n) 1) := rfl

/-- An element is recovered from its coordinates. -/
theorem ofCoords_toCoords (h : HeckeAlgebra a b (n + 1)) :
    ofCoords a b n (toCoords a b n h) = h := by
  rw [toCoords_apply, ofCoords_cosetAction, ofCoords_single, Fin.val_last, cosetWord_self,
    one_mul, map_one, mul_one]

/-- The smaller algebra acts on the coordinate of the empty coset word by left multiplication. -/
theorem cosetAction_ofLE (x y : HeckeAlgebra a b n) :
    cosetAction a b n (ofLE n.le_succ x) (Pi.single (Fin.last n) y) =
      Pi.single (Fin.last n) (x * y) := by
  induction x using induction_on generalizing y with
  | scalar r => simp [Algebra.algebraMap_eq_smul_one, ← Pi.single_smul]
  | gen i =>
    rw [T_eq_gen, ofLE_gen _ (by omega), cosetAction_gen (by omega)]
    funext j
    simp only [genAction_apply, Pi.single_apply, Fin.ext_iff, Fin.val_last]
    split_ifs <;> first | omega | simp
  | mul u v hu hv => rw [map_mul, map_mul, Module.End.mul_apply, hv, hu, mul_assoc]
  | add u v hu hv => rw [map_add, map_add, LinearMap.add_apply, hu, hv, add_mul, Pi.single_add]

/-- A coset word moves the last coordinate to its own place. -/
theorem cosetAction_cosetWord (k : Fin (n + 1)) (x : HeckeAlgebra a b n) :
    cosetAction a b n (cosetWord a b n k.val) (Pi.single (Fin.last n) x) = Pi.single k x := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨d, hd⟩ : ∃ d, k + d = n := ⟨n - k, by omega⟩
  induction d generalizing k with
  | zero =>
    obtain rfl : k = n := hd
    rw [cosetWord_self, map_one, Module.End.one_apply]
    rfl
  | succ d ih =>
    rw [cosetWord_succ (by omega : k < n), map_mul, Module.End.mul_apply,
      ih (k + 1) (by omega) (by omega), cosetAction_gen (by omega)]
    funext j
    simp only [genAction_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp

/-- The coordinates for the coset words are unique. -/
theorem toCoords_ofCoords (v : Fin (n + 1) → HeckeAlgebra a b n) :
    toCoords a b n (ofCoords a b n v) = v := by
  suffices h : ∀ k x, toCoords a b n (ofCoords a b n (Pi.single k x)) = Pi.single k x by
    calc toCoords a b n (ofCoords a b n v)
        = ∑ k, toCoords a b n (ofCoords a b n (Pi.single k (v k))) := by
          conv_lhs => rw [← Finset.univ_sum_single v]
          simp only [map_sum]
      _ = v := by simp only [h, Finset.univ_sum_single]
  intro k x
  rw [ofCoords_single, toCoords_apply, map_mul, Module.End.mul_apply, cosetAction_ofLE, mul_one,
    cosetAction_cosetWord]

variable (a b n) in
/-- The algebra on `n + 1` strands is free as a right module over the algebra on `n` strands. -/
noncomputable def coordEquiv :
    HeckeAlgebra a b (n + 1) ≃ₗ[R] Fin (n + 1) → HeckeAlgebra a b n :=
  LinearEquiv.ofLinearMap (toCoords a b n) (ofCoords a b n)
    (LinearMap.ext toCoords_ofCoords) (LinearMap.ext ofCoords_toCoords)

/-- The elements of the algebra on `n + 1` strands are generated under addition by the products
of a coset word and an element of the algebra on `n` strands. -/
theorem induction_coset {P : HeckeAlgebra a b (n + 1) → Prop} (h : HeckeAlgebra a b (n + 1))
    (word : ∀ (k : Fin (n + 1)) x, P (cosetWord a b n k.val * ofLE n.le_succ x))
    (add : ∀ x y, P x → P y → P (x + y)) : P h := by
  rw [← ofCoords_toCoords h, ofCoords_apply]
  refine Finset.sum_induction _ P add ?_ fun k _ ↦ word k _
  simpa using word 0 0

/-- The inclusions of the tower are injective. -/
theorem ofLE_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (ofLE (a := a) (b := b) h) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [show ofLE le_rfl = AlgHom.id R (HeckeAlgebra a b m) from algHom_ext fun i ↦ by simp]
    exact Function.injective_id
  | succ n h ih =>
    rw [show ofLE (h.trans n.le_succ) = (ofLE n.le_succ).comp (ofLE (a := a) (b := b) h) from
      algHom_ext fun i ↦ by simp]
    refine Function.Injective.comp (g := ofLE (a := a) (b := b) n.le_succ) (fun x y hxy ↦ ?_) ih
    have := congrArg (toCoords a b n) hxy
    simp only [toCoords_apply, cosetAction_ofLE, mul_one] at this
    exact Pi.single_injective (Fin.last n) this

/-- Each algebra embeds into the limit. -/
theorem toLimit_injective (n : ℕ) : Function.Injective (toLimit a b n) := fun x y h ↦ by
  obtain ⟨k, hk, _, hxy⟩ := Quotient.eq.1 h
  exact ofLE_injective hk hxy

variable (a b) in
/-- The algebra without generators is the ground ring. -/
noncomputable def zeroEquiv : HeckeAlgebra a b 0 ≃ₐ[R] R :=
  AlgEquiv.ofAlgHom (lift (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Algebra.ofId R _) (Subsingleton.elim _ _) (algHom_ext fun i ↦ i.elim0)

instance instFree : ∀ n, Module.Free R (HeckeAlgebra a b n)
  | 0 => Module.Free.of_equiv (zeroEquiv a b).toLinearEquiv.symm
  | n + 1 =>
    have := instFree n
    Module.Free.of_equiv (coordEquiv a b n).symm

instance instFinite : ∀ n, Module.Finite R (HeckeAlgebra a b n)
  | 0 => Module.Finite.equiv (zeroEquiv a b).toLinearEquiv.symm
  | n + 1 =>
    have := instFinite n
    Module.Finite.equiv (coordEquiv a b n).symm

/-- The algebra on `n` strands is free of rank `n !`. -/
theorem finrank_eq [Nontrivial R] (n : ℕ) :
    Module.finrank R (HeckeAlgebra a b n) = n.factorial := by
  induction n with
  | zero => rw [(zeroEquiv a b).toLinearEquiv.finrank_eq, Module.finrank_self, Nat.factorial_zero]
  | succ n ih =>
    rw [(coordEquiv a b n).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ih, smul_eq_mul, Nat.factorial_succ]

end Canon.HeckeAlgebra
