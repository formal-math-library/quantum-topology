import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Strings
import Mathlib.Data.Nat.Choose.Sum

/-!
# Raising operators on the algebra on divided powers

The algebra on divided powers, read as lowering operators on a highest vector of weight `l`, carries
for every colour `i` the divided powers `raising l i p` of the raising generator: they pass the
other colours and act through the commutation rule of `sl₂` on the colour `i`.

## Main definitions

* `Canon.DividedPresentation.stringHom`: the action of the algebra on the strings of one colour.
* `Canon.DividedPresentation.raising`: the raising operators.

## Main statements

* `Canon.DividedPresentation.raising_x_mul_of_ne`, `raising_x_mul_self`: the commutation rules.
* `Canon.DividedPresentation.raising_mem_weightPiece`: raising lowers the weight.
* `Canon.DividedPresentation.raising_zero`: raising by zero is the identity.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I} {R : Type*} [CommRing R]

namespace DividedPresentation

variable {A : Type*} [Ring A] [Algebra R A]

lemma shiftOp_mul_shiftOp (e e' : ℤ) (a b : A) :
    shiftOp R e a * shiftOp R e' b = shiftOp R (e + e') (a * b) :=
  Finsupp.lhom_ext fun p d => by
    obtain ⟨μ, q⟩ := p
    simp [Module.End.mul_apply, shiftOp_single, add_comm, add_left_comm, mul_assoc]

/-- The weight of the coroot of `i` on the weight `l` lowered by `ν`. -/
def stringWeight (C : GeneralizedCartanMatrix I) (l : I → ℤ) (i : I) (ν : I →₀ ℕ) : ℤ :=
  l i - ν.sum fun j n => n * C.a i j

open scoped Classical in
/-- The operator of a generator on the strings of colour `i`. -/
def letterOp (i j : I) (n : ℕ) : Module.End R (ℤ × ℕ →₀ DividedPresentation C R) :=
  if j = i then stringOp R (x i) n else shiftOp R ((n : ℤ) * -C.a i j) (x j n)

lemma letterOp_self (i : I) (n : ℕ) :
    (letterOp i i n : Module.End R (ℤ × ℕ →₀ DividedPresentation C R)) = stringOp R (x i) n :=
  if_pos rfl

lemma letterOp_of_ne {i j : I} (h : j ≠ i) (n : ℕ) :
    (letterOp i j n : Module.End R (ℤ × ℕ →₀ DividedPresentation C R)) =
      shiftOp R ((n : ℤ) * -C.a i j) (x j n) :=
  if_neg h

/-- The operators satisfy the relations of divided powers. -/
theorem isDividedFamily_letterOp (i : I) :
    C.IsDividedFamily (letterOp i : I → ℕ → Module.End R (ℤ × ℕ →₀ DividedPresentation C R)) where
  zero j := by
    rcases eq_or_ne j i with rfl | h
    · rw [letterOp_self, stringOp_zero (isDividedFamily_x.zero _)]
    · exact Finsupp.lhom_ext fun p d => by
        obtain ⟨μ, q⟩ := p
        simp [letterOp_of_ne h, shiftOp_single, isDividedFamily_x.zero j]
  mul j a b := by
    rcases eq_or_ne j i with rfl | h
    · simp only [letterOp_self]
      exact stringOp_mul_stringOp (isDividedFamily_x.mul j) a b
    · rw [letterOp_of_ne h, letterOp_of_ne h, letterOp_of_ne h, shiftOp_mul_shiftOp,
        isDividedFamily_x.mul j a b]
      refine Finsupp.lhom_ext fun p d => ?_
      obtain ⟨μ, q⟩ := p
      rw [LinearMap.smul_apply, shiftOp_single, shiftOp_single, Finsupp.smul_single, smul_mul_assoc]
      congr 2
      push_cast
      ring
  serre k j hkj n m hn hm := by
    have hne : ∀ {u v : I}, u ≠ v → ((-C.a u v).toNat : ℤ) = -C.a u v := fun h =>
      Int.toNat_of_nonneg (neg_nonneg.2 (C.a_nonpos h))
    unfold GeneralizedCartanMatrix.higherSerre
    rcases eq_or_ne k i with rfl | hki
    · simp only [letterOp_self, letterOp_of_ne hkj.symm]
      rw [← hne hkj, ← Nat.cast_mul]
      rw [← hne hkj] at hm
      refine higherSerre_stringOp_shiftOp (by exact_mod_cast hm) fun m' hm' => ?_
      exact isDividedFamily_x.serre hkj n m' hn (by rw [← hne hkj]; exact_mod_cast hm')
    · simp only [letterOp_of_ne hki]
      rcases eq_or_ne j i with rfl | hji
      · have he := (hne hkj.symm).symm
        generalize hE : (-C.a j k).toNat = e at he
        simp only [letterOp_self, he, ← Nat.cast_mul]
        rw [← hne hkj] at hm
        refine higherSerre_shiftOp_stringOp (isDividedFamily_x.mul k) (e' := (-C.a k j).toNat)
          (by exact_mod_cast hm) (fun h => ?_) fun n' m' _ hm' => ?_
        · have h0 : C.a k j = 0 := by have := hne hkj; omega
          simp [← hE, (C.a_eq_zero_iff k j).1 h0]
        · rcases Nat.eq_zero_or_pos n' with rfl | hn'
          · rw [isDividedFamily_x.zero j]
            have h : ∀ p ∈ antidiagonal m', (-1 : ℤ) ^ p.1 •
                ((x k p.1 : DividedPresentation C R) * 1 * x k p.2) =
                ((-1 : ℤ) ^ p.1 * m'.choose p.1) • x k m' := fun p hp => by
              rw [mul_one, isDividedFamily_x.mul k, mem_antidiagonal.1 hp, ← natCast_zsmul,
                smul_smul]
            rw [sum_congr rfl h, ← sum_smul, Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a _ => (-1 : ℤ) ^ a * (m'.choose a : ℤ)),
              Int.alternating_sum_range_choose_of_ne (by omega), zero_smul]
          · exact isDividedFamily_x.serre hkj n' m' hn' (by rw [← hne hkj]; exact_mod_cast hm')
      · simp only [letterOp_of_ne hji, shiftOp_mul_shiftOp]
        have h : ∀ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 •
            shiftOp R ((p.1 : ℤ) * -C.a i k + (n : ℤ) * -C.a i j + (p.2 : ℤ) * -C.a i k)
              ((x k p.1 : DividedPresentation C R) * x j n * x k p.2) =
            shiftOp R ((m : ℤ) * -C.a i k + (n : ℤ) * -C.a i j)
              ((-1 : ℤ) ^ p.1 • (x k p.1 * x j n * x k p.2)) := fun p hp => by
          refine Finsupp.lhom_ext fun q d => ?_
          obtain ⟨μ, q⟩ := q
          rw [LinearMap.smul_apply, shiftOp_single, shiftOp_single, Finsupp.smul_single,
            smul_mul_assoc, ← mem_antidiagonal.1 hp]
          congr 2
          push_cast
          ring
        rw [sum_congr rfl h]
        refine Finsupp.lhom_ext fun q d => ?_
        obtain ⟨μ, q⟩ := q
        simp only [LinearMap.sum_apply, shiftOp_single, ← Finsupp.single_finsetSum, ← sum_mul,
          LinearMap.zero_apply]
        rw [show (∑ p ∈ antidiagonal m, (-1 : ℤ) ^ p.1 •
          (x k p.1 * x j n * x k p.2) : DividedPresentation C R) = 0 from
            isDividedFamily_x.serre hkj n m hn hm, zero_mul, Finsupp.single_zero]

/-- The action on the strings of colour `i`. -/
def stringHom (i : I) :
    DividedPresentation C R →ₐ[R] Module.End R (ℤ × ℕ →₀ DividedPresentation C R) :=
  lift (letterOp i) (isDividedFamily_letterOp i)

@[simp] lemma stringHom_x (i j : I) (n : ℕ) :
    stringHom i (x j n : DividedPresentation C R) = letterOp i j n :=
  lift_x _ _ j n

/-- The strings whose weight is `w`. -/
private def ofWeight (w : ℤ) : Submodule R (ℤ × ℕ →₀ DividedPresentation C R) :=
  Finsupp.supported _ R {p | p.1 = w}

private lemma ofWeight_induction {w w' : ℤ}
    (φ : (ℤ × ℕ →₀ DividedPresentation C R) →ₗ[R] ℤ × ℕ →₀ DividedPresentation C R)
    (h : ∀ q d, φ (Finsupp.single (w, q) d) ∈ ofWeight (C := C) (R := R) w')
    {s : ℤ × ℕ →₀ DividedPresentation C R} (hs : s ∈ ofWeight w) : φ s ∈ ofWeight w' := by
  rw [← Finsupp.sum_single s, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [show p = (w, p.2) from Prod.ext ((Finsupp.mem_supported _ _).1 hs hp) rfl]
  exact h _ _

/-- An element of weight `ν` lowers the weight of a string by that of `ν`. -/
lemma weight_of_mem_support_stringHom (i : I) {ν : I →₀ ℕ} {u : DividedPresentation C R}
    (hu : u ∈ weightPiece C R ν) (w : ℤ) {s : ℤ × ℕ →₀ DividedPresentation C R}
    (hs : ∀ p ∈ s.support, p.1 = w) :
    ∀ p ∈ (stringHom i u s).support, p.1 = w - ν.sum fun j n => (n : ℤ) * C.a i j := by
  let W : (I →₀ ℕ) → Submodule R (DividedPresentation C R) := fun ν =>
    { carrier := {u | ∀ w, ∀ s ∈ ofWeight (C := C) (R := R) w,
        stringHom i u s ∈ ofWeight (w - ν.sum fun j n => (n : ℤ) * C.a i j)}
      add_mem' := fun hu hv w s hs => by
        rw [map_add, LinearMap.add_apply]; exact add_mem (hu w s hs) (hv w s hs)
      zero_mem' := fun w s _ => by rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      smul_mem' := fun r u hu w s hs => by
        rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r (hu w s hs) }
  refine fun p hp => (Finsupp.mem_supported _ _).1
    (weightPiece_le (W := W) ?_ ?_ ?_ ν hu w s ((Finsupp.mem_supported _ _).2 hs)) hp
  · exact fun w s hs => by simpa using hs
  · intro j n w s hs
    rw [stringHom_x, Finsupp.sum_single_index (by simp)]
    refine ofWeight_induction _ (fun q d => ?_) hs
    rcases eq_or_ne j i with rfl | h
    · rw [letterOp_self, stringOp_single, C.a_self]
      exact Submodule.sum_mem _ fun t _ =>
        Finsupp.single_mem_supported _ _ (by simp [mul_comm])
    · rw [letterOp_of_ne h, shiftOp_single]
      exact Finsupp.single_mem_supported _ _ (by simp [sub_eq_add_neg])
  · intro μ ν u hu v hv w s hs
    rw [map_mul, Module.End.mul_apply]
    have := hu _ _ (hv w s hs)
    rw [Finsupp.sum_add_index' (by simp) fun j a b => by push_cast; ring]
    rwa [sub_sub, add_comm] at this

/-- The strings of an exponent, added over all weights. -/
def exponentPart (p : ℕ) :
    (ℤ × ℕ →₀ DividedPresentation C R) →ₗ[R] DividedPresentation C R :=
  Finsupp.lsum R fun q => if q.2 = p then LinearMap.id else 0

lemma exponentPart_single (p : ℕ) (μ : ℤ) (q : ℕ) (d : DividedPresentation C R) :
    exponentPart p (Finsupp.single (μ, q) d) = if q = p then d else 0 := by
  simp only [exponentPart, Finsupp.lsum_single]
  split_ifs <;> simp

/-- The divided power `p` of the raising generator of colour `i`, on lowering words applied to a
highest vector of weight `l`. -/
def raising (l : I → ℤ) (i : I) (p : ℕ) :
    DividedPresentation C R →ₗ[R] DividedPresentation C R :=
  exponentPart p ∘ₗ (stringHom (C := C) i).toLinearMap.flip (Finsupp.single (l i, 0) 1)

lemma raising_apply (l : I → ℤ) (i : I) (p : ℕ) (u : DividedPresentation C R) :
    raising l i p u = exponentPart p (stringHom i u (Finsupp.single (l i, 0) 1)) :=
  rfl

lemma raising_one (l : I → ℤ) (i : I) (p : ℕ) :
    raising l i p (1 : DividedPresentation C R) = if p = 0 then 1 else 0 := by
  rw [raising_apply, map_one, Module.End.one_apply, exponentPart_single]
  simp [eq_comm]

/-- Raising passes a lowering power of another colour. -/
theorem raising_x_mul_of_ne (l : I → ℤ) {i j : I} (h : j ≠ i) (n p : ℕ)
    (u : DividedPresentation C R) :
    raising l i p (x j n * u) = x j n * raising l i p u := by
  rw [raising_apply, raising_apply, map_mul, stringHom_x, Module.End.mul_apply, letterOp_of_ne h]
  generalize stringHom i u (Finsupp.single (l i, 0) 1) = s
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | single q d =>
    obtain ⟨μ, q⟩ := q
    rw [shiftOp_single, exponentPart_single, exponentPart_single]
    split_ifs <;> simp

/-- The commutation rule of `sl₂`. -/
theorem raising_x_mul_self (l : I → ℤ) (i : I) (n p : ℕ) {ν : I →₀ ℕ}
    {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) :
    raising l i p (x i n * u) = ∑ t ∈ range (min n p + 1),
      Ring.choose (stringWeight C l i ν + p - n) t • (x i (n - t) * raising l i (p - t) u) := by
  have hw := weight_of_mem_support_stringHom i hu (l i) (s := Finsupp.single (l i, 0) 1)
    fun q hq => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]
  simp only [raising_apply]
  rw [map_mul, stringHom_x, Module.End.mul_apply, letterOp_self]
  revert hw
  generalize stringHom i u (Finsupp.single (l i, 0) 1) = s
  intro hw
  rw [← Finsupp.sum_single s, Finsupp.sum]
  simp only [map_sum, mul_sum, smul_sum]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨μ, q⟩ := q
  obtain rfl : μ = stringWeight C l i ν := hw _ hq
  simp only [stringOp_single, map_sum, exponentPart_single, mul_ite, mul_zero, smul_ite, smul_zero]
  rcases le_or_gt q p with hqp | hqp
  · rcases le_or_gt (p - q) n with hn | hn
    · rw [sum_eq_single (p - q) (fun t _ ht => if_neg (by omega))
          (fun h => absurd (mem_range.2 (by omega)) h),
        sum_eq_single (p - q) (fun t ht htne => if_neg (by
          have := mem_range.1 ht; omega))
          (fun h => absurd (mem_range.2 (by omega)) h),
        if_pos (by omega), if_pos (by omega)]
      congr 2
      push_cast [Nat.cast_sub hqp]
      ring
    · rw [sum_eq_zero fun t ht => if_neg (by have := mem_range.1 ht; omega),
        sum_eq_zero fun t ht => if_neg (by have := mem_range.1 ht; omega)]
  · rw [sum_eq_zero fun t ht => if_neg (by have := mem_range.1 ht; omega),
      sum_eq_zero fun t ht => if_neg (by have := mem_range.1 ht; omega)]

/-- The elements that are `p` times the root of `i` below the weight `ν`. -/
private def belowWeight (i : I) (ν : I →₀ ℕ) (p : ℕ) : Submodule R (DividedPresentation C R) :=
  ⨆ (μ : I →₀ ℕ) (_ : μ + Finsupp.single i p = ν), weightPiece C R μ

private lemma mul_mem_belowWeight {i : I} {κ κ' ν : I →₀ ℕ} {t p : ℕ}
    (hκ : κ + Finsupp.single i t = κ') {a d : DividedPresentation C R}
    (ha : a ∈ weightPiece C R κ) (hd : d ∈ belowWeight i ν p) :
    a * d ∈ belowWeight i (κ' + ν) (p + t) := by
  rw [belowWeight] at hd
  refine Submodule.iSup_induction _ (motive := fun d => a * d ∈ _) hd (fun μ e he => ?_)
    (by simp) fun e e' he he' => by rw [mul_add]; exact add_mem he he'
  refine Submodule.iSup_induction _ (motive := fun d => a * d ∈ _) he (fun h f hf => ?_)
    (by simp) fun e e' he he' => by rw [mul_add]; exact add_mem he he'
  refine Submodule.mem_iSup_of_mem (κ + μ) (Submodule.mem_iSup_of_mem ?_
    (mul_mem_weightPiece ha hf))
  rw [← hκ, ← h, Finsupp.single_add]
  abel

/-- Raising by `p` takes away `p` times the root of its colour. -/
private lemma raising_mem_belowWeight (l : I → ℤ) (i : I) (p : ℕ) {ν : I →₀ ℕ}
    {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) :
    raising l i p u ∈ belowWeight i ν p := by
  let W : (I →₀ ℕ) → Submodule R (DividedPresentation C R) := fun ν =>
    { carrier := {u | ∀ ν', ∀ s : ℤ × ℕ →₀ DividedPresentation C R,
        (∀ q, s q ∈ belowWeight i ν' q.2) → ∀ q, stringHom i u s q ∈ belowWeight i (ν + ν') q.2}
      add_mem' := fun hu hv ν' s hs q => by
        rw [map_add, LinearMap.add_apply, Finsupp.add_apply]
        exact add_mem (hu ν' s hs q) (hv ν' s hs q)
      zero_mem' := fun ν' s _ q => by simp
      smul_mem' := fun r u hu ν' s hs q => by
        rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply]
        exact Submodule.smul_mem _ r (hu ν' s hs q) }
  have hle := weightPiece_le (W := W) (fun ν' s hs q => by simpa using hs q) (fun j n ν' s hs => ?_)
    (fun μ ν u hu v hv ν' s hs q => by
      rw [map_mul, Module.End.mul_apply, add_assoc]
      exact hu _ _ (hv _ s hs) q) ν hu 0 (Finsupp.single (l i, 0) 1) (fun q => by
      classical
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp) one_mem_weightPiece)
      · exact zero_mem _)
  · rw [raising_apply, add_zero] at *
    revert hle
    generalize stringHom i u (Finsupp.single (l i, 0) 1) = s
    intro hs
    rw [← Finsupp.sum_single s, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    obtain ⟨μ, q⟩ := q
    rw [exponentPart_single]
    split_ifs with h
    · exact h ▸ hs (μ, q)
    · exact zero_mem _
  · intro q'
    rw [stringHom_x, ← Finsupp.sum_single s, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Submodule.sum_mem _ fun q _ => ?_
    obtain ⟨μ, q⟩ := q
    classical
    rcases eq_or_ne j i with rfl | h
    · rw [letterOp_self, stringOp_single, Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun t ht => ?_
      rw [Finsupp.single_apply]
      split_ifs with hq
      · subst hq
        refine zsmul_mem (mul_mem_belowWeight ?_ (x_mem_weightPiece _ _) (hs (μ, q))) _
        rw [← Finsupp.single_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 ht))]
      · exact zero_mem _
    · rw [letterOp_of_ne h, shiftOp_single, Finsupp.single_apply]
      split_ifs with hq
      · subst hq
        exact mul_mem_belowWeight (t := 0) (by simp) (x_mem_weightPiece _ _) (hs (μ, q))
      · exact zero_mem _

/-- Raising by `p` lowers the weight by `p` times the root of its colour. -/
theorem raising_mem_weightPiece (l : I → ℤ) {i : I} {p : ℕ} {μ ν : I →₀ ℕ}
    (h : μ + Finsupp.single i p = ν) {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) :
    raising l i p u ∈ weightPiece C R μ := by
  refine (iSup₂_le fun μ' h' => ?_ : belowWeight i ν p ≤ weightPiece C R μ)
    (raising_mem_belowWeight l i p hu)
  rw [add_right_cancel (h'.trans h.symm)]

/-- Raising beyond the coefficient of its colour is zero. -/
theorem raising_eq_zero_of_lt (l : I → ℤ) {i : I} {p : ℕ} {ν : I →₀ ℕ} (h : ν i < p)
    {u : DividedPresentation C R} (hu : u ∈ weightPiece C R ν) : raising l i p u = 0 := by
  refine (iSup₂_le fun μ' h' => absurd h ?_ : belowWeight i ν p ≤ ⊥)
    (raising_mem_belowWeight l i p hu)
  rw [← h', Finsupp.add_apply, Finsupp.single_eq_same]
  omega

/-- Raising by zero is the identity. -/
lemma raising_zero (l : I → ℤ) (i : I) (u : DividedPresentation C R) : raising l i 0 u = u := by
  suffices H : ∀ a v : DividedPresentation C R, raising l i 0 (a * v) = a * raising l i 0 v by
    simpa [raising_one] using H u 1
  intro a
  obtain ⟨a, rfl⟩ := mk_surjective C R a
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro v
    rw [AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  | grade1 z =>
    intro v
    show raising l i 0 (x z.1 z.2 * v) = x z.1 z.2 * _
    rcases eq_or_ne z.1 i with h | h
    · induction v using induction_weightPiece with
      | piece ν v hv => rw [h, raising_x_mul_self l i _ 0 hv]; simp
      | add v w hv hw => rw [mul_add, map_add, map_add, hv, hw, mul_add]
    · exact raising_x_mul_of_ne l h _ _ _
  | mul a b ha hb => intro v; rw [map_mul (mk C R), mul_assoc, ha, hb, mul_assoc]
  | add a b ha hb => intro v; rw [map_add (mk C R), add_mul, map_add, ha, hb, add_mul]

end DividedPresentation

end Canon

end
