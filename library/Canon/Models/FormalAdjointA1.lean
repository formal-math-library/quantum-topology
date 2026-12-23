import Canon.AlgebraicGeometry.DModule.Transfer
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

open Polynomial MulOpposite

universe u

namespace FormalAdjointA1

variable (k : Type u) [Field k] [CharZero k]

/-- `∂ = d/dx` on `k[x]`. -/
abbrev dEnd : Module.End k k[X] := (derivative : k[X] →ₗ[k] k[X])

/-- Multiplication by `a` on `k[x]`. -/
abbrev mEnd (a : k[X]) : Module.End k k[X] := LinearMap.mulLeft k a

/-- `c ↦ Σ cᵢ ∂ⁱ`. -/
def opOf : (ℕ →₀ k[X]) →ₗ[k] Module.End k k[X] :=
  Finsupp.lsum k fun i => LinearMap.mulRight k (dEnd k ^ i) ∘ₗ (Algebra.lmul k k[X]).toLinearMap

/-- `c ↦ Σ (-∂)ⁱ cᵢ`. -/
def adjOf : (ℕ →₀ k[X]) →ₗ[k] Module.End k k[X] :=
  Finsupp.lsum k fun i => LinearMap.mulLeft k ((-dEnd k) ^ i) ∘ₗ (Algebra.lmul k k[X]).toLinearMap

omit [CharZero k] in
/-- The single coefficient `a` in degree `i` gives `a ∂ⁱ`. -/
theorem opOf_single (i : ℕ) (a : k[X]) : opOf k (Finsupp.single i a) = mEnd k a * dEnd k ^ i := by
  simp [opOf]; rfl

omit [CharZero k] in
/-- The single coefficient `a` in degree `i` gives `(-∂)ⁱ a`. -/
theorem adjOf_single (i : ℕ) (a : k[X]) :
    adjOf k (Finsupp.single i a) = (-dEnd k) ^ i * mEnd k a := by
  simp [adjOf]; rfl

omit [CharZero k] in
/-- Multiplication by a polynomial is a differential operator (of order `0`). -/
theorem mEnd_mem (a : k[X]) : mEnd k a ∈ Algebra.diffOp k k[X] :=
  Submodule.mem_iSup_of_mem 1 <| (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => by
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp [Algebra.diffOpCommutator]; ring

omit [CharZero k] in
/-- `∂` is a differential operator (of order `1`). -/
theorem dEnd_mem : dEnd k ∈ Algebra.diffOp k k[X] :=
  Submodule.mem_iSup_of_mem 2 <| (Algebra.mem_diffOpOrderLT_succ _ 1 _).2 fun b =>
    (Algebra.mem_diffOpOrderLT_succ _ 0 _).2 fun c => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun x => ?_
      simp [Algebra.diffOpCommutator, derivative_mul]; ring

omit [CharZero k] in
/-- Every `Σ cᵢ ∂ⁱ` is a differential operator. -/
theorem opOf_mem (c : ℕ →₀ k[X]) : opOf k c ∈ Algebra.diffOp k k[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i a => rw [opOf_single]; exact mul_mem (mEnd_mem k a) (pow_mem (dEnd_mem k) i)

omit [CharZero k] in
/-- Every `Σ (-∂)ⁱ cᵢ` is a differential operator. -/
theorem adjOf_mem (c : ℕ →₀ k[X]) : adjOf k c ∈ Algebra.diffOp k k[X] := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add c d hc hd => rw [map_add]; exact add_mem hc hd
  | single i a =>
    rw [adjOf_single]; exact mul_mem (pow_mem (neg_mem (dEnd_mem k)) i) (mEnd_mem k a)

omit [CharZero k] in
/-- `[a ∂^{i+1}, x] = (i + 1) a ∂ⁱ`. -/
theorem commutator_X_single (i : ℕ) (a : k[X]) :
    Algebra.diffOpCommutator (AlgHom.id k k[X]) (opOf k (Finsupp.single (i + 1) a)) X =
      opOf k (Finsupp.single i (((i : k) + 1) • a)) := by
  refine LinearMap.ext fun p => ?_
  simp only [opOf_single, Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.comp_apply,
    Module.End.mul_apply, LinearMap.mulLeft_apply, Module.End.pow_apply, AlgHom.coe_id, id_eq]
  rw [mul_comm X p, iterate_derivative_mul_X, Nat.add_sub_cancel, nsmul_eq_mul,
    smul_eq_C_mul]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

/-- Every `Σ bᵢ ∂ⁱ` is `[Σ cᵢ ∂ⁱ, x]` for some `c` (characteristic `0`). -/
theorem exists_commutator_eq (b : ℕ →₀ k[X]) :
    ∃ c, Algebra.diffOpCommutator (AlgHom.id k k[X]) (opOf k c) X = opOf k b := by
  induction b using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [Algebra.diffOpCommutator]⟩
  | add b₁ b₂ h₁ h₂ =>
    obtain ⟨c₁, hc₁⟩ := h₁
    obtain ⟨c₂, hc₂⟩ := h₂
    refine ⟨c₁ + c₂, ?_⟩
    rw [map_add, map_add, ← hc₁, ← hc₂]
    simp only [Algebra.diffOpCommutator, LinearMap.add_comp, LinearMap.comp_add]
    abel
  | single i a =>
    refine ⟨Finsupp.single (i + 1) (((i : k) + 1)⁻¹ • a), ?_⟩
    rw [commutator_X_single, smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero i), one_smul]

omit [CharZero k] in
/-- An operator commuting with `x` is multiplication by its value at `1`. -/
theorem eq_mEnd_of_commutator (Q : Module.End k k[X])
    (h : Algebra.diffOpCommutator (AlgHom.id k k[X]) Q X = 0) : Q = mEnd k (Q 1) := by
  have hX (p : k[X]) : Q (X * p) = X * Q p := by
    have := LinearMap.congr_fun h p
    simpa [Algebra.diffOpCommutator, sub_eq_zero] using this
  refine LinearMap.ext fun p => ?_
  induction p using Polynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    simp [smul_eq_C_mul, mul_comm]
  | add p q hp hq => rw [map_add, hp, hq, map_add]
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc, hX, ih]
    simp only [LinearMap.mulLeft_apply]
    ring

/-- Every operator of order `< n` on `k[x]` is some `Σ cᵢ ∂ⁱ`. -/
theorem mem_range_of_mem_orderLT (n : ℕ) :
    ∀ P ∈ Algebra.diffOpOrderLT (AlgHom.id k k[X]) n, P ∈ LinearMap.range (opOf k) := by
  induction n with
  | zero =>
    intro P hP
    rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at hP
    subst hP
    exact zero_mem _
  | succ n ih =>
    intro P hP
    obtain ⟨b, hb⟩ := ih _ ((Algebra.mem_diffOpOrderLT_succ _ _ _).1 hP X)
    obtain ⟨c, hc⟩ := exists_commutator_eq k b
    have h0 : Algebra.diffOpCommutator (AlgHom.id k k[X]) (P - opOf k c) X = 0 := by
      have e : Algebra.diffOpCommutator (AlgHom.id k k[X]) (P - opOf k c) X =
          Algebra.diffOpCommutator (AlgHom.id k k[X]) P X -
            Algebra.diffOpCommutator (AlgHom.id k k[X]) (opOf k c) X := by
        simp only [Algebra.diffOpCommutator, LinearMap.sub_comp, LinearMap.comp_sub]
        abel
      rw [e, hc, ← hb, sub_self]
    refine ⟨c + Finsupp.single 0 ((P - opOf k c) 1), ?_⟩
    rw [map_add, opOf_single, pow_zero, mul_one, ← eq_mEnd_of_commutator k _ h0, add_sub_cancel]

/-- The Grothendieck differential operators on `k[x]` are the `Σ aᵢ ∂ⁱ`. -/
theorem mem_diffOp_iff (P : Module.End k k[X]) :
    P ∈ Algebra.diffOp k k[X] ↔ P ∈ LinearMap.range (opOf k) := by
  constructor
  · intro hP
    exact Submodule.iSup_induction _ (motive := fun P => P ∈ LinearMap.range (opOf k))
      (show P ∈ Algebra.diffOpAlong (AlgHom.id k k[X]) from hP)
      (fun n P hP => mem_range_of_mem_orderLT k n P hP) (zero_mem _) (fun _ _ => add_mem)
  · rintro ⟨c, rfl⟩
    exact opOf_mem k c

omit [CharZero k] in
/-- If `cⱼ = 0` for `j < m`, then `Σ cᵢ ∂ⁱ` sends `x^m` to `m! cₘ`. -/
theorem opOf_apply_X_pow (c : ℕ →₀ k[X]) (m : ℕ) (hc : ∀ j < m, c j = 0) :
    opOf k c (X ^ m) = c m * (m.factorial : k[X]) := by
  simp only [opOf, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single m]
  · simp [Module.End.pow_apply, iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self,
      smul_eq_C_mul, mul_comm]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · simp [hc j hj]
    · simp [Module.End.pow_apply, iterate_derivative_eq_zero (p := (X ^ m : k[X]))
        (by rw [natDegree_X_pow]; exact hj)]
  · intro hm
    simp [Finsupp.notMem_support_iff.1 hm]

/-- The `∂ⁱ` are free over `k[x]` (characteristic `0`). -/
theorem opOf_injective : Function.Injective (opOf k) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  have key (m : ℕ) : c m = 0 := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h := LinearMap.congr_fun hc (X ^ m)
      rw [opOf_apply_X_pow k c m ih, LinearMap.zero_apply] at h
      exact (mul_eq_zero.1 h).resolve_right (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m))
  exact Finsupp.ext key

open Classical in
/-- The formal adjoint `Σ aᵢ ∂ⁱ ↦ Σ (-∂)ⁱ aᵢ` (`0` off `D(𝔸¹)`). -/
def tEnd (P : Module.End k k[X]) : Module.End k k[X] :=
  if h : P ∈ LinearMap.range (opOf k) then adjOf k h.choose else 0

/-- The adjoint of `Σ cᵢ ∂ⁱ` is `Σ (-∂)ⁱ cᵢ`. -/
theorem tEnd_opOf (c : ℕ →₀ k[X]) : tEnd k (opOf k c) = adjOf k c := by
  have h : opOf k c ∈ LinearMap.range (opOf k) := ⟨c, rfl⟩
  rw [tEnd, dif_pos h, opOf_injective k h.choose_spec]

/-- Multiplication by a polynomial is self-adjoint. -/
theorem tEnd_mEnd (a : k[X]) : tEnd k (mEnd k a) = mEnd k a := by
  have := tEnd_opOf k (Finsupp.single 0 a)
  rwa [opOf_single, adjOf_single, pow_zero, pow_zero, mul_one, one_mul] at this

/-- `(-∂)^t = ∂`. -/
theorem tEnd_neg_dEnd : tEnd k (-dEnd k) = dEnd k := by
  have h₁ : mEnd k (-1) * dEnd k ^ 1 = -dEnd k := LinearMap.ext fun p => by simp
  have h₂ : (-dEnd k) ^ 1 * mEnd k (-1) = dEnd k := LinearMap.ext fun p => by simp
  have := tEnd_opOf k (Finsupp.single 1 (-1))
  rwa [opOf_single, adjOf_single, h₁, h₂] at this

/-- The adjoint of a differential operator is one. -/
theorem tEnd_mem {P : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X]) :
    tEnd k P ∈ Algebra.diffOp k k[X] := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [tEnd_opOf]
  exact adjOf_mem k c

/-- The adjoint is additive on differential operators. -/
theorem tEnd_add {P Q : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X])
    (hQ : Q ∈ Algebra.diffOp k k[X]) : tEnd k (P + Q) = tEnd k P + tEnd k Q := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  obtain ⟨d, rfl⟩ := (mem_diffOp_iff k Q).1 hQ
  rw [← map_add, tEnd_opOf, tEnd_opOf, tEnd_opOf, map_add]

/-- The adjoint is `k`-linear on differential operators. -/
theorem tEnd_smul (r : k) {P : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X]) :
    tEnd k (r • P) = r • tEnd k P := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [← map_smul, tEnd_opOf, tEnd_opOf, map_smul]

/-- `∂^t = -∂`. -/
theorem tEnd_dEnd : tEnd k (dEnd k) = -dEnd k := by
  have h₁ : (-1 : k) • -dEnd k = dEnd k := LinearMap.ext fun p => by simp
  have h₂ : (-1 : k) • dEnd k = -dEnd k := LinearMap.ext fun p => by simp
  have h := tEnd_smul k (-1) (neg_mem (dEnd_mem k))
  rwa [tEnd_neg_dEnd, h₁, h₂] at h

/-- `0^t = 0`. -/
theorem tEnd_zero : tEnd k 0 = 0 := by
  have := tEnd_opOf k 0
  rwa [map_zero, map_zero] at this

omit [CharZero k] in
/-- Multiplications by `a` and `b` compose to multiplication by `a b`. -/
theorem mEnd_mul_mEnd (a b : k[X]) : mEnd k a * mEnd k b = mEnd k (a * b) :=
  LinearMap.ext fun p => by simp

omit [CharZero k] in
/-- `∂ b = b ∂ + b'`. -/
theorem dEnd_mul_mEnd (b : k[X]) :
    dEnd k * mEnd k b = mEnd k b * dEnd k + mEnd k (derivative b) := by
  refine LinearMap.ext fun p => ?_
  simp [derivative_mul]; ring

omit [CharZero k] in
/-- `b (-∂) = (-∂) b + b'`. -/
theorem mEnd_mul_neg_dEnd (b : k[X]) :
    mEnd k b * -dEnd k = -dEnd k * mEnd k b + mEnd k (derivative b) := by
  refine LinearMap.ext fun p => ?_
  simp [derivative_mul]

/-- `(b Q)^t = Q^t b`. -/
theorem tEnd_mEnd_mul {Q : Module.End k k[X]} (hQ : Q ∈ Algebra.diffOp k k[X]) (b : k[X]) :
    tEnd k (mEnd k b * Q) = tEnd k Q * mEnd k b := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k Q).1 hQ
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero, tEnd_zero, zero_mul]
  | add c d hc hd =>
    rw [map_add, mul_add, tEnd_add k (mul_mem (mEnd_mem k b) (opOf_mem k c))
      (mul_mem (mEnd_mem k b) (opOf_mem k d)), hc (opOf_mem k c), hd (opOf_mem k d),
      tEnd_add k (opOf_mem k c) (opOf_mem k d), add_mul]
  | single i a =>
    have : mEnd k b * opOf k (Finsupp.single i a) = opOf k (Finsupp.single i (b * a)) := by
      rw [opOf_single, opOf_single, ← mul_assoc, mEnd_mul_mEnd]
    rw [this, tEnd_opOf, tEnd_opOf, adjOf_single, adjOf_single, mul_assoc, mEnd_mul_mEnd,
      mul_comm a b]

/-- `(∂ Q)^t = Q^t (-∂)`. -/
theorem tEnd_dEnd_mul {Q : Module.End k k[X]} (hQ : Q ∈ Algebra.diffOp k k[X]) :
    tEnd k (dEnd k * Q) = tEnd k Q * -dEnd k := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k Q).1 hQ
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, mul_zero, tEnd_zero, zero_mul]
  | add c d hc hd =>
    rw [map_add, mul_add, tEnd_add k (mul_mem (dEnd_mem k) (opOf_mem k c))
      (mul_mem (dEnd_mem k) (opOf_mem k d)), hc (opOf_mem k c), hd (opOf_mem k d),
      tEnd_add k (opOf_mem k c) (opOf_mem k d), add_mul]
  | single i a =>
    have : dEnd k * opOf k (Finsupp.single i a) =
        opOf k (Finsupp.single (i + 1) a + Finsupp.single i (derivative a)) := by
      rw [map_add, opOf_single, opOf_single, opOf_single, pow_succ', ← mul_assoc, dEnd_mul_mEnd]
      noncomm_ring
    rw [this, tEnd_opOf, tEnd_opOf, map_add, adjOf_single, adjOf_single, adjOf_single,
      mul_assoc, mEnd_mul_neg_dEnd, pow_succ]
    noncomm_ring

/-- `(∂ⁱ Q)^t = Q^t (-∂)ⁱ`. -/
theorem tEnd_dEnd_pow_mul {Q : Module.End k k[X]} (hQ : Q ∈ Algebra.diffOp k k[X]) (i : ℕ) :
    tEnd k (dEnd k ^ i * Q) = tEnd k Q * (-dEnd k) ^ i := by
  induction i with
  | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
  | succ i ih =>
    rw [pow_succ', mul_assoc, tEnd_dEnd_mul k (mul_mem (pow_mem (dEnd_mem k) i) hQ), ih, pow_succ,
      mul_assoc]

/-- `(PQ)^t = Q^t P^t`. -/
theorem tEnd_mul {P Q : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X])
    (hQ : Q ∈ Algebra.diffOp k k[X]) : tEnd k (P * Q) = tEnd k Q * tEnd k P := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [tEnd_opOf]
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, zero_mul, tEnd_zero, mul_zero]
  | add c d hc hd =>
    rw [map_add, map_add, add_mul, tEnd_add k (mul_mem (opOf_mem k c) hQ)
      (mul_mem (opOf_mem k d) hQ), hc (opOf_mem k c), hd (opOf_mem k d), mul_add]
  | single i a =>
    rw [opOf_single, adjOf_single, mul_assoc,
      tEnd_mEnd_mul k (mul_mem (pow_mem (dEnd_mem k) i) hQ), tEnd_dEnd_pow_mul k hQ, mul_assoc]

/-- `((-∂)ⁱ)^t = ∂ⁱ`. -/
theorem tEnd_neg_dEnd_pow (i : ℕ) : tEnd k ((-dEnd k) ^ i) = dEnd k ^ i := by
  induction i with
  | zero =>
    have h : (1 : Module.End k k[X]) = mEnd k 1 := LinearMap.ext fun p => by simp
    rw [pow_zero, pow_zero, h, tEnd_mEnd]
  | succ i ih =>
    rw [pow_succ, tEnd_mul k (pow_mem (neg_mem (dEnd_mem k)) i) (neg_mem (dEnd_mem k)), ih,
      tEnd_neg_dEnd, pow_succ']

/-- `(P^t)^t = P`. -/
theorem tEnd_tEnd {P : Module.End k k[X]} (hP : P ∈ Algebra.diffOp k k[X]) :
    tEnd k (tEnd k P) = P := by
  obtain ⟨c, rfl⟩ := (mem_diffOp_iff k P).1 hP
  rw [tEnd_opOf]
  clear hP
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, tEnd_zero]
  | add c d hc hd =>
    rw [map_add, map_add, tEnd_add k (adjOf_mem k c) (adjOf_mem k d), hc, hd]
  | single i a =>
    rw [adjOf_single, opOf_single, tEnd_mul k (pow_mem (neg_mem (dEnd_mem k)) i) (mEnd_mem k a),
      tEnd_mEnd, tEnd_neg_dEnd_pow]

omit [CharZero k] in
/-- A scalar `r`, as an endomorphism of `k[x]`, is multiplication by the constant `r`. -/
theorem algebraMap_eq_mEnd (r : k) :
    algebraMap k (Module.End k k[X]) r = mEnd k (C r) := by
  refine LinearMap.ext fun p => ?_
  simp [Module.algebraMap_end_apply, smul_eq_C_mul]

/-- The formal adjoint as an algebra isomorphism `D(𝔸¹)ᵐᵒᵖ ≃ D(𝔸¹)`. -/
def adjointEquiv : (Algebra.diffOp k k[X])ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k k[X] where
  toFun P := ⟨tEnd k P.unop.1, tEnd_mem k P.unop.2⟩
  invFun P := op ⟨tEnd k P.1, tEnd_mem k P.2⟩
  left_inv P := unop_injective (Subtype.ext (tEnd_tEnd k P.unop.2))
  right_inv P := Subtype.ext (tEnd_tEnd k P.2)
  map_mul' P Q := Subtype.ext (tEnd_mul k Q.unop.2 P.unop.2)
  map_add' P Q := Subtype.ext (tEnd_add k P.unop.2 Q.unop.2)
  commutes' r := Subtype.ext <| by
    change tEnd k (algebraMap k (Module.End k k[X]) r) = algebraMap k (Module.End k k[X]) r
    rw [algebraMap_eq_mEnd, tEnd_mEnd]

/-- Functions are self-adjoint: if `P` is multiplication by `a`, then `P^t = P`. -/
theorem adjointEquiv_of_mul (a : k[X]) (P : Algebra.diffOp k k[X]) (hP : ∀ x, P.1 x = a * x) :
    adjointEquiv k (op P) = P := Subtype.ext <| by
  have h : P.1 = mEnd k a := LinearMap.ext hP
  change tEnd k P.1 = P.1
  rw [h, tEnd_mEnd]

/-- The formal adjoint is involutive: `(P^t)^t = P`. -/
theorem adjointEquiv_adjointEquiv (P : Algebra.diffOp k k[X]) :
    adjointEquiv k (op (adjointEquiv k (op P))) = P :=
  Subtype.ext (tEnd_tEnd k P.2)

/-- The coordinate `x`, as an operator of order `0` on `k[x]`. -/
def xOp : Algebra.diffOp k k[X] := ⟨mEnd k X, mEnd_mem k X⟩

/-- The derivation `∂ = d/dx`, as an operator of order `1` on `k[x]`. -/
def dOp : Algebra.diffOp k k[X] := ⟨dEnd k, dEnd_mem k⟩

/-- On the generator `x`: `x^t = x`. -/
theorem adjointEquiv_xOp : adjointEquiv k (op (xOp k)) = xOp k :=
  adjointEquiv_of_mul k X (xOp k) fun _ => rfl

/-- On the generator `∂`: `∂^t = -∂`. -/
theorem adjointEquiv_dOp : adjointEquiv k (op (dOp k)) = -dOp k :=
  Subtype.ext (tEnd_dEnd k)

omit [CharZero k] in
/-- `∂ x - x ∂ = 1` in `D(𝔸¹)`: the ring of operators is not commutative. -/
theorem dOp_mul_xOp_sub : dOp k * xOp k - xOp k * dOp k = 1 := Subtype.ext <| by
  refine LinearMap.ext fun p => ?_
  change derivative (X * p) - X * derivative p = p
  rw [derivative_mul, derivative_X, one_mul, add_sub_cancel_right]

omit [CharZero k] in
/-- `∂ x ≠ x ∂` in `D(𝔸¹)` (they differ on the constant `1`). -/
theorem dOp_mul_xOp_ne : dOp k * xOp k ≠ xOp k * dOp k := by
  intro h
  have h1 : derivative (X * 1 : k[X]) = X * derivative (1 : k[X]) := by
    have e1 : derivative (X * 1 : k[X]) = (dOp k * xOp k).1 1 := rfl
    have e2 : X * derivative (1 : k[X]) = (xOp k * dOp k).1 1 := rfl
    rw [e1, e2, h]
  simp at h1

omit [CharZero k] in
/-- No anti-automorphism of `D(𝔸¹)` fixes every operator, since `D(𝔸¹)` is not commutative. -/
theorem not_forall_fixed (σ : (Algebra.diffOp k k[X])ᵐᵒᵖ ≃ₐ[k] Algebra.diffOp k k[X]) :
    ¬ ∀ P, σ (op P) = P := by
  intro h
  apply dOp_mul_xOp_ne k
  conv_lhs => rw [← h (dOp k * xOp k)]
  rw [op_mul, map_mul, h, h]

/-- The formal adjoint is not the identity: `∂^t ≠ ∂` (compare `∂^t x = -1` with `∂ x = 1`). -/
theorem adjointEquiv_dOp_ne : adjointEquiv k (op (dOp k)) ≠ dOp k := by
  rw [adjointEquiv_dOp]
  intro h
  have h1 := LinearMap.congr_fun (congrArg Subtype.val h) X
  change -derivative (X : k[X]) = derivative X at h1
  rw [derivative_X] at h1
  have h2 : (2 : k[X]) = 0 := by
    rw [show (2 : k[X]) = 1 + 1 by norm_num]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel 1
  exact two_ne_zero h2

/-- On the point `Spec ℚ`, any two `ℚ`-linear endomorphisms of `ℚ` commute. -/
theorem pointDiffOp_mul_comm (P Q : Algebra.diffOp ℚ ℚ) : P * Q = Q * P := by
  have h (f : Module.End ℚ ℚ) (x : ℚ) : f x = x * f 1 := by
    simpa using f.map_smul x 1
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  change P.1 (Q.1 x) = Q.1 (P.1 x)
  rw [h P.1 (Q.1 x), h Q.1 x, h Q.1 (P.1 x), h P.1 x]
  ring

/-- On the point `Spec ℚ`, `D = ℚ` is commutative and `P ↦ P` is an anti-automorphism. -/
def pointAdjoint : (Algebra.diffOp ℚ ℚ)ᵐᵒᵖ ≃ₐ[ℚ] Algebra.diffOp ℚ ℚ where
  toFun P := P.unop
  invFun P := op P
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' P Q := pointDiffOp_mul_comm Q.unop P.unop
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- On the point, every operator is fixed: `P^t = P`. -/
theorem pointAdjoint_op (P : Algebra.diffOp ℚ ℚ) : pointAdjoint (op P) = P := rfl
end FormalAdjointA1
