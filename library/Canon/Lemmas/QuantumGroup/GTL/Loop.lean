/-
The representation of the quantum loop algebra attached to a representation of a Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.CartanRelations
import Canon.Lemmas.QuantumGroup.GTL.QuantumInteger
import Canon.Lemmas.QuantumGroup.GTL.Serre
import Canon.Lemmas.QuantumGroup.GTL.SymmetricSerre
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation

/-!
# The representation of the quantum loop algebra

For a representation of a Yangian with non-congruent poles at each node the loop currents, the
loop Cartan elements and the coefficients of their logarithms satisfy Drinfeld's relations of
the quantum loop algebra at `q = exp (πiħ)`.
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

/-- Algebra maps commute with the coefficients of exponentials. -/
theorem map_expCoeff {R S : Type*} [Ring R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (a : ℕ → R) (n : ℕ) :
    φ (QuantumAffine.expCoeff a n) = QuantumAffine.expCoeff (fun m => φ (a m)) n := by
  simp only [QuantumAffine.expCoeff, map_sum, map_smul]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  rw [show φ (PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ l)) =
    PowerSeries.coeff n (PowerSeries.map φ.toRingHom
      ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ l)) from
        (PowerSeries.coeff_map φ.toRingHom n _).symm, map_pow]
  congr 2
  ext m
  rcases eq_or_ne m 0 with rfl | hm <;> simp [*]

/-- Taylor coefficients of a function with values in a closed subspace lie in it. -/
theorem jet_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Submodule ℂ E}
    (hW : IsClosed (W : Set E)) {f : ℂ → E} (hf : ∀ z, f z ∈ W) (p : ℂ) (l : ℕ) :
    jet f p l ∈ W := by
  induction l generalizing f with
  | zero => simpa using hf p
  | succ l ih =>
    rw [jet_succ]
    refine ih fun z => ?_
    rcases eq_or_ne z p with rfl | hne
    · rw [dslope_same]
      by_cases hd : DifferentiableAt ℂ f z
      · refine hW.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt)
          (Eventually.of_forall fun w => ?_)
        rw [slope_def_module]
        exact W.smul_mem _ (W.sub_mem (hf w) (hf z))
      · rw [deriv_zero_of_not_differentiableAt hd]
        exact W.zero_mem
    · rw [dslope_of_ne _ hne, slope_def_module]
      exact W.smul_mem _ (W.sub_mem (hf z) (hf p))

/-- The sign of a unit of `ℤ`, as a Boolean: `true` for `1`. -/
def signBool (s : ℤˣ) : Bool :=
  decide (s = 1)

/-- The sign of a Boolean sign. -/
theorem sgn_signBool (s : ℤˣ) : sgn (signBool s) = ((s : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signBool, sgn]

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}

/-- The value of `q_i`. -/
theorem qPow_zpow_eq (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (i : I) (n : ℤ) :
    ((QuantumAffine.qPow C q i ^ n : ℂˣ) : ℂ) = cycExp (ħ * C.d i * n / 2) := by
  rw [QuantumAffine.qPow, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hq,
    ← Complex.exp_nat_mul, ← Complex.exp_int_mul, cycExp]
  congr 1
  ring

/-- The powers of `q_i` that occur in the exchange relations. -/
theorem qPow_zpow_cartan (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (s : ℤˣ) (i j : I) :
    ((QuantumAffine.qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) =
      cycExp (sgn (signBool s) * shift C ħ i j) := by
  rw [qPow_zpow_eq hq, sgn_signBool, shift, CartanDatum.pairing]
  congr 1
  push_cast
  ring

/-- `q_i` is not a root of unity. -/
theorem qPow_zpow_ne_one (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
    (hħ : ∀ r : ℚ, ħ ≠ r) (i : I) {n : ℤ} (hn : n ≠ 0) : QuantumAffine.qPow C q i ^ n ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  rw [qPow_zpow_eq hq, Units.val_one, cycExp_eq_one_iff] at h'
  obtain ⟨m, hm⟩ := h'
  refine hħ (2 * m / (C.d i * n)) ?_
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  push_cast
  field_simp at hm ⊢
  linear_combination hm

/-- `q_i - q_i⁻¹` is not zero. -/
theorem qPow_sub_inv_ne_zero (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ))
    (hħ : ∀ r : ℚ, ħ ≠ r) (i : I) :
    (QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  refine qPow_zpow_ne_one (C := C) hq hħ i (n := 2) two_ne_zero ?_
  rw [zpow_two, mul_eq_one_iff_eq_inv]
  exact Units.ext h

/-- A node is congruent to no translate of its own shift. -/
theorem zero_mem_perSet_shift (hħ : ∀ r : ℚ, ħ ≠ r) (i : I) :
    (0 : ℂ) ∈ perSet {shift C ħ i i} := by
  intro p hp n e
  rw [Finset.mem_singleton] at hp
  subst hp
  refine hħ (-n / C.d i) ?_
  rw [shift_self] at e
  push_cast
  rw [eq_div_iff (Nat.cast_ne_zero.2 (C.d_pos i).ne')]
  linear_combination -e

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  (ρ : Yangian C ħ →ₐ[ℂ] A) (P : I → Finset ℂ) (K : ℕ)

variable (q) in
/-- The element `H_{i,r}`. -/
def loopH (i : I) (r : ℤ) : cartan ρ :=
  ((if 0 < r then 1 else -1) *
      ((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ))⁻¹ : ℂ) •
    logCoeff
      (fun m => loopPsi ρ P K (!decide (0 < r)) i 0 * loopPsi ρ P K (decide (0 < r)) i m) r.natAbs

variable (q) in
/-- The images of the generators of the quantum affine algebra. -/
def loopGen (c : Bool → I → ℂ) : QuantumAffine.Gen I → A
  | .inl (s, i, r) => loopX ρ P K c (signBool s) i r
  | .inr (.inl (i, r)) => (loopH q ρ P K i r : A)
  | .inr (.inr (.inl (s, i))) => (loopPsi ρ P K (signBool s) i 0 : A)
  | .inr (.inr (.inr _)) => 1

variable {ρ P K} {c : Bool → I → ℂ}

omit [FiniteDimensional ℂ A] in
/-- The Cartan subalgebra lies in the image of the Yangian. -/
theorem cartan_le_range : cartan ρ ≤ ρ.range :=
  Algebra.adjoin_le (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)

/-- The two constant loop Cartan elements are inverse. -/
theorem loopPsi_zero_mul (s : Bool) (i : I) :
    loopPsi ρ P K s i 0 * loopPsi ρ P K (!s) i 0 = 1 := by
  rw [loopPsi, loopPsi, if_pos rfl, if_pos rfl, ← cexp_add, ← add_smul,
    show sgn s * (π * Complex.I) + sgn (!s) * (π * Complex.I) = 0 by cases s <;> simp [sgn],
    zero_smul, NormedSpace.exp_zero]

omit [FiniteDimensional ℂ A] in
/-- Powers of `c^{1/2}` act as one. -/
theorem lift_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (loopGen q ρ P K c) (QuantumAffine.freeCPow n) = 1 := by
  unfold QuantumAffine.freeCPow
  split_ifs <;> simp [QuantumAffine.freeC, loopGen]

/-- The images of the `φ^±_{i,n}`. -/
theorem lift_freePhi (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (loopGen q ρ P K c) (QuantumAffine.freePhi C q s i n) =
      if 0 ≤ (s : ℤ) * n then (loopPsi ρ P K (signBool s) i ((s : ℤ) * n).toNat : A) else 0 := by
  unfold QuantumAffine.freePhi
  split_ifs with hsn
  swap
  · exact map_zero _
  set S := signBool s
  set T := fun m => loopPsi ρ P K (!S) i 0 * loopPsi ρ P K S i m
  have hT0 : T 0 = 1 := by simpa [T, mul_comm] using loopPsi_zero_mul S i
  have he : (fun m : ℕ => FreeAlgebra.lift ℂ (loopGen q ρ P K c)
      (if hm : m = 0 then 0
        else (((s : ℤ) : ℂ) * ((QuantumAffine.qPow C q i : ℂ) -
          ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ))) • QuantumAffine.freeH i
            ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)) =
      fun m => (cartan ρ).val (logCoeff T m) := by
    funext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [logCoeff]
    rw [dif_neg hm, map_smul, QuantumAffine.freeH, FreeAlgebra.lift_ι_apply]
    simp only [loopGen, loopH, Subalgebra.coe_val, SetLike.val_smul, smul_smul]
    have hne := qPow_sub_inv_ne_zero (C := C) hq hħ i
    rw [Units.val_inv_eq_inv_val] at hne
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [T, S, signBool, Nat.pos_of_ne_zero hm]
      rw [mul_inv_cancel₀ hne, one_smul]
    · simp [T, S, signBool, (Int.natCast_nonneg m).not_gt]
      rw [← neg_smul, ← neg_mul, neg_sub, mul_inv_cancel₀ hne, one_smul]
  rw [map_mul, QuantumAffine.freeK, FreeAlgebra.lift_ι_apply, map_expCoeff, he, ← map_expCoeff,
    expCoeff_logCoeff hT0]
  simp only [loopGen, Subalgebra.coe_val, ← MulMemClass.coe_mul, T, ← mul_assoc, S]
  rw [loopPsi_zero_mul, one_mul]

/-- The difference of the two families of loop Cartan elements is the residue sum. -/
theorem lift_freePhi_sub (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    {i : I} (hT : (2 * π * Complex.I * ħ) • residueSum ρ P K i 0 =
      loopPsi ρ P K true i 0 - loopPsi ρ P K false i 0) (m : ℤ) :
    FreeAlgebra.lift ℂ (loopGen q ρ P K c) (QuantumAffine.freePhi C q 1 i m) -
        FreeAlgebra.lift ℂ (loopGen q ρ P K c) (QuantumAffine.freePhi C q (-1) i m) =
      (2 * π * Complex.I * ħ) • (residueSum ρ P K i m : A) := by
  rw [lift_freePhi hq hħ, lift_freePhi hq hħ]
  simp only [signBool, Units.val_one, Units.val_neg, one_mul, neg_mul, decide_true,
    show ((-1 : ℤˣ) = 1) = False by simp, decide_false, neg_nonneg]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [if_neg hm.not_ge, if_pos hm.le, zero_sub, loopPsi,
      if_neg (by omega : (-m).toNat ≠ 0)]
    simp only [sgn, if_false, Bool.false_eq_true, Int.toNat_of_nonneg (by omega : 0 ≤ -m),
      neg_neg, SetLike.val_smul, neg_mul, one_mul, neg_smul, NegMemClass.coe_neg]
  · simp only [le_refl, if_true, Int.toNat_zero, neg_zero]
    rw [← AddSubgroupClass.coe_sub, ← SetLike.val_smul, hT]
  · rw [if_pos hm.le, if_neg hm.not_ge, sub_zero, loopPsi, if_neg (by omega : m.toNat ≠ 0)]
    simp only [sgn, if_true, Int.toNat_of_nonneg hm.le, SetLike.val_smul, one_mul]

variable [CompleteSpace A]

/-- The weight relation of the constant loop Cartan elements. -/
theorem IsPoleBound.loopPsi_zero_mul_loopX (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hψ : HasPsiExpansion ρ P K)
    (s ε : Bool) (i j : I) (l : ℤ) :
    (loopPsi ρ P K s i 0 : A) * loopX ρ P K c ε j l =
      cycExp (sgn s * (sgn ε * shift C ħ i j)) •
        (loopX ρ P K c ε j l * (loopPsi ρ P K s i 0 : A)) := by
  have := (h.loopPsi_exchange hP hψ c s ε i j (if s then l else -l)).1
  cases s <;> simpa using this

/-- The commutator of `H_{i,r}` with a current. -/
theorem IsPoleBound.loopH_commutator (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hψ : HasPsiExpansion ρ P K)
    (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r) (s : ℤˣ) (i j : I)
    {r : ℤ} (hr : r ≠ 0) (l : ℤ) :
    (loopH q ρ P K i r : A) * loopX ρ P K c (signBool s) j l -
        loopX ρ P K c (signBool s) j l * (loopH q ρ P K i r : A) =
      (((s : ℤ) : ℂ) * (r : ℂ)⁻¹ * qInt (QuantumAffine.qPow C q i) (r * C.cartan i j)) •
        loopX ρ P K c (signBool s) j (r + l) := by
  set v := QuantumAffine.qPow C q i
  set a := C.cartan i j
  set D := (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) with hD
  have hD0 : D ≠ 0 := qPow_sub_inv_ne_zero hq hħ i
  set b := decide (0 < r) with hb
  have key := logCoeff_loopPsi_commutator h hP hψ c b (signBool s) i j r.natAbs l
  simp only at key
  set n := r.natAbs
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hr)
  have hrc : (r : ℂ) = sgn b * n := by
    by_cases hpos : 0 < r
    · simp only [hb, decide_eq_true hpos, sgn, if_true, one_mul, n]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
    · simp only [hb, decide_eq_false hpos, sgn, if_false, Bool.false_eq_true, neg_one_mul, n]
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (by omega), Int.cast_neg, neg_neg]
  have hidx : (if b then l + (n : ℤ) else l - (n : ℤ)) = r + l := by
    by_cases hpos : 0 < r
    · simp [hb, hpos, n, abs_of_pos hpos, add_comm]
    · simp [hb, hpos, n, abs_of_nonpos (not_lt.1 hpos), add_comm]
  rw [hidx] at key
  have hQ : cycExp (sgn b * (sgn (signBool s) * shift C ħ i j)) ^ n -
      (cycExp (sgn b * (sgn (signBool s) * shift C ħ i j)) ^ n)⁻¹ =
      ((s : ℤ) : ℂ) * (((v ^ (r * a) : ℂˣ) : ℂ) - ((v ^ (-(r * a)) : ℂˣ) : ℂ)) := by
    have e : cycExp (sgn b * (sgn (signBool s) * shift C ħ i j)) ^ n =
        ((v ^ ((s : ℤ) * (r * a)) : ℂˣ) : ℂ) := by
      rw [qPow_zpow_eq hq, cycExp, cycExp, ← Complex.exp_nat_mul, shift, CartanDatum.pairing,
        sgn_signBool]
      congr 1
      push_cast
      rw [hrc]
      ring
    rw [e, ← Units.val_inv_eq_inv_val, ← zpow_neg]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  rw [hQ, ← qInt_mul_sub] at key
  rw [loopH, ← hb, show (if 0 < r then (1 : ℂ) else -1) = sgn b by simp [hb, sgn]]
  simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [(inv_smul_eq_iff₀ hn).2 key.symm |>.symm, smul_smul, smul_smul]
  congr 1
  have hs : sgn b ≠ 0 := by rcases sgn_eq_one_or b with e | e <;> simp [e]
  rw [hrc, ← hD]
  clear_value D
  field_simp
  rcases sgn_eq_one_or b with e | e <;> rw [e] <;> ring

/-- **The commutator of currents of opposite signs.** -/
theorem IsPoleBound.loopX_commutator_eq (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ))
    (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) (i : I) (k l : ℤ) :
    loopX ρ P K c true i k * loopX ρ P K c false i l -
        loopX ρ P K c false i l * loopX ρ P K c true i k =
      ((QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ))⁻¹ •
        ((2 * π * Complex.I * ħ) • (residueSum ρ P K i (k + l) : A)) := by
  classical
  rw [h.loopX_commutator hP (zero_mem_perSet_shift hħ) c i i k l, if_pos rfl, smul_smul]
  congr 1
  rw [hc, shift_self]
  set a := ħ * C.d i with ha
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hint : ∀ n : ℤ, a ≠ n := fun n e => hħ (n / C.d i) (by
    push_cast
    rw [eq_div_iff hd, ← e])
  have ha0 : a ≠ 0 := by simpa using hint 0
  have hΓ : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero fun m e => hint (-m) (by simp [e])
  have hsin : Complex.sin (π * a) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro n e
    exact hint n (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      (by linear_combination e))
  have hD : (QuantumAffine.qPow C q i : ℂ) - (((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) : ℂ) =
      2 * Complex.I * Complex.sin (π * a) := by
    have e1 := qPow_zpow_eq (C := C) hq i 1
    have e2 := qPow_zpow_eq (C := C) hq i (-1)
    rw [zpow_one] at e1
    rw [zpow_neg_one] at e2
    rw [e1, e2, Complex.sin, cycExp, cycExp, Int.cast_one, Int.cast_neg, Int.cast_one, ha]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hD, gammaRatio, add_zero, add_comm 1 a, Complex.Gamma_add_one a ha0,
    show Complex.Gamma (1 - a) = π / Complex.sin (π * a) / Complex.Gamma a by
      rw [← Complex.Gamma_mul_Gamma_one_sub, mul_div_cancel_left₀ _ hΓ]]
  have hΓ' : Complex.Gamma (C.d i * ħ) ≠ 0 := by rwa [mul_comm, ← ha]
  rw [ha]
  field_simp

/-- **The Serre relations of the loop currents.** -/
theorem IsPoleBound.lift_freeSerre (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hψ : HasPsiExpansion ρ P K)
    (hT : ∀ i, (2 * π * Complex.I * ħ) • residueSum ρ P K i 0 =
      loopPsi ρ P K true i 0 - loopPsi ρ P K false i 0)
    (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (s : ℤˣ) {i j : I} (hij : i ≠ j) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ) :
    FreeAlgebra.lift ℂ (loopGen q ρ P K c) (QuantumAffine.freeSerre C q s i j r l) = 0 := by
  classical
  set v := QuantumAffine.qPow C q i with hv
  set ε := signBool s with hε
  have hrel : ∀ (b : I) (t : ℤ), t ≠ 0 → ∀ l,
      (loopH q ρ P K i t : A) * loopX ρ P K c ε b l - loopX ρ P K c ε b l * (loopH q ρ P K i t : A)
        = (((s : ℤ) : ℂ) * (t : ℂ)⁻¹ * qInt v (t * C.cartan i b)) • loopX ρ P K c ε b (l + t) :=
    fun b t ht l => by rw [add_comm]; exact h.loopH_commutator hP hψ hq hħ s i b ht l
  have hne : ∀ t : ℤ, t ≠ 0 → ((s : ℤ) : ℂ) * (t : ℂ)⁻¹ * qInt v (t * C.cartan i i) ≠ 0 := by
    intro t ht
    refine mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
      (inv_ne_zero (Int.cast_ne_zero.2 ht))) (left_ne_zero_of_mul (b := (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) ?_)
    rw [qInt_mul_sub, C.cartan_diag, sub_ne_zero]
    intro e
    refine qPow_zpow_ne_one (C := C) hq hħ i (n := t * 2 + t * 2) (by omega) ?_
    have e' : v ^ (t * 2) = v ^ (-(t * 2)) := Units.ext e
    rw [← hv, zpow_add]
    conv_lhs => arg 1; rw [e']
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  have hK : ∀ b l, (loopPsi ρ P K ε i 0 : A) * loopX ρ P K c ε b l =
      ((v ^ C.cartan i b : ℂˣ) : ℂ) • (loopX ρ P K c ε b l * (loopPsi ρ P K ε i 0 : A)) := by
    intro b l
    rw [h.loopPsi_zero_mul_loopX hP hψ ε ε i b l, ← mul_assoc,
      show sgn ε * sgn ε = 1 by rcases sgn_eq_one_or ε with e | e <;> simp [e], one_mul]
    congr 1
    simpa [signBool, sgn] using (qPow_zpow_cartan hq (1 : ℤˣ) i b).symm
  have hEF : loopX ρ P K c ε i 0 * loopX ρ P K c (!ε) i 0 -
      loopX ρ P K c (!ε) i 0 * loopX ρ P K c ε i 0 =
      ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ))⁻¹ •
        ((loopPsi ρ P K ε i 0 : A) - (loopPsi ρ P K (!ε) i 0 : A)) := by
    have e := h.loopX_commutator_eq hP hq hħ hc i 0 0
    rw [add_zero, ← SetLike.val_smul, hT i, AddSubgroupClass.coe_sub] at e
    cases ε
    · rw [Bool.not_false, ← neg_sub, e, ← smul_neg, neg_sub]
    · exact e
  have hFY : ∀ l, loopX ρ P K c (!ε) i 0 * loopX ρ P K c ε j l =
      loopX ρ P K c ε j l * loopX ρ P K c (!ε) i 0 := by
    intro l
    cases ε
    · refine sub_eq_zero.1 ?_
      rw [Bool.not_false, h.loopX_commutator hP (zero_mem_perSet_shift hħ) c i j 0 l, if_neg hij]
    · refine (sub_eq_zero.1 ?_).symm
      rw [Bool.not_true, h.loopX_commutator hP (zero_mem_perSet_shift hħ) c j i l 0,
        if_neg hij.symm]
  have base : ∀ l, ∑ t ∈ range (C.serreExp i j + 1),
      ((-1 : ℂ) ^ t * qBinomial v (C.serreExp i j) t) •
        serreWord t (fun _ : Fin (C.serreExp i j) => loopX ρ P K c ε i 0)
          (loopX ρ P K c ε j l) = 0 := by
    intro l
    have := qSerre_eq_zero v (fun n hn => qPow_zpow_ne_one hq hħ i hn)
      (K := (loopPsi ρ P K ε i 0 : A)) (K' := (loopPsi ρ P K (!ε) i 0 : A))
      (by rw [← MulMemClass.coe_mul, loopPsi_zero_mul, OneMemClass.coe_one])
      (by rw [← MulMemClass.coe_mul, mul_comm, loopPsi_zero_mul, OneMemClass.coe_one])
      (C.cartan i j) (C.cartan_nonpos i j hij) (by simpa [C.cartan_diag] using hK i 0) (hK j l)
      hEF (hFY l)
    refine Eq.trans (sum_congr rfl fun t ht => ?_) this
    rw [CartanDatum.serreExp] at ht ⊢
    rw [serreWord, List.ofFn_const, List.take_replicate, List.drop_replicate,
      List.prod_replicate, List.prod_replicate, min_eq_left (Nat.lt_succ_iff.1 (mem_range.1 ht))]
  have key := symmetrised_serre_eq_zero (fun t => (-1 : ℂ) ^ t * qBinomial v (C.serreExp i j) t)
    (X := loopX ρ P K c ε i) (Y := loopX ρ P K c ε j)
    (H := fun t => (loopH q ρ P K i t : A)) (hrel i) (hrel j) hne base r l
  simp only [QuantumAffine.freeSerre, map_sum, map_smul, map_mul, map_list_prod, List.map_take,
    List.map_drop, List.map_ofFn, Function.comp_def, QuantumAffine.freeX,
    FreeAlgebra.lift_ι_apply, loopGen]
  simpa only [serreWord, ← hv] using key

/-- **The loop currents satisfy the relations of the quantum loop algebra.** -/
theorem IsPoleBound.lift_rel (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (hψ : HasPsiExpansion ρ P K)
    (hT : ∀ i, (2 * π * Complex.I * ħ) • residueSum ρ P K i 0 =
      loopPsi ρ P K true i 0 - loopPsi ρ P K false i 0)
    (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)
    (u v : FreeAlgebra ℂ (QuantumAffine.Gen I)) (huv : QuantumAffine.Rel C q u v) :
    FreeAlgebra.lift ℂ (loopGen q ρ P K c) u = FreeAlgebra.lift ℂ (loopGen q ρ P K c) v := by
  classical
  have hcomm : ∀ a b : cartan ρ, (a : A) * b = b * a := fun a b => (cartan_commute ρ a b).eq
  have hneg : ∀ s : ℤˣ, signBool (-s) = !signBool s := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signBool]
  rcases huv with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simp [QuantumAffine.freeC, loopGen]
  · simp [QuantumAffine.freeC, loopGen]
  · simp only [map_mul, map_one, QuantumAffine.freeK, FreeAlgebra.lift_ι_apply, loopGen, hneg,
      ← MulMemClass.coe_mul, loopPsi_zero_mul, OneMemClass.coe_one]
  · simp only [map_mul, QuantumAffine.freeK, FreeAlgebra.lift_ι_apply, loopGen, hcomm]
  · simp only [map_mul, QuantumAffine.freeK, QuantumAffine.freeH, FreeAlgebra.lift_ι_apply,
      loopGen, hcomm]
  · simp only [map_mul, map_smul, QuantumAffine.freeK, QuantumAffine.freeX,
      FreeAlgebra.lift_ι_apply, loopGen, qPow_zpow_cartan hq]
    rw [h.loopPsi_zero_mul_loopX hP hψ]
    congr 2
    simp [signBool, sgn]
  · rw [apply_ite (FreeAlgebra.lift ℂ (loopGen q ρ P K c))]
    simp only [map_sub, map_mul, map_smul, map_zero, lift_freeCPow, sub_self, smul_zero, ite_self,
      QuantumAffine.freeH, FreeAlgebra.lift_ι_apply, loopGen, hcomm]
  · simp only [map_sub, map_mul, map_smul, lift_freeCPow, one_mul, QuantumAffine.freeH,
      QuantumAffine.freeX, FreeAlgebra.lift_ι_apply, loopGen]
    exact h.loopH_commutator hP hψ hq hħ s i j r.2 l
  · simp only [map_sub, map_mul, map_smul, QuantumAffine.freeX, FreeAlgebra.lift_ι_apply,
      loopGen, qPow_zpow_cartan hq]
    exact h.loopX_exchange hP c (signBool s) i j r l
  · simp only [map_sub, map_mul, map_smul, lift_freeCPow, one_mul, QuantumAffine.freeX,
      FreeAlgebra.lift_ι_apply, loopGen, lift_freePhi_sub hq hħ (hT i)]
    simpa [signBool] using h.loopX_commutator_eq hP hq hħ hc i r l
  · simp only [map_sub, map_mul, map_zero, QuantumAffine.freeX, FreeAlgebra.lift_ι_apply, loopGen]
    simpa [signBool, hij] using h.loopX_commutator hP (zero_mem_perSet_shift hħ) c i j r l
  · rw [map_zero]
    exact h.lift_freeSerre hP hψ hT hq hħ hc s hij r l

omit [CompleteSpace A] in
/-- The images lie in the image of the Yangian. -/
theorem lift_loopGen_mem_range (u : FreeAlgebra ℂ (QuantumAffine.Gen I)) :
    FreeAlgebra.lift ℂ (loopGen q ρ P K c) u ∈ ρ.range := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | grade1 g =>
    rw [FreeAlgebra.lift_ι_apply]
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun p hp =>
        Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_) _
      · exact jet_mem (W := Subalgebra.toSubmodule ρ.range) (Submodule.closed_of_finiteDimensional _)
          (fun z => cartan_le_range (Subtype.prop _)) p l
      · rw [show xPart ρ P K (signBool s) i p l =
            ρ (evalSeq (fun n => Yangian.x C ħ (signBool s) i n) (interp (P i) K p l)) from
          (map_evalSeq ρ.toLinearMap _ _).symm]
        exact ρ.mem_range_self _
    · exact cartan_le_range (Subtype.prop _)
    · exact cartan_le_range (Subtype.prop _)
    · exact Subalgebra.one_mem _
  | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb

end QuantumGroup.GTL
