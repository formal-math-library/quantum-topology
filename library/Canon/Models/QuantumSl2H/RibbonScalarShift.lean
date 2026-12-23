import Canon.Models.QuantumSl2H.RibbonScalarNormal

noncomputable section

open PowerSeries

namespace UhSl2

namespace RibbonScalar

open RibbonAlg

/-- `p(x, μ) ↦ p(x, (x + 1)²)`. -/
def evB : PR →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom
    (Polynomial.aeval ((Polynomial.X + 1) ^ 2 : Polynomial ℚ)).toRingHom Polynomial.X

theorem evB_C (a : Polynomial ℚ) :
    evB (Polynomial.C a) = a.comp ((Polynomial.X + 1) ^ 2) := by
  rw [evB, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.comp_eq_aeval]
  rfl

theorem evB_X : evB Polynomial.X = Polynomial.X := Polynomial.eval₂_X _ _

theorem eval_shift_two_mul {d : PR} (hd : shift 2 d = d) (n : ℕ) :
    d.eval ((2 * n : ℕ) : Polynomial ℚ) = d.eval 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    conv_rhs => rw [← hd]
    rw [shift_apply, Polynomial.eval_comp]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_X, map_ofNat, Polynomial.eval_ofNat]
    push_cast
    ring

theorem eq_C_of_shift {d : PR} (hd : shift 2 d = d) : d = Polynomial.C (d.eval 0) := by
  refine sub_eq_zero.1 (Polynomial.eq_zero_of_infinite_isRoot _ ?_)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((2 * n : ℕ) : Polynomial ℚ)) (fun a b hab => ?_) fun n => ?_
  · have := Nat.cast_injective hab
    omega
  · simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
      eval_shift_two_mul hd n, sub_self]

theorem eq_zero_of_comp_sq {a : Polynomial ℚ} (ha : a.comp ((Polynomial.X + 1) ^ 2) = 0) :
    a = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (((n + 1) ^ 2 : ℕ) : ℚ)) (fun a b hab => ?_) fun n => ?_
  · have := Nat.cast_injective hab
    simp only [Nat.pow_left_injective two_ne_zero |>.eq_iff, add_left_inj] at this
    exact this
  · have := congrArg (Polynomial.eval (n : ℚ)) ha
    simp only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_zero] at this
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot]
    push_cast
    exact this

/-- A polynomial fixed by `x ↦ x + 2` and vanishing at `μ = (x + 1)²` is zero. -/
theorem eq_zero_of_shift {d : PR} (hd : shift 2 d = d) (hb : evB d = 0) : d = 0 := by
  rw [eq_C_of_shift hd] at hb ⊢
  rw [evB_C] at hb
  rw [eq_zero_of_comp_sq hb, map_zero]

/-- `exp(a h)` over a commutative `ℚ`-algebra. -/
abbrev exS {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) : A⟦X⟧ := rescale a (exp A)

theorem map_exS {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f : A →+* B) (a : A) : PowerSeries.map f (exS a) = exS (f a) := by
  ext n
  have h := congrArg (fun g : ℚ →+* B => g (1 / n.factorial))
    (RingHom.ext_rat (f.comp (algebraMap ℚ A)) (algebraMap ℚ B))
  simp only [RingHom.coe_comp, Function.comp_apply] at h
  simp only [exS, coeff_map, coeff_rescale, coeff_exp, map_mul, map_pow, h]

theorem expX_eq (s : ℚ) : expX s = exS (algebraMap ℚ PR s * Polynomial.X) := by
  refine PowerSeries.ext fun n => ?_
  simp only [expX, exS, coeff_mk, coeff_rescale, coeff_exp, Algebra.smul_def, mul_pow,
    div_eq_mul_inv, map_mul, map_pow, one_mul]
  ring

theorem gaussX_eq : gaussX = exS (algebraMap ℚ PR (-1 / 16) * Polynomial.X ^ 2) := by
  refine PowerSeries.ext fun n => ?_
  simp only [gaussX, exS, coeff_mk, coeff_rescale, coeff_exp, Algebra.smul_def, mul_pow,
    map_mul, map_pow, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem expR_eq : expR = exS (algebraMap ℚ PR (-1 / 4) * casR) := by
  refine PowerSeries.ext fun n => ?_
  simp only [expR, exS, coeff_mk, coeff_rescale, coeff_exp, Algebra.smul_def, mul_pow,
    div_eq_mul_inv, map_mul, map_pow, one_mul]
  ring

/-- The factor `θₘ (-1)ᵐ Π K(x+2(i+1)) (g K⁻¹)(x + 2m)` of the `m`-th ribbon term. -/
def eR (m : ℕ) : PR⟦X⟧ :=
  scR (thetaCoeff m) * ((-1) ^ m * (kProdR m * shiftS (2 * m) (gaussX * expX (-1 / 8))))

/-- The one-step identity `e_m(x + 2) - e_m(x) = e_{m+1}(x) (ψ(x) - ψ(x + 2m + 2))`. -/
def TeleStep : Prop :=
  ∀ m : ℕ, shiftS 2 (eR m) - eR m = eR (m + 1) * (psiR - shiftS (2 * (m + 1 : ℕ)) psiR)

/-- The telescoping terms `e_m (ψ(x) - ψ(x + 2m)) Π_{i<m-1} ψ(x + 2 + 2i)`. -/
def zR (m : ℕ) : PR⟦X⟧ := eR m * (psiR - shiftS (2 * m) psiR) * shiftS 2 (prodR (m - 1))

theorem ribTermR_eq (m : ℕ) : ribTermR m = eR m * prodR m := by
  rw [ribTermR, eR]
  ring

theorem prodR_succ (m : ℕ) : prodR (m + 1) = prodR m * shiftS (2 * m) psiR :=
  Finset.prod_range_succ _ _

theorem prodR_succ' (m : ℕ) : prodR (m + 1) = psiR * shiftS 2 (prodR m) := by
  rw [prodR, Finset.prod_range_succ', prodR, map_prod, mul_comm]
  simp only [Nat.cast_zero, mul_zero, shiftS_zero, shiftS_shiftS]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  push_cast
  ring

theorem shiftS_prodR_succ (m : ℕ) :
    shiftS 2 (prodR (m + 1)) = shiftS 2 (prodR m) * shiftS (2 * (m + 1 : ℕ)) psiR := by
  rw [prodR_succ, map_mul, shiftS_shiftS]
  congr 3
  push_cast
  ring

theorem telescope (hT : TeleStep) (m : ℕ) :
    shiftS 2 (ribTermR m) - ribTermR m = zR (m + 1) - zR m := by
  rcases m with _ | n
  · have h := hT 0
    simp only [ribTermR_eq, zR, prodR, Finset.range_zero, Finset.prod_empty, map_one, mul_one,
      Nat.cast_zero, mul_zero, shiftS_zero, sub_self, zero_add, Nat.sub_self] at h ⊢
    rw [h]
    simp
  · have h := hT (n + 1)
    rw [ribTermR_eq, map_mul, zR, zR, Nat.add_sub_cancel, Nat.add_sub_cancel, shiftS_prodR_succ,
      prodR_succ']
    linear_combination (shiftS 2 (prodR n) * shiftS (2 * (n + 1 : ℕ)) psiR) * h

theorem zR_zero : zR 0 = 0 := by
  simp [zR, shiftS_zero]

theorem dvd_zR (N : ℕ) : (X : PR⟦X⟧) ^ N ∣ zR N := by
  have h : (X : ℚ⟦X⟧) ^ N ∣ thetaCoeff N :=
    X_pow_dvd_iff.2 fun k hk => coeff_thetaCoeff_of_lt hk
  have h' := map_dvd scR h
  rw [map_pow, map_X] at h'
  exact (h'.mul_right _).mul_right _ |>.mul_right _

theorem shiftS_ribbonR (hT : TeleStep) (N : ℕ) :
    shiftS 2 (ribbonR N) - ribbonR N = zR (N + 1) := by
  rw [ribbonR, map_sum, ← Finset.sum_sub_distrib]
  simp_rw [telescope hT]
  rw [Finset.sum_range_sub, zR_zero, sub_zero]

theorem shift_casR : shift 2 casR = casR := by
  simp [casR, shift_apply, map_rat_smul]

theorem shiftS_expR : shiftS 2 expR = expR := by
  ext n
  simp only [shiftS, expR, coeff_map, coeff_mk, map_rat_smul, map_pow, shift_casR]

theorem evB_feR : evB feR = 0 := by
  simp only [feR, map_rat_smul, map_sub, map_pow, map_add, evB_C, evB_X, Polynomial.X_comp,
    map_one, sub_self, smul_zero]

theorem evBS_psiR : PowerSeries.map evB psiR = 0 := by
  rw [psiR, map_mul, map_C, evB_feR, map_zero, zero_mul]

theorem evBS_ribbonR (N : ℕ) : PowerSeries.map evB (ribbonR N) = PowerSeries.map evB expR := by
  rw [ribbonR, Finset.sum_range_succ', map_add, map_sum]
  have h0 : ∀ m ∈ Finset.range N, PowerSeries.map evB (ribTermR (m + 1)) = 0 := fun m _ => by
    rw [ribTermR_eq, prodR_succ', map_mul, map_mul, evBS_psiR, zero_mul, mul_zero]
  rw [Finset.sum_eq_zero h0, zero_add, ribTermR, thetaCoeff_zero]
  simp only [map_one, pow_zero, one_mul, kProdR, prodR, Finset.range_zero, Finset.prod_empty,
    Nat.cast_zero, mul_zero, shiftS_zero, mul_one]
  rw [gaussX_eq, expX_eq, expR_eq, exp_mul_exp_eq_exp_add, map_exS, map_exS]
  congr 1
  simp only [casR, map_add, map_mul, map_pow, map_rat_smul, map_sub, map_one, evB_C, evB_X,
    Polynomial.X_comp]
  have e : ∀ q : ℚ, evB (algebraMap ℚ PR q) = Polynomial.C q := fun q => by
    rw [Polynomial.algebraMap_apply, evB_C, Polynomial.algebraMap_apply, Polynomial.C_comp,
      Algebra.algebraMap_self, RingHom.id_apply]
  simp only [e, Polynomial.smul_eq_C_mul]
  rw [show (Polynomial.C (-1 / 16 : ℚ)) = Polynomial.C (-1 / 4) * Polynomial.C (1 / 4) by
      rw [← Polynomial.C_mul]; norm_num,
    show (Polynomial.C (-1 / 8 : ℚ)) = Polynomial.C (-1 / 4) * Polynomial.C (1 / 4) * 2 by
      rw [← Polynomial.C_mul, ← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num]
  ring

/-- `ribbonR N ≡ exp(-h(μ-1)/16)` mod `h^N`, given the one-step identity. -/
theorem ribbonR_sub_dvd_of (hT : TeleStep) (N : ℕ) : (X : PR⟦X⟧) ^ N ∣ ribbonR N - expR := by
  refine X_pow_dvd_iff.2 fun k hk => eq_zero_of_shift ?_ ?_
  · have h := congrArg (coeff k) (shiftS_ribbonR hT N)
    rw [X_pow_dvd_iff.1 (dvd_zR (N + 1)) k (by omega), map_sub, sub_eq_zero] at h
    have h2 := congrArg (coeff k) shiftS_expR
    simp only [shiftS, coeff_map] at h h2
    rw [map_sub, map_sub, h, h2]
  · have h := congrArg (coeff k) (evBS_ribbonR N)
    simp only [coeff_map] at h
    rw [map_sub, map_sub, h, sub_self]

end RibbonScalar

end UhSl2
