/-
The equation of the relative representations is irreducible: genus zero.
-/
import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.Skein.RogerYang.Independence.RelativeMatrices
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The equation of the relative representations in genus zero

For genus zero and `k + 3` punctures a representation is given by parameters for all but one
parabolic, one of them with a scale `t`.  The last peripheral has trace `-2` exactly when
`sphereEquation` vanishes, which has degree one in `t`; its two coefficients have no common
factor.

## Main results

* `irreducible_sphereEquation`: the equation is irreducible.
-/

open Matrix MvPolynomial

namespace Skein.RogerYang.RelativeVariety

variable {k : ℕ}

/-- The parameters: two for each parabolic but one, and the scale of the first of them. -/
abbrev SphereParam (k : ℕ) := Option (Fin (k + 2) × Fin 2)

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The vector of the `j`th parabolic. -/
def sphereVec (x : SphereParam k → R) (j : Fin (k + 2)) (c : Fin 2) : R := x (some (j, c))

/-- The product of the parabolics but the scaled one. -/
def sphereTail (x : SphereParam k → R) : SpecialLinearGroup (Fin 2) R :=
  (List.ofFn fun i : Fin (k + 1) => negUnipotent 1 (sphereVec x i.succ)).prod

/-- Ring homomorphisms respect the product `sphereTail`. -/
theorem map_sphereTail (f : R →+* S) (x : SphereParam k → R) :
    SpecialLinearGroup.map f (sphereTail x) = sphereTail (f ∘ x) := by
  simp only [sphereTail, map_list_prod, List.map_ofFn, Function.comp_def, map_negUnipotent,
    map_one]
  rfl

/-- Ring homomorphisms respect traces. -/
theorem map_trace_fin_two (f : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    f (Matrix.trace M) = Matrix.trace (M.map f) := by
  simp [trace_fin_two]

end Ring

/-- The equation, as a polynomial in the parameters. -/
noncomputable def sphereEquation (k : ℕ) : MvPolynomial (SphereParam k) ℂ :=
  Matrix.trace (negUnipotent (X none) (sphereVec X 0) * sphereTail X :
    SpecialLinearGroup (Fin 2) (MvPolynomial (SphereParam k) ℂ)).1 + 2

/-- The value of the equation. -/
theorem eval_sphereEquation (y : SphereParam k → ℂ) :
    eval y (sphereEquation k) =
      Matrix.trace (negUnipotent (y none) (sphereVec y 0) * sphereTail y :
        SpecialLinearGroup (Fin 2) ℂ).1 + 2 := by
  have hy : eval y ∘ (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) = y := by
    funext i; simp
  have hv : eval y ∘ sphereVec (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) 0 =
      sphereVec y 0 := by
    funext c; simp [sphereVec]
  have h := congrArg (fun L : SpecialLinearGroup (Fin 2) ℂ => Matrix.trace L.1)
    (show SpecialLinearGroup.map (eval y) (negUnipotent (X none) (sphereVec X 0) * sphereTail X) =
      negUnipotent (y none) (sphereVec y 0) * sphereTail y by
      rw [map_mul, map_negUnipotent, map_sphereTail, hy, hv, eval_X])
  rw [sphereEquation, map_add, map_ofNat, ← h]
  congr 1
  exact map_trace_fin_two _ _

/-- A polynomial fixed by the constant substitutions for a variable is free of it. -/
theorem notMem_vars_of_aeval_update {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℂ} {i : σ}
    (h : aeval (Function.update X i (C 0)) p = p) : p.degreeOf i = 0 ∧ i ∉ p.vars := by
  have h0 : p.degreeOf i = 0 := h ▸ degreeOf_aeval_update_C p i 0
  refine ⟨h0, fun hi => ?_⟩
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).1 hi
  exact Finsupp.mem_support_iff.1 hid (Nat.le_zero.1 ((monomial_le_degreeOf i hd).trans h0.le))

/-- `-a² - c` and `b² - c'`, with `c`, `c'` free of the variables `a` and `b`, share no prime. -/
theorem not_prime_dvd_sq_sub {σ : Type*} [DecidableEq σ] {π c c' : MvPolynomial σ ℂ}
    (hπ : Prime π) {a b : σ} (hab : a ≠ b) (hca : c.degreeOf a = 0) (hcb : c.degreeOf b = 0)
    (hcb' : c'.degreeOf b = 0)
    (h : π ∣ -X a ^ 2 - c) (h' : π ∣ X b ^ 2 - c') : False := by
  have hne : -X a ^ 2 - c ≠ 0 := by
    intro h0
    have e0 := congrArg (aeval (R := ℂ) (Function.update (X : σ → MvPolynomial σ ℂ) a 0)) h0
    have e1 := congrArg (aeval (R := ℂ) (Function.update (X : σ → MvPolynomial σ ℂ) a 1)) h0
    rw [map_sub, map_neg, map_pow, aeval_X, Function.update_self, aeval_update_eq_self hca,
      map_zero] at e0 e1
    have : (1 : MvPolynomial σ ℂ) = 0 := by linear_combination e0 - e1
    exact one_ne_zero this
  have hfree : (-X a ^ 2 - c).degreeOf b = 0 := by
    refine (notMem_vars_of_aeval_update ?_).1
    rw [map_sub, map_neg, map_pow, aeval_X, Function.update_of_ne hab, aeval_update_eq_self hcb]
  have hfix := aeval_update_eq_self_of_dvd hne h hfree
  have h1 : π ∣ 2 * X b + 1 := by
    have := map_dvd (aeval (R := ℂ) (Function.update (X : σ → MvPolynomial σ ℂ) b (X b + 1))) h'
    rw [hfix, map_sub, map_pow, aeval_X, Function.update_self, aeval_update_eq_self hcb'] at this
    convert dvd_sub this h' using 1
    ring
  have h2 : π ∣ C (2 : ℂ) := by
    have := map_dvd (aeval (R := ℂ) (Function.update (X : σ → MvPolynomial σ ℂ) b (X b + 1))) h1
    rw [hfix, map_add, map_mul, map_one, map_ofNat, aeval_X, Function.update_self] at this
    convert dvd_sub this h1 using 1
    rw [map_ofNat]
    ring
  exact hπ.not_isUnit (isUnit_of_dvd_unit h2 ((isUnit_iff_ne_zero.2 two_ne_zero).map C))

/-- The trace of `N(u) M`, expanded. -/
theorem trace_nilOfVec_mul {R : Type*} [CommRing R] (u : Fin 2 → R)
    (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (nilOfVec u * M) =
      u 0 * u 1 * (M 1 1 - M 0 0) + u 0 ^ 2 * M 1 0 - u 1 ^ 2 * M 0 1 := by
  simp [trace_fin_two, nilOfVec, Matrix.vecMul, dotProduct]
  ring

/-- Substituting for a variable that is not one of a tail parabolic leaves the tail alone. -/
theorem aeval_update_sphereTail {i : SphereParam k} (hi : ∀ (j : Fin (k + 1)) (c : Fin 2),
    i ≠ some (j.succ, c)) (p : MvPolynomial (SphereParam k) ℂ) (a b : Fin 2) :
    aeval (R := ℂ) (Function.update (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) i p)
        ((sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 a b) =
      (sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 a b := by
  have key : ∀ (φ : MvPolynomial (SphereParam k) ℂ →+* MvPolynomial (SphereParam k) ℂ),
      (∀ (j : Fin (k + 1)) (c : Fin 2), φ (X (some (j.succ, c))) = X (some (j.succ, c))) →
      SpecialLinearGroup.map φ (sphereTail X) = sphereTail X := by
    intro φ hφ
    rw [map_sphereTail]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
      congrArg (negUnipotent 1) (funext fun c => hφ j c)))
  refine congrArg (fun L : SpecialLinearGroup (Fin 2) _ => L.1 a b)
    (key (aeval (R := ℂ) (Function.update
      (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) i p)).toRingHom fun j c => ?_)
  show aeval _ (X (some (j.succ, c))) = _
  rw [aeval_X, Function.update_of_ne (hi j c).symm]

/-- Parameters separating the tail from scalars. -/
theorem exists_sphere_test_points (k : ℕ) :
    (∃ y : SphereParam k → ℂ, Matrix.trace (sphereTail y).1 ≠ 2) ∧
      ∃ y : SphereParam k → ℂ,
        Matrix.trace (nilOfVec (sphereVec y 0) * (sphereTail y).1) ≠ 0 := by
  constructor
  · let y : SphereParam k → ℂ := fun i => match i with
      | none => 0
      | some (j, c) => if ((j : ℕ) = 1 ∧ c = 0) ∨ ((j : ℕ) = 2 ∧ c = 1) then 1 else 0
    refine ⟨y, ?_⟩
    cases k with
    | zero =>
      simp only [sphereTail, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, trace_negUnipotent]
      norm_num
    | succ k =>
      have h1 : sphereVec y (Fin.succ 0) = ![1, 0] := by
        funext c; fin_cases c <;> simp [sphereVec, y]
      have h2 : sphereVec y (Fin.succ 0).succ = ![0, 1] := by
        funext c
        fin_cases c <;> simp [sphereVec, y, Nat.mod_eq_of_lt (show 2 < k + 1 + 2 by omega)]
      have h3 : ∀ j : Fin k, negUnipotent (1 : ℂ) (sphereVec y j.succ.succ.succ) = -1 :=
        fun j => by
          rw [show sphereVec y j.succ.succ.succ = 0 by funext c; simp [sphereVec, y],
            negUnipotent_zero]
      simp only [sphereTail, List.ofFn_succ, List.prod_cons, h1, h2, h3, List.ofFn_const,
        List.prod_replicate]
      rcases neg_one_pow_eq_or (SpecialLinearGroup (Fin 2) ℂ) k with e | e <;>
        norm_num [e, coe_negUnipotent, nilOfVec, trace_fin_two, Matrix.mul_apply,
          Fin.sum_univ_two]
  · let y : SphereParam k → ℂ := fun i => match i with
      | none => 0
      | some (j, c) => if ((j : ℕ) = 0 ∧ c = 1) ∨ ((j : ℕ) = 1 ∧ c = 0) then 1 else 0
    refine ⟨y, ?_⟩
    have h0 : sphereVec y 0 = ![0, 1] := by
      funext c; fin_cases c <;> simp [sphereVec, y]
    have h1 : sphereVec y (Fin.succ 0) = ![1, 0] := by
      funext c; fin_cases c <;> simp [sphereVec, y]
    have h3 : ∀ j : Fin k, negUnipotent (1 : ℂ) (sphereVec y j.succ.succ) = -1 :=
      fun j => by
        rw [show sphereVec y j.succ.succ = 0 by funext c; simp [sphereVec, y], negUnipotent_zero]
    simp only [sphereTail, List.ofFn_succ, List.prod_cons, h0, h1, h3, List.ofFn_const,
      List.prod_replicate]
    rcases neg_one_pow_eq_or (SpecialLinearGroup (Fin 2) ℂ) k with e | e <;>
      simp [e, coe_negUnipotent, nilOfVec, trace_fin_two, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]

/-- A prime factor of both coefficients divides all entries of the tail minus `1`. -/
theorem prime_dvd_sphereTail_sub_one {π : MvPolynomial (SphereParam k) ℂ} (hπ : Prime π)
    (hf : π ∣ -Matrix.trace (nilOfVec (sphereVec X 0) * (sphereTail (X : SphereParam k → _)).1))
    (hg : π ∣ 2 - Matrix.trace (sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1)
    (i j : Fin 2) :
    π ∣ ((sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 - 1) i j := by
  have hg0 : (2 : MvPolynomial (SphereParam k) ℂ) -
      Matrix.trace (sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 ≠ 0 := by
    obtain ⟨y, hy⟩ := (exists_sphere_test_points k).1
    intro h0
    have h := congrArg (eval y) h0
    rw [map_sub, map_ofNat, map_zero, sub_eq_zero, map_trace_fin_two] at h
    have hmap := congrArg Subtype.val (map_sphereTail (eval y)
      (X : SphereParam k → MvPolynomial (SphereParam k) ℂ))
    rw [show eval y ∘ (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) = y by
      funext i; simp] at hmap
    exact hy ((congrArg Matrix.trace hmap).symm.trans h.symm)
  rw [trace_fin_two] at hg hg0
  have hfree : ∀ i : SphereParam k, (∀ (j : Fin (k + 1)) c, i ≠ some (j.succ, c)) →
      ∀ p, aeval (Function.update X i p) π = π := by
    intro i hi
    refine aeval_update_eq_self_of_dvd hg0 hg ((notMem_vars_of_aeval_update ?_).1)
    rw [map_sub, map_ofNat, map_add, aeval_update_sphereTail hi, aeval_update_sphereTail hi]
  have hne : ∀ (c' : Fin 2) (j : Fin (k + 1)) (c : Fin 2),
      (some ((0 : Fin (k + 2)), c') : SphereParam k) ≠ some (j.succ, c) := by
    intro c' j c h
    exact Fin.succ_ne_zero j (Prod.ext_iff.1 (Option.some_injective _ h)).1.symm
  rw [trace_nilOfVec_mul, dvd_neg] at hf
  simp only [sphereVec] at hf
  have hu : ∀ a b : ℂ, π ∣ C a * C b *
      ((sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 1 1 -
        (sphereTail (X : SphereParam k → _)).1 0 0) +
        C a ^ 2 * (sphereTail (X : SphereParam k → _)).1 1 0 -
        C b ^ 2 * (sphereTail (X : SphereParam k → _)).1 0 1 := by
    intro a b
    have h := map_dvd (aeval (R := ℂ) (Function.update
      (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) (some (0, 0)) (C a))) hf
    simp only [hfree _ (hne 0), map_sub, map_add, map_mul, map_pow, aeval_X,
      aeval_update_sphereTail (hne 0), Function.update_self,
      Function.update_of_ne (show (some (0, 1) : SphereParam k) ≠ some (0, 0) by simp)] at h
    have h' := map_dvd (aeval (R := ℂ) (Function.update
      (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) (some (0, 1)) (C b))) h
    simpa only [hfree _ (hne 1), map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      algebraMap_eq, aeval_update_sphereTail (hne 1), Function.update_self] using h'
  have hu10 := hu 1 0
  have hu01 := hu 0 1
  have hu11 := hu 1 1
  simp only [map_one, map_zero] at hu10 hu01 hu11
  ring_nf at hu10 hu01
  have h2 : ∀ z : MvPolynomial (SphereParam k) ℂ, π ∣ 2 * z → π ∣ z := fun z hz =>
    (hπ.dvd_mul.1 hz).resolve_left fun h => hπ.not_isUnit (isUnit_of_dvd_unit h (by
      rw [← map_ofNat (C : ℂ →+* MvPolynomial (SphereParam k) ℂ) 2]
      exact (isUnit_iff_ne_zero.2 two_ne_zero).map C))
  have hd : π ∣ (sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 1 1 -
      (sphereTail (X : SphereParam k → _)).1 0 0 := by
    convert dvd_sub (dvd_sub hu11 hu10) hu01 using 1
    ring
  fin_cases i <;> fin_cases j <;> simp
  · refine h2 _ ?_
    convert (dvd_add hg hd).neg_right using 1
    ring
  · simpa using hu01
  · exact hu10
  · refine h2 _ ?_
    convert (dvd_sub hg hd).neg_right using 1
    ring

/-- No prime divides both coefficients of the equation. -/
theorem not_prime_dvd_sphere_coefficients {π : MvPolynomial (SphereParam k) ℂ} (hπ : Prime π)
    (hf : π ∣ -Matrix.trace (nilOfVec (sphereVec X 0) * (sphereTail (X : SphereParam k → _)).1))
    (hg : π ∣ 2 - Matrix.trace
      (sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1) :
    False := by
  have hQ1 := prime_dvd_sphereTail_sub_one hπ hf hg
  set u := sphereVec (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) (Fin.last (k + 1))
    with hu'
  obtain ⟨Q', hQ', hQf⟩ : ∃ Q' : SpecialLinearGroup (Fin 2) (MvPolynomial (SphereParam k) ℂ),
      sphereTail X = Q' * negUnipotent 1 u ∧ ∀ c p a b,
        aeval (Function.update X (some (Fin.last (k + 1), c)) p) (Q'.1 a b) = Q'.1 a b := by
    refine ⟨(List.ofFn fun i : Fin k => negUnipotent 1 (sphereVec X i.castSucc.succ)).prod, ?_,
      fun c p a b => ?_⟩
    · rw [sphereTail, List.ofFn_succ', List.prod_concat, hu', Fin.succ_last]
    · set φ : MvPolynomial (SphereParam k) ℂ →ₐ[ℂ] MvPolynomial (SphereParam k) ℂ :=
        aeval (Function.update X (some (Fin.last (k + 1), c)) p)
      refine congrArg (fun L : SpecialLinearGroup (Fin 2) _ => L.1 a b) (show
        SpecialLinearGroup.map φ.toRingHom _ = _ from ?_)
      rw [map_list_prod, List.map_ofFn]
      congr 2
      funext i
      rw [Function.comp_apply, map_negUnipotent, map_one]
      congr 1
      funext c'
      have : (some (i.castSucc.succ, c') : SphereParam k) ≠ some (Fin.last (k + 1), c) := by
        intro h
        have h' := congrArg Fin.val (Prod.ext_iff.1 (Option.some_injective _ h)).1
        simp at h'
        omega
      simp [sphereVec, φ, this]
  have hP : ∀ i j, π ∣ (negUnipotent (1 : MvPolynomial (SphereParam k) ℂ) u).1 i j -
      (adjugate Q'.1) i j := by
    intro i j
    have e : (negUnipotent (1 : MvPolynomial (SphereParam k) ℂ) u).1 - adjugate Q'.1 =
        adjugate Q'.1 *
          ((sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1 - 1) := by
      rw [mul_sub, mul_one, hQ', SpecialLinearGroup.coe_mul, ← mul_assoc, adjugate_mul, Q'.2,
        one_smul, one_mul]
    rw [← Matrix.sub_apply, e, Matrix.mul_apply]
    exact Finset.dvd_sum fun t _ => (hQ1 t j).mul_left _
  have h01 := hP 0 1
  have h10 := hP 1 0
  simp [coe_negUnipotent, nilOfVec, adjugate_fin_two, hu', sphereVec] at h01 h10
  have hfr : ∀ c a b, (Q'.1 a b).degreeOf (some (Fin.last (k + 1), c)) = 0 := fun c a b => by
    rw [← hQf c (C 0) a b]
    exact degreeOf_aeval_update_C _ _ _
  refine not_prime_dvd_sq_sub hπ (a := some (Fin.last (k + 1), 0))
    (b := some (Fin.last (k + 1), 1)) (c := -Q'.1 0 1) (c' := -Q'.1 1 0) (by simp) ?_ ?_ ?_ ?_ ?_
  · simpa [degreeOf_neg] using hfr 0 0 1
  · simpa [degreeOf_neg] using hfr 1 0 1
  · simpa [degreeOf_neg] using hfr 1 1 0
  · simpa using h01
  · simpa using h10

/-- The equation of the relative representations in genus zero is irreducible. -/
theorem irreducible_sphereEquation (k : ℕ) : Irreducible (sphereEquation k) := by
  have he : sphereEquation k =
      -Matrix.trace (nilOfVec (sphereVec X 0) * (sphereTail (X : SphereParam k → _)).1) * X none +
        (2 - Matrix.trace (sphereTail (X : SphereParam k → MvPolynomial (SphereParam k) ℂ)).1) := by
    rw [sphereEquation, SpecialLinearGroup.coe_mul, coe_negUnipotent, neg_mul, add_mul, one_mul,
      Matrix.smul_mul, trace_neg, trace_add, trace_smul, smul_eq_mul]
    ring
  have hn : ∀ (j : Fin (k + 1)) c, (none : SphereParam k) ≠ some (j.succ, c) := fun j c => by simp
  rw [he]
  refine irreducible_mul_X_add _ _ none ?_ (notMem_vars_of_aeval_update ?_).2
    (notMem_vars_of_aeval_update ?_).2 fun d hdf hdg => ?_
  · obtain ⟨y, hy⟩ := (exists_sphere_test_points k).2
    intro h0
    have hy' : eval y ∘ (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) = y := by
      funext i; simp
    have h := congrArg (eval y) (neg_eq_zero.1 h0)
    have hmap := congrArg Subtype.val (map_sphereTail (eval y)
      (X : SphereParam k → MvPolynomial (SphereParam k) ℂ))
    rw [hy'] at hmap
    rw [map_zero, map_trace_fin_two, Matrix.map_mul] at h
    have hv : (nilOfVec (sphereVec (X : SphereParam k → MvPolynomial (SphereParam k) ℂ) 0)).map
        (eval y) = nilOfVec (sphereVec y 0) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [nilOfVec, sphereVec]
    rw [hv] at h
    exact hy ((congrArg (fun M => Matrix.trace (nilOfVec (sphereVec y 0) * M)) hmap).symm.trans h)
  · simp only [trace_nilOfVec_mul, sphereVec, map_neg, map_sub, map_add, map_mul, map_pow,
      aeval_X, aeval_update_sphereTail hn, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne]
  · simp only [trace_fin_two, map_sub, map_add, map_ofNat, aeval_update_sphereTail hn]
  · by_contra hu
    by_cases hd : d = 0
    · rw [hd, zero_dvd_iff] at hdf hdg
      exact not_prime_dvd_sphere_coefficients (X_prime (i := (none : SphereParam k)))
        (by rw [hdf]; exact dvd_zero _) (by rw [hdg]; exact dvd_zero _)
    obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd
    exact not_prime_dvd_sphere_coefficients hπ.prime (hπd.trans hdf) (hπd.trans hdg)

end Skein.RogerYang.RelativeVariety
