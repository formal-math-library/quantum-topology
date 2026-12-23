/-
The equation of the relative representations is irreducible: positive genus.
-/
import Canon.Lemmas.Algebra.MvPolynomialFactors
import Canon.Lemmas.Skein.RogerYang.Independence.RelativeMatrices
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The equation of the relative representations in positive genus

For genus `m + 1` and `l + 1` punctures a representation is given by parameters for all but the
last generator `B` of the last handle, by the matrix `B` and by parameters for all but one
parabolic.  The remaining peripheral has trace `-2` exactly when `handleEquation` vanishes, a
quadratic form in `B` whose coefficients have no common factor and which is no product of two
linear forms.

## Main results

* `irreducible_handleEquation`: the equation is irreducible.
-/

open Matrix MvPolynomial
open scoped commutatorElement

namespace Skein.RogerYang.RelativeVariety

variable {m l : ℕ}

/-- The parameters: four for each `A i`, four for each `B i` but the last, two for each
parabolic but one. -/
abbrev HandleParam (m l : ℕ) := (Fin (m + 1) × Fin 4) ⊕ (Fin m × Fin 4) ⊕ (Fin l × Fin 2)

section Ring

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The matrix `A i` of the parameters `x`. -/
def handleA (x : HandleParam m l → R) (i : Fin (m + 1)) : SpecialLinearGroup (Fin 2) R :=
  fourElementary fun k => x (.inl (i, k))

/-- The matrix `B i` of the parameters `x`, for the handles before the last. -/
def handleB (x : HandleParam m l → R) (i : Fin m) : SpecialLinearGroup (Fin 2) R :=
  fourElementary fun k => x (.inr (.inl (i, k)))

/-- The parabolic matrices of the parameters `x`. -/
def handleP (x : HandleParam m l → R) (j : Fin l) : SpecialLinearGroup (Fin 2) R :=
  negUnipotent 1 fun k => x (.inr (.inr (j, k)))

/-- The product of the parabolics and of the commutators of the handles before the last. -/
def handlePrefix (x : HandleParam m l → R) : SpecialLinearGroup (Fin 2) R :=
  (List.ofFn (handleP x)).prod * (List.ofFn fun i => ⁅handleA x i.castSucc, handleB x i⁆).prod

/-- Ring homomorphisms respect the matrices `A i`. -/
theorem map_handleA (f : R →+* S) (x : HandleParam m l → R) (i : Fin (m + 1)) :
    SpecialLinearGroup.map f (handleA x i) = handleA (f ∘ x) i :=
  map_fourElementary f _

/-- Ring homomorphisms respect the matrices `B i`. -/
theorem map_handleB (f : R →+* S) (x : HandleParam m l → R) (i : Fin m) :
    SpecialLinearGroup.map f (handleB x i) = handleB (f ∘ x) i :=
  map_fourElementary f _

/-- Ring homomorphisms respect the parabolics. -/
theorem map_handleP (f : R →+* S) (x : HandleParam m l → R) (j : Fin l) :
    SpecialLinearGroup.map f (handleP x j) = handleP (f ∘ x) j := by
  rw [handleP, map_negUnipotent, map_one]
  rfl

/-- Ring homomorphisms respect the product `handlePrefix`. -/
theorem map_handlePrefix (f : R →+* S) (x : HandleParam m l → R) :
    SpecialLinearGroup.map f (handlePrefix x) = handlePrefix (f ∘ x) := by
  simp [handlePrefix, map_list_prod, List.map_ofFn, Function.comp_def, map_handleA, map_handleB,
    map_handleP, map_commutatorElement]

end Ring

/-- The generic matrix `!![b 0, b 1; b 2, b 3]`. -/
def matOfVec {R : Type*} (b : Fin 4 → R) : Matrix (Fin 2) (Fin 2) R := !![b 0, b 1; b 2, b 3]

/-- The equation, as a polynomial in all parameters. -/
noncomputable def handleEquation (m l : ℕ) : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ :=
  commForm (handlePrefix fun i => X (.inr i) : SpecialLinearGroup (Fin 2) _).1
    (handleA (fun i => X (.inr i)) (Fin.last m)).1 (matOfVec fun i => X (.inl i))

/-- The value of the equation. -/
theorem eval_handleEquation (y : Fin 4 ⊕ HandleParam m l → ℂ) :
    eval y (handleEquation m l) = commForm (handlePrefix (y ∘ .inr)).1
      (handleA (y ∘ .inr) (Fin.last m)).1 (matOfVec (y ∘ .inl)) := by
  have hB : (matOfVec fun i => (X (.inl i) : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ)).map (eval y)
      = matOfVec (y ∘ .inl) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfVec]
  have hx : (eval y) ∘ (fun i => (X (.inr i) : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ))
      = y ∘ .inr := by
    funext i; simp
  have hY := congrArg Subtype.val
    (map_handlePrefix (eval y) fun i => (X (.inr i) : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ))
  have hA := congrArg Subtype.val
    (map_handleA (eval y) (fun i => (X (.inr i) : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ))
      (Fin.last m))
  rw [hx] at hY hA
  rw [handleEquation, map_commForm, hB]
  exact congrArg₂ (fun P Q => commForm P Q _) hY hA

/-- The values of the form at the four matrix units. -/
theorem commForm_single {R : Type*} [CommRing R] (Y A : Matrix (Fin 2) (Fin 2) R) :
    commForm Y A (matOfVec ![1, 0, 0, 0]) = -((Y * A) 1 0 * A 0 1) ∧
      commForm Y A (matOfVec ![0, 1, 0, 0]) = (Y * A) 1 0 * A 1 0 ∧
      commForm Y A (matOfVec ![0, 0, 1, 0]) = (Y * A) 0 1 * A 0 1 ∧
      commForm Y A (matOfVec ![0, 0, 0, 1]) = -((Y * A) 0 1 * A 1 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [commForm, matOfVec, trace_fin_two, det_fin_two, adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- The last parameter of the last `A`. -/
abbrev lastParam (m l : ℕ) : HandleParam m l := .inl (Fin.last m, 3)

/-- Two polynomial matrices that differ from each other by `lowerUni` of the last parameter, one
of them free of it, share no prime factor of their off-diagonal entries. -/
theorem not_prime_dvd_offDiag {π : MvPolynomial (HandleParam m l) ℂ} (hπ : Prime π)
    (M' : SpecialLinearGroup (Fin 2) (MvPolynomial (HandleParam m l) ℂ))
    (hM' : ∀ i j c, aeval (Function.update X (lastParam m l) (C c)) (M'.1 i j) = M'.1 i j)
    (h0 : M'.1 0 1 ≠ 0)
    (h01 : π ∣ (M' * lowerUni (X (lastParam m l))).1 0 1)
    (h10 : π ∣ (M' * lowerUni (X (lastParam m l))).1 1 0) : False := by
  set d := lastParam m l
  simp [coe_lowerUni, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hfree : ∀ i j, (M'.1 i j).degreeOf d = 0 := fun i j => by
    rw [← hM' i j 0]
    exact degreeOf_aeval_update_C _ _ _
  have hfix : ∀ p : MvPolynomial (HandleParam m l) ℂ,
      aeval (Function.update X d p) π = π :=
    aeval_update_eq_self_of_dvd h0 h01 (hfree 0 1)
  have h11 : π ∣ M'.1 1 1 := by
    have h := map_dvd (aeval (R := ℂ) (Function.update
      (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) d (X d + 1))) h10
    rw [hfix, map_add, map_mul, aeval_X, Function.update_self,
      aeval_update_eq_self (hfree 1 0), aeval_update_eq_self (hfree 1 1)] at h
    have := dvd_sub h h10
    simpa [mul_add] using this
  refine hπ.not_isUnit (isUnit_of_dvd_one ?_)
  rw [show (1 : MvPolynomial (HandleParam m l) ℂ) = M'.1 0 0 * M'.1 1 1 - M'.1 0 1 * M'.1 1 0 by
    rw [← det_fin_two]; exact M'.2.symm]
  exact dvd_sub (h11.mul_left _) (h01.mul_right _)

/-- The point of the parameters at which the last `A` is `upperUni 1` and all else is trivial. -/
noncomputable def unitPoint (m l : ℕ) : HandleParam m l → ℂ :=
  Function.update 0 (.inl (Fin.last m, 0)) 1

/-- The parameters with the last one set to `0`. -/
noncomputable def freeParams (m l : ℕ) : HandleParam m l → MvPolynomial (HandleParam m l) ℂ :=
  Function.update X (lastParam m l) 0

/-- Substituting for the last parameter leaves `freeParams` alone. -/
theorem aeval_comp_freeParams (c : ℂ) :
    (aeval (Function.update X (lastParam m l) (C c)) :
      MvPolynomial (HandleParam m l) ℂ →ₐ[ℂ] _).toRingHom ∘ freeParams m l = freeParams m l := by
  funext i
  by_cases hi : i = lastParam m l <;> simp [freeParams, hi]

/-- Evaluating `freeParams` at `unitPoint` gives `unitPoint`. -/
theorem eval_comp_freeParams : eval (unitPoint m l) ∘ freeParams m l = unitPoint m l := by
  funext i
  by_cases hi : i = lastParam m l
  · subst hi
    simp [freeParams, unitPoint]
  · simp [freeParams, hi]

/-- The last `A` is a matrix free of the last parameter times `lowerUni` of it. -/
theorem handleA_last :
    handleA (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) (Fin.last m) =
      handleA (freeParams m l) (Fin.last m) * lowerUni (X (lastParam m l)) := by
  rw [handleA, fourElementary_eq_mul, handleA]
  congr 2
  funext k
  by_cases hk : k = 3 <;> simp [hk, freeParams]

/-- The product `handlePrefix` does not involve the last parameter. -/
theorem handlePrefix_X :
    handlePrefix (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) =
      handlePrefix (freeParams m l) := by
  have hP : handleP (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) =
      handleP (freeParams m l) := by
    funext j; simp [handleP, freeParams]
  have hA : ∀ i : Fin m, handleA (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ)
      i.castSucc = handleA (freeParams m l) i.castSucc := fun i => by
    simp [handleA, freeParams, Fin.castSucc_ne_last]
  have hB : ∀ i : Fin m, handleB (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ)
      i = handleB (freeParams m l) i := fun i => by
    simp [handleB, freeParams]
  simp [handlePrefix, hP, hA, hB]

/-- At `unitPoint` the last `A` is `upperUni 1`. -/
theorem handleA_unitPoint : handleA (unitPoint m l) (Fin.last m) = upperUni 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [handleA, unitPoint, fourElementary, coe_upperUni, coe_lowerUni, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- At `unitPoint` the product `handlePrefix` is a sign. -/
theorem handlePrefix_unitPoint : handlePrefix (unitPoint m l) = (-1) ^ l := by
  have hz : ∀ i : Fin m,
      ⁅handleA (unitPoint m l) i.castSucc, handleB (unitPoint m l) i⁆ = 1 := fun i => by
    simp [handleA, handleB, unitPoint, Fin.castSucc_ne_last, ← Pi.zero_def, fourElementary_zero]
  have hP : ∀ j, handleP (unitPoint m l) j = -1 := fun j => by
    simp [handleP, unitPoint, ← Pi.zero_def, negUnipotent_zero]
  simp [handlePrefix, hz, funext hP, List.ofFn_const]

/-- A matrix of the shape `handlePrefix * A` or `A` shares no prime in its off-diagonal entries. -/
theorem not_prime_dvd_mul_handleA {π : MvPolynomial (HandleParam m l) ℂ} (hπ : Prime π)
    (L : SpecialLinearGroup (Fin 2) (MvPolynomial (HandleParam m l) ℂ))
    (hL : ∀ c, SpecialLinearGroup.map (aeval (Function.update X (lastParam m l) (C c)) :
      MvPolynomial (HandleParam m l) ℂ →ₐ[ℂ] _).toRingHom L = L)
    (hL0 : SpecialLinearGroup.map (eval (unitPoint m l)) L = 1 ∨
      SpecialLinearGroup.map (eval (unitPoint m l)) L = -1)
    (h01 : π ∣ (L * handleA (X : HandleParam m l → _) (Fin.last m)).1 0 1)
    (h10 : π ∣ (L * handleA (X : HandleParam m l → _) (Fin.last m)).1 1 0) : False := by
  rw [handleA_last, ← mul_assoc] at h01 h10
  set N := L * handleA (freeParams m l) (Fin.last m) with hN
  refine not_prime_dvd_offDiag hπ N (fun i j c => ?_) (fun h0 => ?_) h01 h10
  · have h : SpecialLinearGroup.map (aeval (Function.update X (lastParam m l) (C c)) :
        MvPolynomial (HandleParam m l) ℂ →ₐ[ℂ] _).toRingHom N = N := by
      rw [hN, map_mul, hL, map_handleA, aeval_comp_freeParams]
    exact congrArg (fun P : SpecialLinearGroup (Fin 2) _ => P.1 i j) h
  · have h : (SpecialLinearGroup.map (eval (unitPoint m l)) N).1 0 1 = 0 := by
      change eval _ (N.1 0 1) = 0
      rw [h0, map_zero]
    rw [hN, map_mul, map_handleA, eval_comp_freeParams, handleA_unitPoint] at h
    rcases hL0 with e | e <;> simp [e, coe_upperUni] at h

/-- A prime that divides all values of the form divides both off-diagonal entries of `A` or of
`Y * A`. -/
theorem not_forall_prime_dvd_commForm {R : Type*} [CommRing R] {π : R} (hπ : Prime π)
    (Y A : Matrix (Fin 2) (Fin 2) R) (hA : ¬ (π ∣ A 0 1 ∧ π ∣ A 1 0))
    (hM : ¬ (π ∣ (Y * A) 0 1 ∧ π ∣ (Y * A) 1 0)) : ¬ ∀ b, π ∣ commForm Y A (matOfVec b) := by
  intro h
  obtain ⟨e₀, e₁, e₂, e₃⟩ := commForm_single Y A
  have h₀ := h ![1, 0, 0, 0]
  have h₁ := h ![0, 1, 0, 0]
  have h₂ := h ![0, 0, 1, 0]
  have h₃ := h ![0, 0, 0, 1]
  rw [e₀, dvd_neg, hπ.dvd_mul] at h₀
  rw [e₁, hπ.dvd_mul] at h₁
  rw [e₂, hπ.dvd_mul] at h₂
  rw [e₃, dvd_neg, hπ.dvd_mul] at h₃
  tauto

/-- The coefficients of the quadratic form have no common prime factor. -/
theorem not_prime_dvd_coefficients {π : MvPolynomial (HandleParam m l) ℂ} (hπ : Prime π) :
    ¬ ∀ b, π ∣ commForm (handlePrefix (X : HandleParam m l → _)).1
      (handleA (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) (Fin.last m)).1
        (matOfVec b) := by
  refine not_forall_prime_dvd_commForm hπ _ _ (fun h => ?_) fun h => ?_
  · exact not_prime_dvd_mul_handleA hπ 1 (fun _ => map_one _) (Or.inl (map_one _))
      (by rw [one_mul]; exact h.1) (by rw [one_mul]; exact h.2)
  · refine not_prime_dvd_mul_handleA hπ (handlePrefix X) (fun c => ?_) ?_ h.1 h.2
    · rw [handlePrefix_X, map_handlePrefix, aeval_comp_freeParams]
    · rw [handlePrefix_X, map_handlePrefix, eval_comp_freeParams, handlePrefix_unitPoint]
      exact neg_one_pow_eq_or _ l

/-- The test values: the form is no product of two linear forms. -/
theorem ne_mul_linear {k₁ k₂ k₃ k₄ : ℂ} (hk : k₁ * k₂ ≠ k₃ * k₄) (a b : Fin 4 → ℂ)
    (h : ∀ x : Fin 4 → ℂ, k₁ * (x 0 * x 3) + k₂ * (x 1 * x 2) + k₃ * (x 2 * x 3) +
      k₄ * (x 0 * x 1) = (∑ i, a i * x i) * ∑ i, b i * x i) : False := by
  simp only [Fin.sum_univ_four] at h
  have s0 := h ![1, 0, 0, 0]
  have s1 := h ![0, 1, 0, 0]
  have s2 := h ![0, 0, 1, 0]
  have s3 := h ![0, 0, 0, 1]
  have p03 := h ![1, 0, 0, 1]
  have p12 := h ![0, 1, 1, 0]
  have p23 := h ![0, 0, 1, 1]
  have p01 := h ![1, 1, 0, 0]
  have p02 := h ![1, 0, 1, 0]
  simp at s0 s1 s2 s3 p03 p12 p23 p01 p02
  have e03 : k₁ = a 0 * b 3 + a 3 * b 0 := by
    rcases s0 with z | z <;> rcases s3 with w | w <;> rw [z, w] at p03 ⊢ <;>
      linear_combination p03
  have e12 : k₂ = a 1 * b 2 + a 2 * b 1 := by
    rcases s1 with z | z <;> rcases s2 with w | w <;> rw [z, w] at p12 ⊢ <;>
      linear_combination p12
  have e23 : k₃ = a 2 * b 3 + a 3 * b 2 := by
    rcases s2 with z | z <;> rcases s3 with w | w <;> rw [z, w] at p23 ⊢ <;>
      linear_combination p23
  have e01 : k₄ = a 0 * b 1 + a 1 * b 0 := by
    rcases s0 with z | z <;> rcases s1 with w | w <;> rw [z, w] at p01 ⊢ <;>
      linear_combination p01
  have q0 : a 0 * b 0 = 0 := mul_eq_zero.2 s0
  have q2 : a 2 * b 2 = 0 := mul_eq_zero.2 s2
  have e02 : (a 0 * b 2 - a 2 * b 0) ^ 2 = 0 := by
    have : a 0 * b 2 + a 2 * b 0 = 0 := by
      rcases s0 with z | z <;> rcases s2 with w | w <;> rw [z, w] at p02 ⊢ <;>
        simp at p02 <;> simp [p02]
    linear_combination (a 0 * b 2 + a 2 * b 0) * this - 4 * a 2 * b 2 * q0
  refine hk ?_
  rw [e03, e12, e23, e01]
  linear_combination (a 1 * b 3 - a 3 * b 1) * (pow_eq_zero_iff two_ne_zero).1 e02

/-- Parameters where the form is seen not to split. -/
theorem exists_nonsplit_params (m l : ℕ) : ∃ (x : HandleParam m l → ℂ) (k₁ k₂ k₃ k₄ : ℂ),
    k₁ * k₂ ≠ k₃ * k₄ ∧ ∀ b : Fin 4 → ℂ,
      commForm (handlePrefix x).1 (handleA x (Fin.last m)).1 (matOfVec b) =
        k₁ * (b 0 * b 3) + k₂ * (b 1 * b 2) + k₃ * (b 2 * b 3) + k₄ * (b 0 * b 1) := by
  obtain ⟨v, hv⟩ := exists_fourElementary_eq
    (⟨!![2, 0; 0, 1 / 2], by simp [det_fin_two]⟩ : SpecialLinearGroup (Fin 2) ℂ)
  let x : HandleParam m l → ℂ := fun i => match i with
    | .inl (i, k) => if i = Fin.last m then v k else 0
    | .inr (.inl _) => 0
    | .inr (.inr (j, _)) => if (j : ℕ) = 0 then 1 else 0
  have hAl : handleA x (Fin.last m) = fourElementary v := by simp [handleA, x]
  have hz : ∀ i : Fin m, ⁅handleA x i.castSucc, handleB x i⁆ = 1 := fun i => by
    simp [handleA, handleB, x, Fin.castSucc_ne_last, ← Pi.zero_def, fourElementary_zero]
  have hY : handlePrefix x = 1 ∨ handlePrefix x = negUnipotent 1 ![1, 1] ∨
      handlePrefix x = -negUnipotent 1 ![1, 1] := by
    cases l with
    | zero => simp [handlePrefix, hz]
    | succ l =>
      have h0 : handleP x 0 = negUnipotent 1 ![1, 1] := by
        simp only [handleP, x]
        congr 1
        funext k
        fin_cases k <;> simp
      have hs : ∀ j : Fin l, handleP x j.succ = -1 := fun j => by
        simp [handleP, x, ← Pi.zero_def, negUnipotent_zero]
      simp only [handlePrefix, hz, List.ofFn_const, List.prod_replicate, one_pow, mul_one,
        List.ofFn_succ, List.prod_cons, h0, hs]
      rcases neg_one_pow_eq_or (SpecialLinearGroup (Fin 2) ℂ) l with e | e <;> simp [e]
  refine ⟨x, ?_⟩
  rw [hAl, hv]
  rcases hY with e | e | e <;> rw [e]
  · refine ⟨4, -25 / 4, 0, 0, by norm_num, fun b => ?_⟩
    simp [commForm, matOfVec, trace_fin_two, det_fin_two, adjugate_fin_two]
    ring
  · refine ⟨0, -3 / 2, 3 / 4, 3, by norm_num, fun b => ?_⟩
    simp [commForm, matOfVec, coe_negUnipotent, nilOfVec, trace_fin_two, det_fin_two,
      adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · refine ⟨4, -5 / 2, -3 / 4, -3, by norm_num, fun b => ?_⟩
    simp [commForm, matOfVec, coe_negUnipotent, nilOfVec, trace_fin_two, det_fin_two,
      adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The equation, as a form in `B` over the polynomials in the other parameters. -/
theorem sumAlgEquiv_handleEquation (m l : ℕ) :
    sumAlgEquiv ℂ (Fin 4) (HandleParam m l) (handleEquation m l) =
      commForm ((handlePrefix (X : HandleParam m l → _)).1.map C)
        ((handleA (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) (Fin.last m)).1.map C)
        (matOfVec X) := by
  set e := (sumAlgEquiv ℂ (Fin 4) (HandleParam m l)).toRingEquiv.toRingHom with he
  have hx : e ∘ (fun i => X (.inr i)) = C ∘ (X : HandleParam m l → _) := by
    funext i; simp [he]
  have hB : (matOfVec fun i => (X (.inl i) : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ)).map e =
      matOfVec X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfVec, he]
  change e (handleEquation m l) = _
  rw [handleEquation, map_commForm, hB]
  congr 1
  · exact congrArg Subtype.val ((map_handlePrefix e _).trans
      (hx ▸ (map_handlePrefix (C : MvPolynomial (HandleParam m l) ℂ →+* _) X).symm))
  · exact congrArg Subtype.val ((map_handleA e _ _).trans
      (hx ▸ (map_handleA (C : MvPolynomial (HandleParam m l) ℂ →+* _) X _).symm))

/-- The quadratic form with constant matrices is a form of degree 2. -/
theorem isHomogeneous_commForm {R : Type*} [CommRing R] (Y A : Matrix (Fin 2) (Fin 2) R) :
    (commForm (Y.map C) (A.map C) (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R))).IsHomogeneous
      2 := by
  have hX : ∀ i j, (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R) i j).IsHomogeneous 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [matOfVec, isHomogeneous_X]
  have hXa : ∀ i j, (adjugate (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R)) i j).IsHomogeneous
      1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two] <;>
      first | exact hX _ _ | exact (hX _ _).neg
  have hC : ∀ M : Matrix (Fin 2) (Fin 2) R, ∀ i j,
      ((M.map (C : R →+* MvPolynomial (Fin 4) R)) i j).IsHomogeneous 0 :=
    fun M i j => isHomogeneous_C _ _
  have hmul : ∀ {M N : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) R)} {a b : ℕ},
      (∀ i j, (M i j).IsHomogeneous a) → (∀ i j, (N i j).IsHomogeneous b) →
      ∀ i j, ((M * N) i j).IsHomogeneous (a + b) := fun hM hN i j => by
    rw [Matrix.mul_apply]
    exact IsHomogeneous.sum _ _ _ fun k _ => (hM i k).mul (hN k j)
  have hAa : ∀ i j, (adjugate (A.map (C : R →+* MvPolynomial (Fin 4) R)) i j).IsHomogeneous 0 := by
    intro i j
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    exact hC _ i j
  have hW := hmul (hC Y) (hmul (hmul (hmul (hC A) hX) hAa) hXa)
  refine IsHomogeneous.add ?_ ?_
  · rw [trace_fin_two]
    exact (hW 0 0).add (hW 1 1)
  · rw [det_fin_two, ← map_ofNat (C : R →+* MvPolynomial (Fin 4) R) 2]
    exact (((hX 0 0).mul (hX 1 1)).sub ((hX 0 1).mul (hX 1 0))).C_mul _

/-- A common constant factor of the form divides all its values. -/
theorem dvd_commForm_of_C_dvd {R : Type*} [CommRing R] {r : R} (Y A : Matrix (Fin 2) (Fin 2) R)
    (h : C r ∣ commForm (Y.map C) (A.map C) (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R)))
    (v : Fin 4 → R) : r ∣ commForm Y A (matOfVec v) := by
  have h' := map_dvd (eval v) h
  rw [eval_C, map_commForm, Matrix.map_map, Matrix.map_map] at h'
  have hv : (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R)).map (eval v) = matOfVec v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfVec]
  rw [hv] at h'
  simpa [Function.comp_def] using h'

/-- A form that does not split after a ring homomorphism to `ℂ` is no product of linear forms. -/
theorem commForm_ne_mul {R : Type*} [CommRing R] (Y A : Matrix (Fin 2) (Fin 2) R) (φ : R →+* ℂ)
    {k₁ k₂ k₃ k₄ : ℂ} (hk : k₁ * k₂ ≠ k₃ * k₄)
    (hform : ∀ b : Fin 4 → ℂ, commForm (Y.map φ) (A.map φ) (matOfVec b) =
      k₁ * (b 0 * b 3) + k₂ * (b 1 * b 2) + k₃ * (b 2 * b 3) + k₄ * (b 0 * b 1))
    (a b : Fin 4 → R) : commForm (Y.map C) (A.map C) (matOfVec X) ≠
      (∑ i, C (a i) * X i) * ∑ i, C (b i) * X i := by
  intro hab
  refine ne_mul_linear hk (φ ∘ a) (φ ∘ b) fun z => ?_
  rw [← hform]
  have h := congrArg (eval₂Hom φ z) hab
  have hz : (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R)).map (eval₂Hom φ z) = matOfVec z := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matOfVec]
  rw [map_commForm, hz, Matrix.map_map, Matrix.map_map] at h
  simpa [Function.comp_def] using h

/-- The equation of the relative representations in positive genus is irreducible. -/
theorem irreducible_handleEquation (m l : ℕ) : Irreducible (handleEquation m l) := by
  refine Irreducible.of_map (f := sumAlgEquiv ℂ (Fin 4) (HandleParam m l)) ?_
  rw [sumAlgEquiv_handleEquation]
  refine irreducible_of_isHomogeneous_two (isHomogeneous_commForm _ _) (fun r hr => ?_)
    fun a b => ?_
  · have hdvd := dvd_commForm_of_C_dvd _ _ hr
    by_contra hu
    by_cases hr0 : r = 0
    · refine not_prime_dvd_coefficients (m := m) (l := l) (X_prime (i := lastParam m l))
        fun v => ?_
      have h0 := hdvd v
      rw [hr0, zero_dvd_iff] at h0
      rw [h0]
      exact dvd_zero _
    obtain ⟨π, hπ, hπr⟩ := WfDvdMonoid.exists_irreducible_factor hu hr0
    exact not_prime_dvd_coefficients hπ.prime fun v => hπr.trans (hdvd v)
  · obtain ⟨x, k₁, k₂, k₃, k₄, hk, hform⟩ := exists_nonsplit_params m l
    have hx : eval x ∘ (X : HandleParam m l → MvPolynomial (HandleParam m l) ℂ) = x := by
      funext i; simp
    refine commForm_ne_mul _ _ (eval x) hk (fun z => ?_) a b
    have hY := congrArg Subtype.val (map_handlePrefix (eval x) X)
    have hA := congrArg Subtype.val (map_handleA (eval x) X (Fin.last m))
    rw [hx] at hY hA
    exact (congrArg₂ (fun P Q => commForm P Q (matOfVec z)) hY hA).trans (hform z)

end Skein.RogerYang.RelativeVariety
