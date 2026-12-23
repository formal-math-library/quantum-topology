/-
Functions on the normalised zero set of the equation in positive genus.
-/
import Canon.Lemmas.Skein.RogerYang.Independence.RelativeQuadric

/-!
# The normalised zero set of the equation in positive genus

The relative representations are the zeros of the irreducible `handleEquation` at which the matrix
`B` has determinant one.  A polynomial that takes equal values at `B` and `-B` there agrees with
one that is homogeneous in `B`, so the irreducibility of the cone passes to this zero set.

## Main results

* `eq_zero_on_normalised`: of two such polynomials with product zero, one is zero.
-/

open Matrix MvPolynomial

namespace Skein.RogerYang.RelativeVariety

variable {m l : ℕ}

/-- The zeros of the equation at which the matrix has determinant `1`. -/
def normalisedZeros (m l : ℕ) : Set (Fin 4 ⊕ HandleParam m l → ℂ) :=
  {y | eval y (handleEquation m l) = 0 ∧ det (matOfVec (y ∘ Sum.inl)) = 1}

/-- The point with the matrix negated. -/
def negMatrix (y : Fin 4 ⊕ HandleParam m l → ℂ) : Fin 4 ⊕ HandleParam m l → ℂ :=
  Sum.elim (-(y ∘ Sum.inl)) (y ∘ Sum.inr)

/-- A polynomial is read as one in the matrix, with coefficients in the parameters. -/
theorem eval_eq_eval_eval (y : Fin 4 ⊕ HandleParam m l → ℂ)
    (p : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ) :
    eval y p = eval (y ∘ Sum.inr)
      (eval (fun i => C (y (.inl i))) (sumAlgEquiv ℂ (Fin 4) (HandleParam m l) p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

/-- The determinant of the variable matrix is a form of degree 2. -/
theorem isHomogeneous_det_matOfVec {R : Type*} [CommRing R] :
    (det (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R))).IsHomogeneous 2 := by
  simp only [det_fin_two, matOfVec, Matrix.of_apply, cons_val_zero, cons_val_one]
  exact ((isHomogeneous_X R 0).mul (isHomogeneous_X R 3)).sub
    ((isHomogeneous_X R 1).mul (isHomogeneous_X R 2))

/-- The value of the determinant of the variable matrix. -/
theorem eval_det_matOfVec {R : Type*} [CommRing R] (v : Fin 4 → R) :
    eval v (det (matOfVec (X : Fin 4 → MvPolynomial (Fin 4) R))) = det (matOfVec v) := by
  simp [matOfVec, det_fin_two]

/-- The even part of `q`, made homogeneous with the determinant. -/
noncomputable def homogeniseEven {R : Type*} [CommRing R] (q : MvPolynomial (Fin 4) R) :
    MvPolynomial (Fin 4) R :=
  ∑ j ∈ Finset.range (q.totalDegree + 1),
    homogeneousComponent (2 * j) q * det (matOfVec X) ^ (q.totalDegree - j)

/-- `homogeniseEven q` is homogeneous, of even degree. -/
theorem isHomogeneous_homogeniseEven {R : Type*} [CommRing R] (q : MvPolynomial (Fin 4) R) :
    (homogeniseEven q).IsHomogeneous (2 * q.totalDegree) := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have h := (homogeneousComponent_isHomogeneous (2 * j) q).mul
    ((isHomogeneous_det_matOfVec (R := R)).pow (q.totalDegree - j))
  rw [← mul_add, Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hj)] at h
  exact h

/-- Where the determinant is one, `homogeniseEven q` takes the mean of the values at `v`, `-v`. -/
theorem two_mul_eval_homogeniseEven {R : Type*} [CommRing R] [IsDomain R]
    (q : MvPolynomial (Fin 4) R) {v : Fin 4 → R} (hv : det (matOfVec v) = 1) :
    2 * eval v (homogeniseEven q) = eval v q + eval (-v) q := by
  rw [eval_add_eval_neg (K := q.totalDegree) (by omega) v]
  congr 1
  simp only [homogeniseEven, map_sum, map_mul, map_pow, eval_det_matOfVec, hv, one_pow, mul_one]

/-- The part of `p` even in the matrix, made homogeneous with the determinant. -/
noncomputable abbrev homogenise (p : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ) :
    MvPolynomial (Fin 4) (MvPolynomial (HandleParam m l) ℂ) :=
  homogeniseEven (sumAlgEquiv ℂ (Fin 4) (HandleParam m l) p)

/-- Where the determinant is one, `homogenise p` takes the mean of the values at `B` and `-B`. -/
theorem two_mul_eval_homogenise (p : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ)
    (y : Fin 4 ⊕ HandleParam m l → ℂ) (hy : det (matOfVec (y ∘ Sum.inl)) = 1) :
    2 * eval (y ∘ Sum.inr) (eval (fun i => C (y (.inl i))) (homogenise p)) =
      eval y p + eval (negMatrix y) p := by
  have hv : det (matOfVec fun i => (C (y (.inl i)) : MvPolynomial (HandleParam m l) ℂ)) = 1 := by
    rw [← map_one (C : ℂ →+* MvPolynomial (HandleParam m l) ℂ), ← hy]
    simp [matOfVec, det_fin_two]
  have h := congrArg (eval (y ∘ Sum.inr))
    (two_mul_eval_homogeniseEven (sumAlgEquiv ℂ (Fin 4) (HandleParam m l) p) hv)
  have hn : (-(fun i => C (y (.inl i))) : Fin 4 → MvPolynomial (HandleParam m l) ℂ) =
      fun i => C (negMatrix y (.inl i)) := by
    funext i; simp [negMatrix]
  rw [map_add, map_mul, map_ofNat, hn, ← eval_eq_eval_eval] at h
  exact h.trans (congrArg (_ + ·) (eval_eq_eval_eval (negMatrix y) p).symm)

/-- A polynomial vanishing where the equation does is a multiple of it, read in the matrix. -/
theorem dvd_of_forall_eval_eq_zero
    {P : MvPolynomial (Fin 4) (MvPolynomial (HandleParam m l) ℂ)}
    (h : ∀ y : Fin 4 ⊕ HandleParam m l → ℂ, eval y (handleEquation m l) = 0 →
      eval (y ∘ Sum.inr) (eval (fun i => C (y (.inl i))) P) = 0) :
    sumAlgEquiv ℂ (Fin 4) (HandleParam m l) (handleEquation m l) ∣ P := by
  set e := sumAlgEquiv ℂ (Fin 4) (HandleParam m l)
  have h' : handleEquation m l ∣ e.symm P := by
    refine dvd_of_prime_of_forall_eval_eq_zero (irreducible_handleEquation m l).prime fun y hy => ?_
    rw [eval_eq_eval_eval, e.apply_symm_apply]
    exact h y hy
  simpa using map_dvd e h'

/-- Scaling the matrix scales the equation by the square. -/
theorem eval_handleEquation_smul (c : ℂ) (y : Fin 4 ⊕ HandleParam m l → ℂ) :
    eval (Sum.elim (c • (y ∘ Sum.inl)) (y ∘ Sum.inr)) (handleEquation m l) =
      c ^ 2 * eval y (handleEquation m l) := by
  rw [eval_handleEquation, eval_handleEquation]
  simp [commForm, matOfVec, trace_fin_two, det_fin_two, adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- Two polynomials even in the matrix on the normalised zero set with product zero there: if the
second is not zero there, the first is. -/
theorem eq_zero_on_normalised {p γ : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ}
    (hp : ∀ y ∈ normalisedZeros m l, eval (negMatrix y) p = eval y p)
    (hγ : ∀ y ∈ normalisedZeros m l, eval (negMatrix y) γ = eval y γ)
    (h : ∀ y ∈ normalisedZeros m l, eval y p * eval y γ = 0)
    {y₀ : Fin 4 ⊕ HandleParam m l → ℂ} (hy₀ : y₀ ∈ normalisedZeros m l)
    (hne : eval y₀ γ ≠ 0) : ∀ y ∈ normalisedZeros m l, eval y p = 0 := by
  have hval : ∀ t : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ,
      (∀ y ∈ normalisedZeros m l, eval (negMatrix y) t = eval y t) → ∀ y ∈ normalisedZeros m l,
      eval (y ∘ Sum.inr) (eval (fun i => C (y (.inl i))) (homogenise t)) = eval y t := by
    intro t ht y hy
    have := two_mul_eval_homogenise t y hy.2
    rw [ht y hy] at this
    linear_combination this / 2
  have hdvd : sumAlgEquiv ℂ (Fin 4) (HandleParam m l) (handleEquation m l) ∣
      homogenise p * (homogenise γ * det (matOfVec X)) := by
    refine dvd_of_forall_eval_eq_zero fun y hy => ?_
    rw [map_mul, map_mul, map_mul, map_mul, eval_det_matOfVec]
    set d := eval (y ∘ Sum.inr) (det (matOfVec fun i => C (y (.inl i)))) with hd
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero, mul_zero]
    have hd' : d = det (matOfVec (y ∘ Sum.inl)) := by
      simp [hd, matOfVec, det_fin_two]
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq d two_pos
    have hs0 : s ≠ 0 := fun h0 => hd0 (by rw [← hs, h0]; ring)
    set y' := Sum.elim (s⁻¹ • (y ∘ Sum.inl)) (y ∘ Sum.inr) with hy'
    have hmem : y' ∈ normalisedZeros m l := by
      refine ⟨by rw [hy', eval_handleEquation_smul, hy, mul_zero], ?_⟩
      rw [hd'] at hs
      simp [hy', matOfVec, det_fin_two] at hs ⊢
      field_simp
      linear_combination -hs
    have hscale : ∀ t : MvPolynomial (Fin 4 ⊕ HandleParam m l) ℂ, ∃ K : ℕ,
        eval (y ∘ Sum.inr) (eval (fun i => C (y (.inl i))) (homogenise t)) =
          s ^ K * eval (y' ∘ Sum.inr) (eval (fun i => C (y' (.inl i))) (homogenise t)) := by
      intro t
      refine ⟨2 * (sumAlgEquiv ℂ (Fin 4) (HandleParam m l) t).totalDegree, ?_⟩
      have hyv : (fun i => C (y (.inl i)) : Fin 4 → MvPolynomial (HandleParam m l) ℂ) =
          (C s : MvPolynomial (HandleParam m l) ℂ) •
            (fun i => C (y' (.inl i)) : Fin 4 → MvPolynomial (HandleParam m l) ℂ) := by
        funext i
        rw [Pi.smul_apply, smul_eq_mul, ← C_mul]
        simp [hy', mul_inv_cancel_left₀ hs0]
      rw [hyv, eval_smul_of_isHomogeneous (isHomogeneous_homogeniseEven _), map_mul, map_pow,
        eval_C]
      rfl
    obtain ⟨K₁, e₁⟩ := hscale p
    obtain ⟨K₂, e₂⟩ := hscale γ
    rw [e₁, e₂, hval p hp y' hmem, hval γ hγ y' hmem]
    linear_combination (s ^ K₁ * s ^ K₂ * d) * h y' hmem
  have hprime : Prime (sumAlgEquiv ℂ (Fin 4) (HandleParam m l) (handleEquation m l)) :=
    ((irreducible_handleEquation m l).map (sumAlgEquiv ℂ (Fin 4) (HandleParam m l))).prime
  have hzero : ∀ (y : Fin 4 ⊕ HandleParam m l → ℂ), y ∈ normalisedZeros m l → ∀ P,
      sumAlgEquiv ℂ (Fin 4) (HandleParam m l) (handleEquation m l) ∣ P →
      eval (y ∘ Sum.inr) (eval (fun i => C (y (.inl i))) P) = 0 := by
    rintro y hy _ ⟨Q, rfl⟩
    rw [map_mul, map_mul, ← eval_eq_eval_eval, hy.1, zero_mul]
  rcases hprime.dvd_or_dvd hdvd with h₁ | h₂
  · intro y hy
    rw [← hval p hp y hy]
    exact hzero y hy _ h₁
  · refine absurd (hzero y₀ hy₀ _ h₂) ?_
    rw [map_mul, map_mul, hval γ hγ y₀ hy₀, eval_det_matOfVec]
    have hd1 : eval (y₀ ∘ Sum.inr) (det (matOfVec fun i => C (y₀ (.inl i)))) = 1 := by
      rw [← hy₀.2]
      simp [matOfVec, det_fin_two]
    rw [hd1, mul_one]
    exact hne

end Skein.RogerYang.RelativeVariety
