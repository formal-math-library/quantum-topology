/-
The derivative of a polynomial in elements with variable coefficients.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Matrix.Basis
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil

/-!
# The derivative of a polynomial in elements with variable coefficients
-/

open scoped ContDiff

noncomputable section

namespace ChernWeil

variable {𝕂 A E σ β : Type*} [NormedField 𝕂] [NormedAlgebra ℝ 𝕂] [CommRing A] [Algebra 𝕂 A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype σ] [Fintype β]

/-- The derivative of a linear functional of `P (W y)`, for elements `W y s = ∑ b, c s b y • u b`
of a commutative algebra with differentiable coefficients. -/
theorem exists_hasFDerivAt_aeval {c : σ → β → E → 𝕂} {c' : σ → β → E →L[ℝ] 𝕂} {x : E}
    (hc : ∀ s b, HasFDerivAt (c s b) (c' s b) x) (u : β → A) (P : MvPolynomial σ 𝕂)
    (f : A →ₗ[𝕂] 𝕂) : ∃ L : E →L[ℝ] 𝕂,
      HasFDerivAt (fun y => f (MvPolynomial.aeval (fun s => ∑ b, c s b y • u b) P)) L x ∧
        ∀ v, L v = f (∑ s, MvPolynomial.aeval (fun s => ∑ b, c s b x • u b)
          (MvPolynomial.pderiv s P) * ∑ b, c' s b v • u b) := by
  classical
  induction P using MvPolynomial.induction_on generalizing f with
  | C r => exact ⟨0, by simpa using hasFDerivAt_const _ _, fun v => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨L, hL, hL'⟩ := hP f
    obtain ⟨L₁, hL₁, hL₁'⟩ := hQ f
    refine ⟨L + L₁, (hL.add hL₁).congr_of_eventuallyEq (.of_forall fun y => by simp), fun v => ?_⟩
    rw [add_apply, hL', hL₁', ← map_add, ← Finset.sum_add_distrib]
    simp only [map_add, add_mul]
  | mul_X P t hP =>
    choose L hL hL' using fun b => hP (f ∘ₗ LinearMap.mulRight 𝕂 (u b))
    refine ⟨∑ b, (c t b x • L b +
      f (MvPolynomial.aeval (fun s => ∑ b, c s b x • u b) P * u b) • c' t b), ?_, fun v => ?_⟩
    · have h := HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) => (hc t b).mul (hL b)
      refine h.congr_of_eventuallyEq (.of_forall fun y => ?_)
      simp [Finset.mul_sum]
    · set W := fun s => ∑ b, c s b x • u b
      have h1 : ∀ s, MvPolynomial.aeval W (MvPolynomial.pderiv s (P * MvPolynomial.X t)) *
          ∑ b, c' s b v • u b = MvPolynomial.aeval W (MvPolynomial.pderiv s P) *
            (∑ b, c' s b v • u b) * W t +
          if t = s then MvPolynomial.aeval W P * ∑ b, c' t b v • u b else 0 := by
        intro s
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X, add_mul,
          MvPolynomial.pderiv_X, mul_right_comm]
        congr 1
        rcases eq_or_ne t s with rfl | h
        · simp
        · simp [h]
      simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, map_add]
      set S := ∑ s, MvPolynomial.aeval W (MvPolynomial.pderiv s P) * ∑ b, c' s b v • u b
      have h2 : S * W t = ∑ b, c t b x • (S * u b) := by simp [W, Finset.mul_sum]
      have h3 : MvPolynomial.aeval W P * ∑ b, c' t b v • u b =
          ∑ b, c' t b v • (MvPolynomial.aeval W P * u b) := by simp [Finset.mul_sum]
      rw [h2, h3, map_sum, map_sum, add_apply, sum_apply, sum_apply]
      congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_
      · rw [smul_apply, hL', map_smul]
        rfl
      · simp [mul_comm]

omit [Fintype σ] in
/-- The same functional is smooth where the coefficients are. -/
theorem contDiffOn_aeval {c : σ → β → E → 𝕂} {N : Set E} {n : WithTop ℕ∞}
    (hc : ∀ s b, ContDiffOn ℝ n (c s b) N) (u : β → A) (P : MvPolynomial σ 𝕂) (f : A →ₗ[𝕂] 𝕂) :
    ContDiffOn ℝ n (fun y => f (MvPolynomial.aeval (fun s => ∑ b, c s b y • u b) P)) N := by
  induction P using MvPolynomial.induction_on generalizing f with
  | C r => simpa using contDiffOn_const
  | add P Q hP hQ => exact ((hP f).add (hQ f)).congr fun y _ => by simp
  | mul_X P t hP =>
    refine (ContDiffOn.sum fun b (_ : b ∈ Finset.univ) =>
      (hc t b).mul (hP (f ∘ₗ LinearMap.mulRight 𝕂 (u b)))).congr fun y _ => ?_
    simp [Finset.mul_sum]

variable {ι : Type*} [Fintype ι] {P : MvPolynomial (ι × ι) 𝕂}

/-- **Infinitesimal invariance.** For an invariant polynomial `P` with partial derivatives
`P_ij` the matrix products `P' Xᵀ` and `Xᵀ P'` agree. -/
theorem sum_pderiv_mul_eval_eq (hP : Matrix.IsInvariantPolynomial P) (X : Matrix ι ι 𝕂) (a b : ι) :
    ∑ j, MvPolynomial.eval (fun ij => X ij.1 ij.2) (MvPolynomial.pderiv (a, j) P) * X b j =
      ∑ i, MvPolynomial.eval (fun ij => X ij.1 ij.2) (MvPolynomial.pderiv (i, b) P) * X i a := by
  classical
  have key : ∀ Y : Matrix ι ι 𝕂, ∃ L : ℝ →L[ℝ] 𝕂,
      HasFDerivAt (fun t : ℝ => MvPolynomial.eval (fun ij => (X + t • Y) ij.1 ij.2) P) L 0 ∧
        L 1 = ∑ s : ι × ι, MvPolynomial.eval (fun ij => X ij.1 ij.2) (MvPolynomial.pderiv s P) *
          Y s.1 s.2 := by
    intro Y
    obtain ⟨L, hL, h⟩ := exists_hasFDerivAt_aeval (σ := ι × ι) (β := Unit) (E := ℝ) (A := 𝕂)
      (c := fun s _ t => X s.1 s.2 + t • Y s.1 s.2)
      (c' := fun s _ => ContinuousLinearMap.toSpanSingleton ℝ (Y s.1 s.2)) (x := 0)
      (fun s _ => ((ContinuousLinearMap.toSpanSingleton ℝ (Y s.1 s.2)).hasFDerivAt).const_add _)
      (fun _ => 1) P LinearMap.id
    refine ⟨L, ?_, ?_⟩
    · simpa [MvPolynomial.aeval_eq_eval] using hL
    · simpa [MvPolynomial.aeval_eq_eval] using h 1
  obtain ⟨L, hL, h1⟩ := key (Matrix.single a b 1 * X)
  obtain ⟨L', hL', h1'⟩ := key (X * Matrix.single a b 1)
  have h : L = L' := by
    refine hL.unique (hL'.congr_of_eventuallyEq (.of_forall fun t => ?_))
    have h2 := hP (1 + t • Matrix.single a b 1) X
    rwa [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm] at h2
  rw [← h, h1, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1'
  simpa [Matrix.mul_apply, Matrix.single_apply, ite_and] using h1'

/-- **Infinitesimal invariance** in a commutative algebra. -/
theorem sum_aeval_pderiv_mul_eq (hP : Matrix.IsInvariantPolynomial P) (W : ι × ι → A) (a b : ι) :
    ∑ j, MvPolynomial.aeval W (MvPolynomial.pderiv (a, j) P) * W (b, j) =
      ∑ i, MvPolynomial.aeval W (MvPolynomial.pderiv (i, b) P) * W (i, a) := by
  have : Infinite 𝕂 := .of_injective _ (algebraMap ℝ 𝕂).injective
  have h : ∑ j, MvPolynomial.pderiv (a, j) P * MvPolynomial.X (b, j) =
      ∑ i, MvPolynomial.pderiv (i, b) P * MvPolynomial.X (i, a) :=
    MvPolynomial.funext fun X => by
      simpa using sum_pderiv_mul_eval_eq hP (fun i j => X (i, j)) a b
  simpa using congrArg (MvPolynomial.aeval W) h

end ChernWeil
