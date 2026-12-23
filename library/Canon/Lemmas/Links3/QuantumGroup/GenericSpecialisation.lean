import Canon.Published3.QuantumGroup.GenericSpecialisation

/-!
# Specialisation at a transcendental parameter

The specialisation of a quantum group over `ℚ(q)` at a transcendental `ζ` sends the scalar `q` to
`ζ` and the elements `K_μ` to those of the restricted quantum group, and it is injective.
-/

namespace Published3.GenericSpecialisation

open _root_.QuantumGroup
open scoped TensorProduct

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {k : Type*} [Field k] (ζ : kˣ) (hζ : Transcendental ℤ (ζ : k))

/-- On Laurent polynomials the embedding of `ℚ(q)` in `k` is evaluation at `ζ`. -/
theorem ratFuncEval_coe (a : laurentSubalgebra ℤ ℚ) :
    ratFuncEval ζ hζ a = RestrictedUq.specializationHom k ζ a :=
  IsFractionRing.lift_algebraMap (injective_specializationHom ζ hζ) a

/-- The embedding of `ℚ(q)` in `k` sends the powers of `q` to those of `ζ`. -/
theorem ratFuncEval_zpow (n : ℤ) :
    ratFuncEval ζ hζ ((genericParameter ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = (ζ ^ n : kˣ) := by
  have h : Units.map (ratFuncEval ζ hζ : RatFunc ℚ →* k) (genericParameter ℚ) = ζ :=
    Units.ext ((ratFuncEval_coe ζ hζ (RestrictedUq.parameterUnit : laurentSubalgebra ℤ ℚ)).trans
      (congrArg Units.val (RestrictedUq.map_parameterUnit k ζ)))
  exact congrArg Units.val ((map_zpow _ _ n).trans (congrArg (· ^ n) h))

/-- The specialisation of `c x`, for an element `x` of Lusztig's form. -/
theorem genericSpecialisation_smul_coe (c : RatFunc ℚ) (x : Uq.lusztigForm ℤ ℚ R) :
    letI := specializationAlgebra k ζ
    genericSpecialisation R ζ hζ (c • (x : Uq (RatFunc ℚ) (genericParameter ℚ) R)) =
      (ratFuncEval ζ hζ c ⊗ₜ[laurentSubalgebra ℤ ℚ] x :
        k ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R) := by
  rw [← lusztigFormMul_tmul ℤ ℚ R]
  let := specializationAlgebra k ζ
  exact (congrArg _ ((lusztigFormBaseChange ℤ ℚ R).symm_apply_apply (c ⊗ₜ x))).trans
    (Algebra.TensorProduct.map_tmul _ _ _ _)

/-- The specialisation sends `K_μ` to `K_μ`. -/
theorem genericSpecialisation_K (μ : Λ) :
    genericSpecialisation R ζ hζ (Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ) =
      RestrictedUq.K R k ζ μ := by
  have h := genericSpecialisation_smul_coe R ζ hζ 1
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩
  rw [one_smul, map_one] at h
  exact h

/-- The specialisation sends the scalar `c` to its value at `ζ`. -/
theorem genericSpecialisation_smul (c : RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R) :
    genericSpecialisation R ζ hζ (c • x) =
      ratFuncEval ζ hζ c • genericSpecialisation R ζ hζ x := by
  let := specializationAlgebra k ζ
  have h : genericSpecialisation R ζ hζ (c • 1) = ratFuncEval ζ hζ c • 1 := by
    refine (genericSpecialisation_smul_coe R ζ hζ c 1).trans ?_
    change _ = ratFuncEval ζ hζ c • ((1 : k) ⊗ₜ[laurentSubalgebra ℤ ℚ] (1 : Uq.lusztigForm ℤ ℚ R))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [← smul_one_mul, map_mul, h, smul_one_mul]

/-- The specialisation is injective. -/
theorem injective_genericSpecialisation : Function.Injective (genericSpecialisation R ζ hζ) := by
  obtain ⟨r, h0, h1⟩ : ∃ r : k →+ RatFunc ℚ, (∀ a b, r (ratFuncEval ζ hζ a * b) = a * r b) ∧
      ∀ a, r (ratFuncEval ζ hζ a) = a := by
    let := (ratFuncEval ζ hζ).toAlgebra
    obtain ⟨r, hr⟩ := (Algebra.linearMap (RatFunc ℚ) k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (ratFuncEval ζ hζ).injective)
    exact ⟨r, r.map_smul, DFunLike.congr_fun hr⟩
  let := specializationAlgebra k ζ
  let r' : k →ₗ[laurentSubalgebra ℤ ℚ] RatFunc ℚ :=
    { r with map_smul' a x := (congrArg (r <| · * x) (ratFuncEval_coe ζ hζ a).symm).trans (h0 a x) }
  have h (y) : r'.rTensor (Uq.lusztigForm ℤ ℚ R)
      (genericSpecialisation R ζ hζ (lusztigFormBaseChange ℤ ℚ R y)) = y := by
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact map_zero _
    | tmul c x =>
      refine (congrArg _ ((congrArg _ (lusztigFormMul_tmul ℤ ℚ R c x)).trans
        (genericSpecialisation_smul_coe R ζ hζ c x))).trans ?_
      exact congrArg (· ⊗ₜ[laurentSubalgebra ℤ ℚ] x) (h1 c)
    | add a b ha hb => rw [map_add, map_add]; exact (map_add _ _ _).trans (congrArg₂ _ ha hb)
  exact Function.Injective.of_comp_right (Function.LeftInverse.injective h)
    (lusztigFormBaseChange ℤ ℚ R).surjective

end Published3.GenericSpecialisation
