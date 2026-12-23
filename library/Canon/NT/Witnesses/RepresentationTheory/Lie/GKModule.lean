import Canon.RepresentationTheory.Lie.GKModule
import Canon.RepresentationTheory.Lie.GKModule.Sanity
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Finsupp.LSum

namespace NT.Witnesses.RepresentationTheory.Lie.GKModule

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The diagonal operator `eₙ ↦ c(n) eₙ` on `⊕_{n ∈ ℤ} ℂ eₙ`. -/
noncomputable def diag (c : ℤ → ℂ) : Module.End ℂ (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => c n • Finsupp.lsingle n

theorem diag_single (c : ℤ → ℂ) (n : ℤ) (a : ℂ) :
    diag c (Finsupp.single n a) = Finsupp.single n (c n * a) := by
  simp [diag, Finsupp.smul_single]

theorem diag_mul (c d : ℤ → ℂ) : diag c * diag d = diag (c * d) :=
  Finsupp.lhom_ext fun n a => by
    simp only [Module.End.mul_apply, diag_single, Pi.mul_apply, mul_assoc]

theorem diag_one : diag 1 = 1 :=
  Finsupp.lhom_ext fun n a => by simp [diag_single]

theorem apply_diag (ℓ : Module.Dual ℂ (ℤ →₀ ℂ)) (c : ℤ → ℂ) (v : ℤ →₀ ℂ) :
    ℓ (diag c v) = ∑ n ∈ v.support, c n * ℓ (Finsupp.single n (v n)) := by
  simp only [diag, Finsupp.lsum_apply, Finsupp.sum, map_sum, LinearMap.smul_apply,
    Finsupp.lsingle_apply, map_smul, smul_eq_mul]

/-- The character `n ↦ zⁿ` of `ℤ` attached to `z ∈ S¹`. -/
noncomputable def circleChar (z : Circle) (n : ℤ) : ℂ := ((z ^ n : Circle) : ℂ)

/-- The action of `S¹` on the trigonometric polynomials: `z · eₙ = zⁿ eₙ`. -/
noncomputable def circleRep : Representation ℂ Circle (ℤ →₀ ℂ) where
  toFun z := diag (circleChar z)
  map_one' := by
    have : circleChar 1 = 1 := funext fun n => by simp [circleChar]
    rw [this, diag_one]
  map_mul' a b := by
    rw [diag_mul]
    congr 1
    funext n
    simp [circleChar, mul_zpow]

/-- The eigenvalues `n ↦ inX` of `X ∈ Lie(S¹) = ℝ`. -/
noncomputable def lieEigen (X : ℝ) (n : ℤ) : ℂ := (X : ℂ) * n * Complex.I

/-- The action of `Lie(S¹) = ℝ` on the trigonometric polynomials: `X · eₙ = inX eₙ`. -/
noncomputable def circleLie : ℝ →ₗ[ℝ] Module.End ℂ (ℤ →₀ ℂ) where
  toFun X := diag (lieEigen X)
  map_add' X Y := Finsupp.lhom_ext fun n a => by
    simp only [diag_single, LinearMap.add_apply, lieEigen, Complex.ofReal_add]
    rw [← Finsupp.single_add]
    congr 1
    ring
  map_smul' r X := Finsupp.lhom_ext fun n a => by
    simp only [diag_single, lieEigen, RingHom.id_apply, LinearMap.smul_apply,
      Finsupp.smul_single]
    congr 1
    rw [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- `exp : Lie(S¹) → S¹`, `t ↦ e^{it}`, on the Lie subalgebra `𝔨 = 𝔤`. -/
noncomputable def circleExp : (⊤ : LieSubalgebra ℝ ℝ) → Circle := fun X => Circle.exp X.1

theorem continuous_circleChar (n : ℤ) : Continuous fun z : Circle => circleChar z n :=
  continuous_subtype_val.comp (continuous_zpow n)

theorem circleChar_exp (s : ℝ) (n : ℤ) :
    circleChar (Circle.exp s) n = Complex.exp ((s : ℂ) * (n * Complex.I)) := by
  rw [circleChar, Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
  ring_nf

theorem hasDerivAt_circleChar_exp (X : ℝ) (n : ℤ) :
    HasDerivAt (fun t : ℝ => circleChar (Circle.exp (t * X)) n) (lieEigen X n) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const X).ofReal_comp.mul_const
    ((n : ℂ) * Complex.I)).cexp
  have hf : (fun t : ℝ => circleChar (Circle.exp (t * X)) n) =
      fun t : ℝ => Complex.exp (((t * X : ℝ) : ℂ) * ((n : ℂ) * Complex.I)) :=
    funext fun t => circleChar_exp _ n
  rw [hf]
  refine h.congr_deriv ?_
  simp only [lieEigen, id_eq, zero_mul, one_mul, Complex.ofReal_zero, Complex.exp_zero]
  ring

/-- The `(Lie(S¹), S¹)`-module of `S¹`-finite vectors of `L²(S¹)`: the trigonometric
polynomials `⊕_{n ∈ ℤ} ℂ e^{inθ}`, with `z · eₙ = zⁿ eₙ` and `X · eₙ = inX eₙ`. -/
noncomputable def circleGKModule :
    GKModule ℝ Circle (Representation.trivial ℝ Circle ℝ) ⊤ circleExp (ℤ →₀ ℂ) where
  lie := circleLie
  map_lie X Y := by
    have h0 : ⁅X, Y⁆ = 0 := by rw [Ring.lie_def, mul_comm, sub_self]
    change circleLie ⁅X, Y⁆ = diag (lieEigen X) * diag (lieEigen Y) -
      diag (lieEigen Y) * diag (lieEigen X)
    rw [h0, map_zero, diag_mul, diag_mul, mul_comm (lieEigen X)]
    exact (sub_self (diag (lieEigen Y * lieEigen X))).symm
  rep := circleRep
  continuous_apply v ℓ := by
    change Continuous fun z => ℓ (diag (circleChar z) v)
    simp only [apply_diag]
    exact continuous_finsetSum _ fun n _ => (continuous_circleChar n).mul continuous_const
  exists_decomposition := by
    let b := (Finsupp.basisSingleOne (R := ℂ) (ι := ℤ)).reindex Equiv.intEquivNat
    refine ⟨fun i => ℂ ∙ b i, b.linearIndependent.iSupIndep_span_singleton, ?_,
      fun i => ⟨inferInstance, fun z x hx => ?_⟩⟩
    · rw [← Submodule.span_range_eq_iSup, b.span_eq]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      refine Submodule.mem_span_singleton.mpr ⟨a * circleChar z (Equiv.intEquivNat.symm i), ?_⟩
      change _ = diag (circleChar z) _
      simp only [b, Module.Basis.reindex_apply, Finsupp.coe_basisSingleOne,
        Finsupp.smul_single, smul_eq_mul, mul_one, diag_single]
      rw [mul_comm]
  hasDerivAt X v ℓ := by
    change HasDerivAt (fun t : ℝ => ℓ (diag (circleChar (Circle.exp (t * X.1))) v))
      (ℓ (diag (lieEigen X.1) v)) 0
    simp only [apply_diag]
    exact HasDerivAt.fun_sum fun n _ => (hasDerivAt_circleChar_exp X.1 n).mul_const _
  conj_eq z X := by
    change diag (circleChar z) * diag (lieEigen X) * diag (circleChar z⁻¹) = diag (lieEigen X)
    rw [diag_mul, diag_mul]
    congr 1
    funext n
    have : circleChar z n * circleChar z⁻¹ n = 1 := by
      simp only [circleChar, inv_zpow', ← Circle.coe_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Circle.coe_one]
    simp only [Pi.mul_apply]
    linear_combination lieEigen X n * this

end NT.Witnesses.RepresentationTheory.Lie.GKModule

