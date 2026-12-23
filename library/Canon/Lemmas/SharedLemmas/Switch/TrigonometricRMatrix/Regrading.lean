import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Tensor
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.SpectralYangBaxter.Equivalence

/-!
# Families that differ by their degrees

When an automorphism matches two families of operators up to their degrees, and `ad a` measures the
difference of the degrees, the tensors of the two families are holomorphically equivalent through
the automorphisms `exp (u ad a)`.

## Main results

* `SharedLemmas.Trigonometric.isHolomorphicallyEquivalent_of_regrading`: the equivalence.
-/

noncomputable section

open Module Module.End TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld
open Complex Filter Topology Set

namespace SharedLemmas.Trigonometric

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] 

/-- The exponential of an inner derivation on an eigenvector. -/
theorem expAdjoint_apply_of_lie_eq_smul [IsSimple ℂ g] {a y : g} {d : ℂ} (h : ⁅a, y⁆ = d • y)
    (u : ℂ) : expAdjoint a u y = exp (d * u) • y := by
  have : CompleteSpace g := FiniteDimensional.complete ℂ g
  rw [expAdjoint_eq_exp, exp_eq_exp_ℂ]
  refine ((ContinuousLinearMap.apply ℂ g y).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (u • adCLM a))).unique
    (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (d * u)).smul_const y).congr_fun fun n ↦ ?_)
  have hn : ((u • adCLM a) ^ n) y = (d * u) ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, smul_apply, adCLM_apply, h,
        smul_smul, smul_smul, pow_succ, mul_comm d, mul_assoc]
  simp [hn, smul_smul]

variable {B : LinearMap.BilinForm ℂ g} {N M : ℕ} {V W : ℤ → Submodule ℂ g}
  {F G : ℤ → Module.End ℂ g}

/-- The series of the kernel of a family on a homogeneous vector. -/
theorem hasSum_loopKernel_of_mem (hF : IsLoopCayley B N V F) (hB : B.Nondegenerate) {n : ℤ} {x : g}
    (hx : x ∈ V n) {u : ℂ} (hu : u.re < 0) :
    HasSum (fun k : ℤ ↦ loopExp N (n + N * k) u • F (n + N * k) x) (-loopKernel N V F u x) := by
  obtain ⟨D, hD⟩ := hF.eventually
  have he : Function.Injective fun k : ℤ ↦ n + N * k := fun k l hkl ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.2 hF.grading.ne_zero) (add_left_cancel hkl)
  refine ((he.hasSum_iff fun m hm ↦ ?_).2
    (hasSum_loopKernel_apply hF.grading hB hD hu x).1).congr_fun fun k ↦ ?_
  · rw [hF.grading.gradingProj_apply hB hx, if_neg, map_zero, smul_zero]
    rintro ⟨k, hk⟩
    exact hm ⟨-k, by dsimp only; linarith⟩
  · rw [Function.comp_apply, hF.grading.gradingProj_apply hB hx, if_pos ⟨-k, by ring⟩]

/-- Tensors of two families are equivalent when an automorphism `σ` matches the families up to
their degrees, and `ad a` measures the difference of the degrees. -/
theorem isHolomorphicallyEquivalent_of_regrading [IsSimple ℂ g]
    (hF : IsLoopCayley (killingForm ℂ g) N V F) (hG : IsLoopCayley B M W G) (hB : B.Nondegenerate)
    (hinv : B.lieInvariant g) {r r' : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g (r u)) =
      loopKernel N V F u)
    (hr' : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r' u)) = loopKernel M W G u)
    (σ : g ≃ₗ⁅ℂ⁆ g) {a : g} {S : Set g} (hS : Submodule.span ℂ S = ⊤)
    (h : ∀ x ∈ S, ∃ n m : ℤ, x ∈ V n ∧ σ x ∈ W m ∧ ⁅a, x⁆ = ((m : ℂ) / M - n / N) • x ∧
      ∀ k : ℤ, G (m + M * k) (σ x) = σ (F (n + N * k) x) ∧
        ⁅a, F (n + N * k) x⁆ = ((m : ℂ) / M - n / N) • F (n + N * k) x) :
    IsHolomorphicallyEquivalent r r' := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  have hκ := IsKilling.killingForm_nondegenerate ℂ g
  obtain ⟨q, hq, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  obtain ⟨D, hD⟩ := hF.eventually
  obtain ⟨D', hD'⟩ := hG.eventually
  obtain ⟨hreg, hmero, -⟩ := isTrigonometric_of_loopKernel hF.grading hκ hD hr
  obtain ⟨hreg', hmero', -⟩ := isTrigonometric_of_loopKernel hG.grading hB hD' hr'
  -- the kernels on the vectors of `S`
  have hlie : ∀ x ∈ S, ∃ d : ℂ, ⁅a, x⁆ = d • x ∧
      (∀ u, ⁅a, loopKernel N V F u x⁆ = d • loopKernel N V F u x) ∧
      ∀ u, exp u ≠ 1 → loopKernel M W G u (σ x) = exp (d * u) • σ (loopKernel N V F u x) := by
    intro x hx
    obtain ⟨n, m, hxV, hxW, hax, hk⟩ := h x hx
    set d := (m : ℂ) / M - n / N with hd
    refine ⟨d, hax, fun u ↦ ?_, fun u hu ↦ ?_⟩
    · have hP : ∀ j, gradingProj N V j x ∈ eigenspace (ad ℂ g a) d ∧
          F j (gradingProj N V j x) ∈ eigenspace (ad ℂ g a) d := fun j ↦ by
        rw [hF.grading.gradingProj_apply hκ hxV]
        split_ifs with hj
        · obtain ⟨k, hk'⟩ := hj
          obtain rfl : j = n + N * -k := by linarith
          exact ⟨mem_eigenspace_iff.2 hax, mem_eigenspace_iff.2 (hk _).2⟩
        · exact ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
      suffices loopKernel N V F u x ∈ eigenspace (ad ℂ g a) d from mem_eigenspace_iff.1 this
      rw [loopKernel, loopPrincipal, loopTail_eq_sum hD]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
      refine sub_mem (Submodule.smul_mem _ _ (sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hP j).1))
        (sum_mem fun j _ ↦ Submodule.smul_mem _ _ (sub_mem (hP j).2 ?_))
      split_ifs
      · exact (hP j).1
      · exact zero_mem _
    · let L : g ⊗[ℂ] g →ₗ[ℂ] g := (σ : g →ₗ[ℂ] g) ∘ₗ LinearMap.applyₗ x ∘ₗ
        (killingForm ℂ g).tensorOperator ∘ₗ (TensorProduct.comm ℂ g g)
      let L' : g ⊗[ℂ] g →ₗ[ℂ] g :=
        LinearMap.applyₗ (σ x) ∘ₗ B.tensorOperator ∘ₗ (TensorProduct.comm ℂ g g)
      have hf : ∀ φ : Dual ℂ g, (fun v ↦ φ (loopKernel M W G v (σ x) -
          exp (d * v) • σ (loopKernel N V F v x))) = fun v ↦
            (φ ∘ₗ L') (r' v) - exp (d * v) * (φ ∘ₗ L) (r v) := fun φ ↦ funext fun v ↦ by
        simp [L, L', hr, hr']
      have hexp : ∀ v, AnalyticAt ℂ (fun v ↦ exp (d * v)) v := fun v ↦ by fun_prop
      refine sub_eq_zero.1 (eq_zero_of_eventually (z₀ := -1)
        (f := fun v ↦ loopKernel M W G v (σ x) - exp (d * v) • σ (loopKernel N V F v x))
        (fun φ v hv ↦ ?_) ?_ fun φ ↦ ?_)
      · rw [hf]
        exact (hmero' _ v hv).fun_sub ((hexp v).meromorphicAt.fun_mul (hmero _ v hv))
      · filter_upwards [((continuous_re.tendsto (-1)).eventually_lt_const
          (show (-1 : ℂ).re < 0 by simp)).filter_mono nhdsWithin_le_nhds] with v hv
        have h1 := (((LinearMap.toContinuousLinearMap (σ : g →ₗ[ℂ] g)).hasSum
          (hasSum_loopKernel_of_mem hF hκ hxV hv)).const_smul (exp (d * v))).unique
            ((hasSum_loopKernel_of_mem hG hB hxW hv).congr_fun fun k ↦ ?_)
        · rw [map_neg, smul_neg, neg_inj] at h1
          exact sub_eq_zero.2 h1.symm
        · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hF.grading.ne_zero
          have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hG.grading.ne_zero
          rw [(hk k).1, map_smul, smul_smul]
          congr 1
          rw [loopExp, loopExp, ← exp_add, hd]
          push_cast
          congr 1
          field_simp
          ring
      · rw [hf]
        exact (hreg' u hu _).fun_sub ((hexp u).fun_mul (hreg u hu _))
  refine IsGaugeStep.isHolomorphicallyEquivalent ⟨.mk0 q⁻¹ (inv_ne_zero hq), 1,
    σ, a, fun u hu ↦ ?_, mem_codiscrete.2 fun u ↦ disjoint_principal_right.2 ?_⟩
  · refine (contractCLM g).injective (ContinuousLinearMap.coe_injective
      (LinearMap.ext_on hS fun x hx ↦ ?_))
    obtain ⟨d, hax, hK, -⟩ := hlie x hx
    change killingContract ℂ g ⁅a, r u⁆ x = 0
    rw [killingContract_lie, ← tensorOperator_comm_killingForm, hr, hK, hax, map_smul, sub_self]
  · rw [compl_compl]
    filter_upwards [(hasDerivAt_exp u).eventually_ne (exp_ne_zero u) (c := 1)] with v hv
    refine (contractCLM g).injective (ContinuousLinearMap.ext fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := σ.surjective y
    refine LinearMap.congr_fun (LinearMap.ext_on hS
      (f := killingContract ℂ g (r' v) ∘ₗ (σ : g →ₗ[ℂ] g))
      (g := killingContract ℂ g _ ∘ₗ (σ : g →ₗ[ℂ] g)) fun x hx ↦ ?_) x
    obtain ⟨d, -, hK, hK'⟩ := hlie x hx
    have hscale : ∀ t : g ⊗[ℂ] g, q • killingContract ℂ g t =
        B.tensorOperator (TensorProduct.comm ℂ g g t) := fun t ↦ by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        exact LinearMap.ext fun z ↦ (by simp [hBκ, smul_smul, LieModule.traceForm_comm ℂ g g y])
      | add s t hs ht => simp only [map_add, smul_add, hs, ht]
    have hσ : ∀ t : g ⊗[ℂ] g, killingContract ℂ g
        (TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g) t) (σ x) = σ (killingContract ℂ g t x) :=
      fun t ↦ by
        rw [← tensorOperator_comm_killingForm, ← tensorOperator_comm_killingForm,
          ← TensorProduct.map_comm, tensorOperator_map σ (killingForm_of_equiv_apply σ)]
        exact congrArg (fun z ↦ σ ((killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g t) z))
          (σ.symm_apply_apply x)
    change killingContract ℂ g (r' v) (σ x) = killingContract ℂ g (q⁻¹ • _) (σ x)
    rw [← inv_smul_smul₀ hq (killingContract ℂ g (r' v)), hscale, hr', map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, hσ, killingContract_rTensor, Units.val_one,
      one_mul, LinearMap.comp_apply, ← tensorOperator_comm_killingForm, hr,
      expAdjoint_apply_of_lie_eq_smul (hK v), map_smul, hK' v hv]

end SharedLemmas.Trigonometric

end
