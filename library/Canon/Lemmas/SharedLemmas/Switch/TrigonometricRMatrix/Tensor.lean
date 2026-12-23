/-
The tensor whose operator is the kernel of a family of operators.
-/
import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Series
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor

/-!
# The tensor of a kernel

The tensor whose operator in the second leg is the kernel of a family of operators has its poles at
the zeros of `exp u - 1`. It is a nondegenerate trigonometric solution when the family satisfies the
loop equations, and the family satisfies them when the tensor is a solution.

## Main results

* `SharedLemmas.Trigonometric.isTrigonometric_of_loopKernel`: the poles.
* `SharedLemmas.Trigonometric.isSolution_of_isLoopCayley`,
  `SharedLemmas.Trigonometric.isLoopCayley_of_isSolution`: solutions and the loop equations.
-/

noncomputable section

open Module TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld Complex Filter Topology Set

namespace SharedLemmas.Trigonometric

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g} {D : ℕ}
  {r : ℂ → g ⊗[ℂ] g}

/-- The coordinates of a tensor whose operator is the kernel. -/
theorem exists_coordinates (hB : B.Nondegenerate)
    (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u) :
    ∃ e : g ⊗[ℂ] g ≃ₗ[ℂ] Module.End ℂ g, ∀ φ : Dual ℂ (g ⊗[ℂ] g), ∃ b : ℂ → ℂ,
      Differentiable ℂ b ∧ Differentiable ℂ (fun u ↦ φ (e.symm (loopPrincipal N V u))) ∧
        ∀ u, φ (r u) = (exp u - 1)⁻¹ * φ (e.symm (loopPrincipal N V u)) - b u := by
  let e := TensorProduct.comm ℂ g g ≪≫ₗ LinearEquiv.ofBijective B.tensorOperator
    (LinearMap.BilinForm.tensorOperator_bijective (LinearMap.BilinForm.toDual B hB).bijective)
  refine ⟨e, fun φ ↦ ⟨fun u ↦ φ (e.symm (loopTail N V F u)), ?_, ?_, fun u ↦ ?_⟩⟩
  · simp only [loopTail_eq_sum hD, map_sum, map_smul]
    exact Differentiable.fun_sum fun n _ ↦ (differentiable_loopExp n).smul_const _
  · simp only [loopPrincipal, map_sum, map_smul]
    exact Differentiable.fun_sum fun n _ ↦ (differentiable_loopExp n).smul_const _
  · rw [e.eq_symm_apply.2 (hr u), loopKernel, map_sub, map_smul, map_sub, map_smul, smul_eq_mul]

/-- The poles of a tensor whose operator is the kernel are the zeros of `exp u - 1`. -/
theorem isTrigonometric_of_loopKernel [Nontrivial g] (hV : IsPeriodicGrading B N V)
    (hB : B.Nondegenerate)
    (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u) :
    (∀ u, exp u ≠ 1 → IsRegularAt r u) ∧ IsTrigonometric r := by
  obtain ⟨e, he⟩ := exists_coordinates hB hD hr
  have hexp : Differentiable ℂ fun u ↦ exp u - 1 := differentiable_exp.sub_const 1
  have hreg : ∀ u, exp u ≠ 1 → IsRegularAt r u := fun u hu φ ↦ by
    obtain ⟨b, hb, ha, h⟩ := he φ
    simp only [h]
    exact (((hexp.analyticAt u).fun_inv (sub_ne_zero.2 hu)).fun_mul (ha.analyticAt u)).fun_sub
      (hb.analyticAt u)
  have hmero : IsMeromorphicMapOn r univ := fun φ u _ ↦ by
    obtain ⟨b, hb, ha, h⟩ := he φ
    simp only [h]
    exact ((hexp.analyticAt u).meromorphicAt.fun_inv.fun_mul
      (ha.analyticAt u).meromorphicAt).fun_sub (hb.analyticAt u).meromorphicAt
  refine ⟨hreg, hmero, 2 * Real.pi * I, two_pi_I_ne_zero, Set.ext fun u ↦ ?_⟩
  have hmem : u ∈ (AddSubgroup.zmultiples (2 * Real.pi * I) : Set ℂ) ↔ exp u = 1 := by
    simp [AddSubgroup.mem_zmultiples_iff, exp_eq_one_iff, eq_comm]
  rw [hmem]
  refine ⟨fun ⟨φ, hφ⟩ ↦ by_contra fun h ↦ hφ.not_ge (hreg u h φ).meromorphicOrderAt_nonneg,
    fun hu ↦ by_contra fun hpole ↦ ?_⟩
  -- without a pole the numerator vanishes
  have hP : e.symm (loopPrincipal N V u) = 0 := (forall_dual_apply_eq_zero_iff ℂ _).1 fun φ ↦ by
    obtain ⟨b, hb, ha, h⟩ := he φ
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hmero φ u (mem_univ u))
      (not_lt.1 fun h' ↦ hpole ⟨φ, h'⟩)
    have h0 := tendsto_nhds_unique_of_eventuallyEq
      (((ha.continuous.sub (hexp.continuous.mul hb.continuous)).tendsto u).mono_left
        nhdsWithin_le_nhds)
      (((hexp.continuous.tendsto u).mono_left nhdsWithin_le_nhds).mul hc) (by
        filter_upwards [(hasDerivAt_exp u).eventually_ne (exp_ne_zero u) (c := 1)] with v hv
        rw [h, mul_sub, mul_inv_cancel_left₀ (sub_ne_zero.2 hv)]
        rfl)
    simpa [hu] using h0
  obtain ⟨x, hx⟩ := exists_ne (0 : g)
  refine hx (LinearMap.congr_fun (hV.hom_ext (f := 1) (f' := 0) fun m y hy ↦ ?_) x)
  have h1 : loopPrincipal N V u y = loopExp N m u • (1 : Module.End ℂ g) y := by
    rw [← hV.sum_gradingProj hB, loopPrincipal, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, hV.gradingProj_apply hB hy]
    split_ifs with hd
    · obtain ⟨k, hk⟩ := hd
      rw [show m = j + N * k by linarith, loopExp_mul_period hV.ne_zero, hu, one_zpow, mul_one]
    · rw [smul_zero, smul_zero]
  rw [e.symm.map_eq_zero_iff.1 hP] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left (exp_ne_zero _)

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- A tensor whose operator is the kernel is nondegenerate. -/
theorem isNondegenerateOn_of_loopKernel (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
    (hs : B.IsSymm)
    (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u)
    (hreg : ∀ u, exp u ≠ 1 → IsRegularAt r u) : IsNondegenerateOn r univ := by
  have hc : Continuous fun u ↦ LinearMap.toContinuousLinearMap (loopNumerator N V F u) := by
    simp only [loopNumerator, loopPrincipal, loopTail_eq_sum hD, map_sub, map_smul, map_sum]
    have := fun n ↦ (differentiable_loopExp (N := N) n).continuous
    fun_prop
  have h0 : loopNumerator N V F 0 = 1 := by
    simp [loopNumerator, loopPrincipal, loopExp, hV.sum_gradingProj hB]
  obtain ⟨u, hu, hu1⟩ := (((ContinuousLinearMap.continuous_det.comp hc).continuousAt.eventually_ne
    (x := 0) (y := 0) (by simp [h0])).filter_mono nhdsWithin_le_nhds).and
      ((hasDerivAt_exp 0).eventually_ne (exp_ne_zero 0) (c := 1)) |>.exists
  have hsurj : Function.Surjective (loopKernel N V F u) := by
    rw [Function.comp_apply, loopNumerator_eq_smul hu1, ContinuousLinearMap.det,
      LinearMap.coe_toContinuousLinearMap, LinearMap.det_smul] at hu
    exact ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (right_ne_zero_of_mul hu)))).2
  refine ⟨u, mem_univ u, hreg u hu1, ?_⟩
  have hinj : Function.Injective
      (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (r u))) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    obtain ⟨x, rfl⟩ := (LinearMap.BilinForm.toDual B hB).surjective ξ
    have key : LinearMap.applyₗ (B x) ∘ₗ dualTensorHom ℂ (Dual ℂ g) g ∘ₗ
        (Dual.eval ℂ g).rTensor g = LinearMap.applyₗ x ∘ₗ B.tensorOperator :=
      TensorProduct.ext' fun a b ↦ by simp [hs.eq x a]
    have h := (LinearMap.congr_fun key (r u)).symm.trans hξ
    rw [hB.2 x fun w ↦ ?_, map_zero]
    obtain ⟨v, rfl⟩ := hsurj w
    rw [← hr, LinearMap.BilinForm.apply_tensorOperator_comm hs]
    exact (congrArg (B v) h).trans (map_zero _)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq).1 hinj⟩

/-- The tensor of a family with the loop equations is a nondegenerate trigonometric solution. -/
theorem isSolution_of_isLoopCayley [Nontrivial g] (hF : IsLoopCayley B N V F)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (hinv : B.lieInvariant g)
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u) :
    IsDifferenceYangBaxterSolution r univ ∧ IsNondegenerateOn r univ ∧ IsTrigonometric r := by
  obtain ⟨D, hD⟩ := hF.eventually
  obtain ⟨hreg, htrig⟩ := isTrigonometric_of_loopKernel hF.grading hB hD hr
  refine ⟨isDifferenceYangBaxterSolution_of_eventually htrig.1 (x₀ := -1) (y₀ := -1) ?_,
    isNondegenerateOn_of_loopKernel hF.grading hB hs hD hr hreg, htrig⟩
  have hneg : ∀ᶠ x : ℂ in 𝓝[≠] (-1), x.re < 0 :=
    ((continuous_re.tendsto (-1)).eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hneg] with x hx
  filter_upwards [hneg] with y hy
  refine eq_zero_of_pairTriple hB fun θ η ζ ↦ (hasSum_pairTriple hF.grading hB hD hF.map_mem hs hinv
    hF.form_map hr hx hy θ η ζ).unique (hasSum_zero.congr_fun fun p ↦ ?_)
  rw [hF.lie_map (gradingProj_mem _ _ _ _) (gradingProj_mem _ _ _ _), sub_self, map_zero,
    LinearMap.zero_apply, mul_zero]

/-- The operator of the second leg for the Killing form. -/
theorem tensorOperator_comm_killingForm (t : g ⊗[ℂ] g) :
    (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g t) = killingContract ℂ g t :=
  LinearMap.congr_fun (f := (killingForm ℂ g).tensorOperator ∘ₗ (TensorProduct.comm ℂ g g))
    (TensorProduct.ext' fun a b ↦ LinearMap.ext fun x ↦ by
      simp [LieModule.traceForm_comm ℂ g g b]) t

/-- A family for which the tensor of the kernel is a solution satisfies the loop equations. -/
theorem isLoopCayley_of_isSolution [IsSimple ℂ g] (hV : IsPeriodicGrading (killingForm ℂ g) N V)
    (hmem : ∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n)
    (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    (hr : ∀ u, (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g (r u)) =
      loopKernel N V F u)
    (hsol : IsDifferenceYangBaxterSolution r univ) : IsLoopCayley (killingForm ℂ g) N V F := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  have hB := IsKilling.killingForm_nondegenerate ℂ g
  have hs : (killingForm ℂ g).IsSymm := ⟨LieModule.traceForm_comm ℂ g g⟩
  obtain ⟨hreg', -⟩ := isTrigonometric_of_loopKernel hV hB hD hr
  have hreg : ∀ u : ℂ, u.re ≠ 0 → IsRegularAt r u := fun u hu ↦ hreg' u fun h ↦ hu (by
    simpa [norm_exp] using congrArg norm h)
  have hform : ∀ {n : ℤ} {x y : g}, x ∈ V n → y ∈ V (-n) →
      killingForm ℂ g (F n x) y + killingForm ℂ g x (F (-n) y) = killingForm ℂ g x y := by
    refine (form_map_iff hV hB hD hmem).2 fun u hu η θ ↦ ?_
    have hop : ∀ v x, contractCLM g (r v) x = loopKernel N V F v x := fun v x ↦ by
      rw [← hr, contractCLM_apply, tensorOperator_comm_killingForm]
    have h := (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ (mem_univ 0) hsol
      (isNondegenerateOn_of_loopKernel hV hB hs hD hr hreg')).killingAdjoint_neg (mem_univ u)
      (mem_univ _) (analyticAt_contractCLM_iff.2 (hreg u hu.ne))
      (analyticAt_contractCLM_iff.2 (hreg _ (by simpa using hu.ne)))
    rw [← hop, ← hop, ← killingForm_killingAdjoint_left, h, neg_apply, map_neg, LinearMap.neg_apply,
      add_neg_cancel]
  refine ⟨hV, hmem, fun {m n x y} hx hy ↦ ?_, hform, D, hD⟩
  refine sub_eq_zero.1 (hV.eq_zero_of_orthogonal hB (n := m + n) (sub_mem (hV.lie_mem (hmem hx)
    (hmem hy)) (hmem (sub_mem (add_mem (hV.lie_mem (hmem hx) hy) (hV.lie_mem hx (hmem hy)))
      (hV.lie_mem hx hy)))) fun θ hθ ↦ ?_)
  have hzero : ∀ u v : ℂ, u.re < 0 → v.re < 0 →
      yangBaxterTriple ℂ (r u) (r (u + v)) (r v) = 0 := fun u v hu hv ↦ by
    have huv : (u + v).re ≠ 0 := by simp only [add_re]; linarith
    refine (sum_commutators_eq_zero_iff _ _ _).1 ?_
    simpa using hsol.2 (u + v) v 0 (mem_univ _) (mem_univ _) (mem_univ _)
      (by simpa using hreg u hu.ne) (by simpa using hreg _ huv) (by simpa using hreg v hv.ne)
  have h := eq_zero_of_hasSum_loopExp₂ hV.ne_zero (fun u v hu hv ↦ by
    simpa only [hzero u v hu hv, map_zero] using hasSum_pairTriple hV hB hD hmem hs
      (LieModule.traceForm_lieInvariant ℂ g g) hform hr hu hv θ x y) m n
  simpa only [hV.gradingProj_apply_self hB hx, hV.gradingProj_apply_self hB hy,
    hV.gradingProj_apply_self hB hθ] using h

end SharedLemmas.Trigonometric
