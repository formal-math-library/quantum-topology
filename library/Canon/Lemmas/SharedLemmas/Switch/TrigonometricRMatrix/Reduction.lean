import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Laurent
import Canon.Lemmas.Lie.SpectralYangBaxter.Equivalence
import Canon.Lemmas.Lie.SpectralYangBaxter.Translates
import Canon.Lemmas.Lie.TrigonometricRMatrix.PoleMonodromy

/-!
# From trigonometric solutions to families of operators

The normal form of a nondegenerate solution with a cyclic group of poles makes its numerator a
Laurent polynomial in an exponential, which the monodromy, corrected by an inner automorphism, moves
along the period.  So the solution is equivalent to the tensor of a family on a periodic grading.

## Main results

* `SharedLemmas.Trigonometric.exists_isLoopCayley_of_isTrigonometric`: the family.
-/

noncomputable section

open Module TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld Complex Filter Topology Set

namespace SharedLemmas.Trigonometric

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

/-- A nondegenerate trigonometric solution whose monodromy lies on an entire path of automorphisms
from the identity is equivalent to the tensor of a family that satisfies the loop equations. -/
theorem exists_isLoopCayley_of_isTrigonometric {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r univ) (hnd : IsNondegenerateOn r univ)
    (htrig : IsTrigonometric r)
    (hmon : ∀ (p : ℂ) (A : g ≃ₗ⁅ℂ⁆ g), poleSet r = AddSubgroup.zmultiples p →
      ((fun u ↦ r (u + p)) =ᶠ[codiscrete ℂ]
        fun u ↦ LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) →
      ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
        (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (φ u x)) ∧ φ 1 = A) :
    ∃ (N : ℕ) (V : ℤ → Submodule ℂ g) (F : ℤ → Module.End ℂ g) (A : ℂ → g ≃ₗ⁅ℂ⁆ g)
      (r' : ℂ → g ⊗[ℂ] g), IsLoopCayley (killingForm ℂ g) N V F ∧ (∀ x, A 0 x = x) ∧
      (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (A u x)) ∧
      (A 1 : g →ₗ[ℂ] g) ^ N = 1 ∧ (∀ x, A 1 x = x ↔ x ∈ V 0) ∧
      (∀ u, (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g (r' u)) =
        loopKernel N V F u) ∧ IsHolomorphicallyEquivalent r r' := by
  have : CompleteSpace g := FiniteDimensional.complete ℂ g
  obtain ⟨G, hG, hN, hRG⟩ := (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ
    (mem_univ 0) hr hnd).exists_extension isConnected_univ
  have hev : ∀ u, (fun z ↦ contractCLM g (r z)) =ᶠ[𝓝[≠] u] G := fun u ↦ by
    have h := mem_codiscreteWithin.1 hRG u (mem_univ u)
    rw [disjoint_principal_right] at h
    filter_upwards [h] with z hz
    simpa using hz
  have hpole : ∀ w, w ∈ poleSet r ↔ ¬AnalyticAt ℂ G w := fun w ↦
    mem_poleSet_iff_not_analyticAt (hN (mem_univ w)) (hev w)
  obtain ⟨hmero, p₀, hp₀, hpole₀⟩ := htrig
  obtain ⟨k, H, a, hz, hH, hHG, ha, -, hP⟩ := hG.exists_normalForm_of_cyclic hN (ω := p₀)
    (SetLike.ext fun w ↦ by rw [hG.mem_quasiPeriods_iff hN, ← hpole, hpole₀]; rfl)
  have hk : k ≠ 0 := by
    rintro rfl
    have h := (hpole p₀).1 (hpole₀ ▸ AddSubgroup.mem_zmultiples p₀)
    rw [hz, degenerateSine_of_zero] at h
    exact h hp₀
  obtain ⟨n, hn, P, hP⟩ := hP hk
  -- the scale of the variable
  set ν := (2 * k)⁻¹ with hν
  have hν0 : ν ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hk)
  have hsin : ∀ s, degenerateSine k (ν * s) = ν * exp (-(s / 2)) * (exp s - 1) := fun s ↦ by
    have h1 : k * (ν * s) = s / 2 := by rw [hν]; field_simp
    have h2 : exp s = exp (s / 2) * exp (s / 2) := by rw [← exp_add, add_halves]
    rw [degenerateSine, if_neg hk, h1, sinh, h2, mul_sub, mul_assoc, ← mul_assoc (exp (-(s / 2))),
      ← exp_add, neg_add_cancel, exp_zero, hν]
    field_simp
  have hsurj : ∀ w, ∃ s, w = ν * s := fun w ↦ ⟨ν⁻¹ * w, by field_simp⟩
  set p := ν * (2 * Real.pi * I) with hp
  have hpole' : poleSet r = AddSubgroup.zmultiples p := by
    ext w
    obtain ⟨s, rfl⟩ := hsurj w
    rw [hpole, hz, not_not, hsin, mul_eq_zero_iff_left (mul_ne_zero hν0 (exp_ne_zero _)),
      sub_eq_zero, exp_eq_one_iff]
    refine exists_congr fun m ↦ ?_
    beta_reduce
    rw [hp, zsmul_eq_mul, mul_left_comm (m : ℂ) ν, mul_right_inj' hν0, eq_comm]
  obtain ⟨A₁, hA₁⟩ := exists_monodromy_of_mem_poleSet hr hnd (γ := p)
    (by rw [hpole']; exact AddSubgroup.mem_zmultiples p)
  obtain ⟨φ, hφ0, hφd, rfl⟩ := hmon p A₁ hpole' hA₁
  obtain ⟨ψ, hψ, hψ0, hψd⟩ := exists_expAdjoint_path (-p • a)
  -- the numerator commutes with `ad a` and with the monodromy
  obtain ⟨c, hc, hH0⟩ := hG.exists_numerator_zero hz hH hHG
  set X := adCLM a
  set Λ : g →L[ℂ] g := LinearMap.toContinuousLinearMap (φ 1 : g →ₗ[ℂ] g)
  have hXH : ∀ u, Commute X (H u) := fun u ↦ sub_eq_zero.1 (hG.eq_zero_of_eq_zero_off_poles hz
    (Z := fun u ↦ X * H u - H u * X) ((continuous_const.mul hH.continuous).sub
      (hH.continuous.mul continuous_const)) 0 (fun x hx _ ↦ ContinuousLinearMap.ext fun η ↦ by
        simp [X, hHG x hx, ContinuousLinearMap.mul_def, ha x ((hz x).2 hx)]) u)
  have hexp : ∀ s, exp ((s + 2 * Real.pi * I) / 2) = -exp (s / 2) := fun s ↦ by
    rw [show (s + 2 * Real.pi * I) / 2 = s / 2 + Real.pi * I by ring, exp_add, exp_pi_mul_I,
      mul_neg_one]
  have hsinp : ∀ u, degenerateSine k (u + p) = -degenerateSine k u := fun u ↦ by
    obtain ⟨s, rfl⟩ := hsurj u
    rw [hp, ← mul_add, hsin, hsin, exp_neg, hexp, exp_periodic, inv_neg, exp_neg]
    ring
  have hHp : ∀ u, H (u + p) = -(Λ * H u) := fun u ↦ by
    refine tendsto_nhds_unique (l := 𝓝[≠] u) (((hH.continuous.comp
      (continuous_add_const p)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
      ((((continuous_const.mul hH.continuous).neg.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)).congr' ?_)
    have h1 := disjoint_principal_right.1 (mem_codiscrete.1 hA₁ u)
    rw [compl_compl] at h1
    have ht : Tendsto (fun w ↦ w + p) (𝓝[≠] u) (𝓝[≠] (u + p)) := map_add_right_nhdsNE.le
    filter_upwards [h1, hev u, ht.eventually (hev (u + p)),
      hG.eventually_degenerateSine_ne_zero_nhdsNE hz u] with w h1 h2 h3 h4
    refine ContinuousLinearMap.ext fun η ↦ ?_
    have h5 : degenerateSine k (w + p) ≠ 0 := by rwa [hsinp, neg_ne_zero]
    change -(φ 1 (H w η)) = H (w + p) η
    rw [hHG _ h5, ← h3, h1, hsinp, hHG w h4, ← h2]
    simp [contractCLM_apply, killingContract_rTensor]
  have hΛX : Commute X Λ := by
    have h : Λ = -c⁻¹ • H (0 + p) := by
      rw [hHp, hH0]
      ext
      simp [hc]
    exact h ▸ (hXH _).smul_right _
  have hΛH : ∀ u, Commute Λ (H u) := fun u ↦ ContinuousLinearMap.ext fun η ↦
    killingForm_ext fun θ ↦ by
      have h := hG.killingAdjoint_numerator_neg hz hH hHG
      have h1 := hHp (-(u + p))
      rw [neg_add, neg_add_cancel_right, ← neg_add] at h1
      change killingForm ℂ g (φ 1 (H u η)) θ = killingForm ℂ g (H u (φ 1 η)) θ
      have h2 : φ 1 (H u η) = -H (u + p) η := by rw [hHp, neg_apply, neg_neg]; rfl
      rw [h2, ← h u, killingForm_killingAdjoint_left, h1, ← h (u + p), map_neg, LinearMap.neg_apply,
        killingForm_killingAdjoint_left]
      exact ((map_neg _ _).trans (congrArg Neg.neg (killingForm_of_equiv_apply (φ 1) η _))).symm
  -- the numerator in the new variable
  let K : ℂ → g →L[ℂ] g := fun s ↦
    (c⁻¹ * exp (s / 2)) • (NormedSpace.exp (-(ν * s) • X) * H (ν * s))
  have hψ1 : ∀ x, (φ 1).trans (ψ 1) x = (NormedSpace.exp (-p • X) * Λ) x := fun x ↦ by
    have h := LinearMap.congr_fun ((hψ 1).trans (expAdjoint_eq_exp _ 1)) (φ 1 x)
    rwa [one_smul, map_smul] at h
  have hE : ∀ {u v : ℂ}, Commute (NormedSpace.exp (u • X)) (NormedSpace.exp (v • X)) :=
    (((Commute.refl X).smul_left _).smul_right _).exp
  have hEΛ : ∀ u : ℂ, Commute (NormedSpace.exp (u • X)) Λ := fun u ↦ (hΛX.smul_left u).exp_left
  have hEH : ∀ u v : ℂ, Commute (NormedSpace.exp (u • X)) (H v) := fun u v ↦
    ((hXH v).smul_left u).exp_left
  have hK' : ∀ s, Commute (K s) (NormedSpace.exp (-p • X) * Λ) := fun s ↦
    ((hE.mul_right (hEΛ _)).mul_left ((hEH _ _).symm.mul_right (hΛH _).symm)).smul_left _
  have hKp : ∀ s, K (s + 2 * Real.pi * I) = NormedSpace.exp (-p • X) * Λ * K s := fun s ↦ by
    let : NormedAlgebra ℚ (g →L[ℂ] g) := NormedAlgebra.restrictScalars ℚ ℂ _
    simp only [K]
    rw [hexp, mul_add ν, ← hp, hHp, neg_add, add_smul, NormedSpace.exp_add_of_commute
      (((Commute.refl X).smul_left _).smul_right _), mul_neg, neg_smul, mul_neg, smul_neg, neg_neg,
      mul_smul_comm, hE.eq, mul_assoc, mul_assoc, ← mul_assoc _ Λ, (hEΛ _).eq, mul_assoc]
  have hK0 : K 0 = 1 := by
    ext x
    simp [K, hH0, hc]
  set Q : ℤ →₀ Module.End ℂ g :=
    P.sum fun i v ↦ Finsupp.single (i + n) (c⁻¹ • (v : g →ₗ[ℂ] g)) with hQ
  have hKQ : ∀ s, (K s : g →ₗ[ℂ] g) = ∑ j ∈ Q.support, loopExp (2 * n) j s • Q j := fun s ↦ by
    change _ = Q.sum fun j q ↦ loopExp (2 * n) j s • q
    rw [hQ, Finsupp.sum_sum_index (fun _ ↦ by simp) fun _ _ _ ↦ smul_add _ _ _]
    refine LinearMap.ext fun x ↦ ?_
    simp only [K, ContinuousLinearMap.mul_def, hP, ContinuousLinearMap.coe_coe]
    rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum, sum_apply,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : loopExp (2 * n) (i + n) s = exp (s / 2) * exp (i * k * (ν * s) / n) := by
      rw [loopExp, ← exp_add, hν]
      push_cast
      congr 1
      field_simp
      ring
    rw [Finsupp.sum_single_index (h := fun j q ↦ loopExp (2 * n) j s • q) (smul_zero _), h]
    simp [smul_smul, mul_assoc, mul_left_comm, mul_comm]
  obtain ⟨hAN, V, F, D, hfix, hV, hmem, hD, hker⟩ := exists_loopKernel_eq_of_laurent
    ((φ 1).trans (ψ 1)) (mul_ne_zero two_ne_zero hn) Q hKQ (by rw [hK0]; rfl)
    (fun s x ↦ by rw [hKp, hψ1]; rfl) fun s x ↦ by rw [hψ1, hψ1]; exact congr($((hK' s).eq) x)
  -- the equivalence
  let r' : ℂ → g ⊗[ℂ] g := fun s ↦
    (contractCLM g).symm (LinearMap.toContinuousLinearMap (loopKernel (2 * n) V F s))
  have hr' : ∀ s, (killingForm ℂ g).tensorOperator (TensorProduct.comm ℂ g g (r' s)) =
      loopKernel (2 * n) V F s := fun s ↦ by
    rw [tensorOperator_comm_killingForm]
    exact LinearMap.ext fun η ↦ DFunLike.congr_fun ((contractCLM g).apply_symm_apply _) η
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  have heq : IsHolomorphicallyEquivalent r r' := by
    refine IsGaugeStep.isHolomorphicallyEquivalent
      ⟨.mk0 (c⁻¹ * ν) (mul_ne_zero (inv_ne_zero hc) hν0), .mk0 ν hν0, LieEquiv.refl, -ν • a,
        fun u hu ↦ ?_, mem_codiscrete.2 fun s ↦ disjoint_principal_right.2 ?_⟩
    · refine eq_zero_of_eventually (f := fun u ↦ ⁅-ν • a, r u⁆) (z₀ := u)
        (fun ξ v hv ↦ hmero (ξ ∘ₗ LieModule.toEnd ℂ g (g ⊗[ℂ] g) (-ν • a)) v hv) ?_
        fun ξ ↦ hu (ξ ∘ₗ LieModule.toEnd ℂ g (g ⊗[ℂ] g) (-ν • a))
      filter_upwards [hev u, hG.eventually_analyticAt_univ u] with w h1 h2
      refine (contractCLM g).injective (ContinuousLinearMap.ext fun η ↦ ?_)
      rw [contractCLM_apply, killingContract_lie, ← contractCLM_apply, ← contractCLM_apply, h1,
        smul_lie, smul_lie, map_smul, ha w h2, sub_self, map_zero, zero_apply]
    · rw [compl_compl]
      have ht : Tendsto (fun s ↦ ν * s) (𝓝[≠] s) (𝓝[≠] (ν * s)) :=
        ((Homeomorph.mulLeft₀ ν hν0).map_punctured_nhds_eq s).le
      filter_upwards [ht.eventually (hev (ν * s)),
        ht.eventually (hG.eventually_degenerateSine_ne_zero_nhdsNE hz (ν * s))] with w h1 h2
      have h3 : exp w - 1 ≠ 0 := (mul_ne_zero_iff.1 (hsin w ▸ h2)).2
      have h4 : LinearMap.toContinuousLinearMap (loopKernel (2 * n) V F w) =
          (c⁻¹ * ν) • (NormedSpace.exp (-(ν * w) • X) * G (ν * w)) := by
        rw [hker w (sub_ne_zero.1 h3)]
        change (exp w - 1)⁻¹ • K w = _
        simp only [K, hHG _ h2, hsin, exp_neg, mul_smul_comm, smul_smul]
        congr 1
        field_simp [exp_ne_zero (w / 2)]
      have h5 : adCLM (-ν • a) = -ν • X := map_smul _ _ _
      dsimp only [r', Units.smul_mk0, Units.val_mk0]
      rw [h4, (contractCLM g).eq_symm_apply.2 h1, rTensor_expAdjoint_symm, h5, smul_smul, map_smul,
        mul_neg, mul_comm w]
      exact congrArg _ (LinearMap.congr_fun TensorProduct.map_id _).symm
  refine ⟨2 * n, V, F, fun u ↦ (φ u).trans (ψ u), r', isLoopCayley_of_isSolution hV hmem hD hr'
    (isDifferenceYangBaxterSolution_of_isHolomorphicallyEquivalent hr (isTrigonometric_of_loopKernel
      hV (IsKilling.killingForm_nondegenerate ℂ g) hD hr').2.1 heq), fun x ↦ ?_,
    differentiable_comp_path ψ φ hψd hφd, hAN, hfix, hr', heq⟩
  exact (hψ0 _).trans (hφ0 x)

end SharedLemmas.Trigonometric

end
