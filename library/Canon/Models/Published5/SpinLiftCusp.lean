import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Models.Published5.SpinLiftFlow

/-!
# The punctured disc as a hyperbolic surface

The map `z ↦ exp (2πiz)` presents the punctured unit disc as the quotient of the upper half-plane by
the translations `z ↦ z + n`.
-/

open UpperHalfPlane Manifold
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published5.SpinLiftModel

attribute [local instance] Complex.finrank_real_complex_fact

/-- The punctured unit disc. -/
def puncturedDisc : TopologicalSpace.Opens ℂ :=
  ⟨{z | z ≠ 0 ∧ ‖z‖ < 1}, isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)⟩

/-- The projection of the upper half-plane to the punctured disc. -/
def cuspProj (z : ℍ) : puncturedDisc :=
  ⟨Complex.exp (2 * Real.pi * Complex.I * z), Complex.exp_ne_zero _, by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have h : (2 * Real.pi * Complex.I * (z : ℂ)).re = -(2 * Real.pi * z.im) := by simp
    rw [h, neg_lt_zero]
    have := z.im_pos
    positivity⟩

theorem isLocalDiffeomorph_coe : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ((↑) : ℍ → ℂ) := fun z => by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ ℍ := isOpenEmbedding_coe.isManifold_singleton
  exact isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt ℂ z) contMDiffOn_chart
    contMDiffOn_chart_symm (mem_chart_source ℂ z)

theorem isLocalDiffeomorph_cuspProj :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ cuspProj := by
  refine isLocalDiffeomorph_codRestrict_opens (f := fun z : ℍ =>
    Complex.exp (2 * Real.pi * Complex.I * z)) (fun z => ?_) puncturedDisc _
  have h (w : ℂ) : HasDerivAt (fun w => Complex.exp (2 * Real.pi * Complex.I * w))
      (Complex.exp (2 * Real.pi * Complex.I * w) * (2 * Real.pi * Complex.I)) w := by
    simpa using ((hasDerivAt_id w).const_mul (2 * Real.pi * Complex.I)).cexp
  refine (isLocalDiffeomorph_coe z).comp _ _ (isLocalDiffeomorphAt_of_analyticAt
    (f := fun w => Complex.exp (2 * Real.pi * Complex.I * w)) (by fun_prop) ?_)
  rw [(h _).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.two_pi_I_ne_zero

theorem cuspProj_eq_iff (z w : ℍ) :
    cuspProj z = cuspProj w ↔ ∃ A ∈ Subgroup.zpowers (Teichmuller.trans 1), A • z = w := by
  have h : cuspProj z = cuspProj w ↔ ∃ n : ℤ, (w : ℂ) = z + n := by
    rw [Subtype.ext_iff]
    show Complex.exp _ = Complex.exp _ ↔ _
    rw [eq_comm, Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun n => ?_
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero]
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨_, zpow_mem (Subgroup.mem_zpowers _) n, UpperHalfPlane.ext ?_⟩
    show ((Teichmuller.trans 1 ^ n • z : ℍ) : ℂ) = w
    rw [Teichmuller.trans_zpow, Teichmuller.trans_smul_coe, hn]
    simp
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    show ((Teichmuller.trans 1 ^ n • z : ℍ) : ℂ) = _
    rw [Teichmuller.trans_zpow, Teichmuller.trans_smul_coe]
    simp

theorem cuspProj_surjective : Function.Surjective cuspProj := by
  rintro ⟨w, hw, hw1⟩
  have hlog : Real.log ‖w‖ < 0 := Real.log_neg (norm_pos_iff.2 hw) hw1
  refine ⟨⟨⟨w.arg / (2 * Real.pi), -Real.log ‖w‖ / (2 * Real.pi)⟩,
    div_pos (neg_pos.2 hlog) (by positivity)⟩, Subtype.ext ?_⟩
  have hpi := Real.pi_ne_zero
  refine (congrArg Complex.exp (Complex.ext ?_ ?_)).trans (Complex.exp_log hw)
  · show (2 * Real.pi * Complex.I * (⟨_, _⟩ : ℂ)).re = _
    simp [Complex.log_re]
    field_simp
  · show (2 * Real.pi * Complex.I * (⟨_, _⟩ : ℂ)).im = _
    simp [Complex.log_im]
    field_simp

instance : ConnectedSpace puncturedDisc :=
  cuspProj_surjective.connectedSpace isLocalDiffeomorph_cuspProj.contMDiff.continuous

/-- The punctured disc is a hyperbolic surface. -/
theorem isUniformization_cuspProj :
    Teichmuller.IsUniformization (Subgroup.zpowers (Teichmuller.trans 1)) cuspProj := by
  have h := isLocalDiffeomorph_cuspProj.isLocalHomeomorph
  exact ⟨Teichmuller.UniformizationSanity.discreteTopology_of_fibres _ _ h cuspProj_eq_iff,
    h.isOpenMap.isQuotientMap h.continuous cuspProj_surjective, h, cuspProj_eq_iff⟩

/-- The circle around the puncture is a simple closed curve along which the lift of the holonomy is
the unipotent matrix. -/
theorem exists_cuspCurve : ∃ γ : C(Circle, puncturedDisc),
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
    (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
    Function.Injective γ ∧ Teichmuller.IsHolonomyLift cuspProj id
      (fun t => γ (Circle.exp (2 * Real.pi * t))) (Teichmuller.trans 1) := by
  have hadd (t s : ℝ) : Teichmuller.trans (1 * (t + s)) =
      Teichmuller.trans (1 * t) * Teichmuller.trans (1 * s) := by
    rw [mul_add, Teichmuller.trans_add]
  have h0 : Teichmuller.trans (1 * 0) = 1 := by rw [mul_zero, Teichmuller.trans_zero]
  have hsm := Teichmuller.contDiff_trans_smul (n := ∞) 1 UpperHalfPlane.I
  have hκ := Teichmuller.deriv_flow_ne_zero (fun u => Teichmuller.trans (1 * u)) h0 hadd
    UpperHalfPlane.I _ (Teichmuller.hasDerivAt_trans_smul_zero 1 UpperHalfPlane.I) (by simp)
  have hper (t : ℝ) : cuspProj (Teichmuller.trans (1 * (t + 1)) • UpperHalfPlane.I) =
      cuspProj (Teichmuller.trans (1 * t) • UpperHalfPlane.I) :=
    ((cuspProj_eq_iff _ _).2 ⟨_, Subgroup.mem_zpowers _, by
      rw [add_comm, hadd, mul_smul, mul_one]⟩).symm
  obtain ⟨γ, h1, h2, hγ⟩ := exists_closedCurve isLocalDiffeomorph_cuspProj hsm hκ hper
  refine ⟨γ, h1, h2, fun z w h => ?_,
    (Teichmuller.HolonomyLiftSanity.isHolonomyLift_iff_of_isUniformization _ _
      isUniformization_cuspProj _ _).2 ⟨fun t => ?_, fun t => Teichmuller.trans (1 * t) •
        UpperHalfPlane.I, Teichmuller.continuous_of_coe _ hsm.continuous, fun t => (hγ t).symm,
        hsm.of_le (by simp), hκ, ?_⟩⟩
  · obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hγ, hγ, cuspProj_eq_iff] at h
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := h
    have h3 := congrArg (fun z : ℍ => (z : ℂ)) h
    simp only [Teichmuller.trans_zpow, Teichmuller.trans_smul_coe] at h3
    have h4 : ((t : ℝ) : ℂ) + n = (s : ℝ) := by
      push_cast at h3
      linear_combination h3
    have h5 : (t : ℝ) + n = s := by exact_mod_cast h4
    exact Circle.exp_eq_exp.2 ⟨-n, by rw [← h5]; push_cast; ring⟩
  · exact (hγ (t + 1)).trans ((hper t).trans (hγ t).symm)
  · have h := Teichmuller.HolonomyLiftSanity.isTangentLift_flow
      (fun u => Teichmuller.trans (1 * u)) (Teichmuller.continuous_trans.comp (by fun_prop)) h0 hadd
      UpperHalfPlane.I
    rwa [mul_one] at h

/-- An open subset of the plane has a global chart. -/
instance : HasGlobalChart ℂ puncturedDisc where
  chartAt_eq _ _ := rfl
  chartAt_source x := by
    show ((chartAt ℂ (x : ℂ)).subtypeRestr ⟨x⟩).source = Set.univ
    rw [chartAt_self_eq]
    simp

end Published5.SpinLiftModel
