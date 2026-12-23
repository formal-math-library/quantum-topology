/-
The residual gauge group of the Coulomb slice.
-/
import Canon.Lemmas.Manifold.CircleLattice.Lattice
import Canon.Lemmas.Manifold.HodgeDecomposition.Coulomb
import Canon.Lemmas.Manifold.SpincFour.Operator.Connection
import Canon.Lemmas.Manifold.SpincFour.Operator.Forms
import Canon.Lemmas.SeibergWitten.Four.Gauge.Invariance

/-!
# The residual gauge group

On a closed connected manifold a gauge transformation that keeps the condition `d*a = 0` moves
`a` by `4 π` times its angular form, which is then harmonic.  The harmonic forms arising so are
discrete, and those gauge transformations that do not move `a` are the constants.

## Main results

* `Manifold.SpincStructureFour.exists_eq_const_of_angularForm_eq_zero`.
* `Manifold.SpincStructureFour.mem_harmonicForms_of_codifferentialOne`.
* `Manifold.SpincStructureFour.exists_pos_eq_zero_of_angularForm`: discreteness.
* `Manifold.SpincStructureFour.gaugeEquivalent_addForm_iff`: gauge equivalence relative to a base
  connection.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- On a connected manifold a map to the circle without angular form is constant. -/
theorem exists_eq_const_of_angularForm_eq_zero [PreconnectedSpace M] [Nonempty M] {u : M → ℂ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u) (h1 : ∀ x, ‖u x‖ = 1)
    (h : angularForm (𝓡 4) u = 0) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, u x = c := by
  have hlc : IsLocallyConstant u := by
    refine (IsLocallyConstant.iff_eventually_eq u).2 fun x => ?_
    obtain ⟨t, V, hV, hxV, ht, hut, hd⟩ := CircleLattice.exists_angle hu h1 x
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
      (show (extChartAt (𝓡 4) x).target ∩ (extChartAt (𝓡 4) x).symm ⁻¹' V ∈
          𝓝 (extChartAt (𝓡 4) x x) from
        inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
          ((continuousAt_extChartAt_symm x).preimage_mem_nhds
            (by rw [extChartAt_to_inv]; exact hV.mem_nhds hxV)))
    have hU : IsOpen ((extChartAt (𝓡 4) x).source ∩
        extChartAt (𝓡 4) x ⁻¹' Metric.ball (extChartAt (𝓡 4) x x) ρ) :=
      isOpen_extChartAt_preimage' x Metric.isOpen_ball
    have hsub : ∀ z ∈ Metric.ball (extChartAt (𝓡 4) x x) ρ,
        HasFDerivAt (t ∘ (extChartAt (𝓡 4) x).symm) (0 : _ →L[ℝ] ℝ) z := fun z hz => by
      have hz' := hball hz
      have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
          (extChartAt (𝓡 4) x).symm z :=
        ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
          ((isOpen_extChartAt_target x).mem_nhds hz'.1)).mdifferentiableAt (by simp)
      have h1' := ((ht _ hz'.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hs.hasMFDerivAt
      refine hasMFDerivAt_iff_hasFDerivAt.1 (h1'.congr_mfderiv ?_)
      ext w
      have := (hd _ hz'.2 (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4)
        (extChartAt (𝓡 4) x).symm z w)).symm
      rw [h] at this
      exact this.trans rfl
    filter_upwards [hU.mem_nhds ⟨mem_extChartAt_source x, Metric.mem_ball_self hρ⟩] with y hy
    have hc := (convex_ball (extChartAt (𝓡 4) x x) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := t ∘ (extChartAt (𝓡 4) x).symm)
      (fun z hz => (hsub z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hsub z hz).fderiv])
      hy.2 (Metric.mem_ball_self hρ)
    simp only [Function.comp_apply, (extChartAt (𝓡 4) x).left_inv hy.1, extChartAt_to_inv] at hc
    rw [hut y, hut x, hc]
  exact ⟨u (Classical.arbitrary M), h1 _, fun x =>
    hlc.apply_eq_of_preconnectedSpace x _⟩

/-- The difference of two forms satisfying the slice condition which differ by a multiple of an
angular form is harmonic. -/
theorem mem_harmonicForms_of_codifferentialOne
    {a a' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ}
    (ha : IsSmoothForm (𝓡 4) a) (h : codifferentialOne g o a = 0)
    (h' : codifferentialOne g o a' = 0) {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
    (h1 : ∀ x, ‖u x‖ = 1) (he : a' = a + (4 * Real.pi) • angularForm (𝓡 4) u) :
    (4 * Real.pi) • angularForm (𝓡 4) u ∈ harmonicForms g o 1 := by
  have hw := CircleLattice.smooth_closed_angularForm (I := 𝓡 4) hu h1
  have hzero : ∀ b, codifferentialOne g o b = 0 → codiff g o 0 b = 0 := fun b hb => by
    funext x
    ext v
    rw [Subsingleton.elim v ![]]
    exact congrFun hb x
  refine mem_harmonicForms_succ_iff.2 ⟨hw.1.const_smul _, by rw [extDeriv_smul, hw.2, smul_zero],
    ?_⟩
  have hsum := hzero a' h'
  rw [he, codiff_add ha (hw.1.const_smul _), hzero a h, zero_add] at hsum
  exact hsum

/-- **The angular forms among the harmonic forms are discrete**, in the norm of any linear
injection into a normed space. -/
theorem exists_pos_eq_zero_of_angularForm [T2Space M] [CompactSpace M] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : harmonicForms g o 1 →ₗ[ℝ] X)
    (hΨ : Function.Injective Ψ) :
    ∃ δ > 0, ∀ (h : harmonicForms g o 1) (u : M → ℂ), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u →
      (∀ x, ‖u x‖ = 1) → h.1 = (4 * Real.pi) • angularForm (𝓡 4) u → ‖Ψ h‖ < δ → h = 0 := by
  have := finiteDimensional_harmonicForms g o 1
  let b := finBasis ℝ (harmonicForms g o 1)
  let e := b.equivFun
  let Φ : (Fin (finrank ℝ (harmonicForms g o 1)) → ℝ) →ₗ[ℝ]
      ((x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ) :=
    (harmonicForms g o 1).subtype ∘ₗ e.symm.toLinearMap
  have hev := CircleLattice.eventually_eq_zero_of_angularForm Φ (fun w => (e.symm w).2.1)
    (fun w => (e.symm w).2.2.1) fun w f hf hw => by
      have hz : Φ w = extDeriv (𝓡 4) fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ
          (TangentSpace (𝓡 4) x) (Fin 0) (f x) := by
        funext x
        refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
        rw [hw, extDeriv_constOfIsEmpty_apply f x (hf.mdifferentiableAt (by simp)) v]
        rfl
      have h0 : (e.symm w).1 = 0 := eq_zero_of_mem_harmonicForms_of_mem_exactForms (e.symm w).2
        ⟨⟨_, (isSmoothForm_constOfIsEmpty_iff f).2 hf⟩, hz.symm⟩
      exact e.symm.map_eq_zero_iff.1 (Subtype.ext h0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hinj : Function.Injective (Ψ ∘ₗ e.symm.toLinearMap) := hΨ.comp e.symm.injective
  obtain ⟨K, hK, hanti⟩ :=
    (Ψ ∘ₗ e.symm.toLinearMap).injective_iff_antilipschitz.1 hinj
  refine ⟨4 * Real.pi * (ε / K), by positivity, fun h u hu h1 he hlt => ?_⟩
  set w := (4 * Real.pi)⁻¹ • e h with hw
  have hΦ : Φ w = angularForm (𝓡 4) u := by
    simp only [Φ, hw, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Submodule.coe_subtype, he]
    rw [inv_smul_smul₀ (by positivity)]
  have hnorm : ‖w‖ < ε := by
    have h2 := hanti.le_mul_dist w 0
    simp only [dist_zero_right, map_zero] at h2
    refine h2.trans_lt ?_
    rw [hw, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    calc (K : ℝ) * ((4 * Real.pi)⁻¹ * ‖Ψ h‖)
        < K * ((4 * Real.pi)⁻¹ * (4 * Real.pi * (ε / K))) := by gcongr
      _ = ε := by
          have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
          field_simp
  have h0 := hball (by simpa using hnorm) u hu h1 hΦ
  simpa [hw] using h0

/-- **Gauge equivalence relative to a base connection.** -/
theorem gaugeEquivalent_addForm_iff (A : DeterminantConnection S)
    {a a' : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡 4) a)
    (ha' : IsSmoothForm (𝓡 4) a') (φ φ' : S.plusSections) :
    Configuration.GaugeEquivalent ⟨A.addForm a ha, φ⟩ ⟨A.addForm a' ha', φ'⟩ ↔
      ∃ u : M → ℂ, ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧
        a' = a + (4 * Real.pi) • angularForm (𝓡 4) u ∧ ∀ x, φ'.1 x = conj (u x) • φ.1 x := by
  constructor
  · intro h
    obtain ⟨u, hu, h1, hs, hf⟩ := h.exists_gaugeTransform
    refine ⟨u, hu, h1, funext fun x => ?_, fun x => (congrFun (congrArg Subtype.val hs) x).symm⟩
    have := hf (S.indexAt x) x (S.mem_baseSet_at x)
    simp only [Configuration.gaugeTransform_form_apply, DeterminantConnection.addForm_form,
      add_assoc, add_right_inj] at this
    exact this.symm
  · rintro ⟨u, hu, h1, hf, hs⟩
    refine (Configuration.gaugeEquivalent_gaugeTransform _ u hu h1).trans
      (Configuration.Agree.gaugeEquivalent ⟨Subtype.ext (funext fun x => (hs x).symm),
        fun i x _ => ?_⟩)
    simp [Configuration.gaugeTransform_form_apply, hf, add_assoc]

end Manifold.SpincStructureFour
