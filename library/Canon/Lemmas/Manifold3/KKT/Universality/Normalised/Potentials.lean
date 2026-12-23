/-
Potentials of the integral of a split propagator along a core against a prescribed form.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ShapePairs
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExactOffCores
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.MemberTubes
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.MeridianPeriod
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePeriods

/-!
# Potentials along a core

On a rational homology sphere the integral of a split propagator along a core less a closed form
with the same period on the meridian is the differential of a function vanishing at infinity.
Where the difference is a multiple of the angle of another solid torus, the multiple is zero and
the function is constant.

## Main results

* `Manifold.SplitPropagator.exists_corePotential`.
* `Manifold.SplitPropagator.coreIntegral_congr`.
* `Knot.Tube.eq_zero_of_extDeriv_eq_angle`: constancy on a solid torus.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Tube L)

/-- A function on a solid torus whose differential is `c` times the angle, in turns, is constant,
and `c` is zero. -/
theorem eq_zero_of_extDeriv_eq_angle (j : Fin n) {a c : ℝ} (ha : 0 < a) {g : M → ℝ}
    (hg : ∀ q : ℝ × ℂ, ‖q.2‖ < a → ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g (T j q))
    (hd : ∀ q : ℝ × ℂ, ‖q.2‖ < a → ∀ u : ℝ × ℂ,
      Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) (T j q) ![T.deriv j q u] =
        c / (2 * Real.pi) * u.1) :
    c = 0 ∧ ∀ q : ℝ × ℂ, ‖q.2‖ < a → g (T j q) = g (T j (0, 0)) := by
  set D : Set (ℝ × ℂ) := univ ×ˢ ball (0 : ℂ) a with hDdef
  have hD : IsOpen D := isOpen_univ.prod isOpen_ball
  have hDc : IsPreconnected D := (convex_univ.prod (convex_ball _ _)).isPreconnected
  set A : ℝ × ℂ →L[ℝ] ℝ := (c / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ ℂ
  set G : ℝ × ℂ → ℝ := fun q => g (T j q) - A q
  have hG : ∀ q ∈ D, HasFDerivAt G (0 : ℝ × ℂ →L[ℝ] ℝ) q := fun q hq => by
    have hq' : ‖q.2‖ < a := mem_ball_zero_iff.1 hq.2
    have h1 := ((hg q hq').mdifferentiableAt (by simp)).hasMFDerivAt.comp q
      ((T.contMDiff_self j q).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivAt (g ∘ T j) A q := by
      refine (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun u => ?_
      refine Eq.trans ?_ (hd q hq' u)
      refine Eq.trans ?_ (Manifold.extDeriv_zeroForm_apply (hg q hq') _).symm
      rw [T.deriv_eq_tubeDeriv]
      rfl
    exact (h2.sub A.hasFDerivAt).congr_fderiv (sub_self A)
  have hconst : ∀ q ∈ D, G q = G (0, 0) := fun q hq =>
    hD.is_const_of_fderiv_eq_zero hDc (fun x hx => (hG x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hG x hx).fderiv) hq ⟨mem_univ _, mem_ball_self ha⟩
  have hc : c = 0 := by
    have h1 := hconst (2 * Real.pi, 0) ⟨mem_univ _, mem_ball_self ha⟩
    have h2 : T j (2 * Real.pi, 0) = T j (0, 0) := by
      conv_lhs => rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi from (zero_add _).symm]
      exact T.periodic j 0 0
    simp [G, A, h2] at h1
    exact h1
  refine ⟨hc, fun q hq => ?_⟩
  have h1 := hconst q ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩
  simpa [G, A, hc] using h1

end Knot.Tube

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The model of covered pairs. -/
private abbrev J₀ : ModelWithCorners ℝ ((E₃ × ℂ) × ℝ) (ModelProd (ModelProd E₃ ℂ) ℝ) :=
  ((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {i : Fin n} {e : E₃ → M}
  {S β β' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The integral along a core at a point depends only on the correction at the pairs of the core
and the point. -/
theorem coreIntegral_congr {y : M} (h : ∀ t, β' (L i t, y) = β (L i t, y)) :
    coreIntegral T i e S β' y = coreIntegral T i e S β y := by
  show (∫ t in (0 : ℝ)..2 * Real.pi, timeInsertion E₃ 1 _) =
    ∫ t in (0 : ℝ)..2 * Real.pi, timeInsertion E₃ 1 _
  refine intervalIntegral.integral_congr fun t _ => congrArg (timeInsertion E₃ 1) ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (pullback_apply _ _ _ v).trans (Eq.trans ?_ (pullback_apply _ _ _ v).symm)
  refine congrArg (fun A : TangentSpace J₀ (tubeCore (y, t)) [⋀^Fin 2]→L[ℝ] ℝ => A _) ?_
  have h1 : β' (T.pairMap i (tubeCore (y, t))) = β (T.pairMap i (tubeCore (y, t))) := by
    rw [show T.pairMap i (tubeCore (y, t)) = (L i t, y) from Prod.ext (T.core i t) rfl]
    exact h t
  have h0 : β' (baseMap T i (tubeCore (y, t))) = β (baseMap T i (tubeCore (y, t))) := by
    rw [show baseMap T i (tubeCore (y, t)) = (L i 0, y) from Prod.ext (T.core i 0) rfl]
    exact h 0
  unfold tubeDifference
  congr 2 <;> refine ContinuousAlternatingMap.ext fun w => ?_
  · refine (pullback_apply _ _ _ w).trans (Eq.trans ?_ (pullback_apply _ _ _ w).symm)
    rw [h1]
  · refine (pullback_apply _ _ _ w).trans (Eq.trans ?_ (pullback_apply _ _ _ w).symm)
    rw [h0]

variable [T2Space M] {o : Orientation (𝓡 3) M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {G : M × M → E₃} {N : Set (M × M)}
  (h : SplitPropagator o e r τ S β G N)
  (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
  (hT : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (T i) (Real.pi, 0))
include h hfar hT

/-- The period of the integral along the core on a meridian is one. -/
theorem loopIntegral_meridian_coreIntegral {t ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    loopIntegral (fun s : ℝ => T i (t, ρ * Complex.exp (s * Complex.I)))
      (coreIntegral T i e S β) = 1 := by
  refine Eq.trans (intervalIntegral.integral_congr fun s _ => ?_)
    (h.isPropagator.loopIntegral_meridian_coreForm T i
      (fun θ w hw => apply_ne_infinity h hfar θ hw) hT h0 h1 (t := t))
  show coreIntegral T i e S β _ _ = coreForm (S + β) (L i) _ _
  rw [coreIntegral_eq_coreForm (apply_ne_infinity h hfar t
    (by simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos h0] using h1))]

/-- **The potential** of the integral along the core against a form with the same periods. -/
theorem exists_corePotential [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
    (he : e 0 ∉ T.closedTube) {φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hφ : IsSmoothFormOn (𝓡 3) (range (L i))ᶜ φ)
    (hdφ : ∀ x ∈ (range (L i))ᶜ, extDeriv (𝓡 3) φ x = 0) {a l : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hφv : HasTubeValues (T i) a φ 1 l) :
    ∃ g : M → ℝ, g (e 0) = 0 ∧ (∀ y ∈ (range (L i))ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
      ∀ y ∈ (range (L i))ᶜ, extDeriv (𝓡 3) (zeroForm (𝓡 3) g) y =
        coreIntegral T i e S β y - φ y := by
  obtain ⟨L', T', hT', hL'⟩ := T.exists_single i
  have hcompl : (L'.complement : Set M) = (range (L i))ᶜ := by
    ext x
    simp only [SetLike.mem_coe, L'.mem_complement, mem_compl_iff, mem_range, not_exists, hL']
    exact ⟨fun h t => h 0 t, fun h _ t => h t⟩
  have he' : e 0 ∉ T'.closedTube := fun hm => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 hm
    rw [hT' m] at hm
    exact he (mem_iUnion.2 ⟨i, hm⟩)
  have hc := isSmoothFormOn_coreIntegral h hfar
  obtain ⟨g, hge, hg, hgd⟩ := T'.exists_primitive_complement he'
    (ν := coreIntegral T i e S β - φ) (hcompl ▸ hc.sub hφ) (fun x hx => by
      rw [hcompl] at hx
      rw [hc.extDeriv_sub hφ hx, extDeriv_coreIntegral h hfar hx, hdφ x hx, sub_zero])
    fun m => by
      have hr : 0 < a / 2 := half_pos ha
      refine ⟨a / 2, hr, by linarith, ?_⟩
      rw [hT' m]
      set γ : ℝ → M := fun s => T i (0, ((a / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I))
      have hn : ∀ s : ℝ, ‖((a / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I)‖ = a / 2 := fun s => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hr.le]
      have hcurve : ∀ s, γ s ∈ (range (L i))ᶜ := fun s ⟨t, ht⟩ => by
        have h' := congrArg norm (T.disc_eq_of_apply_eq ((T.core i t).trans ht))
        rw [norm_zero, hn] at h'
        linarith
      have hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ :=
        (T.contMDiff_self i).comp (contDiff_const.prodMk (contDiff_const.mul
          (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))).contMDiff
      have hsum := loopIntegral_sub_sum hγ hcurve hc (fun _ : Unit => (1 : ℝ))
        (ψ := fun _ => φ) fun _ => hφ
      rw [Fintype.sum_unique, one_smul, Fintype.sum_unique, one_mul] at hsum
      refine hsum.trans (sub_eq_zero.2 ?_)
      refine (loopIntegral_meridian_coreIntegral h hfar hT hr (by linarith)).trans (Eq.symm ?_)
      refine (intervalIntegral.integral_congr (g := fun _ => 1 / (2 * Real.pi)) fun s _ => ?_).trans
        (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp)
      set c : ℝ → ℝ × ℂ := fun s => (0, ((a / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I))
      set z : ℂ := ((a / 2 : ℝ) : ℂ) * Complex.exp (s * Complex.I) with hz
      have hexp : HasDerivAt c ((0 : ℝ), z * Complex.I) s := by
        refine (hasDerivAt_const s (0 : ℝ)).prodMk ?_
        simpa [hz, mul_assoc] using
          (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp).const_mul
            ((a / 2 : ℝ) : ℂ)
      have hγd : mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ) =
          tubeDeriv (T i) (0, z) ((0 : ℝ), z * Complex.I) := by
        rw [show γ = T i ∘ c from rfl, mfderiv_comp s
          ((T.contMDiff_self i).mdifferentiableAt (by simp)) hexp.differentiableAt.mdifferentiableAt,
          mfderiv_eq_fderiv]
        refine congrArg (tubeDeriv (T i) (0, z)) ?_
        exact (congrArg (fun A : ℝ →L[ℝ] ℝ × ℂ => A 1) hexp.hasFDerivAt.fderiv).trans (by simp)
      show φ (γ s) ![mfderiv 𝓘(ℝ) (𝓡 3) γ s (1 : ℝ)] = _
      rw [hγd]
      refine (hφv 0 z (by rw [← norm_pos_iff, hz, hn]; exact hr) (by rw [hz, hn]; linarith)
        ((0 : ℝ), z * Complex.I)).trans ?_
      have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hz, hn]; exact hr
      show 1 / (2 * Real.pi) * (z * Complex.I / z).im + l / (2 * Real.pi) * (0 : ℝ) = _
      rw [mul_div_cancel_left₀ _ hz0]
      simp
  exact ⟨g, hge, fun y hy => hg y (hcompl ▸ hy), fun y hy => hgd y (hcompl ▸ hy)⟩

end Manifold.SplitPropagator

end
