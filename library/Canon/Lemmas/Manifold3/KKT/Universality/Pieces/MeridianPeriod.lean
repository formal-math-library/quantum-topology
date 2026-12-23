/-
The integral of a propagator along a curve has period one on the meridians of the curve.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.CoreForm
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.DiagonalLimit
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.GaussKernel
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePeriods

/-!
# The period on a meridian

For a propagator `η` and a positively oriented tube of a link the one-form obtained from `η` by
integration along a component has period one on the meridians of that component: as the meridian
shrinks, only the pairs near one point count, and there `η` tends to the linking integral of a
straight line and a circle around it.

## Main results

* `Manifold.IsPropagator.loopIntegral_meridian_coreForm`: the period.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- The integrand of the period on the meridian of radius `ρ` at `t = π` of the integral of a
two-form on pairs along the core. -/
def meridianIntegrand (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (K : ℝ × ℂ → M) (ρ θ s : ℝ) : ℝ :=
  η (K (θ, 0), K (Real.pi, ρ * Complex.exp (s * Complex.I)))
    ![(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) K (θ, 0) (1, 0), 0),
      (0, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) K (Real.pi, ρ * Complex.exp (s * Complex.I))
        (0, ρ * (Complex.I * Complex.exp (s * Complex.I))))]

/-- Coordinates of an orientation preserving map in a positive frame have positive determinant. -/
theorem det_columns_pos {o : Orientation (𝓡 3) M} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {K : ℝ × ℂ → M} {p : ℝ × ℂ}
    (hτ : _root_.Orientation.map (Fin (Module.finrank ℝ E₃)) (τ (K p))
      ((Orientation.euclidean 3).toFun 0) = o.toFun (K p))
    (hK : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o K p) :
    0 < (GaussKernel.columns ((frameCoordinates τ (K p)).comp
      (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) K p))).det := by
  obtain ⟨A, hA, hAo⟩ := hK
  set b := Manifold3.realComplexBasis with hb
  set c := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hc
  set T : E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) (K p) := τ (K p) with hT
  set e₁ : Fin 3 ≃ Fin (Module.finrank ℝ (ℝ × ℂ)) :=
    finCongr Manifold3.finrank_real_prod_complex.symm
  set e₂ : Fin 3 ≃ Fin (Module.finrank ℝ E₃) :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  let A' : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡 3) (K p) := A
  have hA' : ∀ v : ℝ × ℂ, A' v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) K p v := hA
  have h1 : (((b.reindex e₁).map A').reindex (finCongr A'.finrank_eq)).orientation =
      ((c.reindex e₂).map T).orientation := by
    rw [Module.Basis.orientation_reindex, Module.Basis.orientation_map, Module.Basis.orientation_map,
      hb, ← Manifold3.stdOrientationRealComplex_eq, Module.Basis.orientation_reindex]
    exact hAo.trans hτ.symm
  have h2 := (Module.Basis.orientation_eq_iff_det_pos _ _).1 h1.symm
  rw [Module.Basis.det_map, Module.Basis.det_reindex, Module.Basis.det_apply] at h2
  refine h2.trans_eq (congrArg Matrix.det ?_)
  ext i j
  rw [Module.Basis.toMatrix_apply]
  have hv : ((⇑T.symm ∘ ⇑(((b.reindex e₁).map A').reindex (finCongr A'.finrank_eq))) ∘ ⇑e₂) j =
      T.symm (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) K p (b j)) := by
    rw [← hA']
    show T.symm ((((b.reindex e₁).map A').reindex (finCongr A'.finrank_eq)) (e₂ j)) = _
    erw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    rfl
  refine (congrArg (fun x => c.repr x i) hv).trans ?_
  rw [hc, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  fin_cases j <;> fin_cases i <;>
    simp [GaussKernel.columns, hb, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two] <;> rfl

namespace IsPropagator

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

variable [T2Space M] (hη : IsPropagator o e r τ η) (T : Knot.Tube L) (i : Fin n)
  (he : ∀ t (w : ℂ), ‖w‖ < 1 → T i (t, w) ≠ e 0)

include hη he

/-- The integrand is continuous where the two points differ. -/
theorem continuousAt_meridianIntegrand {q : ℝ × ℝ × ℝ} (hρ : |q.1| < 1)
    (hne : T i (q.2.1, 0) ≠ T i (Real.pi, q.1 * Complex.exp (q.2.2 * Complex.I))) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => meridianIntegrand η (T i) q.1 q.2.1 q.2.2) q := by
  have hT := T.contMDiff_self i
  set c₁ : ℝ × ℝ × ℝ → ℝ × ℂ := fun q => (q.2.1, 0) with hc₁
  set c₂ : ℝ × ℝ × ℝ → ℝ × ℂ :=
    fun q => (Real.pi, q.1 * Complex.exp (q.2.2 * Complex.I)) with hc₂
  set Q : ℝ × ℝ × ℝ → M × M := fun q => (T i (c₁ q), T i (c₂ q)) with hQ
  have hC : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2.2 * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const))
  have hc₁s : ContDiff ℝ ∞ c₁ := (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have hc₂s : ContDiff ℝ ∞ c₂ := contDiff_const.prodMk hC
  have hQs : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) ∞ Q :=
    (hT.comp hc₁s.contMDiff).prodMk (hT.comp hc₂s.contMDiff)
  have hq : Q q ∈ {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} := by
    refine ⟨hne, he _ _ (by simp), he _ _ ?_⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hρ
  have h := ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ × ℝ) ℝ
    ![((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0, 0, 1)]).continuous.continuousAt).comp
      (hη.contDiffAt_comp_mfderiv hQs hq).continuousAt
  refine h.congr (Eventually.of_forall fun x => ?_)
  show η (Q x) (fun j => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) Q x
    ((![((0 : ℝ), (1 : ℝ), (0 : ℝ)), (0, 0, 1)] : Fin 2 → ℝ × ℝ × ℝ) j)) = _
  have hd₁ : HasFDerivAt c₁ (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0) x :=
    (HasFDerivAt.comp (g := Prod.fst) x hasFDerivAt_fst hasFDerivAt_snd).prodMk
      (hasFDerivAt_const _ _)
  have hd₂ : ∀ a : ℝ × ℝ × ℝ, fderiv ℝ c₂ x a = (0,
      (a.1 : ℂ) * Complex.exp (x.2.2 * Complex.I) +
        (x.1 : ℂ) * ((a.2.2 : ℂ) * (Complex.I * Complex.exp (x.2.2 * Complex.I)))) := by
    intro a
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) x :=
      HasFDerivAt.comp (g := Complex.ofRealCLM) x (ContinuousLinearMap.hasFDerivAt _) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) x :=
      HasFDerivAt.comp (g := Complex.ofRealCLM) x (ContinuousLinearMap.hasFDerivAt _)
        (HasFDerivAt.comp (g := Prod.snd) x hasFDerivAt_snd hasFDerivAt_snd)
    have h3 : HasFDerivAt c₂ _ x :=
      (hasFDerivAt_const Real.pi x).prodMk (h1.mul (h2.mul_const Complex.I).cexp)
    rw [h3.fderiv]
    simp
    ring
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) Q x _ :=
    (((hT (c₁ x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x hd₁.hasMFDerivAt).prodMk
      (((hT (c₂ x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        ((hc₂s.differentiable (by simp)) x).hasFDerivAt.hasMFDerivAt)
  rw [hd.mfderiv]
  show η (Q x) _ = η (Q x) _
  congr 1
  funext j
  fin_cases j
  · refine Prod.ext rfl ?_
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (c₂ x) (fderiv ℝ c₂ x (0, 1, 0)) = (0 : E₃)
    rw [hd₂]
    simp
    exact map_zero (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (c₂ x))
  · refine Prod.ext ?_ ?_
    · exact map_zero (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (c₁ x))
    · show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (c₂ x) (fderiv ℝ c₂ x (0, 0, 1)) = _
      rw [hd₂]
      simp
      rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] hη he in
/-- The integrand vanishes on the core. -/
theorem meridianIntegrand_zero (θ s : ℝ) : meridianIntegrand η (T i) 0 θ s = 0 := by
  refine (η _).toMultilinearMap.map_coord_zero (1 : Fin 2) (Prod.ext rfl ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) _ (0, ((0 : ℝ) : ℂ) * _) = (0 : E₃)
  simp only [Complex.ofReal_zero, zero_mul]
  exact map_zero (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) _)

/-- For a positive radius the integrand is continuous in both variables. -/
theorem continuous_meridianIntegrand {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Continuous fun q : ℝ × ℝ => meridianIntegrand η (T i) ρ q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q =>
    (ContinuousAt.comp (g := fun q : ℝ × ℝ × ℝ => meridianIntegrand η (T i) q.1 q.2.1 q.2.2)
      (f := fun q : ℝ × ℝ => (ρ, q.1, q.2)) (x := q) ?_
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousAt :)
  refine hη.continuousAt_meridianIntegrand T i he (by rwa [abs_of_pos h0]) fun h => ?_
  have := T.disc_eq_of_apply_eq h
  simp [h0.ne'] at this

/-- The period on a meridian at `t = π` is the double integral of the integrand. -/
theorem loopIntegral_meridian_eq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    loopIntegral (fun s : ℝ => T i (Real.pi, ρ * Complex.exp (s * Complex.I))) (coreForm η (L i)) =
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
        meridianIntegrand η (T i) ρ θ s := by
  have hT := T.contMDiff_self i
  have hL : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (L i) := L.contMDiff i
  rw [hη.loopIntegral_coreForm hL (L.periodic i) (fun θ => T.core i θ ▸ he θ 0 (by simp)) fun s => ?_]
  · refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun θ _ => ?_
    have hc₁ : HasDerivAt (fun θ : ℝ => ((θ, 0) : ℝ × ℂ)) (1, 0) θ :=
      (hasDerivAt_id θ).prodMk (hasDerivAt_const θ 0)
    have hc₂ : HasDerivAt
        (fun s : ℝ => ((Real.pi, ρ * Complex.exp (s * Complex.I)) : ℝ × ℂ))
        (0, ρ * (Complex.I * Complex.exp (s * Complex.I))) s := by
      refine (hasDerivAt_const s _).prodMk ?_
      have h := (((hasDerivAt_id s).ofReal_comp).mul_const Complex.I).cexp.const_mul (ρ : ℂ)
      refine h.congr_deriv ?_
      simp only [id, Complex.ofReal_one, one_mul]
      ring
    have hd : ∀ {c : ℝ → ℝ × ℂ} {c' : ℝ × ℂ} {t : ℝ}, HasDerivAt c c' t →
        mfderiv 𝓘(ℝ) (𝓡 3) (T i ∘ c) t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (c t) c' := by
      intro c c' t hc
      rw [mfderiv_comp t ((hT _).mdifferentiableAt (by simp))
        hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
      show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (c t) (fderiv ℝ c t 1) = _
      rw [fderiv_apply_one_eq_deriv, hc.deriv]
    have hcore : (L i : ℝ → M) = T i ∘ fun θ => ((θ, 0) : ℝ × ℂ) :=
      funext fun θ => (T.core i θ).symm
    unfold meridianIntegrand
    rw [← hd hc₁, ← hd hc₂, ← hcore, T.core]
    rfl
  · have hw : (ρ : ℂ) * Complex.exp (s * Complex.I) ≠ 0 := by simp [h0.ne']
    have hn : ‖(ρ : ℂ) * Complex.exp (s * Complex.I)‖ < 1 := by
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h0.le]
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
    exact ⟨fun ⟨θ, h⟩ => hw (T.disc_eq_of_apply_eq ((T.core i θ).trans h)).symm, he _ _ hn⟩

/-- Near the point where the meridian shrinks the inner integral is bounded and tends to the
linking integral of a line and a circle. -/
theorem exists_near_limit :
    ∃ δ C : ℝ, 0 < δ ∧ δ < Real.pi ∧ δ ≤ 1 ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ∀ s,
        |∫ θ in (Real.pi - δ)..(Real.pi + δ), meridianIntegrand η (T i) ρ θ s| ≤ C) ∧
      ∀ s : ℝ, Tendsto
        (fun ρ => ∫ θ in (Real.pi - δ)..(Real.pi + δ), meridianIntegrand η (T i) ρ θ s) (𝓝[>] 0)
        (𝓝 (∫ u : ℝ,
          solidAngleForm (frameCoordinates τ (T i (Real.pi, 0))
              (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Real.pi, 0) (-u, Complex.exp (s * Complex.I))))
            ![frameCoordinates τ (T i (Real.pi, 0))
                (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Real.pi, 0) (-1, 0)),
              frameCoordinates τ (T i (Real.pi, 0))
                (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Real.pi, 0)
                  (0, Complex.I * Complex.exp (s * Complex.I)))])) := by
  have hT := T.contMDiff_self i
  set p₀ : ℝ × ℂ := (Real.pi, 0) with hp₀
  set x₀ : M := T i p₀ with hx₀
  have hx₀e : x₀ ≠ e 0 := he _ _ (by simp)
  set φ := extChartAt (𝓡 3) x₀ with hφ
  set Φ : ℝ × ℂ → E₃ := fun p => φ (T i p) with hΦ
  set W : Set (ℝ × ℂ) := T i ⁻¹' φ.source with hW
  have hWo : IsOpen W := (isOpen_extChartAt_source x₀).preimage hT.continuous
  have hp₀W : p₀ ∈ W := mem_extChartAt_source x₀
  have hΦs : ContDiffOn ℝ ∞ Φ W := fun p hp => by
    have h : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ φ (T i p) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡 3)]; exact hp)
    exact (contMDiffAt_iff_contDiffAt.1 (h.comp p (hT p))).contDiffWithinAt
  set A : ℝ × ℂ →L[ℝ] E₃ := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p₀ with hA
  have hΦ0 : HasFDerivAt Φ A p₀ := by
    have h := ((hT p₀).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have hAinj : Injective A := by
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p₀)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T.mfderiv_injective i p₀
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ≤ ‖A v‖ := by
    obtain ⟨K, hK0, hK⟩ :=
      A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hAinj)
    refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    simpa using hK.le_mul_dist v 0
  have hstrict : HasStrictFDerivAt Φ A p₀ :=
    (hΦs.contDiffAt (hWo.mem_nhds hp₀W)).hasStrictFDerivAt' hΦ0 (by simp)
  obtain ⟨ρ₀, C, hρ₀, hC⟩ := hη.exists_pairValue_le hx₀e
  have hev : ∀ᶠ q : (ℝ × ℂ) × (ℝ × ℂ) in 𝓝 (p₀, p₀), q.1 ∈ W ∧
      Φ q.1 ∈ closedBall (φ x₀) ρ₀ ∧ ‖fderiv ℝ Φ q.1‖ ≤ ‖A‖ + 1 ∧
      c / 2 * ‖q.1 - q.2‖ ≤ ‖Φ q.1 - Φ q.2‖ := by
    have hfst : Tendsto Prod.fst (𝓝 (p₀, p₀)) (𝓝 p₀) := continuous_fst.tendsto _
    have hcd : ContinuousAt (fun p => ‖fderiv ℝ Φ p‖) p₀ :=
      (((hΦs.continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds hp₀W))).norm
    refine (hfst.eventually (hWo.eventually_mem hp₀W)).and ((hfst.eventually
      (hΦ0.continuousAt.eventually_mem (closedBall_mem_nhds _ hρ₀))).and ((hfst.eventually
      ((hcd.eventually_lt (g := fun _ => ‖A‖ + 1) continuousAt_const
        (by show ‖fderiv ℝ Φ p₀‖ < ‖A‖ + 1; rw [hΦ0.fderiv]; linarith)).mono fun _ h => h.le)).and ?_))
    filter_upwards [hstrict.isLittleO.def (show 0 < c / 2 by positivity)] with q hq
    have h1 := hc (q.1 - q.2)
    have h2 := norm_le_insert (Φ q.1 - Φ q.2) (A (q.1 - q.2))
    linarith
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.mem_nhds_iff.1 hev
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ0 : 0 < δ := lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδp : δ < Real.pi := hδ1.trans_lt (by linarith [Real.two_le_pi])
  have hin : ∀ p q : ℝ × ℂ, p ∈ closedBall p₀ δ → q ∈ closedBall p₀ δ → p ∈ W ∧
      Φ p ∈ closedBall (φ x₀) ρ₀ ∧ ‖fderiv ℝ Φ p‖ ≤ ‖A‖ + 1 ∧
      c / 2 * ‖p - q‖ ≤ ‖Φ p - Φ q‖ := fun p q hp hq => hδ (show (p, q) ∈ ball (p₀, p₀) δ₀ by
    have h : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith)
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt (mem_closedBall.1 hp) h) (lt_of_le_of_lt (mem_closedBall.1 hq) h))
  have hd : ∀ p ∈ W, ∀ v : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v =
      mfderiv (𝓡 3) (𝓡 3) φ.symm (Φ p) (fderiv ℝ Φ p v) := by
    intro p hp v
    have hev' : T i =ᶠ[𝓝 p] φ.symm ∘ Φ := by
      filter_upwards [hWo.mem_nhds hp] with x hx using (φ.left_inv hx).symm
    have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm (Φ p) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (φ.map_source hp))).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p :=
      (contMDiffAt_iff_contDiffAt.2 (hΦs.contDiffAt (hWo.mem_nhds hp))).mdifferentiableAt (by simp)
    rw [hev'.mfderiv_eq, mfderiv_comp p h1 h2, mfderiv_eq_fderiv]
    rfl
  have hmem₁ : ∀ u : ℝ, |u| ≤ δ → ((Real.pi + u, 0) : ℝ × ℂ) ∈ closedBall p₀ δ := fun u hu => by
    simp [mem_closedBall, Prod.dist_eq, p₀, hu]
  have hmem₂ : ∀ {ρ : ℝ} (s : ℝ), 0 < ρ → ρ ≤ δ →
      ((Real.pi, ρ * Complex.exp (s * Complex.I)) : ℝ × ℂ) ∈ closedBall p₀ δ := fun {ρ} s h0 h => by
    simp [mem_closedBall, Prod.dist_eq, p₀, h0.le, h, Complex.norm_exp_ofReal_mul_I,
      abs_of_pos h0]
  have hval : ∀ {ρ : ℝ} (s u : ℝ), 0 < ρ → ρ ≤ δ → |u| ≤ δ →
      meridianIntegrand η (T i) ρ (Real.pi + u) s = pairValue η x₀ (Φ (Real.pi + u, 0))
        (Φ (Real.pi, ρ * Complex.exp (s * Complex.I))) (fderiv ℝ Φ (Real.pi + u, 0) (1, 0))
        (fderiv ℝ Φ (Real.pi, ρ * Complex.exp (s * Complex.I))
          (0, ρ * (Complex.I * Complex.exp (s * Complex.I)))) := by
    intro ρ s u h0 h hu
    have hpW := (hin _ _ (hmem₁ u hu) (hmem₁ u hu)).1
    have hqW := (hin _ _ (hmem₂ s h0 h) (hmem₂ s h0 h)).1
    unfold meridianIntegrand pairValue
    rw [hd _ hpW, hd _ hqW, ← hφ, φ.left_inv hpW, φ.left_inv hqW]
  have hsmul : ∀ (ρ : ℝ) (z : ℂ), ((0, (ρ : ℂ) * z) : ℝ × ℂ) = ρ • ((0, z) : ℝ × ℂ) := fun ρ z => by
    simp [Prod.smul_def, Complex.real_smul]
  set C₁ : ℝ := max C 0 * (‖A‖ + 1) ^ 2 / (c / 2) ^ 2 * 2 with hC₁
  have hbound : ∀ {ρ : ℝ} (s u : ℝ), 0 < ρ → ρ ≤ δ → |ρ * u| ≤ δ →
      |ρ * meridianIntegrand η (T i) ρ (Real.pi + ρ * u) s| ≤ C₁ * (1 + u ^ 2)⁻¹ := by
    intro ρ s u h0 h hu
    set p : ℝ × ℂ := (Real.pi + ρ * u, 0) with hp
    set q : ℝ × ℂ := (Real.pi, ρ * Complex.exp (s * Complex.I)) with hq
    obtain ⟨-, hp2, hp3, -⟩ := hin p p (hmem₁ _ hu) (hmem₁ _ hu)
    obtain ⟨-, hq2, hq3, hqp⟩ := hin q p (hmem₂ s h0 h) (hmem₁ _ hu)
    set m : ℝ := max |u| 1 with hm
    have hm0 : 0 < m := lt_max_of_lt_right one_pos
    have hnorm : ‖q - p‖ = ρ * m := by
      simp [p, q, m, Prod.norm_def, Complex.norm_exp_ofReal_mul_I, abs_of_pos h0,
        mul_max_of_nonneg _ _ h0.le]
    rw [hnorm] at hqp
    have hne : Φ p ≠ Φ q := fun he' => by
      rw [← he', sub_self, norm_zero] at hqp
      exact absurd hqp (not_le.2 (by positivity))
    have ha : ‖fderiv ℝ Φ p (1, 0)‖ ≤ ‖A‖ + 1 := by
      refine ((fderiv ℝ Φ p).le_opNorm _).trans ?_
      simpa [Prod.norm_def] using hp3
    have hb : ‖fderiv ℝ Φ q (0, ρ * (Complex.I * Complex.exp (s * Complex.I)))‖ ≤
        ρ * (‖A‖ + 1) := by
      rw [hsmul, map_smul, norm_smul, Real.norm_of_nonneg h0.le]
      refine mul_le_mul_of_nonneg_left (((fderiv ℝ Φ q).le_opNorm _).trans ?_) h0.le
      simpa [Prod.norm_def, Complex.norm_exp_ofReal_mul_I] using hq3
    have hpv := hC _ hp2 _ hq2 hne (fderiv ℝ Φ p (1, 0))
      (fderiv ℝ Φ q (0, ρ * (Complex.I * Complex.exp (s * Complex.I))))
    rw [hval s _ h0 h hu, abs_mul, abs_of_pos h0]
    refine (mul_le_mul_of_nonneg_left hpv h0.le).trans ?_
    have h3 : (m ^ 2)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
        one_le_div (by positivity)]
      nlinarith [sq_abs u, pow_le_pow_left₀ (abs_nonneg u) (le_max_left |u| 1) 2,
        pow_le_pow_left₀ zero_le_one (le_max_right |u| 1) 2]
    calc ρ * (C * (‖fderiv ℝ Φ p (1, 0)‖ *
          ‖fderiv ℝ Φ q (0, ρ * (Complex.I * Complex.exp (s * Complex.I)))‖) / ‖Φ q - Φ p‖ ^ 2)
        ≤ ρ * (max C 0 * ((‖A‖ + 1) * (ρ * (‖A‖ + 1))) / (c / 2 * (ρ * m)) ^ 2) := by
          gcongr
          · exact le_max_left _ _
      _ = max C 0 * (‖A‖ + 1) ^ 2 / (c / 2) ^ 2 * (m ^ 2)⁻¹ := by
          field_simp
      _ ≤ max C 0 * (‖A‖ + 1) ^ 2 / (c / 2) ^ 2 * (2 * (1 + u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C₁ * (1 + u ^ 2)⁻¹ := by rw [hC₁]; ring
  -- the rescaled integrand on the whole line
  set g : ℝ → ℝ → ℝ → ℝ := fun ρ s => (Ioc (-(δ / ρ)) (δ / ρ)).indicator
    fun u => ρ * meridianIntegrand η (T i) ρ (Real.pi + ρ * u) s with hg
  have habs : ∀ {ρ u : ℝ}, 0 < ρ → u ∈ Ioc (-(δ / ρ)) (δ / ρ) → |ρ * u| ≤ δ := by
    intro ρ u h0 hu
    rw [abs_mul, abs_of_pos h0, ← le_div_iff₀' h0, abs_le]
    exact ⟨hu.1.le, hu.2⟩
  have hgb : ∀ {ρ : ℝ} (s u : ℝ), 0 < ρ → ρ ≤ δ → ‖g ρ s u‖ ≤ C₁ * (1 + u ^ 2)⁻¹ := by
    intro ρ s u h0 h
    simp only [hg, indicator]
    split_ifs with hu
    · exact hbound s u h0 h (habs h0 hu)
    · rw [norm_zero]; positivity
  have hgm : ∀ {ρ : ℝ} (s : ℝ), 0 < ρ → ρ < 1 → AEStronglyMeasurable (g ρ s) := by
    intro ρ s h0 h
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    exact (continuous_const.mul ((hη.continuous_meridianIntegrand T i he h0 h).comp
      ((continuous_const.add (continuous_const.mul continuous_id')).prodMk
        continuous_const))).aestronglyMeasurable
  have hint : ∀ {ρ : ℝ} (s : ℝ), 0 < ρ →
      ∫ θ in (Real.pi - δ)..(Real.pi + δ), meridianIntegrand η (T i) ρ θ s = ∫ u, g ρ s u := by
    intro ρ s h0
    have h := intervalIntegral.smul_integral_comp_add_mul
      (f := fun θ => meridianIntegrand η (T i) ρ θ s) (a := -(δ / ρ)) (b := δ / ρ) ρ Real.pi
    rw [mul_neg, mul_div_cancel₀ _ h0.ne', ← sub_eq_add_neg] at h
    rw [← h, smul_eq_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [div_pos hδ0 h0]),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine ⟨δ, C₁ * Real.pi, hδ0, hδp, hδ1, fun ρ h0 h s => ?_, fun s => ?_⟩
  · rw [hint s h0, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C₁)
      (Eventually.of_forall fun u => hgb s u h0 h)).trans_eq ?_
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
  · have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ ≤ δ ∧ ρ < 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ0),
        nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ρ h1 h2 h3
      exact ⟨h1, le_of_lt h2, h3⟩
    refine Tendsto.congr' (hsmall.mono fun ρ h => (hint s h.1).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun u => C₁ * (1 + u ^ 2)⁻¹)
      (hsmall.mono fun ρ h => hgm s h.1 h.2.2)
      (hsmall.mono fun ρ h => Eventually.of_forall fun u => hgb s u h.1 h.2.1)
      (integrable_inv_one_add_sq.const_mul C₁) (Eventually.of_forall fun u => ?_)
    set v : ℝ × ℂ := (-u, Complex.exp (s * Complex.I)) with hv
    have hv0 : A v ≠ 0 := fun h => by
      have := congrArg Prod.snd (hAinj (h.trans (map_zero A).symm))
      simp [v] at this
    have hρ : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hpl : Tendsto (fun ρ : ℝ => ((Real.pi + ρ * u, 0) : ℝ × ℂ)) (𝓝[>] 0) (𝓝 p₀) := by
      have h : Continuous fun ρ : ℝ => ((Real.pi + ρ * u, 0) : ℝ × ℂ) := by fun_prop
      simpa [p₀] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hql : Tendsto (fun ρ : ℝ => ((Real.pi, ρ * Complex.exp (s * Complex.I)) : ℝ × ℂ))
        (𝓝[>] 0) (𝓝 p₀) := by
      have h : Continuous fun ρ : ℝ => ((Real.pi, ρ * Complex.exp (s * Complex.I)) : ℝ × ℂ) := by
        fun_prop
      simpa [p₀] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    have hslope : Tendsto (fun ρ : ℝ => ρ⁻¹ • (Φ (Real.pi, ρ * Complex.exp (s * Complex.I)) -
        Φ (Real.pi + ρ * u, 0))) (𝓝[>] 0) (𝓝 (A v)) := by
      have h1 : HasDerivAt (fun ρ : ℝ => ((Real.pi, ρ * Complex.exp (s * Complex.I)) : ℝ × ℂ))
          (0, Complex.exp (s * Complex.I)) 0 :=
        (hasDerivAt_const _ _).prodMk (by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
            (Complex.exp (s * Complex.I)))
      have h2 : HasDerivAt (fun ρ : ℝ => ((Real.pi + ρ * u, 0) : ℝ × ℂ)) (u, 0) 0 :=
        HasDerivAt.prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add Real.pi)
          (hasDerivAt_const _ _)
      have h3 := (hΦ0.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp [p₀])).sub
        (hΦ0.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp [p₀]))
      have h4 := h3.tendsto_slope_zero_right
      simp only [zero_add, comp_apply, Pi.sub_apply, Complex.ofReal_zero, zero_mul, add_zero,
        sub_self, sub_zero] at h4
      rwa [← map_sub, show ((0, Complex.exp (s * Complex.I)) : ℝ × ℂ) - (u, 0) = v by
        simp [v]] at h4
    have hcd : ContinuousAt (fderiv ℝ Φ) p₀ :=
      (hΦs.continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds hp₀W)
    have ha := ((ContinuousLinearMap.apply ℝ E₃ ((1, 0) : ℝ × ℂ)).continuous.tendsto _).comp
      (hcd.tendsto.comp hpl)
    have hb := ((ContinuousLinearMap.apply ℝ E₃
      ((0, Complex.I * Complex.exp (s * Complex.I)) : ℝ × ℂ)).continuous.tendsto _).comp
      (hcd.tendsto.comp hql)
    rw [hΦ0.fderiv] at ha hb
    have hlim := hη.tendsto_pairValue (x₀ := x₀) hx₀e (l := 𝓝[>] (0 : ℝ)) (t := fun ρ => ρ)
      (z := fun ρ => Φ (Real.pi + ρ * u, 0))
      (z' := fun ρ => Φ (Real.pi, ρ * Complex.exp (s * Complex.I)))
      (a := fun ρ => fderiv ℝ Φ (Real.pi + ρ * u, 0) (1, 0))
      (b := fun ρ => fderiv ℝ Φ (Real.pi, ρ * Complex.exp (s * Complex.I))
        (0, ρ * (Complex.I * Complex.exp (s * Complex.I)))) tendsto_id
      (hΦ0.continuousAt.tendsto.comp hpl) hslope hv0 ha (hb.congr' ?_)
    · simp only [ContinuousLinearMap.apply_apply] at hlim
      rw [show -A ((1 : ℝ), (0 : ℂ)) = A (-1, 0) by rw [← map_neg]; simp] at hlim
      refine hlim.congr' ?_
      have hsm : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * |u| < δ := by
        have h : Tendsto (fun ρ : ℝ => ρ * |u|) (𝓝[>] 0) (𝓝 0) := by
          simpa using hρ.mul_const |u|
        exact h.eventually (Iio_mem_nhds hδ0)
      filter_upwards [hsmall, hsm] with ρ h hu
      have hu' : |ρ * u| ≤ δ := by rw [abs_mul, abs_of_pos h.1]; exact hu.le
      have hmem : u ∈ Ioc (-(δ / ρ)) (δ / ρ) := by
        have h' : |u| < δ / ρ := by rw [lt_div_iff₀' h.1]; exact hu
        exact ⟨(abs_lt.1 h').1, (abs_lt.1 h').2.le⟩
      show _ = (Ioc (-(δ / ρ)) (δ / ρ)).indicator _ u
      rw [indicator_of_mem hmem, hval s _ h.1 h.2.1 hu']
    · filter_upwards [self_mem_nhdsWithin] with ρ (h : 0 < ρ)
      simp only [comp_apply, ContinuousLinearMap.apply_apply]
      rw [hsmul, map_smul, smul_smul, inv_mul_cancel₀ h.ne', one_smul]

/-- **The period on a meridian is one.** -/
theorem loopIntegral_meridian_coreForm
    (hT : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt o (T i)
      (Real.pi, 0))
    {t ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    loopIntegral (fun s : ℝ => T i (t, ρ * Complex.exp (s * Complex.I))) (coreForm η (L i)) = 1 := by
  have hTs := T.contMDiff_self i
  have hL : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (L i) := L.contMDiff i
  have hLe : ∀ θ, L i θ ≠ e 0 := fun θ => T.core i θ ▸ he θ 0 (by simp)
  -- all meridians have the same period
  have hconst : ∀ ρ' ∈ Ioo (0 : ℝ) 1,
      loopIntegral (fun s : ℝ => T i (Real.pi, ρ' * Complex.exp (s * Complex.I))) (coreForm η (L i)) =
        loopIntegral (fun s : ℝ => T i (t, ρ * Complex.exp (s * Complex.I))) (coreForm η (L i)) := by
    intro ρ' hρ'
    refine T.loopIntegral_meridian_congr (hη.isSmoothFormOn_coreForm hL (L.periodic i) hLe)
      (fun x hx => extDeriv_coreForm hL (L.periodic i) hη hLe hx) i (fun t w hw hw1 => ?_)
      hρ'.1 hρ'.2 h0 h1
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
    exact ⟨fun ⟨θ, h⟩ => hw (T.disc_eq_of_apply_eq ((T.core i θ).trans h)).symm, he _ _ hw1⟩
  obtain ⟨δ, C, hδ0, hδp, hδ1, hC, hlim⟩ := hη.exists_near_limit T i he
  -- the part away from the point
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 (δ / 2) ×ˢ
    (Icc 0 (Real.pi - δ) ∪ Icc (Real.pi + δ) (2 * Real.pi)) ×ˢ Icc 0 (2 * Real.pi) with hK
  have hKne : ∀ q ∈ K, |q.1| < 1 ∧
      T i (q.2.1, 0) ≠ T i (Real.pi, q.1 * Complex.exp (q.2.2 * Complex.I)) := by
    rintro ⟨a, θ, s⟩ ⟨ha, hθ, -⟩
    refine ⟨by rw [abs_of_nonneg ha.1]; linarith [ha.2], fun h => ?_⟩
    obtain ⟨k, hk⟩ := (T.injective h).2.2
    have h2 : |(k : ℝ)| < 1 := by
      by_contra hle
      have h3 : |θ - Real.pi| ≤ Real.pi := by
        rw [abs_le]
        rcases hθ with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h3
      nlinarith [Real.pi_pos, not_lt.1 hle]
    have hk0 : k = 0 := by rw [← Int.abs_lt_one_iff]; exact_mod_cast h2
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    rcases hθ with h' | h' <;> linarith [h'.1, h'.2]
  have hKc : IsCompact K := isCompact_Icc.prod ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc)
  have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => meridianIntegrand η (T i) q.1 q.2.1 q.2.2) K :=
    fun q hq => (hη.continuousAt_meridianIntegrand T i he (hKne q hq).1
      (hKne q hq).2).continuousWithinAt
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hcont
  have hsmall : ∀ᶠ ρ' in 𝓝[>] (0 : ℝ), 0 < ρ' ∧ ρ' ≤ δ / 2 ∧ ρ' < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hδ0)),
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ρ' h1 h2 h3
    exact ⟨h1, le_of_lt h2, h3⟩
  have hfar : ∀ a b : ℝ, uIcc a b ⊆ Icc 0 (Real.pi - δ) ∪ Icc (Real.pi + δ) (2 * Real.pi) →
      ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), Tendsto
        (fun ρ' => ∫ θ in a..b, meridianIntegrand η (T i) ρ' θ s) (𝓝[>] 0) (𝓝 0) := by
    intro a b hab s hs
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (l := 𝓝[>] (0 : ℝ)) (F := fun ρ' θ => meridianIntegrand η (T i) ρ' θ s) (f := fun _ => 0)
      (a := a) (b := b) (fun _ => B)
      (hsmall.mono fun ρ' h => ((hη.continuous_meridianIntegrand T i he h.1 h.2.2).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (hsmall.mono fun ρ' h => Eventually.of_forall fun θ hθ =>
        hB (ρ', θ, s) ⟨⟨h.1.le, h.2.1⟩, hab (uIoc_subset_uIcc hθ), hs⟩)
      intervalIntegrable_const (Eventually.of_forall fun θ hθ => ?_)
    · simpa using h
    · have hmem : ((0, θ, s) : ℝ × ℝ × ℝ) ∈ K :=
        ⟨⟨le_rfl, (half_pos hδ0).le⟩, hab (uIoc_subset_uIcc hθ), hs⟩
      have hc : ContinuousAt (fun ρ' => meridianIntegrand η (T i) ρ' θ s) 0 :=
        ContinuousAt.comp (f := fun ρ' : ℝ => ((ρ', θ, s) : ℝ × ℝ × ℝ))
          (g := fun q : ℝ × ℝ × ℝ => meridianIntegrand η (T i) q.1 q.2.1 q.2.2)
          (hη.continuousAt_meridianIntegrand T i he (hKne _ hmem).1 (hKne _ hmem).2) (by fun_prop)
      simpa [meridianIntegrand_zero T i] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsplit : ∀ {ρ' : ℝ} (s : ℝ), 0 < ρ' → ρ' < 1 →
      ∫ θ in (0 : ℝ)..2 * Real.pi, meridianIntegrand η (T i) ρ' θ s =
        (∫ θ in (0 : ℝ)..(Real.pi - δ), meridianIntegrand η (T i) ρ' θ s) +
        (∫ θ in (Real.pi - δ)..(Real.pi + δ), meridianIntegrand η (T i) ρ' θ s) +
        ∫ θ in (Real.pi + δ)..2 * Real.pi, meridianIntegrand η (T i) ρ' θ s := by
    intro ρ' s h h'
    have hi : ∀ a b, IntervalIntegrable (fun θ => meridianIntegrand η (T i) ρ' θ s) volume a b :=
      fun a b => ((hη.continuous_meridianIntegrand T i he h h').comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable a b
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hsub₁ : uIcc (0 : ℝ) (Real.pi - δ) ⊆
      Icc 0 (Real.pi - δ) ∪ Icc (Real.pi + δ) (2 * Real.pi) := by
    rw [uIcc_of_le (by linarith)]; exact subset_union_left
  have hsub₂ : uIcc (Real.pi + δ) (2 * Real.pi) ⊆
      Icc 0 (Real.pi - δ) ∪ Icc (Real.pi + δ) (2 * Real.pi) := by
    rw [uIcc_of_le (by linarith)]; exact subset_union_right
  set J : ℝ → ℝ := fun s => ∫ u : ℝ,
    solidAngleForm (((frameCoordinates τ (T i (Real.pi, 0))).comp
        (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Real.pi, 0)))
          (-u, Complex.exp (s * Complex.I)))
      ![((frameCoordinates τ (T i (Real.pi, 0))).comp
          (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Real.pi, 0))) (-1, 0),
        ((frameCoordinates τ (T i (Real.pi, 0))).comp
          (show ℝ × ℂ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (Real.pi, 0)))
            (0, Complex.I * Complex.exp (s * Complex.I))]
  have hmain : Tendsto (fun ρ' => ∫ s in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
      meridianIntegrand η (T i) ρ' θ s) (𝓝[>] 0) (𝓝 1) := by
    have hJ : ∫ s in (0 : ℝ)..2 * Real.pi, J s = 1 :=
      GaussKernel.integral_eq_one (det_columns_pos (hη.1.2.2.2.2.1 _ (he _ _ (by simp))) hT)
    rw [← hJ]
    have hB0 : ∀ {ρ' : ℝ}, 0 < ρ' → ρ' ≤ δ / 2 → ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∀ a b : ℝ, uIcc a b ⊆ Icc 0 (Real.pi - δ) ∪ Icc (Real.pi + δ) (2 * Real.pi) →
          |∫ θ in a..b, meridianIntegrand η (T i) ρ' θ s| ≤ B * |b - a| :=
      fun {ρ'} h h' s hs a b hab => by
        rw [← Real.norm_eq_abs]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ =>
          hB (ρ', θ, s) ⟨⟨h.le, h'⟩, hab (uIoc_subset_uIcc hθ), hs⟩
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => B * |Real.pi - δ - 0| + C + B * |2 * Real.pi - (Real.pi + δ)|)
      (hsmall.mono fun ρ' h => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun s θ => meridianIntegrand η (T i) ρ' θ s)
        ((hη.continuous_meridianIntegrand T i he h.1 h.2.2).comp continuous_swap)
        0 (2 * Real.pi)).aestronglyMeasurable)
      (hsmall.mono fun ρ' h => Eventually.of_forall fun s hs => ?_)
      intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
    · have hs' : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le Real.two_pi_pos.le] at hs; exact ⟨hs.1.le, hs.2⟩
      rw [hsplit s h.1 h.2.2, Real.norm_eq_abs]
      exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (hB0 h.1 h.2.1 s hs' _ _ hsub₁)
        (hC ρ' h.1 (by linarith [h.2.1]) s)) (hB0 h.1 h.2.1 s hs' _ _ hsub₂))
    · have hs' : s ∈ Icc (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le Real.two_pi_pos.le] at hs; exact ⟨hs.1.le, hs.2⟩
      have h := ((hfar _ _ hsub₁ s hs').add (hlim s)).add (hfar _ _ hsub₂ s hs')
      rw [zero_add, add_zero] at h
      exact h.congr' (hsmall.mono fun ρ' h' => (hsplit s h'.1 h'.2.2).symm)
  refine tendsto_nhds_unique ?_ hmain
  refine tendsto_const_nhds.congr' (hsmall.mono fun ρ' h => ?_)
  rw [← hconst ρ' ⟨h.1, h.2.2⟩, hη.loopIntegral_meridian_eq T i he h.1 h.2.2]

end IsPropagator

end Manifold

end
