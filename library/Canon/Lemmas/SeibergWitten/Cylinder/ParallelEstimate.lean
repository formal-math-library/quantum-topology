/-
The linearised monopole operator at a constant spinor over a region of parallel direction is
bounded below.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ParallelSymbol
import Canon.Lemmas.SeibergWitten.Cylinder.EndOperator
import Canon.Lemmas.SeibergWitten.Cylinder.SupportedJets

/-!
# The estimate over a region of parallel direction

Over an open set on which the direction `n` is parallel the flux of the pointwise estimate of the
neck is a vector field covariant in `n`, so its divergence integrates to zero on triples with
compact support there: `|s| ‖h‖ ≤ 2 ‖T h‖` in `L²` for the operator `T` at the constant spinor
`s`, with no constant of the region.  The coefficients of `T` are bounded by the structure
functions there.

## Main definitions

* `SeibergWitten.Cylinder.IsParallelRegion`: a region of parallel direction.
* `SeibergWitten.Cylinder.parallelFluxCLM`: the flux as a trilinear map.

## Main results

* `SeibergWitten.Cylinder.abs_mul_norm_tripleIncl_le_of_parallel`: the bound from below.
* `SeibergWitten.Cylinder.norm_linearizationField_le_of_parallel`: the coefficients, by a bound
  `parallelBound` which is the same for all manifolds.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter Matrix

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

/-- An open set on which the direction of `u` and the constant spinor are parallel. -/
structure IsParallelRegion (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (U : Set M) : Prop where
  isOpen : IsOpen U
  contMDiffOn_direction : ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) U
  isParallelAt : ∀ x ∈ U, IsParallelAt he u x

/-- The divergence of the frame from the connection vectors. -/
theorem frameDivergence_eq_spinVector (he : IsLocalFrameOn I E ∞ e univ) (l : Fin 3) (x : M) :
    frameDivergence he l x =
      spinVector he (l + 1) x (l + 2) - spinVector he (l + 2) x (l + 1) := by
  have hc : ∀ i j k, structureFunction he i j k x = -structureFunction he j i k x :=
    fun i j k => by unfold structureFunction; rw [VectorField.mlieBracket_swap_apply, map_neg]
  have h0 : ∀ i k, structureFunction he i i k x = 0 := fun i k => by linarith [hc i i k]
  simp only [frameDivergence, spinVector, frameLeviCivitaCoeff, Fin.sum_univ_three]
  fin_cases l <;> simp [h0, hc 1 0, hc 2 0, hc 2 1] <;> ring

/-- The flux is linear in the direction. -/
theorem parallelFlux_eq_sum (n : Fin 3 → ℝ) (h k : V₈) (l : Fin 3) :
    parallelFlux n h k l = ∑ j, n j * parallelFlux (Pi.single j 1) h k l := by
  fin_cases l <;>
    simp [parallelFlux, cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail] <;> ring

/-- The flux of one coordinate direction as a bilinear map. -/
private def coordFlux (n : Fin 3 → ℝ) (l : Fin 3) : V₈ →L[ℝ] V₈ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.toContinuousLinearMap : (V₈ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun h k => parallelFlux n h k l)
        (fun h h' k => by
          fin_cases l <;> simp [parallelFlux, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
        (fun c h k => by
          fin_cases l <;> simp [parallelFlux, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
        (fun h k k' => by
          fin_cases l <;>
            simp [parallelFlux, cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail] <;>
            ring)
        (fun c h k => by
          fin_cases l <;>
            simp [parallelFlux, cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail] <;>
            ring)

set_option maxSynthPendingDepth 3 in
/-- The flux as a trilinear map. -/
def parallelFluxCLM (l : Fin 3) : (Fin 3 → ℝ) →L[ℝ] V₈ →L[ℝ] V₈ →L[ℝ] ℝ :=
  ∑ j, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight (coordFlux (Pi.single j 1) l)

set_option maxSynthPendingDepth 3 in
/-- Its value. -/
theorem parallelFluxCLM_apply (l : Fin 3) (n : Fin 3 → ℝ) (h k : V₈) :
    parallelFluxCLM l n h k = parallelFlux n h k l := by
  rw [parallelFlux_eq_sum n h k l]
  simp [parallelFluxCLM, coordFlux]

/-- The divergence of the flux is the flux of the covariant derivatives. -/
private theorem sum_parallelFlux_covariant (n : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ)
    (J : V₈ × (Fin 3 → V₈)) :
    ∑ l, (parallelFlux (n ⨯₃ W l) J.1 J.1 l + parallelFlux n (J.2 l) J.1 l +
        parallelFlux n J.1 (J.2 l) l +
        (W (l + 1) (l + 2) - W (l + 2) (l + 1)) * parallelFlux n J.1 J.1 l) =
      ∑ l, (parallelFlux n ((covariantTriple W J).2 l) J.1 l +
        parallelFlux n J.1 ((covariantTriple W J).2 l) l) := by
  have q₀ : ∀ v, (imQ v).re = 0 := fun _ => rfl
  have q₁ : ∀ v, (imQ v).imI = v 0 := fun _ => rfl
  have q₂ : ∀ v, (imQ v).imJ = v 1 := fun _ => rfl
  have q₃ : ∀ v, (imQ v).imK = v 2 := fun _ => rfl
  simp only [parallelFlux, covariantTriple, Fin.sum_univ_three]
  simp [cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail, q₀, q₁, q₂, q₃]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The coefficients at a constant spinor where the direction is parallel. -/
theorem linearizationField_parallel {x : M} (h : IsParallelAt he u x) (s : ℝ) (v : V₈) :
    linearizationField he u (fun _ => ((s : ℍ[ℝ]), 0)) x v = tripleEquiv
      (parallelSymbol (direction he u x) s (covariantTriple (fun i => spinVector he i x) (v, 0))) := by
  rw [← linearizationSymbol_parallel he h s (v, 0),
    linearizationSymbol_eq_add he u x ((s : ℍ[ℝ]), (0 : Fin 3 → ℝ)) (v, 0)]
  simp [linearizationField, baseAt_apply]

/-- The symbol at a constant spinor on values is continuous in the direction, the connection
vectors and the value. -/
theorem continuous_parallelSymbol (s : ℝ) :
    Continuous fun q : ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) × V₈ =>
      tripleEquiv (parallelSymbol q.1.1 s (covariantTriple q.1.2 (q.2, 0))) := by
  have hq : Continuous imQ := imQCLM.continuous
  have hre : Continuous fun q : ℍ[ℝ] => q.re := Quaternion.continuous_re
  refine tripleEquiv.continuous.comp ?_
  simp only [parallelSymbol, covariantTriple, clifford, quadraticPolar, quadratic, spinorInner,
    spinorSMul, cross_apply, Fin.sum_univ_three, Complex.mk_eq_add_mul_I, Pi.zero_apply,
    Pi.add_apply, Prod.fst_zero, Prod.snd_zero]
  fun_prop (maxSteps := 100000)

/-- The symbol at a constant spinor on values, for bounded directions and connection vectors. -/
theorem exists_bound_parallelSymbol (s N : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ) (v : V₈), ‖n‖ ≤ 1 → ‖W‖ ≤ 3 / 2 * |N| → ‖v‖ = 1 →
      ‖tripleEquiv (parallelSymbol n s (covariantTriple W (v, 0)))‖ ≤ B := by
  have hc := continuous_parallelSymbol s
  obtain ⟨B, hB⟩ := ((((isCompact_closedBall (0 : Fin 3 → ℝ) 1).prod
    (isCompact_closedBall (0 : Fin 3 → Fin 3 → ℝ) (3 / 2 * |N|))).prod
      (isCompact_closedBall (0 : V₈) 1)).image hc.norm).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun n W v hn hW hv => (hB ⟨((n, W), v),
    ⟨⟨mem_closedBall_zero_iff.2 hn, mem_closedBall_zero_iff.2 hW⟩, mem_closedBall_zero_iff.2 hv.le⟩,
    rfl⟩).trans (le_max_left _ _)⟩

/-- The bound of the coefficients at the constant spinor `s` where the direction is parallel and
the structure functions are at most `N`; it does not depend on the manifold or the frame. -/
def parallelBound (s N : ℝ) : ℝ := (exists_bound_parallelSymbol s N).choose

/-- It is not negative. -/
theorem parallelBound_nonneg (s N : ℝ) : 0 ≤ parallelBound s N :=
  (exists_bound_parallelSymbol s N).choose_spec.1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] in
/-- The coefficients are bounded by the structure functions. -/
theorem norm_linearizationField_le_of_parallel {x : M} (hx : IsParallelAt he u x) (s : ℝ) {N : ℝ}
    (hN : ∀ i j k, |structureFunction he i j k x| ≤ N) :
    ‖linearizationField he u (fun _ => ((s : ℍ[ℝ]), 0)) x‖ ≤ parallelBound s N := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (parallelBound_nonneg s N) fun v hv => ?_
  rw [linearizationField_parallel hx]
  refine (exists_bound_parallelSymbol s N).choose_spec.2 _ _ v ?_ ?_ hv
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h1 := hx.dotProduct_self
    simp only [dotProduct, Fin.sum_univ_three] at h1
    rw [Real.norm_eq_abs, abs_le_one_iff_mul_self_le_one]
    fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (direction he u x 0),
      mul_self_nonneg (direction he u x 1), mul_self_nonneg (direction he u x 2)]
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have hL : ∀ a b d, |frameLeviCivitaCoeff he a b d x| ≤ 3 / 2 * |N| := fun a b d => by
      rw [frameLeviCivitaCoeff, abs_div, abs_two]
      linarith [abs_add_le (structureFunction he a b d x - structureFunction he b d a x)
          (structureFunction he d a b x),
        abs_sub (structureFunction he a b d x) (structureFunction he b d a x),
        hN a b d, hN b d a, hN d a b, le_abs_self N]
    rw [Real.norm_eq_abs]
    fin_cases j <;> exact hL _ _ _

variable [T2Space M] [SigmaCompactSpace M]

set_option maxSynthPendingDepth 3 in
/-- The flux of a smooth triple supported in the region has integrable divergence of integral
zero. -/
private theorem integral_flux_eq_zero (hU : IsParallelRegion he u U) {w : M → V₈}
    (hw : ContMDiff I 𝓘(ℝ, V₈) ∞ w) (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U) :
    Integrable (fun x => ∑ l,
        (parallelFlux (direction he u x) ((covariantTriple (fun i => spinVector he i x)
            (w x, fun i => frameDeriv e i w x)).2 l) (w x) l +
          parallelFlux (direction he u x) (w x) ((covariantTriple (fun i => spinVector he i x)
            (w x, fun i => frameDeriv e i w x)).2 l) l)) (frameVolume e) ∧
      ∫ x, ∑ l,
        (parallelFlux (direction he u x) ((covariantTriple (fun i => spinVector he i x)
            (w x, fun i => frameDeriv e i w x)).2 l) (w x) l +
          parallelFlux (direction he u x) (w x) ((covariantTriple (fun i => spinVector he i x)
            (w x, fun i => frameDeriv e i w x)).2 l) l) ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  set n := direction he u
  set X : Fin 3 → M → ℝ := fun l y => parallelFluxCLM l (n y) (w y) (w y) with hX
  have hX0 : ∀ l y, y ∉ tsupport w → X l y = 0 := fun l y hy => by
    simp [hX, image_eq_zero_of_notMem_tsupport hy]
  have hXs : ∀ l, tsupport (X l) ⊆ tsupport w := fun l =>
    closure_minimal (fun y hy => by_contra fun h => hy (hX0 l y h)) (isClosed_tsupport w)
  have hnAt : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ n x := fun x hx =>
    hU.contMDiffOn_direction.contMDiffAt (hU.isOpen.mem_nhds hx)
  have hG : ∀ l, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, V₈ →L[ℝ] ℝ) ∞
      (fun y => parallelFluxCLM l (n y) (w y)) x := fun l x hx =>
    ((parallelFluxCLM l).contMDiff.contMDiffAt.comp x (hnAt x hx)).clm_apply (hw x)
  have hXc : ∀ l, ContMDiff I 𝓘(ℝ) 1 (X l) := fun l => contMDiff_of_tsupport fun x hx =>
    ((hG l x (hwU (hXs l hx))).clm_apply (hw x)).of_le (by simp)
  have hXcs : ∀ l, HasCompactSupport (X l) := fun l =>
    hwc.of_isClosed_subset (isClosed_tsupport _) (hXs l)
  have hint : ∀ l, Integrable (fun x => frameDeriv e l (X l) x + frameDivergence he l x • X l x)
      (frameVolume e) := fun l => by
    refine ((continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he l).continuous
      (hXc l) le_rfl).add ((continuous_frameDivergence he l).smul (hXc l).continuous))
      |>.integrable_of_hasCompactSupport ((hasCompactSupport_frameDeriv e l (hXcs l)).add ?_)
    exact (hXcs l).smul_left
  have heq : ∀ x, ∑ l, (frameDeriv e l (X l) x + frameDivergence he l x • X l x) =
      ∑ l, (parallelFlux (n x) ((covariantTriple (fun i => spinVector he i x)
            (w x, fun i => frameDeriv e i w x)).2 l) (w x) l +
          parallelFlux (n x) (w x) ((covariantTriple (fun i => spinVector he i x)
            (w x, fun i => frameDeriv e i w x)).2 l) l) := fun x => by
    by_cases hx : x ∈ tsupport w
    · refine Eq.trans ?_ (sum_parallelFlux_covariant (n x) (fun i => spinVector he i x)
        (w x, fun i => frameDeriv e i w x))
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 := frameDeriv_fun_bilin e l (parallelFluxCLM l)
        ((hnAt x (hwU hx)).mdifferentiableAt (by simp)) (hw.mdifferentiableAt (x := x) (by simp))
      have h2 := frameDeriv_fun_bilin e l (ContinuousLinearMap.id ℝ (V₈ →L[ℝ] ℝ))
        ((hG l x (hwU hx)).mdifferentiableAt (by simp)) (hw.mdifferentiableAt (x := x) (by simp))
      simp only [ContinuousLinearMap.id_apply] at h2
      rw [show frameDeriv e l (X l) x = _ from h2, h1, (hU.isParallelAt x (hwU hx)).frameDeriv_eq l,
        frameDivergence_eq_spinVector he l x]
      simp only [hX, n, _root_.add_apply, parallelFluxCLM_apply, smul_eq_mul]
    · have hd : ∀ l, frameDeriv e l (X l) x = 0 := fun l =>
        frameDeriv_eq_zero_of_notMem_tsupport e l fun h => hx (hXs l h)
      have hw0 : w x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hdw : ∀ i, frameDeriv e i w x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e i hx
      simp [hd, hX0 _ x hx, hw0, hdw, covariantTriple, ← parallelFluxCLM_apply]
  refine ⟨(integrable_finsetSum _ fun l _ => hint l).congr (ae_of_all _ heq), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ heq), integral_finsetSum _ fun l _ => hint l]
  exact Finset.sum_eq_zero fun l _ =>
    integral_frameDeriv_add_frameDivergence_smul he l (hXc l) (hXcs l)

/-- **The operator at a constant spinor bounds the value** of jets with compact support in a
region of parallel direction, with a constant which depends on the spinor alone.  The
configuration only needs to be the constant spinor on the region. -/
theorem abs_mul_norm_tripleIncl_le_of_parallel {K : Set M} (hU : IsParallelRegion he u U) {s : ℝ}
    {c : M → ℍ[ℝ] × (Fin 3 → ℝ)} (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
    (hcs : ∀ x ∈ U, c x = ((s : ℍ[ℝ]), 0))
    (hK : IsCompact K) (hKU : K ⊆ U) {J : ↥(frameSobolevJets V₈ he)}
    (hJ : J ∈ supportedJets he K) :
    |s| * ‖tripleIncl he J‖ ≤ 2 * ‖boundedLinearization he u _ hc J‖ := by
  obtain ⟨Jn, w, hw, hwc, hwU, hJn, hlim⟩ := exists_seq_smooth_tendsto hU.isOpen hK hKU hJ
  set T := boundedLinearization he u _ hc
  refine le_of_tendsto_of_tendsto' ((((tripleIncl he).continuous.tendsto _).comp hlim).norm.const_mul _)
    (((T.continuous.tendsto _).comp hlim).norm.const_mul _) fun n => ?_
  simp only [Function.comp_apply]
  set Φ : M → ℝ := fun x => ∑ l,
      (parallelFlux (direction he u x) ((covariantTriple (fun i => spinVector he i x)
          (w n x, fun i => frameDeriv e i (w n) x)).2 l) (w n x) l +
        parallelFlux (direction he u x) (w n x) ((covariantTriple (fun i => spinVector he i x)
          (w n x, fun i => frameDeriv e i (w n) x)).2 l) l)
  obtain ⟨hΦi, hΦ⟩ := integral_flux_eq_zero hU (hw n) (hwc n) (hwU n)
  have hle : ∀ᵐ x ∂frameVolume e,
      s ^ 2 / 4 * ‖tripleIncl he (Jn n) x‖ ^ 2 ≤ ‖T (Jn n) x‖ ^ 2 + s * Φ x := by
    filter_upwards [coeFn_tripleIncl he (Jn n), coeFn_boundedLinearization hc (Jn n), hJn n]
      with x h1 h2 h3
    rw [h1, h2, h3, norm_sq_tripleEquiv, norm_sq_tripleEquiv]
    by_cases hx : x ∈ tsupport (w n)
    · have hp := hU.isParallelAt x (hwU n hx)
      rw [hcs x (hwU n hx), linearizationSymbol_parallel he hp]
      exact sq_mul_le_parallelSymbol hp.dotProduct_self s
        (covariantTriple (fun i => spinVector he i x) (w n x, fun i => frameDeriv e i (w n) x))
    · have hJ0 : (w n x, fun i => frameDeriv e i (w n) x) = (0 : V₈ × (Fin 3 → V₈)) :=
        Prod.ext (image_eq_zero_of_notMem_tsupport hx : w n x = 0)
          (funext fun i => frameDeriv_eq_zero_of_notMem_tsupport e i hx)
      have hΦ0 : Φ x = 0 := by
        simp [Φ, image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e _ hx,
          covariantTriple, ← parallelFluxCLM_apply]
      rw [hΦ0, mul_zero, add_zero, image_eq_zero_of_notMem_tsupport hx]
      simp [tripleSq]
      positivity
  have hsq : ∀ f : Lp TripleSpace 2 (frameVolume e),
      ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂frameVolume e := fun f => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  have h0 : s ^ 2 / 4 * ‖tripleIncl he (Jn n)‖ ^ 2 ≤ ‖T (Jn n)‖ ^ 2 := by
    rw [hsq, hsq, ← integral_const_mul]
    have hT : Integrable (fun x => ‖T (Jn n) x‖ ^ 2) (frameVolume e) :=
      (Lp.memLp (T (Jn n))).norm.integrable_sq
    refine (integral_mono_ae (((Lp.memLp _).norm.integrable_sq).const_mul _)
      (hT.add (hΦi.const_mul s)) hle).trans_eq ((integral_add hT (hΦi.const_mul s)).trans ?_)
    rw [integral_const_mul, hΦ, mul_zero, add_zero]
  refine pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero |>.1 ?_
  rw [mul_pow, mul_pow, sq_abs]
  nlinarith

end SeibergWitten.Cylinder
