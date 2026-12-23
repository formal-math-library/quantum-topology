/-
Bounds of the normalised forms of the second kind by a disc radius of the curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.CutOff
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.DerivativeBound
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Cousin.MaximalSurface
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Bilinear
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Potential
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.MarkedFunctions

/-!
# The normalised forms of the second kind and a disc radius

The polar part of such a form, cut off between the radii `r / 3` and `r / 2`, has a `∂̄` of energy
at most a geometric sequence in the order, whatever the surface.  Off the cut-off annulus the form
less its polar part has two orthogonal parts whose energy is this one, as conjugation along the
Lagrangian subgroup is an isometry.  Mean values then bound the expansions at all the points and
the form on the exterior of the discs, with constants depending on the radius alone.

## Main results

* `FarTopology.ConformalBlocks.exists_isNormalisedSecondKind_formEnergy_le`: the form and the
  energy.
* `FarTopology.ConformalBlocks.exists_secondKind_bound`: the bounds.
-/

open Set Filter Metric MeasureTheory StableMappingClass.Moduli LaurentSeries AlgebraicTopology
open BordismB
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- All holomorphic charts form the atlas of a complex structure with the same holomorphic
charts. -/
theorem ComplexStructure.exists_atlas_eq_maximalAtlas {S : MarkedSurface}
    (C : ComplexStructure S.surface) :
    ∃ C' : ComplexStructure S.surface,
      (∀ e : OpenPartialHomeomorph C.Curve ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve →
        e ∈ C'.chartedSpace.atlas) ∧
      ∀ e : OpenPartialHomeomorph C'.Curve ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C'.Curve →
        e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve := by
  let C' : ComplexStructure S.surface :=
    { chartedSpace := maximalChartedSpace C.Curve
      isRiemannSurface := inferInstanceAs (RiemannSurface (MaximalSurface C.Curve))
      contMDiffOn_chart := fun e he => PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C he
      preservesAt_chart := fun e he x hx => C.preservesAt_of_mem_maximalAtlas he hx
        (((PointedCurve.contMDiffOn_of_mem_maximalAtlas_curve C he).contMDiffAt
          (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)) }
  exact ⟨C', fun e he => he, fun e he e' he' =>
    he e' (IsManifold.subset_maximalAtlas (M := C.Curve) he')⟩

/-- The `∂̄` of a cut-off pole of order `n + 1` has energy at most the square of a geometric
sequence in `n`. -/
theorem exists_integral_normSq_cutOff_pole_le {r : ℝ} (hr : 0 < r) {χ : ℂ → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall 0 (r / 2))
    (hχ1 : ∀ w ∈ ball (0 : ℂ) (r / 3), χ w = 1) :
    ∃ K, 0 ≤ K ∧ ∀ n : ℕ, ∫ z, Complex.normSq
      (wirtingerBar χ z * ((z ^ (n + 1))⁻¹ * (-1 / ((n : ℂ) + 1)))) ≤ (K * (3 / r) ^ n) ^ 2 := by
  obtain ⟨B, hB⟩ := (contDiff_wirtinger hχ).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger
      ((isCompact_closedBall 0 (r / 2)).of_isClosed_subset (isClosed_tsupport χ) hχs)).2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨Real.sqrt (volume.real (closedBall (0 : ℂ) (r / 2))) * (B * (3 / r)), by positivity,
    fun n => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 (r / 2)) fun z hz => by
    simp [(wirtinger_of_notMem_tsupport fun h => hz (hχs h)).2]]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := (B * (3 / r) ^ (n + 1)) ^ 2)
    measure_closedBall_lt_top fun z _ => ?_).trans_eq ?_
  · rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases hz : z ∈ ball (0 : ℂ) (r / 3)
    · have h : χ =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact hχ1 w hw
      rw [(wirtinger_congr h).2,
        (wirtinger_of_differentiableAt (differentiableAt_const (1 : ℂ))).2, zero_mul, norm_zero]
      positivity
    · rw [mem_ball_zero_iff, not_lt] at hz
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by linarith) hz
      have h1 : ‖(-1 : ℂ) / ((n : ℂ) + 1)‖ ≤ 1 := by
        rw [norm_div, norm_neg, norm_one, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
          Complex.norm_natCast]
        exact div_le_one_of_le₀ (by simp) (Nat.cast_nonneg _)
      rw [norm_mul, norm_mul, norm_inv, norm_pow, ← inv_pow]
      calc ‖wirtingerBar χ z‖ * (‖z‖⁻¹ ^ (n + 1) * ‖(-1 : ℂ) / ((n : ℂ) + 1)‖)
          ≤ B * (‖z‖⁻¹ ^ (n + 1) * 1) := by gcongr; exact hB z
        _ ≤ B * (3 / r) ^ (n + 1) := by
          rw [mul_one]
          gcongr
          rw [← inv_div]
          exact inv_anti₀ (by positivity) hz
  · rw [mul_pow (Real.sqrt _ * _), mul_pow (Real.sqrt _), Real.sq_sqrt measureReal_nonneg, pow_succ]
    ring

variable {S : BordismB.ClosedOrientedManifold 2}

/-- **A normalised form of the second kind and its energy.**  The form of order `n + 2` at the
centre of a chart has off a closed disc the coefficients `τ`, holomorphic off the cut-off annulus,
and near the centre these and the polar term; the energy of `τ` is at most that of the cut-off
pole. -/
theorem exists_isNormalisedSecondKind_formEnergy_le (C : ComplexStructure S)
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L) {r : ℝ}
    (hr : 0 < r) {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall 0 (r / 2))
    (hχ1 : ∀ w ∈ ball (0 : ℂ) (r / 3), χ w = 1) (n : ℕ) :
    letI := C.chartedSpace
    letI := C.isRiemannSurface
    ∀ e : atlas ℂ S.carrier, closedBall 0 r ⊆ e.1.target →
      ∃ (η : CovectorField S.carrier) (τ : atlas ℂ S.carrier → ℂ → ℂ),
        IsHolomorphicFormOn η {e.1.symm 0}ᶜ ∧ HasZeroPeriods S η {e.1.symm 0}ᶜ L ∧
        (∀ e' : atlas ℂ S.carrier, ContinuousOn (τ e') e'.1.target) ∧
        IsDensity (fun e' z => (Complex.normSq (τ e' z) : ℂ)) ∧
        formEnergy τ ≤ ∫ z, Complex.normSq
          (wirtingerBar χ z * ((z ^ (n + 1))⁻¹ * (-1 / ((n : ℂ) + 1)))) ∧
        (∀ e' : atlas ℂ S.carrier, ∀ z ∈ e'.1.target,
          e'.1.symm z ∉ e.1.symm '' (closedBall 0 (r / 2) \ ball 0 (r / 3)) →
            DifferentiableAt ℂ (τ e') z) ∧
        (∀ e' : atlas ℂ S.carrier, ∀ z ∈ e'.1.target,
          e'.1.symm z ∉ e.1.symm '' closedBall 0 (2 * r / 3) →
            ∀ v : TangentSpace (𝓡 2) (e'.1.symm z),
            η (e'.1.symm z) v = τ e' z * coordinateDifferential e'.1 (e'.1.symm z) v) ∧
        ∀ z ∈ ball (0 : ℂ) (r / 3), z ≠ 0 → ∀ v : TangentSpace (𝓡 2) (e.1.symm z),
          η (e.1.symm z) v =
            ((z ^ (n + 2))⁻¹ + τ e z) * coordinateDifferential e.1 (e.1.symm z) v := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  intro e hsub
  have hC := C.hasRegularCharts
  obtain ⟨N, hN, hNiff⟩ := exists_reflection_hasZeroPeriods C hL
  set P : ℂ → ℂ := fun w => (w ^ (n + 1))⁻¹ * (-1 / ((n : ℂ) + 1))
  have hδ : 0 < 2 * r / 3 := by linarith
  have hδsub : closedBall 0 (2 * r / 3) ⊆ e.1.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hPa : ∀ w ∈ closedBall (0 : ℂ) (2 * r / 3), w ≠ 0 → AnalyticAt ℂ P w := fun w _ hw =>
    ((analyticAt_id.pow _).inv (pow_ne_zero _ hw)).mul analyticAt_const
  obtain ⟨hφd, hφs, hφ0, hq0, hqP, hq⟩ := cutOff_mul e hδ hδsub hχ
    (by rwa [show 3 * (2 * r / 3) / 4 = r / 2 by ring])
    (by rwa [show 2 * r / 3 / 2 = r / 3 by ring]) hPa
  rw [show 3 * (2 * r / 3) / 4 = r / 2 by ring] at hφs
  rw [show 2 * r / 3 / 2 = r / 3 by ring] at hφ0 hqP
  set φ : ℂ → ℂ := fun w => wirtingerBar χ w * P w
  set q : S.carrier → ℂ := e.1.source.indicator fun y => χ (e.1 y) * P (e.1 y)
  have hφt : tsupport φ ⊆ e.1.target :=
    hφs.trans ((closedBall_subset_closedBall (by linarith)).trans hsub)
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall 0 (r / 2)).of_isClosed_subset (isClosed_tsupport φ) hφs
  have hφann : tsupport φ ⊆ closedBall 0 (r / 2) \ ball 0 (r / 3) :=
    closure_minimal (fun w hw => ⟨hφs (subset_tsupport _ hw), fun h => hw (hφ0 w h)⟩)
      (isClosed_closedBall.sdiff isOpen_ball)
  obtain ⟨⟨⟨u, hu : IsSmoothFunction u⟩, k, hk⟩, he⟩ :=
    Beltrami.parts_surjective (Beltrami.EnergyForm.of (chartForm_mem e hφd hφc hφt))
  have hsplit : chartForm e φ = dbar u + fun e' z => conj (k e' z) :=
    (congrArg Beltrami.EnergyForm.coeff he).symm
  set h : atlas ℂ S.carrier → ℂ → ℂ := (N ⟨k, hk⟩).1
  have hh : h ∈ RiemannSurface.holomorphicOneForms S.carrier := (N ⟨k, hk⟩).2
  set u' : S.carrier → ℂ := fun y => (-1) * u y
  have hu' : IsSmoothFunction u' := (isSmoothFunction_const (-1)).mul hu
  have hu'w : ∀ e' : atlas ℂ S.carrier, ∀ z ∈ e'.1.target,
      wirtingerBar (u' ∘ e'.1.symm) z = conj (k e' z) - chartForm e φ e' z := fun e' z hz => by
    have h1 : dbar u' e' z = -1 * dbar u e' z :=
      congrFun (congrFun (dbar_const_mul (-1) hu).1 e') z
    rw [dbar, dbar, indicator_of_mem hz, indicator_of_mem hz] at h1
    rw [h1, hsplit, Pi.add_apply, Pi.add_apply, dbar, indicator_of_mem hz]
    ring
  set F : S.carrier → ℂ := fun y => q y + u' y
  have hF : ∀ e' : atlas ℂ S.carrier, ∀ z ∈ e'.1.target, e'.1.symm z ∈ ({e.1.symm 0}ᶜ : Set _) →
      DifferentiableAt ℝ (F ∘ e'.1.symm) z ∧ wirtingerBar (F ∘ e'.1.symm) z = conj (k e' z) :=
    fun e' z hz hzx => by
      obtain ⟨h1, h2⟩ := hq e' z hz hzx
      refine ⟨h1.add (hu'.differentiableAt e' hz), ?_⟩
      refine ((wirtinger_add h1 (hu'.differentiableAt e' hz)).2).trans ?_
      rw [h2, hu'w e' z hz]
      ring
  set τ : atlas ℂ S.carrier → ℂ → ℂ := del u' + h
  have hτc : (fun e' z => conj (τ e' z)) ∈ zeroOneForms S.carrier := by
    have h1 := add_mem (dbar_mem hu'.conj) (conjForm_mem hh)
    rw [Beltrami.dbar_conj hu'] at h1
    refine (show (fun e' z => conj (τ e' z)) = _ from ?_) ▸ h1
    funext e' z
    simp [τ]
  have hτcont : ∀ e' : atlas ℂ S.carrier, ContinuousOn (τ e') e'.1.target := fun e' =>
    (Complex.continuous_conj.comp_continuousOn (hτc e' e').1.continuousOn).congr fun z _ => by
      simp
  have hτD : IsDensity fun e' z => (Complex.normSq (τ e' z) : ℂ) := by
    simpa only [Complex.normSq_conj] using isDensity_normSq_of_mem hτc
  have hval : ∀ e' : atlas ℂ S.carrier, ∀ z ∈ e'.1.target, e'.1.symm z ≠ e.1.symm 0 →
      ∀ v : TangentSpace (𝓡 2) (e'.1.symm z), covectorOfForm (del F + h) (e'.1.symm z) v =
        (wirtinger (F ∘ e'.1.symm) z + h e' z) *
          coordinateDifferential e'.1 (e'.1.symm z) v := fun e' z hz hzx v => by
    rw [covectorOfForm_apply hC (fun a b w hw hwy => del_add_transition hh a b hw
        (hF a _ (a.1.map_source hw.2) fun h0 =>
          hzx (hwy.symm.trans ((symm_transition a b hw).symm.trans h0))).1)
      e' (e'.1.map_target hz) v, e'.1.right_inv hz, Pi.add_apply, Pi.add_apply, del,
      indicator_of_mem hz]
  refine ⟨covectorOfForm (del F + h), τ,
    isHolomorphicFormOn_covectorOfForm_del_add hC isOpen_compl_singleton hh hk hF, ?_, hτcont,
    hτD, ?_, fun e' z hz hzK => ?_, fun e' z hz hzK v => ?_, fun z hz hz0 v => ?_⟩
  · intro a ha γ hγ hγx
    rw [pathIntegral_covectorOfForm_del_add hC C.contMDiffOn_chart isOpen_compl_singleton hh hk hF
      hγ.1 hγ.2.1 hγx]
    exact (hNiff (N ⟨k, hk⟩) ⟨k, hk⟩).1 rfl a ha γ hγ (subset_univ _)
  · -- the orthogonal parts
    have h1 : formEnergy (dbar u') = formEnergy (dbar u) := by
      rw [show dbar u' = fun e' z => -1 * dbar u e' z from (dbar_const_mul (-1) hu).1]
      simp [formEnergy]
    rw [Beltrami.formEnergy_del_add hu' hh, h1, hN ⟨k, hk⟩,
      ← Beltrami.formEnergy_dbar_add_conj hu hk, ← hsplit, formEnergy_chartForm e hφd hφc hφt]
  · have hK : IsClosed (e.1.symm '' (closedBall 0 (r / 2) \ ball 0 (r / 3))) :=
      (((isCompact_closedBall 0 (r / 2)).diff isOpen_ball).image_of_continuousOn
        (e.1.continuousOn_symm.mono (sdiff_subset.trans
          ((closedBall_subset_closedBall (by linarith)).trans hsub)))).isClosed
    have hd : DifferentiableAt ℂ (wirtinger (u' ∘ e'.1.symm)) z :=
      differentiableAt_wirtinger_of_wirtingerBar_eq_conj
        (e'.1.isOpen_inter_preimage_symm hK.isOpen_compl) ((hk e' e').1.mono inter_subset_left)
        (fun w hw => hu'.differentiableAt e' hw.1)
        (fun w hw => by
          rw [hu'w e' w hw.1,
            chartForm_eq_zero_of_notMem e e' fun hm => hw.2 (image_mono hφann hm), sub_zero])
        ⟨hz, hzK⟩
    refine (hd.add ((hh e' e').1.differentiableAt
      (e'.1.open_target.mem_nhds hz))).congr_of_eventuallyEq ?_
    filter_upwards [e'.1.open_target.mem_nhds hz] with w hw
    simp [τ, del, indicator_of_mem hw]
  · have hK : IsClosed (e.1.symm '' closedBall 0 (2 * r / 3)) :=
      ((isCompact_closedBall 0 _).image_of_continuousOn
        (e.1.continuousOn_symm.mono hδsub)).isClosed
    have hev : F ∘ e'.1.symm =ᶠ[𝓝 z] u' ∘ e'.1.symm := by
      filter_upwards [(e'.1.continuousAt_symm hz).preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds hzK)] with w hw
      simp only [Function.comp_apply, F, hq0 _ hw, zero_add]
    rw [hval e' z hz (fun h0 => hzK ⟨0, mem_closedBall_self hδ.le, h0.symm⟩) v,
      (wirtinger_congr hev).1, show τ e' z = wirtinger (u' ∘ e'.1.symm) z + h e' z by
        simp [τ, del, indicator_of_mem hz]]
  · have hzt : z ∈ e.1.target :=
      hsub (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
    have hev : F ∘ e.1.symm =ᶠ[𝓝 z] fun w => P w + u' (e.1.symm w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [Function.comp_apply, F, hqP w hw]
    have hP : HasDerivAt P ((z ^ (n + 2))⁻¹) z := by
      refine (((hasDerivAt_pow (n + 1) z).inv (pow_ne_zero _ hz0)).mul_const _).congr_deriv ?_
      rw [Nat.add_sub_cancel]
      have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      push_cast
      field_simp
      ring
    rw [hval e z hzt (fun h0 => hz0 (e.1.symm.injOn hzt (hsub (mem_closedBall_self hr.le)) h0)) v,
      (wirtinger_congr hev).1, (wirtinger_add (hP.differentiableAt.restrictScalars ℝ)
        (show DifferentiableAt ℝ (fun w => u' (e.1.symm w)) z from hu'.differentiableAt e hzt)).1,
      (wirtinger_of_differentiableAt hP.differentiableAt).1, hP.deriv,
      show τ e z = wirtinger (u' ∘ e.1.symm) z + h e z by simp [τ, del, indicator_of_mem hzt]]
    rw [Function.comp_def]
    ring

/-- **The bounds of the normalised forms of the second kind depend on a disc radius alone.**
The coefficients of their expansions at all the points grow at most geometrically in the order
and the degree, and so do the forms near each point of the exterior of the discs. -/
theorem exists_secondKind_bound {r : ℝ} (hr : 0 < r) :
    ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ ∀ {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m),
      IsDiscRadius c.insertion r →
      letI := c.complexStructure.chartedSpace
      ∃ (η : PointIndex S m → ℕ → CovectorField S.surface.carrier)
        (a : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ),
        (∀ i n, IsNormalisedSecondKind S.surface S.lagrangian (c.point i) (c.insertion.coord i) n
          (η i n) (a i n i)) ∧
        (∀ i n j, IsFormExpansion (η i n) (c.insertion.coord j) (a i n j)) ∧
        (∀ i n j (k : ℤ), ‖(a i n j).coeff k‖ ≤ M * R ^ (n + k.natAbs)) ∧
        ∀ y : S.surface.carrier, y ∈ discExterior c.insertion r →
          ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S.surface.carrier, ∃ U ∈ 𝓝 y, U ⊆ e.source ∧
            ∃ A : ℝ, ∀ i n, ∀ z ∈ U, ∀ v : TangentSpace (𝓡 2) z,
              ‖η i n z v‖ ≤ A * R ^ n * ‖coordinateDifferential e z v‖ := by
  classical
  obtain ⟨χ, hχ, hχs, hχ1⟩ := exists_cutOff (0 : ℂ) (show 0 < 2 * r / 3 by linarith)
  rw [show 3 * (2 * r / 3) / 4 = r / 2 by ring] at hχs
  rw [show 2 * r / 3 / 2 = r / 3 by ring] at hχ1
  obtain ⟨K, hK0, hK⟩ := exists_integral_normSq_cutOff_pole_le hr hχ hχs hχ1
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_setIntegral (c := (0 : ℂ)) (show 0 < r / 8 by linarith)
    (show r / 8 < r / 4 by linarith)
  set V : ℝ := Real.sqrt (volume.real (closedBall (0 : ℂ) (r / 4)))
  set R : ℝ := max 1 (8 / r)
  have hR1 : 1 ≤ R := le_max_left _ _
  have h3R : 3 / r ≤ R :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hr.le) (le_max_right _ _)
  refine ⟨D * V * K + 1, R, by positivity, hR1, fun {S m} c hc => ?_⟩
  obtain ⟨C', hatlas, hmax⟩ := c.complexStructure.exists_atlas_eq_maximalAtlas
  let := C'.chartedSpace
  have := C'.isRiemannSurface
  have hC := C'.hasRegularCharts
  let e : PointIndex S m → atlas ℂ S.surface.carrier := fun i =>
    ⟨c.insertion.coord i, hatlas _ (c.insertion.2 i).1⟩
  have h2 : ∀ i, closedBall (0 : ℂ) (2 * r) ⊆ (e i).1.target := hc.subset_target
  have hsmall : ∀ {t : ℝ}, t ≤ 2 * r → ∀ i, closedBall (0 : ℂ) t ⊆ (e i).1.target := fun ht i =>
    (closedBall_subset_closedBall ht).trans (h2 i)
  have hx : ∀ i, (e i).1.symm 0 = c.point i := coord_symm_zero c.insertion
  have hzero : ∀ i, (e i).1 (c.point i) = 0 := fun i => (c.insertion.2 i).2.2
  have hsrc : ∀ i, c.point i ∈ (e i).1.source := fun i => (c.insertion.2 i).2.1
  choose η τ hη hper hcont hdens hE hdiff hout hin using fun i n =>
    exists_isNormalisedSecondKind_formEnergy_le C' S.isIntegralLagrangian hr hχ hχs hχ1 n (e i)
      (hsmall (by linarith) i)
  have hEK : ∀ i n, Real.sqrt (formEnergy (τ i n)) ≤ K * R ^ n := fun i n =>
    ((Real.sqrt_le_sqrt ((hE i n).trans (hK n))).trans_eq (Real.sqrt_sq (by positivity))).trans
      (by gcongr)
  have hdisj : ∀ {i j}, i ≠ j → ∀ {t : ℝ}, t ≤ 2 * r → ∀ z ∈ closedBall (0 : ℂ) (2 * r),
      (e j).1.symm z ∉ (e i).1.symm '' closedBall 0 t := fun {i j} hij t ht z hz h =>
    (hc.disjoint i j hij).le_bot
      ⟨image_mono (closedBall_subset_closedBall ht) h, mem_image_of_mem _ hz⟩
  have hb2 : ball (0 : ℂ) (r / 3) ⊆ closedBall 0 (2 * r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  -- the coefficients are holomorphic on the small discs
  have hdj : ∀ i n j, ∀ z ∈ ball (0 : ℂ) (r / 3), DifferentiableAt ℂ (τ i n (e j)) z := by
    intro i n j z hz
    refine hdiff i n (e j) z (h2 j (hb2 hz)) fun hm => ?_
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨w, hw, hwz⟩ := hm
      exact hw.2 ((e i).1.symm.injOn (hsmall (by linarith) i hw.1) (h2 i (hb2 hz)) hwz ▸ hz)
    · exact hdisj hij (show r / 2 ≤ 2 * r by linarith) z (hb2 hz) (image_mono sdiff_subset hm)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (r / 3) := mem_ball_self (by linarith)
  choose T hT hT0 using fun i n j => exists_isExpansionAtZero_of_analyticAt
    (F := τ i n (e j)) (DifferentiableOn.analyticAt
      (fun z hz => (hdj i n j z hz).differentiableWithinAt) (isOpen_ball.mem_nhds h0))
  set a : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ := fun i n j =>
    (if j = i then HahnSeries.single (-((n : ℤ) + 2)) 1 else 0) + T i n j
  have hnearj : ∀ j, ∀ᶠ y in 𝓝[≠] c.point j,
      y ∈ (e j).1.source ∧ (e j).1 y ∈ ball (0 : ℂ) (r / 3) ∧ (e j).1 y ≠ 0 := fun j => by
    filter_upwards [nhdsWithin_le_nhds
      (((e j).1.isOpen_inter_preimage isOpen_ball).mem_nhds
        (show c.point j ∈ (e j).1.source ∩ (e j).1 ⁻¹' ball 0 (r / 3) from
          ⟨hsrc j, by rw [mem_preimage, hzero j]; exact h0⟩)),
      self_mem_nhdsWithin] with y hy (hyx : y ≠ c.point j)
    exact ⟨hy.1, hy.2, fun h => hyx ((e j).1.injOn hy.1 (hsrc j) (h.trans (hzero j).symm))⟩
  have hsingle : ∀ i n, (a i n i).IsExpansionAtZero fun z => (z ^ (n + 2))⁻¹ + τ i n (e i) z :=
    fun i n => by
      simp only [a, if_pos]
      refine ((isExpansionAtZero_monomial _ 1).add_series (hT i n i)).of_eventuallyEq ?_
      refine Eventually.of_forall fun z => ?_
      show (1 : ℂ) * z ^ (-((n : ℤ) + 2)) + τ i n (e i) z = _
      rw [one_mul, zpow_neg, show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hexp : ∀ i n j, IsFormExpansion (η i n) (e j).1 (a i n j) := by
    intro i n j
    rcases eq_or_ne j i with rfl | hji
    · refine ⟨_, hsingle j n, ?_⟩
      rw [hx j]
      filter_upwards [hnearj j] with y ⟨hy, hyb, hy0⟩ v
      have h := hin j n _ hyb hy0
      rw [(e j).1.left_inv hy] at h
      exact h v
    · refine ⟨τ i n (e j), by simpa [a, hji] using hT i n j, ?_⟩
      rw [hx j]
      filter_upwards [hnearj j] with y ⟨hy, hyb, _⟩ v
      have h := hout i n (e j) _ ((e j).1.map_source hy)
        (hdisj hji.symm (show 2 * r / 3 ≤ 2 * r by linarith) _ (hb2 hyb))
      rw [(e j).1.left_inv hy] at h
      exact h v
  have hpol : ∀ i n (k : ℤ), k < 0 →
      (a i n i).coeff k = if k = -((n : ℤ) + 2) then 1 else 0 := fun i n k hk => by
    simp only [a, if_pos, HahnSeries.coeff_add, hT0 i n i k hk, add_zero, HahnSeries.coeff_single]
    congr
  have hconv : ∀ (η : CovectorField S.surface.carrier) (U : Set S.surface.carrier),
      IsHolomorphicFormOn η U →
        @IsHolomorphicFormOn S.surface.carrier _ _ c.complexStructure.chartedSpace η U :=
    fun η U h e he => h e (IsManifold.subset_maximalAtlas (hatlas e he))
  have hnorm : ∀ i n, IsNormalisedSecondKind S.surface S.lagrangian (c.point i) (e i).1 n
      (η i n) (a i n i) := by
    intro i n
    have hη' := hη i n
    have hper' := hper i n
    rw [hx i] at hη' hper'
    obtain ⟨f, -, hf⟩ := hη' (e i).1 (IsManifold.subset_maximalAtlas (e i).2)
    refine ⟨hη', hper', hpol i n, f, (hsingle i n).of_eventuallyEq ?_,
      fun y hy v => hf y ⟨hy.1, hy.2⟩ v⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0), self_mem_nhdsWithin]
      with z hz (hz0 : z ≠ 0)
    have hzt := h2 i (hb2 hz)
    refine hC.eq_of_mul_eq (IsManifold.subset_maximalAtlas (e i).2) ((e i).1.map_target hzt)
      fun v => ?_
    have hzx : (e i).1.symm z ≠ c.point i := fun h => hz0
      ((e i).1.symm.injOn hzt (h2 i (hb2 h0)) (h.trans (hx i).symm))
    rw [← hin i n z hz hz0 v, hf _ ⟨(e i).1.map_target hzt, hzx⟩ v, (e i).1.right_inv hzt]
  refine ⟨η, a, fun i n => ?_, hexp, fun i n j k => ?_, fun y hy => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hnorm i n
    exact ⟨hconv _ _ h1, h2, h3⟩
  · -- Cauchy's estimate
    have hsup : ∀ z ∈ closedBall (0 : ℂ) (r / 8),
        ‖τ i n (e j) z‖ ≤ D * V * K * R ^ n := fun z hz => by
      refine ((hD (ball 0 (r / 3)) isOpen_ball (closedBall_subset_ball (by linarith))
        (τ i n (e j)) (fun w hw => (hdj i n j w hw).differentiableWithinAt) z hz).trans
          (mul_le_mul_of_nonneg_left (setIntegral_norm_le_sqrt_formEnergy (hdens i n) (e j)
            (hcont i n (e j)) (isCompact_closedBall 0 (r / 4))
            (hsmall (by linarith) j)) hD0)).trans ?_
      calc D * (V * Real.sqrt (formEnergy (τ i n))) ≤ D * (V * (K * R ^ n)) := by
            gcongr
            exact hEK i n
        _ = _ := by ring
    have hTk : ‖(T i n j).coeff k‖ ≤ D * V * K * R ^ (n + k.natAbs) := by
      rcases lt_or_ge k 0 with hk | hk
      · rw [hT0 i n j k hk, norm_zero]
        positivity
      · refine ((hT i n j).norm_coeff_le (ρ := r / 8) (by linarith) (fun z hz _ => hdj i n j z
          (closedBall_subset_ball (by linarith) hz))
          (fun z hz => hsup z (sphere_subset_closedBall hz)) k).trans ?_
        obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [zpow_neg, zpow_natCast, Int.natAbs_natCast, pow_add, ← mul_assoc, ← inv_pow, inv_div]
        gcongr
        exact le_max_right _ _
    have hone : ‖(if j = i then HahnSeries.single (-((n : ℤ) + 2)) (1 : ℂ) else 0 :
        LaurentSeries ℂ).coeff k‖ ≤ R ^ (n + k.natAbs) := by
      split
      · rw [HahnSeries.coeff_single]
        split
        · simpa using one_le_pow₀ hR1
        · simpa using pow_nonneg (zero_le_one.trans hR1) _
      · simpa using pow_nonneg (zero_le_one.trans hR1) _
    simp only [a, HahnSeries.coeff_add]
    refine (norm_add_le _ _).trans ((add_le_add hone hTk).trans_eq ?_)
    ring
  · -- the exterior
    set W : Set S.surface.carrier := (⋃ i, (e i).1.symm '' closedBall 0 (2 * r / 3))ᶜ
    have hW : IsOpen W := (isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((e i).1.continuousOn_symm.mono (hsmall (by linarith) i))).isClosed).isOpen_compl
    have hyW : y ∈ W := fun h => hy (iUnion_mono (fun i => image_mono
      (closedBall_subset_ball (show 2 * r / 3 < r by linarith))) h)
    set e' : atlas ℂ S.surface.carrier := chartMem y
    have hys : y ∈ e'.1.source := mem_chart_source ℂ y
    have hO : IsOpen (e'.1.target ∩ e'.1.symm ⁻¹' W) := e'.1.isOpen_inter_preimage_symm hW
    obtain ⟨ρ, hρ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds
      ⟨e'.1.map_source hys, by rwa [mem_preimage, e'.1.left_inv hys]⟩)
    obtain ⟨D', hD'0, hD'⟩ :=
      exists_norm_le_setIntegral (c := e'.1 y) (half_pos hρ) (half_lt_self hρ)
    set A : ℝ := D' * Real.sqrt (volume.real (closedBall (e'.1 y) ρ)) * K
    refine ⟨e'.1, hmax _ (IsManifold.subset_maximalAtlas e'.2),
      e'.1.source ∩ e'.1 ⁻¹' ball (e'.1 y) (ρ / 2),
      (e'.1.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hys, mem_ball_self (half_pos hρ)⟩,
      inter_subset_left, A, fun i n z hz v => ?_⟩
    have hzS : e'.1 z ∈ closedBall (e'.1 y) (ρ / 2) := ball_subset_closedBall hz.2
    have hdW : DifferentiableOn ℂ (τ i n e') (e'.1.target ∩ e'.1.symm ⁻¹' W) := fun w hw =>
      (hdiff i n e' w hw.1 fun hm => hw.2 (mem_iUnion.2 ⟨i,
        image_mono (sdiff_subset.trans (closedBall_subset_closedBall (by linarith))) hm⟩)
        ).differentiableWithinAt
    have hτle : ‖τ i n e' (e'.1 z)‖ ≤ A * R ^ n := by
      refine ((hD' _ hO hball (τ i n e') hdW _ hzS).trans
        (mul_le_mul_of_nonneg_left (setIntegral_norm_le_sqrt_formEnergy (hdens i n) e'
          (hcont i n e') (isCompact_closedBall _ _) (hball.trans inter_subset_left)) hD'0)).trans ?_
      calc D' * (Real.sqrt (volume.real (closedBall (e'.1 y) ρ)) *
            Real.sqrt (formEnergy (τ i n)))
          ≤ D' * (Real.sqrt (volume.real (closedBall (e'.1 y) ρ)) * (K * R ^ n)) := by
            gcongr
            exact hEK i n
        _ = _ := by ring
    have h := hout i n e' (e'.1 z) (e'.1.map_source hz.1) fun hm =>
      (hball (closedBall_subset_closedBall (half_le_self hρ.le) hzS)).2 (mem_iUnion.2 ⟨i, hm⟩)
    rw [e'.1.left_inv hz.1] at h
    rw [h v, norm_mul]
    exact mul_le_mul_of_nonneg_right hτle (norm_nonneg _)

end FarTopology.ConformalBlocks

end
