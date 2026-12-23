/-
The bounds of a cap for a relatively compact region.
-/
import Canon.Lemmas.Links3.RicciFlow.IndexNotation
import Canon.Lemmas.Links3.Riemannian.CurvatureRadius
import Canon.Lemmas.Riemannian.Surgery.Existence.CapNeighbourhoodStatic
import Canon.Published3.Riemannian.Diameter
import Canon.Riemannian.VolumeMeasure

/-!
# Relatively compact regions of positive scalar curvature

The canonical neighbourhoods of Morgan and Tian satisfy bounds for the curvature, the diameter and
the volume, with one constant `C`. A relatively compact open subset of a connected three-manifold
satisfies them all for large `C`, when the scalar curvature is positive on its closure and its
intrinsic diameter is finite (`Published3.RicciFlow.exists_forall_cap_bounds`).
-/

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published3.RicciFlow

open _root_.Riemannian (ball isOpen_ball mem_ball_self ball_subset_ball volumeMeasure
  volumeMeasure_compact_lt_top volumeMeasure_pos_of_isOpen)
open Published3.Riemannian (diameter exists_sSup_image_ball_eq gradientNormSqAt laplaceBeltrami
  ricciNormSqAt scalarCurvatureAt)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))

/-- The scalar curvature is a continuous function. -/
theorem continuous_scalarCurvatureAt : Continuous (scalarCurvatureAt g) :=
  funext (scal_eq_scalarCurvatureAt g) ▸ (_root_.Riemannian.Global.contMDiff_scal g).continuous

/-- On a compact set of positive scalar curvature the derivatives of the scalar curvature are
bounded. -/
theorem exists_derivative_bounds {K : Set M} (hK : IsCompact K)
    (hR : ∀ y ∈ K, 0 < scalarCurvatureAt g y) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ y ∈ K,
      1 ≤ C₀ * scalarCurvatureAt g y ∧ scalarCurvatureAt g y ≤ C₀ ∧
      gradientNormSqAt g (scalarCurvatureAt g) y ≤ C₀ ^ 2 * scalarCurvatureAt g y ^ 3 ∧
      |laplaceBeltrami g (scalarCurvatureAt g) y + 2 * ricciNormSqAt g y| ≤
        C₀ * scalarCurvatureAt g y ^ 2 := by
  have hb (k : ℕ) : ∃ B, ∀ y ∈ K, _root_.Riemannian.Global.derivSq g k y ≤ B := by
    obtain ⟨B, hB⟩ := hK.bddAbove_image
      (_root_.Riemannian.Global.contMDiff_derivSq g k).continuous.continuousOn
    exact ⟨B, fun y hy => hB (mem_image_of_mem _ hy)⟩
  choose B hB using hb
  obtain ⟨a, ha, ha'⟩ : ∃ a : ℝ, 1 ≤ a ∧ ∀ y ∈ K, 1 ≤ a * scalarCurvatureAt g y := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, le_rfl, fun y hy => hy.elim⟩
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne (continuous_scalarCurvatureAt g).continuousOn
    refine ⟨max 1 (scalarCurvatureAt g w)⁻¹, le_max_left _ _, fun y hy => ?_⟩
    calc (1 : ℝ) = (scalarCurvatureAt g w)⁻¹ * scalarCurvatureAt g w :=
          (inv_mul_cancel₀ (hR w hw).ne').symm
      _ ≤ max 1 (scalarCurvatureAt g w)⁻¹ * scalarCurvatureAt g y :=
          mul_le_mul (le_max_right _ _) (hmin hy) (hR w hw).le (zero_le_one.trans (le_max_left _ _))
  set D := max 1 (max (B 0) (max (B 1) (B 2))) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have h1 : 1 ≤ 81 * D * a ^ 3 := by nlinarith [one_le_pow₀ ha (n := 3)]
  refine ⟨81 * D * a ^ 3, h1, fun y hy => ?_⟩
  have h := _root_.Riemannian.Surgery.bounds_of_derivSq_le (g := g) (p := y) one_pos hD1 ha
    (by rw [scal_eq_scalarCurvatureAt]; exact ha' y hy) fun k hk => by
      rw [one_pow, mul_one]
      refine (hB k y hy).trans ?_
      interval_cases k <;> simp [hD]
  have hfun : _root_.Riemannian.Global.scal g = scalarCurvatureAt g :=
    funext (scal_eq_scalarCurvatureAt g)
  rw [lap_eq_laplaceBeltrami g (_root_.Riemannian.Global.contMDiff_scal g),
    gradInner_eq_gradientNormSqAt, ricNormSq_eq_ricciNormSqAt, hfun] at h
  obtain ⟨h2, h3, h4, h5⟩ := h
  refine ⟨h2, by simpa using h3, h4.trans ?_, h5⟩
  have h0 := pow_pos (hR y hy) 3
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (zero_le_one.trans h1) h0.le)]

/-- The balls of a given radius about the points of a compact set have volumes bounded from
below. -/
theorem exists_le_volumeMeasure_ball [MeasurableSpace M] [BorelSpace M] {K : Set M}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ v : ℝ, 0 < v ∧ ∀ y ∈ K, ENNReal.ofReal v ≤ volumeMeasure g (ball g y r) := by
  have hpos (y : M) : 0 < volumeMeasure g (ball g y (r / 2)) :=
    volumeMeasure_pos_of_isOpen g (isOpen_ball g y _) ⟨y, mem_ball_self g y (half_pos hr)⟩
  choose v hv hv' using fun y => ENNReal.lt_iff_exists_nnreal_btwn.1 (hpos y)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => ball g y (r / 2)) fun y _ =>
    (isOpen_ball g y _).mem_nhds (mem_ball_self g y (half_pos hr))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun y hy => by simpa using ht hy⟩
  obtain ⟨w, -, hw⟩ := t.exists_min_image v hne
  refine ⟨v w, NNReal.coe_pos.2 (ENNReal.coe_pos.1 (hv w)), fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  rw [ENNReal.ofReal_coe_nnreal]
  refine ((ENNReal.coe_le_coe.2 (hw z hz)).trans (hv' z).le).trans (measure_mono fun x hx => ?_)
  rw [← add_halves r]
  exact _root_.Riemannian.Surgery.mem_ball_add_of_mem_ball_of_mem_ball hyz hx

variable [T2Space M] [PreconnectedSpace M] {U K : Set M}

/-- Let `U` be a relatively compact open subset of a connected three-manifold, with positive scalar
curvature on its closure and with finite diameter. Let `K` be a subset of `U` such that the balls of
radius `R(y)^{-1/2}` about the points `y` of `K` have their closures in `U`. Then for all large `C`
the bounds for an `(ε, C)`-cap `U` with the core `K` are satisfied. -/
theorem exists_forall_cap_bounds (hne : U.Nonempty) (hc : IsCompact (closure U))
    (hR : ∀ y ∈ closure U, 0 < scalarCurvatureAt g y) (hd : diameter g U ≠ ⊤) (hKU : K ⊆ U)
    (hK : ∀ y ∈ K, closure (ball g y (√(scalarCurvatureAt g y))⁻¹) ⊆ U) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀,
      diameter g U < ENNReal.ofReal (C / √(sSup (scalarCurvatureAt g '' U))) ∧
      (∃ c < C, ∀ y ∈ U, ∀ z ∈ U, scalarCurvatureAt g y ≤ c * scalarCurvatureAt g z) ∧
      (letI : MeasurableSpace M := borel M
      haveI : BorelSpace M := ⟨rfl⟩
      volumeMeasure g U < ENNReal.ofReal (C / √(sSup (scalarCurvatureAt g '' U)) ^ 3)) ∧
      (letI : MeasurableSpace M := borel M
      haveI : BorelSpace M := ⟨rfl⟩
      ∃ c > C⁻¹, ∀ y ∈ K, ∃ r > 0,
        sSup (scalarCurvatureAt g '' ball g y r) = (r ^ 2)⁻¹ ∧ IsCompact (closure (ball g y r)) ∧
        closure (ball g y r) ⊆ U ∧ ENNReal.ofReal (c * r ^ 3) ≤ volumeMeasure g (ball g y r)) ∧
      ∃ c ∈ Ico 0 C, ∀ y ∈ U,
        gradientNormSqAt g (scalarCurvatureAt g) y ≤ c ^ 2 * scalarCurvatureAt g y ^ 3 ∧
          |laplaceBeltrami g (scalarCurvatureAt g) y + 2 * ricciNormSqAt g y| ≤
            c * scalarCurvatureAt g y ^ 2 := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hUc : U ⊆ closure U := subset_closure
  obtain ⟨a, ha, h⟩ := exists_derivative_bounds g hc hR
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  set S := sSup (scalarCurvatureAt g '' U) with hS
  have hbdd : BddAbove (scalarCurvatureAt g '' U) :=
    ⟨a, forall_mem_image.2 fun y hy => (h y (hUc hy)).2.1⟩
  have hS0 : 0 < S := by
    obtain ⟨y, hy⟩ := hne
    exact (hR y (hUc hy)).trans_le (le_csSup hbdd (mem_image_of_mem _ hy))
  have hvol : volumeMeasure g U < ⊤ :=
    (measure_mono hUc).trans_lt (volumeMeasure_compact_lt_top g hc)
  obtain ⟨v, hv, hv'⟩ := exists_le_volumeMeasure_ball g hc (r := (√a)⁻¹) (by positivity)
  -- the radius of a ball on the scale of its curvature lies between `a^{-1/2}` and `a^{1/2}`
  have hrad : ∀ y ∈ K, ∃ r > 0, sSup (scalarCurvatureAt g '' ball g y r) = (r ^ 2)⁻¹ ∧
      IsCompact (closure (ball g y r)) ∧ closure (ball g y r) ⊆ U ∧
      ENNReal.ofReal (v / √a ^ 3 * r ^ 3) ≤ volumeMeasure g (ball g y r) := fun y hy => by
    have hy' := hUc (hKU hy)
    have hy0 := hR y hy'
    obtain ⟨r, ⟨hr, hr'⟩, hsup⟩ := exists_sSup_image_ball_eq g (continuous_scalarCurvatureAt g)
      (r₁ := (√(scalarCurvatureAt g y))⁻¹) (by positivity)
      (hc.of_isClosed_subset isClosed_closure ((hK y hy).trans hUc))
      (by rw [inv_pow, Real.sq_sqrt hy0.le, inv_inv])
    have hsub : closure (ball g y r) ⊆ U :=
      (closure_mono (ball_subset_ball g y hr')).trans (hK y hy)
    refine ⟨r, hr, hsup, hc.of_isClosed_subset isClosed_closure (hsub.trans hUc), hsub, ?_⟩
    have h1 : (r ^ 2)⁻¹ ≤ a := hsup ▸ csSup_le ⟨_, mem_image_of_mem _ (mem_ball_self g y hr)⟩
      (forall_mem_image.2 fun z hz => (h z (hUc (hsub (subset_closure hz)))).2.1)
    have h2 : (√a)⁻¹ ≤ r := by
      rw [inv_le_comm₀ (by positivity) hr]
      exact Real.le_sqrt_of_sq_le (by rwa [inv_pow])
    have h3 : r ≤ √a := hr'.trans (by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, Real.sq_sqrt ha0.le]
      exact (inv_le_iff_one_le_mul₀' ha0).2 (h y hy').1)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      ((hv' y hy').trans (measure_mono (ball_subset_ball g y h2)))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h3 3) hv.le
  refine ⟨max (max ((diameter g U).toReal * √S + 1) ((volumeMeasure g U).toReal * √S ^ 3 + 1))
    (max (a ^ 2 + 1) ((v / √a ^ 3)⁻¹ + 1)), fun C hC => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hC
  obtain ⟨⟨hC1, hC2⟩, hC3, hC4⟩ := hC
  refine ⟨?_, ⟨a ^ 2, by linarith, fun y hy z hz => ?_⟩, ?_, ⟨v / √a ^ 3, ?_, hrad⟩,
    ⟨a, ⟨ha0.le, by nlinarith⟩, fun y hy => (h y (hUc hy)).2.2⟩⟩
  · rw [ENNReal.lt_ofReal_iff_toReal_lt hd, lt_div_iff₀ (by positivity)]
    linarith
  · have h1 := (h z (hUc hz)).1
    nlinarith [(h y (hUc hy)).2.1]
  · rw [ENNReal.lt_ofReal_iff_toReal_lt hvol.ne, lt_div_iff₀ (by positivity)]
    linarith
  · have h0 : 0 < v / √a ^ 3 := by positivity
    exact inv_lt_of_inv_lt₀ h0 (by linarith)

end Published3.RicciFlow
