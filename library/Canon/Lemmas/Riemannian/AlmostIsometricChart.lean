/-
Charts that nearly preserve the Riemannian distance.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Cutoff.Chart
import Canon.Lemmas.Riemannian.VolumePullback
import Canon.Lemmas.Riemannian.Geometrisation.DistanceLift

/-!
# Almost isometric charts

* `Riemannian.Coord.exists_normalising`: a linear change of coordinates makes a metric in
  coordinates Euclidean at a given point.
* `Riemannian.exists_almostIsometric_chart`: for each `τ > 1` every point of a Riemannian manifold
  has a neighbourhood and a chart on it that, after a linear change of coordinates, distorts
  distances at most by the factor `τ` and the volume density at most by the factor `τ`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- At a point a metric in coordinates is the inner product pulled back by a linear automorphism
`L`, whose determinant is then the volume density at the point. -/
theorem Coord.exists_normalising {n : ℕ}
    {G : Coord.Space n → Coord.Space n →L[ℝ] Coord.Space n →L[ℝ] ℝ} {U : Set (Coord.Space n)}
    (hG : IsMetricOn G U) {c : Coord.Space n} (hc : c ∈ U) :
    ∃ L : Coord.Space n ≃L[ℝ] Coord.Space n,
      (∀ v, ‖L v‖ ^ 2 = G c v v) ∧
      gramDensity (G c) = ENNReal.ofReal |(L : Coord.Space n →L[ℝ] Coord.Space n).det| := by
  obtain ⟨_, F, -, hF, -⟩ := Coord.exists_frame hG hc
  let T : Coord.Space n →ₗ[ℝ] Coord.Space n :=
    { toFun := fun v => WithLp.toLp 2 fun s => ∑ l, F s l * v l
      map_add' := fun v w => by
        ext s
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        ext s
        simp [Finset.mul_sum, mul_left_comm] }
  have hT : ∀ v, ‖T v‖ ^ 2 = G c v v := fun v => by
    rw [Coord.apply_self_eq_sum_sq hF, EuclideanSpace.norm_sq_eq]
    simp [T]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    by_contra hne
    have h := hG.pos c hc v hne
    rw [← hT, hv, norm_zero] at h
    simp at h
  let L : Coord.Space n ≃L[ℝ] Coord.Space n :=
    (LinearEquiv.ofInjectiveEndo T hinj).toContinuousLinearEquiv
  have hL : ∀ v, L v = T v := fun v => rfl
  refine ⟨L, fun v => by rw [hL, hT], ?_⟩
  have hB : G c = (innerSL ℝ (E := Coord.Space n)).bilinearComp
      (L : Coord.Space n →L[ℝ] Coord.Space n) (L : Coord.Space n →L[ℝ] Coord.Space n) := by
    have hs := hG.symm c
    have hq : ∀ v, G c v v = ‖L v‖ ^ 2 := fun v => by rw [hL, hT]
    ext v w
    have h1 := hq (v + w)
    simp only [map_add, _root_.add_apply, norm_add_sq_real, hq v, hq w, hs w v] at h1
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      innerSL_apply_apply]
    linarith
  have h1 : gramDensity (innerSL ℝ (E := Coord.Space n)) = 1 := by
    have : (Matrix.of fun i j : Fin n => innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j 1)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_left, Matrix.one_apply]
    rw [gramDensity, this, Matrix.det_one, Real.sqrt_one, ENNReal.ofReal_one]
  rw [hB, gramDensity_bilinearComp, h1, mul_one]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [RegularSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **Almost isometric charts.** For every `τ > 1` and every point `x` there are a neighbourhood `U`
of `x` in a chart `e` and a linear automorphism `L` such that `L ∘ e` changes the distances between
points of `U` at most by the factor `τ`, and the volume density on `e '' U` differs from `|det L|`
at most by the factor `τ`. -/
theorem exists_almostIsometric_chart (x : M) {τ : ℝ≥0} (hτ : 1 < τ) :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∃ U : Set M,
      IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      (∀ p ∈ U, ∀ q ∈ U,
        Manifold.riemannianEDist (𝓡 n) p q ≤ τ * edist (L (e p)) (L (e q)) ∧
          edist (L (e p)) (L (e q)) ≤ τ * Manifold.riemannianEDist (𝓡 n) p q) ∧
      ∀ p ∈ U,
        chartVolumeDensity g e (e p) ≤
            τ * ENNReal.ofReal |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det| ∧
          ENNReal.ofReal |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] _).det| ≤
            τ * chartVolumeDensity g e (e p) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := isContinuousRiemannianBundle g
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  set G := chartMetric g.inner e
  have hG : IsMetricOn G e.target := isMetricOn_chartMetric g he
  set c := e x
  have hx : x ∈ e.source := mem_chart_source _ x
  have hc : c ∈ e.target := e.map_source hx
  obtain ⟨L, hL, hdet⟩ := Coord.exists_normalising hG hc
  set D := |(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det|
  have hD : 0 < D := abs_pos.2 L.toLinearEquiv.isUnit_det'.ne_zero
  have hτ' : (1 : ℝ) < τ := by exact_mod_cast hτ
  have hτ2 : (1 : ℝ) < (τ : ℝ) ^ 2 := one_lt_pow₀ hτ' two_ne_zero
  -- near the centre the metric and its density differ little from their values at the centre
  set η : ℝ := 1 - ((τ : ℝ) ^ 2)⁻¹
  have hη : 0 < η := sub_pos.2 (inv_lt_one_of_one_lt₀ hτ2)
  have hev : ∀ᶠ y in 𝓝 c, y ∈ e.target ∧ ‖G y - G c‖ *
      (‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ^ 2) < η ∧
      Coord.volDensity G y < τ * D ∧ D < τ * Coord.volDensity G y := by
    have hGc : ContinuousAt G c :=
      hG.contDiffOn.continuousOn.continuousAt (e.open_target.mem_nhds hc)
    have hvc : ContinuousAt (Coord.volDensity G) c :=
      (Coord.contDiffOn_volDensity hG).continuousOn.continuousAt (e.open_target.mem_nhds hc)
    have hv : Coord.volDensity G c = D :=
      (ENNReal.ofReal_eq_ofReal_iff (Real.sqrt_nonneg _) hD.le).1 hdet
    refine (e.open_target.eventually_mem hc).and (.and ?_ (.and ?_ ?_))
    · exact ((hGc.sub continuousAt_const).norm.mul continuousAt_const).eventually_lt
        continuousAt_const (by simpa [G] using hη)
    · exact hvc.eventually_lt continuousAt_const (by rw [hv]; exact lt_mul_left hD hτ')
    · exact continuousAt_const.eventually_lt (continuousAt_const.mul hvc)
        (by rw [hv]; exact lt_mul_left hD hτ')
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hlow : ∀ y ∈ Metric.ball c r, ∀ v,
      ‖L v‖ ≤ τ * √(G y v v) ∧ √(G y v v) ≤ τ * ‖L v‖ := by
    intro y hy v
    obtain ⟨-, hGy, -⟩ := hball y hy
    have h1 : |G y v v - ‖L v‖ ^ 2| ≤ η * ‖L v‖ ^ 2 := by
      refine le_trans (le_of_eq (by rw [hL v])) ?_
      have hv : ‖v‖ ≤ ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
          ‖L v‖ := by
        simpa using (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm (L v)
      calc |G y v v - G c v v| = ‖(G y - G c) v v‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖G y - G c‖ * ‖v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ = ‖G y - G c‖ * ‖v‖ ^ 2 := by ring
        _ ≤ ‖G y - G c‖ *
            (‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖L v‖) ^ 2 := by
          gcongr
        _ ≤ η * ‖L v‖ ^ 2 := by
          rw [mul_pow, ← mul_assoc]
          gcongr
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have hτp : (0 : ℝ) < τ := one_pos.trans hτ'
    have hi : (τ : ℝ) ^ 2 * ((τ : ℝ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg (L v)), ← Real.sqrt_sq hτp.le,
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (τ : ℝ))
      have e1 : (τ : ℝ) ^ 2 * (η * ‖L v‖ ^ 2) = ((τ : ℝ) ^ 2 - 1) * ‖L v‖ ^ 2 := by
        rw [← mul_assoc, mul_sub, hi, mul_one]
      linarith
    · rw [← Real.sqrt_sq (norm_nonneg (L v)), ← Real.sqrt_sq hτp.le,
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have h4 : 1 + η ≤ (τ : ℝ) ^ 2 := by
        have h5 : η * (τ : ℝ) ^ 2 = (τ : ℝ) ^ 2 - 1 := by rw [sub_mul, one_mul, mul_comm _⁻¹, hi]
        have h6 : η * 1 ≤ η * (τ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hτ2.le hη.le
        linarith
      nlinarith [sq_nonneg ‖L v‖]
  -- short paths between points near `x` stay in the part of the chart where this holds
  set V := e.source ∩ e ⁻¹' Metric.ball c r
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  obtain ⟨δ₀, hδ₀, hδ₀V⟩ := setOfPred_riemannianEDist_lt_subset_nhds' (𝓡 n)
    (hV.mem_nhds ⟨hx, Metric.mem_ball_self hr⟩)
  set δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδt : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hδV : ∀ y, Manifold.riemannianEDist (𝓡 n) x y < δ → y ∈ V := fun y hy =>
    hδ₀V (hy.trans_le (min_le_left _ _))
  have hδ4 : 0 < δ / 4 := ENNReal.div_pos hδ.ne' (by norm_num)
  set U := {y | Manifold.riemannianEDist (𝓡 n) x y < δ / 4} ∩ V
  have hUV : U ⊆ V := inter_subset_right
  refine ⟨e, he, L, U, (Manifold.isOpen_setOf_riemannianEDist_lt x (δ / 4)).inter hV, ⟨show
      Manifold.riemannianEDist (𝓡 n) x x < δ / 4 by
      rw [Manifold.riemannianEDist_self]; exact hδ4,
    hx, Metric.mem_ball_self hr⟩, fun p hp => (hUV hp).1, fun p hp q hq => ⟨?_, ?_⟩,
    fun p hp => ?_⟩
  · have h := riemannianEDist_chart_symm_le g he (convex_ball c r) (fun y hy => (hball y hy).1)
      (hUV hp).2 (hUV hq).2 (a := τ * ‖L (e q - e p)‖) fun w hw => (hlow w hw _).2
    rw [e.left_inv (hUV hp).1, e.left_inv (hUV hq).1] at h
    refine h.trans_eq ?_
    rw [ENNReal.ofReal_mul τ.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm, edist_comm,
      edist_eq_enorm_sub, map_sub]
  · have hpq : Manifold.riemannianEDist (𝓡 n) p q < δ / 2 := by
      refine (Manifold.riemannianEDist_triangle (y := x)).trans_lt ?_
      rw [Manifold.riemannianEDist_comm]
      exact (ENNReal.add_lt_add hp.1 hq.1).trans_eq (by
        rw [← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_div_mul_left _ _ two_ne_zero ENNReal.ofNat_ne_top])
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    obtain ⟨γ, hγ0, hγ1, hγ, hγlen⟩ : ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
        ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) ∧
        Manifold.pathELength (𝓡 n) γ 0 1 < min (δ / 2) (a / τ) := by
      refine Manifold.exists_lt_of_riemannianEDist_lt (lt_min hpq ?_)
      rw [ENNReal.lt_div_iff_mul_lt (.inl (by simp [(one_pos.trans hτ).ne']))
        (.inl ENNReal.coe_ne_top), mul_comm]
      exact ha
    have hstay : MapsTo γ (Icc 0 1) V := fun t ht => hδV _ <| by
      have h1 : Manifold.riemannianEDist (𝓡 n) p (γ t) ≤ Manifold.pathELength (𝓡 n) γ 0 1 :=
        (Manifold.riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right ht.2)) hγ0 rfl
          ht.1).trans (Manifold.pathELength_mono le_rfl ht.2)
      calc Manifold.riemannianEDist (𝓡 n) x (γ t)
          ≤ Manifold.riemannianEDist (𝓡 n) x p + Manifold.riemannianEDist (𝓡 n) p (γ t) :=
            Manifold.riemannianEDist_triangle
        _ < δ / 4 + δ / 2 :=
            ENNReal.add_lt_add hp.1 (h1.trans_lt (hγlen.trans_le (min_le_left _ _)))
        _ ≤ δ / 2 + δ / 2 := by
            gcongr
            norm_num
        _ = δ := ENNReal.add_halves δ
    have hη : ContDiffOn ℝ 1 (fun t => L (e (γ t))) (Icc 0 1) := by
      refine L.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 ?_)
      exact ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) he)).of_le
        (by simp)).comp hγ fun t ht => (hstay ht).1
    have hlen := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hη zero_le_one
    rw [edist_comm, edist_eq_enorm_sub, ← hγ0, ← hγ1]
    refine hlen.trans ?_
    calc ∫⁻ t in Icc (0 : ℝ) 1, ‖derivWithin (fun t => L (e (γ t))) (Icc 0 1) t‖ₑ
        ≤ ∫⁻ t in Icc (0 : ℝ) 1, τ * ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) t 1‖ₑ := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
            (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
          have hm : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (e ∘ γ) (Icc 0 1) t =
              (mfderiv (𝓡 n) (𝓡 n) e (γ t)).comp
                (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) t) :=
            mfderiv_comp_mfderivWithin t (mdifferentiableAt_atlas he (hstay ht).1)
              ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
          rw [mfderivWithin_eq_fderivWithin] at hm
          have hd : derivWithin (fun t => L (e (γ t))) (Icc 0 1) t =
              L (mfderiv (𝓡 n) (𝓡 n) e (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) t 1)) := by
            rw [← fderivWithin_derivWithin]
            change fderivWithin ℝ (L ∘ (e ∘ γ)) (Icc 0 1) t 1 = _
            rw [L.comp_fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
              ContinuousLinearMap.comp_apply, hm]
            rfl
          rw [hd, ← ofReal_norm, Riemannian.enorm_tangentSpace_eq g]
          refine (ENNReal.ofReal_le_ofReal (hlow _ (hstay ht).2 _).1).trans_eq ?_
          rw [ENNReal.ofReal_mul τ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          congr 3
          exact chartMetric_apply_mfderiv g he (hstay ht).1 _ _
      _ = τ * Manifold.pathELength (𝓡 n) γ 0 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            Manifold.pathELength_eq_lintegral_mfderivWithin_Icc]
      _ ≤ τ * (a / τ) := mul_le_mul' le_rfl (hγlen.le.trans (min_le_right _ _))
      _ ≤ a := ENNReal.mul_div_le
  · obtain ⟨-, -, h1, h2⟩ := hball _ (hUV hp).2
    constructor
    · refine (ENNReal.ofReal_le_ofReal h1.le).trans_eq ?_
      rw [ENNReal.ofReal_mul τ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    · refine (ENNReal.ofReal_le_ofReal h2.le).trans_eq ?_
      rw [ENNReal.ofReal_mul τ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rfl

end Riemannian
