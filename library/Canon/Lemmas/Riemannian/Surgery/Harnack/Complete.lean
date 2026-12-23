/-
Hamilton's Harnack inequality on a complete manifold with bounded curvature.
-/
import Canon.Lemmas.Riemannian.Geodesic.DistanceSupport
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit
import Canon.Lemmas.Riemannian.Coordinate.CompNorm
import Canon.Lemmas.Riemannian.Surgery.Harnack.InitialTime
import Canon.Lemmas.Riemannian.Surgery.Harnack.MaximumPrinciple
import Canon.Lemmas.Riemannian.Surgery.Harnack.Trace
import Canon.Lemmas.Riemannian.Surgery.Harnack.TensorBounds
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime

/-!
# The Harnack inequality on a complete manifold

Along a flow with `|∇ᵏRm|² ≤ B`, `k ≤ 2`, of complete metrics the function
`1 + max (d - 1, 0)²` of the distance from a point has upper supports with bounded derivatives and
changes at most exponentially in time.

* `Riemannian.Global.exists_harnackBounds_of_isComplete`: so the maximum principle applies.
* `Riemannian.Global.isNonnegOperator_harnack_of_isComplete`: **the Harnack tensor of such a flow is
  nonnegative if the curvature operator is nonnegative at the first time.**
-/

open Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter TensorCalc
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The profile `r ↦ 1 + max (r - 1, 0)²` of the exhaustion. -/
noncomputable def exhaustionProfile (r : ℝ) : ℝ := 1 + max (r - 1) 0 ^ 2

theorem one_le_exhaustionProfile (r : ℝ) : 1 ≤ exhaustionProfile r :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem exhaustionProfile_le_pow_mul {r s c : ℝ} (hc : 1 ≤ c) (h : r ≤ c * s) :
    exhaustionProfile r ≤ c ^ 4 * exhaustionProfile s := by
  simp only [exhaustionProfile]
  set a := max (s - 1) 0
  have ha : 0 ≤ a := le_max_right _ _
  have hb : max (r - 1) 0 ≤ c * a + (c - 1) := max_le (by
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (s - 1) 0) (zero_le_one.trans hc)])
    (by nlinarith [mul_nonneg (zero_le_one.trans hc) ha])
  have h1 : max (r - 1) 0 ^ 2 ≤ (c * a + (c - 1)) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) hb 2
  nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans hc) (sub_nonneg.2 hc)) (sq_nonneg (a - 1)),
    mul_nonneg (sq_nonneg a) (add_nonneg (sq_nonneg (c ^ 2 - 1)) (sub_nonneg.2 hc)),
    add_nonneg (sq_nonneg (c ^ 2 - 1)) (sub_nonneg.2 hc)]

/-- The Ricci curvature is bounded below where `|Rm|` is bounded. -/
theorem ricciTensor_ge_of_derivSq_le (g : ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) {B : ℝ} {x : M}
    (hB : derivSq g 0 x ≤ B) (v : TangentSpace (𝓡 n) x) :
    -(n * √B) * g.inner x v v ≤ ricciTensor g x v v := by
  have hm := isMetricOn_chartG g x
  have hy := chartPt_mem (n := n) x
  have hpos : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos x v hv).le
  have e : chartG g x (chartPt x) v v = g.inner x v v := by
    show chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) v v = _
    rw [LocalModels.chartMetric_chartAt]
    rfl
  have hB0 : 0 ≤ B := (Coord.compSq_nonneg hm hy _).trans hB
  have h := Coord.sq_sum_le hm hy (Coord.ricComp (chartG g x))
    (fun _ : Fin 2 => (v : EuclideanSpace ℝ (Fin n)))
  simp only [Fin.prod_univ_two, Coord.sum_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Coord.ricComp, e] at h
  let w : EuclideanSpace ℝ (Fin n) := v
  have hr : ricciTensor g x v v = ∑ i, ∑ j, w i * w j * Coord.ric (chartG g x) i j (chartPt x) :=
    Coord.ricci_eq_sum_ric hm hy v v
  have hC : Coord.compSq (chartG g x) (Coord.ricComp (chartG g x)) (chartPt x) ≤
      ((n : ℝ) * √B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB0]
    exact (Coord.compSq_covIter_ricComp_le hm hy 0).trans
      (mul_le_mul_of_nonneg_left hB (sq_nonneg _))
  have h2 : ricciTensor g x v v ^ 2 ≤ (n * √B * g.inner x v v) ^ 2 := by
    rw [hr, mul_pow, sq (g.inner x v v)]
    exact h.trans (mul_le_mul_of_nonneg_right hC (mul_nonneg hpos hpos))
  linarith [(abs_le.1 (abs_le_of_sq_le_sq h2 (by positivity))).1]

/-- The distance from a point in a connected manifold. -/
noncomputable def distFrom (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (p x : M) : ℝ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  (riemannianEDist (𝓡 n) p x).toReal

section Connected

variable [PreconnectedSpace M]

theorem ofReal_distFrom (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (p x : M) :
    ENNReal.ofReal (distFrom g p x) =
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      riemannianEDist (𝓡 n) p x) :=
  ENNReal.ofReal_toReal (riemannianEDist_ne_top_of_preconnected g p x)

theorem continuous_distFrom (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (p : M) : Continuous (distFrom g p) := by
  refine continuous_of_lipschitz g fun a b => ?_
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hfin := riemannianEDist_ne_top_of_preconnected g
  rw [← ENNReal.ofReal_toReal (hfin a b)]
  refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  · rw [sub_le_iff_le_add', distFrom, distFrom, ← ENNReal.toReal_add (hfin p b) (hfin a b),
      riemannianEDist_comm (x := a) (y := b)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin p b, hfin b a⟩) riemannianEDist_triangle
  · rw [sub_le_iff_le_add', distFrom, distFrom, ← ENNReal.toReal_add (hfin p a) (hfin a b)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin p a, hfin a b⟩) riemannianEDist_triangle

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T B : ℝ}

/-- Distances at two times differ at most by an exponential factor. -/
theorem distFrom_le_exp_mul (hg : IsRicciFlowOn g (Icc 0 T))
    (hB : ∀ t ∈ Icc 0 T, ∀ x, derivSq (g t) 0 x ≤ B) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (p x : M) :
    distFrom (g s) p x ≤ Real.exp (n * √B * |t - s|) * distFrom (g t) p x := by
  set c := Real.exp (n * √B * |t - s|)
  have hc : 0 < c := Real.exp_pos _
  have h := riemannianEDist_le_mul_of_inner_le (g t) (g s) hc (fun z v => by
    refine (Shi.inner_le_exp_mul hg (fun r hr => hB r hr z) ht hs v).trans_eq ?_
    rw [← Real.exp_nat_mul, abs_sub_comm]
    push_cast
    ring_nf) p x
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le ENNReal.toReal_nonneg)).1 ?_
  rw [ENNReal.ofReal_mul hc.le]
  exact (ofReal_distFrom (g s) p x).trans_le (h.trans_eq
    (congrArg (ENNReal.ofReal c * ·) (ofReal_distFrom (g t) p x).symm))

variable [T2Space M]

/-- **A flow of complete metrics with bounded derivatives of the curvature has the bounds of the
maximum principle.** -/
theorem exists_harnackBounds_of_isComplete (hg : IsRicciFlowOn g (Icc 0 T))
    (hc : ∀ t ∈ Icc 0 T, IsComplete (g t))
    (hB : ∀ t ∈ Icc 0 T, ∀ x, ∀ k ≤ 2, derivSq (g t) k x ≤ B) (p : M) :
    ∃ K, HarnackBounds g T (fun t x => exhaustionProfile (distFrom (g t) p x)) K := by
  obtain ⟨K₀, hK₀, hbound⟩ := Coord.exists_harnackAdd_bounds n B T
  set κ := (n : ℝ) * √B
  have hκ : 0 ≤ κ := by positivity
  have hT : 0 ≤ T := by
    obtain ⟨a, ha, -⟩ := hg.nontrivial
    exact ha.1.trans ha.2
  set K := max K₀ (4 * κ + 2 * n + 2 * κ * 2 + 4)
  have hKK : K₀ ≤ K := le_max_left _ _
  have hK2 : 4 * κ + 2 * n + 2 * κ * 2 + 4 ≤ K := le_max_right _ _
  have hK : 0 ≤ K := hK₀.trans hKK
  refine ⟨K, hg, hK, fun _ _ x => one_le_exhaustionProfile _, fun t _ => ?_,
    fun s hs t ht x => ?_, fun C => ?_, fun t ht x => ?_, ?_, ?_, ?_⟩
  · exact continuous_const.add ((((continuous_distFrom _ p).sub continuous_const).max
      continuous_const).pow 2)
  · refine (exhaustionProfile_le_pow_mul (Real.one_le_exp (by positivity))
      (distFrom_le_exp_mul hg (fun r hr z => hB r hr z 0 (by norm_num)) hs ht p x)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (one_le_exhaustionProfile _))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hcont : Continuous fun x => exhaustionProfile (distFrom (g 0) p x) :=
      continuous_const.add ((((continuous_distFrom _ p).sub continuous_const).max
        continuous_const).pow 2)
    refine (isCompact_setOf_riemannianEDist_le (g 0) (hc 0 (left_mem_Icc.2 hT)) p
      (C + 1)).of_isClosed_subset (isClosed_le hcont continuous_const) fun x hx => ?_
    show _ ≤ ENNReal.ofReal (C + 1)
    rw [← ofReal_distFrom]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := le_max_left (distFrom (g 0) p x - 1) 0
    simp only [exhaustionProfile, mem_ofPred_eq] at hx
    nlinarith [sq_nonneg (max (distFrom (g 0) p x - 1) 0 - 1)]
  · set e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have htI := Ioc_subset_Icc_self ht
    set d := distFrom (g t) p x
    have hy : chartPt x ∈ e.target := chartPt_mem x
    have hex : e.symm (chartPt x) = x := e.left_inv (mem_chart_source _ x)
    rcases lt_or_ge d 1 with hd | hd
    · have hf : exhaustionProfile d = 1 := by
        simp [exhaustionProfile, max_eq_right (sub_nonpos.2 hd.le)]
      refine ⟨e.target ∩ e.symm ⁻¹' {z | distFrom (g t) p z < 1}, fun _ => 1,
        e.symm.isOpen_inter_preimage (isOpen_lt (continuous_distFrom _ p) continuous_const),
        ⟨hy, by simpa [hex] using hd⟩, inter_subset_left, contDiffOn_const, hf.symm,
        fun z hz => le_of_eq ?_, ?_, ?_⟩
      · have h1 : distFrom (g t) p (e.symm z) < 1 := hz.2
        simp only [exhaustionProfile]
        rw [max_eq_right (sub_nonpos.2 h1.le)]
        ring
      · rw [Coord.lap_const, hf, mul_one]
        exact hK
      · rw [Coord.gradInner_const_right]
        exact sq_nonneg _
    · have hball := isCompact_setOf_riemannianEDist_le (g t) (hc t htI) p d
      obtain ⟨σ, hσ, hσd, hle, hgrad, hlap⟩ := exists_distance_support (g t) (p := p) (x := x)
        (lt_of_lt_of_le one_pos hd) hκ (ofReal_distFrom (g t) p x).symm hball
        (fun z _ v => ricciTensor_ge_of_derivSq_le (g t) (hB t htI z 0 (by norm_num)) v)
      obtain ⟨V, hV, hVo, hyV⟩ := eventually_nhds_iff.1
        (hle.and (e.open_target.eventually_mem hy))
      set φ : ℝ → ℝ := fun r => 1 + (r - 1) ^ 2
      have hφ : ∀ r, HasDerivAt φ (2 * (r - 1)) r := fun r => by
        have h2 : HasDerivAt (fun z : ℝ => (z - 1) ^ 2) (2 * (r - 1)) r := by
          simpa [Pi.pow_def] using ((hasDerivAt_id' r).sub_const 1).fun_pow 2
        exact h2.const_add 1
      have hφ' : HasDerivAt (fun r : ℝ => 2 * (r - 1)) 2 (σ (chartPt x)) := by
        simpa using ((hasDerivAt_id (σ (chartPt x))).sub_const 1).const_mul 2
      have hσd' : σ (chartPt x) = d := hσd
      have hf : exhaustionProfile d = 1 + (d - 1) ^ 2 := by
        simp [exhaustionProfile, max_eq_left (sub_nonneg.2 hd)]
      have hdiff : DifferentiableAt ℝ σ (chartPt x) := hσ.differentiable (by simp) _
      refine ⟨V, φ ∘ σ, hVo, hyV, fun z hz => (hV z hz).2,
        ((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).comp hσ).contDiffOn,
        by rw [comp_apply, hσd', hf], fun z hz => ?_, ?_, ?_⟩
      · refine add_le_add le_rfl ?_
        have h1 : distFrom (g t) p (e.symm z) ≤ σ z := (hV z hz).1.2
        rcases le_total (distFrom (g t) p (e.symm z) - 1) 0 with h | h
        · rw [max_eq_right h, zero_pow two_ne_zero]
          exact sq_nonneg _
        · rw [max_eq_left h]
          exact pow_le_pow_left₀ h (by linarith) 2
      · rw [Coord.lap_comp (y := chartPt x) hVo hσ.contDiffOn hyV (Eventually.of_forall hφ) hφ', hσd', hf,
          show Coord.gradInner (chartG (g t) x) σ σ (chartPt x) = 1 from hgrad]
        have hl : Coord.lap (chartG (g t) x) σ (chartPt x) ≤ n + κ * d + 1 :=
          hlap.trans (add_le_add (add_le_add (div_le_self (Nat.cast_nonneg n) hd) le_rfl) le_rfl)
        nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.2 hd),
          mul_le_mul_of_nonneg_right hK2 (add_nonneg zero_le_one (sq_nonneg (d - 1))),
          mul_nonneg hκ (sq_nonneg (d - 2)), Nat.cast_nonneg (α := ℝ) n,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (d - 2)), sq_nonneg (d - 2),
          mul_nonneg hκ (sub_nonneg.2 hd)]
      · rw [Coord.gradInner_comp_left hdiff (hφ _), Coord.gradInner_comp_right hdiff (hφ _),
          show Coord.gradInner (chartG (g t) x) σ σ (chartPt x) = 1 from hgrad, hσd', hf]
        have h4 : (2 : ℝ) ≤ K := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [mul_le_mul h4 h4 zero_le_two hK, sq_nonneg (d - 1), sq_nonneg ((d - 1) ^ 2)]
  all_goals
    intro t ht x
    have htI := Ioc_subset_Icc_self ht
    have hG := hg.isFlowOn_chart (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
    obtain ⟨hlow, hup, hsh⟩ := hbound _ _ _ hG hg.ordConnected hg.nontrivial t htI _ (chartPt_mem x)
      (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (fun k hk => hB t htI x k hk)
    have hw := (Coord.isPosOperator_wedge_spaceTimeForm (isMetricOn_chartG (g t) x)
      (chartPt_mem x)).isNonnegOperator
  · exact hsh.trans hKK
  · rw [show harnackAdd g (Icc 0 T) K t x = fun b c p' q => harnackAdd g (Icc 0 T) K₀ t x b c p' q +
      (K - K₀) * wedge (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
        (Coord.spaceTimeForm (chartG (g t) x) (chartPt x)) b c p' q from
      funext fun b => funext fun c => funext fun p' => funext fun q => by
        rw [← harnackAdd_add, add_sub_cancel]]
    refine ⟨hlow.toIsOperator.add (hw.toIsOperator.smul _), fun U hU => ?_⟩
    rw [quadForm_add, quadForm_smul]
    exact add_nonneg (hlow.nonneg U hU) (mul_nonneg (sub_nonneg.2 hKK) (hw.nonneg U hU))
  · rw [show (fun b c p' q => -harnackAdd g (Icc 0 T) (-K) t x b c p' q) = fun b c p' q =>
      -harnackAdd g (Icc 0 T) (-K₀) t x b c p' q +
      (K - K₀) * wedge (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
        (Coord.spaceTimeForm (chartG (g t) x) (chartPt x)) b c p' q from
      funext fun b => funext fun c => funext fun p' => funext fun q => by
        rw [show -K = -K₀ + -(K - K₀) by ring, harnackAdd_add]; ring]
    refine ⟨hup.toIsOperator.add (hw.toIsOperator.smul _), fun U hU => ?_⟩
    rw [quadForm_add, quadForm_smul]
    exact add_nonneg (hup.nonneg U hU) (mul_nonneg (sub_nonneg.2 hKK) (hw.nonneg U hU))

end Connected

variable [T2Space M] [PreconnectedSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T B : ℝ}

/-- **Hamilton's Harnack inequality on a complete manifold**: along a flow with bounded curvature
and derivatives, if the curvature operator is nonnegative at the first time, the Harnack tensor is
nonnegative at all times. -/
theorem isNonnegOperator_harnack_of_isComplete (hg : IsRicciFlowOn g (Icc 0 T))
    (hc : ∀ t ∈ Icc 0 T, IsComplete (g t))
    (hB : ∀ t ∈ Icc 0 T, ∀ x, ∀ k ≤ 2, derivSq (g t) k x ≤ B)
    (h0 : ∀ x, IsNonnegOperator (curvatureOperator (g 0) x)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    IsNonnegOperator (harnackAdd g (Icc 0 T) 0 t x) :=
  let ⟨_, hK⟩ := exists_harnackBounds_of_isComplete hg hc hB x
  isNonnegOperator_harnack hK
    (fun y => isNonnegOperator_harnackAdd_zero hg (left_mem_Icc.2 (ht.1.trans ht.2)) (h0 y)) ht x

end Global

end Riemannian
