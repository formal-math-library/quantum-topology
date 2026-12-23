/-
No almost conical points with a long backward flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.TensorConvergence
import Canon.Lemmas.Riemannian.Elliptisation.Spherical.DevelopingChart
import Canon.Lemmas.Riemannian.Geometrisation.DefectHistory
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.HyperbolicBall
import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Immersion
import Canon.Lemmas.Riemannian.PositiveRicci.ChartLimit
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.Surgery.Compactness.LocalLimit
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.ConeExclusion
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeSmooth.Limit

/-!
# The blow-up at an almost conical point

A point `z` with `R = P` has, on the scale `P`, a backward flow with bounded derivatives and
`Ric ≥ -η`.  If in addition the half squared distance from some point is, up to `η`, quadratic
along the geodesics near `z`, then `η` is bounded below: in a limit the metric would be the Hessian
of a function at the last time of a flow with `Ric ≥ 0`, so that `R ≤ 0`.

* `Riemannian.Coord.exists_not_almost_quadratic`: the statement in coordinates.
* `Riemannian.Surgery.exists_not_conical`: the statement on a manifold.
-/

open scoped Manifold ContDiff Topology Matrix
open Bundle Set Filter Metric
open SmoothConvergence (TendstoNear)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian

open Coord (Space Form)

universe u

namespace Coord

variable {n : ℕ} {G : ℝ → Space n → Form n} {I : Set ℝ} {U V : Set (Space n)}

/-- A flow restricted to a smaller open set. -/
theorem IsFlowOn.mono_set (hG : IsFlowOn G I U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsFlowOn G I V where
  isMetricOn t := ⟨hV, (hG.isMetricOn t).contDiffOn.mono hVU, (hG.isMetricOn t).symm,
    fun y hy => (hG.isMetricOn t).pos y (hVU hy)⟩
  contDiffOn := hG.contDiffOn.mono (prod_mono subset_rfl hVU)
  hasDerivWithinAt t ht y hy i j := hG.hasDerivWithinAt t ht y (hVU hy) i j

/-- Equibounded and equi-Lipschitz functions have a subsequence that converges uniformly on a
compact set. -/
theorem exists_subseq_tendstoUniformlyOn_of_lipschitz {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {F : ℕ → X → ℝ} {A : ℝ}
    (hb : ∀ k, ∀ y ∈ K, |F k y| ≤ A)
    (hl : ∀ k, ∀ y ∈ K, ∀ z ∈ K, |F k y - F k z| ≤ A * dist y z) :
    ∃ (φ : ℕ → ℕ) (f : X → ℝ), StrictMono φ ∧ ContinuousOn f K ∧
      TendstoUniformlyOn (fun k => F (φ k)) f atTop K := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hc : ∀ k, ContinuousOn (F k) K := fun k => by
    refine (LipschitzOnWith.of_dist_le_mul (K := A.toNNReal) fun y hy z hz => ?_).continuousOn
    rw [Real.dist_eq]
    exact (hl k y hy z hz).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal A) dist_nonneg)
  let Fn : ℕ → BoundedContinuousFunction K ℝ := fun k => BoundedContinuousFunction.mkOfCompact
    ⟨fun y : K => F k y, continuousOn_iff_continuous_domRestrict.1 (hc k)⟩
  have hcomp : IsCompact (closure (range Fn)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-A) A) isCompact_Icc (range Fn) ?_ ?_
    · rintro h y ⟨k, rfl⟩
      exact abs_le.1 (hb k y y.2)
    · refine UniformEquicontinuous.equicontinuous
        (Metric.uniformEquicontinuous_iff.2 fun ε hε => ?_)
      refine ⟨ε / (|A| + 1), by positivity, ?_⟩
      rintro y z hyz ⟨_, k, rfl⟩
      show dist (F k y) (F k z) < ε
      rw [Real.dist_eq]
      refine (hl k y y.2 z z.2).trans_lt ?_
      calc A * dist (y : X) z ≤ (|A| + 1) * dist (y : X) z :=
            mul_le_mul_of_nonneg_right ((le_abs_self A).trans (by linarith)) dist_nonneg
        _ < (|A| + 1) * (ε / (|A| + 1)) := mul_lt_mul_of_pos_left hyz (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨f, -, φ, hφ, hf⟩ := hcomp.tendsto_subseq fun k => subset_closure (mem_range_self k)
  refine ⟨φ, Function.extend Subtype.val f 0, hφ, ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun y => ?_)
    exact (Subtype.val_injective.extend_apply f 0 y).symm
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hf ε hε] with k hk y hy
    rw [show Function.extend Subtype.val (⇑f) 0 y = f ⟨y, hy⟩ from
      Subtype.val_injective.extend_apply f 0 ⟨y, hy⟩, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (f := Fn (φ k)) (g := f) ⟨y, hy⟩).trans_lt hk

/-- A function that is quadratic along geodesics has the metric as its Hessian. -/
theorem hess_eq_gram_of_isQuadratic {g : Space n → Form n} {f : Space n → ℝ}
    (hq : IsQuadraticAlongGeodesics g V f) (hg : IsMetricOn g V) (hf : ContinuousOn f V)
    {z : Space n} (hz : z ∈ V) (i j : Fin n) : hess g f i j z = gram g z i j := by
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((((hq.contDiffOn hg hf).contDiffAt (hg.isOpen.mem_nhds hz)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e : pd i (pd j f) z = fderiv ℝ (fderiv ℝ f) z (vec i) (vec j) := by
    have h := h2.clm_apply (hasFDerivAt_const (vec j) z)
    show fderiv ℝ (fun y => fderiv ℝ f y (vec j)) z (vec i) = _
    rw [h.fderiv]
    simp
  have hΓ : fderiv ℝ f z (christoffel g z (vec i) (vec j)) =
      ∑ k, gamma g k i j z * pd k f z := by
    conv_lhs => rw [← sum_smul_vec (christoffel g z (vec i) (vec j))]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  show pd i (pd j f) z - ∑ k, gamma g k i j z * pd k f z = _
  rw [e, hq.fderiv_fderiv hg hf hz, hΓ, add_sub_cancel_right]
  rfl

/-- **No almost cone at the last time, in coordinates.** -/
theorem exists_not_almost_quadratic (τ ρ A : ℝ) (hτ : 0 < τ) (hρ : 0 < ρ) (B c : ℕ → ℝ) :
    ∃ η > (0 : ℝ), ∀ (G : ℝ → Space 3 → Form 3) (F : Space 3 → ℝ),
      IsFlowOn G (Icc (-τ) 0) (Metric.ball 0 ρ) →
      (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ v : Space 3, 1 / 2 * ‖v‖ ^ 2 ≤ G 0 y v v) →
      (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ k, ‖iteratedFDeriv ℝ k (G 0) y‖ ≤ c k) →
      (∀ t ∈ Icc (-τ) 0, ∀ y ∈ Metric.ball (0 : Space 3) ρ,
        (ricMatrix (G t) y + η • gram (G t) y).PosSemidef ∧ ∀ m, derivSq (G t) m y ≤ B m) →
      scal (G 0) 0 = 1 → (∀ y ∈ Metric.ball (0 : Space 3) ρ, |F y| ≤ A) →
      (∀ y ∈ Metric.ball (0 : Space 3) ρ, ∀ z ∈ Metric.ball (0 : Space 3) ρ,
        |F y - F z| ≤ A * dist y z) →
      (∀ c J, IsGeodesicOn (G 0) (Metric.ball 0 ρ) c J → IsPreconnected J →
        Icc (0 : ℝ) 1 ⊆ J → ∀ t ∈ Icc (0 : ℝ) 1, |F (c t) - ((1 - t) * F (c 0) + t * F (c 1) -
          t * (1 - t) / 2 * G 0 (c 0) (deriv c 0) (deriv c 0))| ≤ η) → False := by
  by_contra hcon
  push Not at hcon
  choose G F hG hlo hb hR hs hFb hFl hq _ using
    fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  set U := Metric.ball (0 : Space 3) ρ
  have hI : (Icc (-τ) (0 : ℝ)).OrdConnected := ordConnected_Icc
  have hI' : (Icc (-τ) (0 : ℝ)).Nontrivial := nontrivial_of_mem_mem_ne
    (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith : -τ ≠ 0)
  have h0I : (0 : ℝ) ∈ Icc (-τ) 0 := right_mem_Icc.2 (by linarith)
  obtain ⟨φ, H, hφ, hH, hu⟩ := IsFlowOn.exists_subseq_tendsto (G := G) hI hI' Metric.isOpen_ball
    (fun b T _ hsub => Eventually.of_forall fun k => (hG k).mono hsub) h0I
    (fun K hKU _ => ⟨1 / 2, by norm_num,
      Eventually.of_forall fun k y hy v => hlo k y (hKU hy) v⟩)
    (fun K hKU _ l => ⟨c l, Eventually.of_forall fun k y hy => hb k y (hKU hy) l⟩)
    (fun b T hsub K hKU _ m => ⟨((3 : ℕ) : ℝ) ^ 2 * B m, Eventually.of_forall fun k t ht y hy =>
      (compSq_covIter_ricComp_le ((hG k).isMetricOn t) (hKU hy) m).trans
        (mul_le_mul_of_nonneg_left ((hR k t (hsub ht) y (hKU hy)).2 m) (sq_nonneg _))⟩)
  have hGm : ∀ t, ∀ᶠ k in atTop, IsMetricOn (G (φ k) t) U :=
    fun t => Eventually.of_forall fun k => (hG (φ k)).isMetricOn t
  have hnear : ∀ t ∈ Icc (-τ) 0, ∀ y ∈ U,
      TendstoNear atTop (fun k => G (φ k) t) (H t) y := fun t ht y hy => by
    obtain ⟨hnear, -⟩ := SmoothLimit.tendstoNear_slices hI hI' Metric.isOpen_ball
      (fun b T _ hsub => Eventually.of_forall fun k =>
        ((hG (φ k)).mono hsub).contDiffOn)
      (fun s _ => (hH.isMetricOn s).contDiffOn)
      (fun l => (SmoothLimit.contDiffOn_iteratedFDeriv_slice (uniqueDiffOn_Icc (by linarith))
        Metric.isOpen_ball hH.contDiffOn l).continuousOn) hu ht hy
    exact hnear.comp_tendsto (σ := fun k => (k, t)) (Tendsto.prodMk tendsto_id
      (tendsto_const_pure.mono_right (pure_le_nhdsWithin ht))) (Eventually.of_forall fun _ => rfl)
  have hη : Tendsto (fun k => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  -- `Ric ≥ 0` in the limit
  have hpos : ∀ t ∈ Icc (-τ) 0, (ricMatrix (H t) 0).PosSemidef := fun t ht => by
    have h0 : (0 : Space 3) ∈ U := Metric.mem_ball_self hρ
    have hgram : ∀ i j, Tendsto (fun k => gram (G (φ k) t) 0 i j) atTop
        (𝓝 (gram (H t) 0 i j)) := fun i j =>
      (tendstoNear_gram (hnear t ht 0 h0) i j).tendsto_apply
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.2 (isSymm_ricMatrix (hH.isMetricOn t) h0)) fun v => ?_
    refine ge_of_tendsto (x := atTop) (f := fun k => star v ⬝ᵥ
      ((ricMatrix (G (φ k) t) 0 + (1 / ((φ k : ℝ) + 1)) • gram (G (φ k) t) 0) *ᵥ v)) ?_
      (Eventually.of_forall fun k => (hR (φ k) t ht 0 h0).1.dotProduct_mulVec_nonneg v)
    simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ricMatrix, Matrix.of_apply]
    refine tendsto_finsetSum _ fun i _ =>
      (tendsto_finsetSum _ fun j _ => Tendsto.mul_const _ ?_).const_mul _
    have hric : Tendsto (fun k => ric (G (φ k) t) i j 0) atTop (𝓝 (ric (H t) i j 0)) :=
      tendsto_finsetSum _ fun m _ => (tendstoNear_riem (hnear t ht 0 h0) (hGm t)
        (hH.isMetricOn t) h0 m i j m).tendsto_apply
    simpa using hric.add (hη.mul (hgram i j))
  -- the limit has `R = 1`
  have hs1 : scal (H 0) 0 = 1 :=
    tendsto_nhds_unique (tendstoNear_scal (hnear 0 h0I 0 (Metric.mem_ball_self hρ)) (hGm 0)
      (hH.isMetricOn 0) (Metric.mem_ball_self hρ)).tendsto_apply (by simp only [hs]; exact tendsto_const_nhds)
  -- the limit function on a smaller ball
  set V := Metric.ball (0 : Space 3) (ρ / 2)
  set K₀ := Metric.closedBall (0 : Space 3) (ρ / 2)
  have hVK : V ⊆ K₀ := Metric.ball_subset_closedBall
  have hKU : K₀ ⊆ U := Metric.closedBall_subset_ball (by linarith)
  have hVU : V ⊆ U := hVK.trans hKU
  obtain ⟨ψ, f, hψ, hfc, hfu⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitz
    (ProperSpace.isCompact_closedBall (0 : Space 3) (ρ / 2)) (F := fun k => F (φ k)) (A := A)
    (fun k y hy => hFb (φ k) y (hKU hy)) fun k y hy z hz => hFl (φ k) y (hKU hy) z (hKU hz)
  have hg0 : IsMetricOn (H 0) V := ((hH.mono_set Metric.isOpen_ball hVU).isMetricOn 0)
  have hquad : IsQuadraticAlongGeodesics (H 0) V f := by
    refine IsQuadraticAlongGeodesics.of_tendsto (l := atTop)
      (G := fun k => G (φ (ψ k)) 0) (F := fun k => F (φ (ψ k))) hg0
      (Eventually.of_forall fun k => ((hG _).mono_set Metric.isOpen_ball hVU).isMetricOn 0)
      (fun K hK hKc => ?_) (fun y hy => ?_)
      (fun K hK _ => hfu.mono (hK.trans hVK)) (hfc.mono hVK) fun ε hε => ?_
    · simp only [funext (christoffelCLM_eq_sum _)]
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      set S := ∑ a, ∑ b, ∑ d, ‖bilinBasis (n := 3) a b d‖ + 1
      have hS : 0 < S := by positivity
      have hu1 : ∀ a b d, ∀ᶠ k in atTop, ∀ z ∈ K,
          dist (gamma (H 0) a b d z) (gamma (G (φ (ψ k)) 0) a b d z) < ε / S := fun a b d => by
        have hloc : TendstoLocallyUniformlyOn (fun k => gamma (G (φ (ψ k)) 0) a b d)
            (gamma (H 0) a b d) atTop V := by
          refine Metric.tendstoLocallyUniformlyOn_iff.2 fun δ hδ z hz => ?_
          obtain ⟨W, hW, hzW, -, -, hd⟩ := tendstoNear_gamma (hnear 0 h0I z (hVU hz)) (hGm 0)
            (hH.isMetricOn 0) (hVU hz) a b d
          refine ⟨W, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hzW), ?_⟩
          filter_upwards [hψ.tendsto_atTop.eventually (hd 0 0 le_rfl δ hδ)] with k hk w hw
          rw [dist_eq_norm, norm_sub_rev]
          simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using hk w hw
        exact Metric.tendstoUniformlyOn_iff.1
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).1 hloc K hK hKc) _
          (div_pos hε hS)
      filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b =>
        eventually_all.2 fun d => hu1 a b d] with k hk z hz
      rw [dist_eq_norm, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib, ← sub_smul]
      calc ‖∑ a, ∑ b, ∑ d, (gamma (H 0) a b d z - gamma (G (φ (ψ k)) 0) a b d z) • bilinBasis a b d‖
          ≤ ∑ a, ∑ b, ∑ d, ε / S * ‖bilinBasis (n := 3) a b d‖ := by
            refine norm_sum_le_of_le _ fun a _ => norm_sum_le_of_le _ fun b _ =>
              norm_sum_le_of_le _ fun d _ => (norm_smul_le _ _).trans
                (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            rw [← dist_eq_norm]
            exact (hk a b d z hz).le
        _ = ε / S * (S - 1) := by simp only [S, add_sub_cancel_right, Finset.mul_sum]
        _ < ε / S * S := mul_lt_mul_of_pos_left (by linarith) (div_pos hε hS)
        _ = ε := div_mul_cancel₀ _ hS.ne'
    · exact (hnear 0 h0I y (hVU hy)).tendsto_apply.comp hψ.tendsto_atTop
    · filter_upwards [(hη.comp hψ.tendsto_atTop).eventually (ge_mem_nhds hε)]
        with k hk γ J hγ hJ hJ1 t ht
      exact (hq (φ (ψ k)) γ J ⟨hγ.isOpen, fun s hs => hVU (hγ.mem s hs), hγ.hasDerivAt,
        hγ.hasDerivAt_deriv⟩ hJ hJ1 t ht).trans hk
  have h := (hH.mono_set Metric.isOpen_ball hVU).scal_nonpos_of_hess_eq_gram (by linarith : -τ < 0)
    (Metric.mem_ball_self (half_pos hρ)) hpos (hquad.contDiffOn hg0 (hfc.mono hVK))
    fun z hz i j => hess_eq_gram_of_isQuadratic hquad hg0 (hfc.mono hVK) hz i j
  linarith

end Coord

namespace Surgery

/-- At `z` every immersed piece of the ball of radius `P^(-1/2)` carries a flow for the time
`τ / P` back, with `Ric ≥ -η P` and derivative bounds at scale `P`. -/
def HasBackwardFlowAt {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    (z : M) (P τ η : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ (χ : Space 3 → M) (U : Set (Space 3)), IsOpen U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ U →
    (∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) χ y)) →
    MapsTo χ U (Metric.ball z (1 / √P)) →
    ∃ G, Coord.IsFlowOn G (Icc (-(τ / P)) 0) U ∧ (∀ y ∈ U, G 0 y = pullback g χ y) ∧
      ∀ t ∈ Icc (-(τ / P)) 0, ∀ y ∈ U,
        (Coord.ricMatrix (G t) y + (η * P) • Coord.gram (G t) y).PosSemidef ∧
        ∀ m, Coord.derivSq (G t) m y ≤ B m * P ^ (m + 2)

variable {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {z : M} {P τ η : ℝ} {B : ℕ → ℝ}

/-- A backward flow bounds the derivatives of the curvature at the time zero. -/
theorem HasBackwardFlowAt.derivSq_le (hF : HasBackwardFlowAt g z P τ η B) (hP : 0 < P)
    (hτ : 0 ≤ τ) (m : ℕ) {x : M} (hx : x ∈ Metric.ball z (1 / √P)) :
    Global.derivSq g m x ≤ B m * P ^ (m + 2) := by
  set e := chartAt (Space 3) x
  have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ x
  set U := e.target ∩ e.symm ⁻¹' Metric.ball z (1 / √P)
  have hU : IsOpen U := e.isOpen_inter_preimage_symm Metric.isOpen_ball
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hyU : e x ∈ U :=
    ⟨e.map_source hxe, show e.symm (e x) ∈ Metric.ball z (1 / √P) by rwa [e.left_inv hxe]⟩
  have hmg := isMetricOn_chartMetric g he
  have hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e.symm y) := fun y hy => by
    refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun hne => ?_
    refine (hmg.pos y hy.1 v hne).ne' ?_
    show g.inner (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y v) = 0
    rw [hv]
    simp
  obtain ⟨G, hG, hG0, hb⟩ := hF e.symm U hU
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) he)).mono
      inter_subset_left) hinj fun y hy => hy.2
  have hp : PullsBackNear (G 0) (chartMetric g.inner e) id (e x) := by
    filter_upwards [hU.mem_nhds hyU] with y hy u v
    simp only [fderiv_id, ContinuousLinearMap.id_apply, id_eq, hG0 y hy]
    rfl
  have h0 : (0 : ℝ) ∈ Icc (-(τ / P)) 0 :=
    ⟨neg_nonpos.2 (div_nonneg hτ hP.le), le_rfl⟩
  refine le_of_eq_of_le ?_ ((hb 0 h0 (e x) hyU).2 m)
  rw [Global.derivSq_eq g he hxe m]
  exact (Coord.derivSq_pullback (hG.isMetricOn 0) hmg hyU (τ := id) hyU.1 contDiffAt_id hp
    m).symm

/-- A flow on the scale `P` seen on the scale one: the time zero is multiplied by `P`, and the
bounds lose their powers of `P`. -/
theorem exists_scaled_flow {n : ℕ} {G : ℝ → Space n → Form n} {U : Set (Space n)} (hP : 0 < P)
    (hG : Coord.IsFlowOn G (Icc (-(τ / P)) 0) U)
    (hb : ∀ t ∈ Icc (-(τ / P)) 0, ∀ y ∈ U,
      (Coord.ricMatrix (G t) y + (η * P) • Coord.gram (G t) y).PosSemidef ∧
        ∀ m, Coord.derivSq (G t) m y ≤ B m * P ^ (m + 2)) :
    ∃ H : ℝ → Space n → Form n, Coord.IsFlowOn H (Icc (-τ) 0) U ∧ H 0 = (fun y => P • G 0 y) ∧
      ∀ t ∈ Icc (-τ) 0, ∀ y ∈ U, (Coord.ricMatrix (H t) y + η • Coord.gram (H t) y).PosSemidef ∧
        ∀ m, Coord.derivSq (H t) m y ≤ B m := by
  have hcP : (0 : ℝ) < P⁻¹ := inv_pos.2 hP
  have hJ : ∀ t ∈ Icc (-τ) 0, P⁻¹ * t ∈ Icc (-(τ / P)) 0 := fun t ht =>
    ⟨by rw [div_eq_inv_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left ht.1 hcP.le,
      mul_nonpos_of_nonneg_of_nonpos hcP.le ht.2⟩
  refine ⟨fun t y => (P⁻¹)⁻¹ • G (P⁻¹ * t) y, hG.scale hcP hJ, by simp, fun t ht y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hb _ (hJ t ht) y hy
  simp only [inv_inv]
  refine ⟨?_, fun m => ?_⟩
  · convert h1 using 1
    ext i j
    simp only [Coord.ricMatrix, Coord.gram, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_apply, smul_eq_mul]
    rw [show Coord.ric (fun y => P • G (P⁻¹ * t) y) i j y = Coord.ric (G (P⁻¹ * t)) i j y from
      (hG.isMetricOn _).ricci_const_smul hy hP _ _]
    ring
  · rw [Coord.derivSq_smul hP (hG.isMetricOn _) hy, inv_mul_le_iff₀ (pow_pos hP _),
      show P ^ (2 + m) * B m = B m * P ^ (m + 2) by rw [mul_comm, add_comm]]
    exact h2 m

omit [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] in
/-- The interpolation law of squared distances at three points of a segment of length `L`, divided
by the length. -/
theorem abs_half_sq_dist_interp_le {x b w p : M} {t L : ℝ} (hP : 0 < P) (hη : 0 ≤ η)
    (hL : 0 ≤ L) (hxb : dist x b = t * L) (hbw : dist b w = (1 - t) * L) (hxw : dist x w = L)
    (h : |dist x w * dist p b ^ 2 - dist b w * dist p x ^ 2 - dist x b * dist p w ^ 2 +
      dist x b * dist b w * dist x w| ≤ η / P * dist x w) :
    |P * dist p b ^ 2 / 2 - ((1 - t) * (P * dist p x ^ 2 / 2) + t * (P * dist p w ^ 2 / 2) -
      t * (1 - t) / 2 * (P * L ^ 2))| ≤ η := by
  set X := dist p b ^ 2 - (1 - t) * dist p x ^ 2 - t * dist p w ^ 2 + t * (1 - t) * L ^ 2 with hX
  rw [show P * dist p b ^ 2 / 2 - ((1 - t) * (P * dist p x ^ 2 / 2) +
    t * (P * dist p w ^ 2 / 2) - t * (1 - t) / 2 * (P * L ^ 2)) = P / 2 * X by
      simp only [hX]; ring, abs_mul, abs_of_pos (half_pos hP)]
  suffices hX' : |X| ≤ η / P by
    calc P / 2 * |X| ≤ P / 2 * (η / P) := mul_le_mul_of_nonneg_left hX' (half_pos hP).le
      _ = η / 2 := by field_simp
      _ ≤ η := half_le_self hη
  rcases eq_or_lt_of_le hL with h0 | h0
  · obtain rfl : x = b := dist_eq_zero.1 (by rw [hxb, ← h0, mul_zero])
    obtain rfl : x = w := dist_eq_zero.1 (by rw [hxw, ← h0])
    rw [hX, ← h0]
    ring_nf
    rw [abs_zero]
    positivity
  · rw [hxw, hxb, hbw] at h
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ h) h0
    rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, hX]
    ring_nf

/-- Distances of the metric multiplied by `c`. -/
theorem riemannianEDist_scaleMetric {n : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (Space n) N] [IsManifold (𝓡 n) ∞ N]
    (k : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x))
    {c : ℝ} (hc : 0 < c) (x y : N) :
    (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) :=
      ⟨(scaleMetric k c).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y) = ENNReal.ofReal √c *
      (letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨k.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y) := by
  have h2 : (√c) ^ 2 = c := Real.sq_sqrt hc.le
  refine le_antisymm (riemannianEDist_le_mul_of_inner_le k (scaleMetric k c) (Real.sqrt_pos.2 hc)
    (fun p v => by rw [scaleMetric_inner hc, h2]) x y) ?_
  refine le_trans (mul_le_mul_right (riemannianEDist_le_mul_of_inner_le (scaleMetric k c) k
    (inv_pos.2 (Real.sqrt_pos.2 hc)) (fun p v => ?_) x y) _) ?_
  · rw [scaleMetric_inner hc, inv_pow, h2, inv_mul_cancel_left₀ hc.ne']
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg c),
      mul_inv_cancel₀ (Real.sqrt_pos.2 hc).ne', ENNReal.ofReal_one, one_mul]

/-- **No almost conical points with a long backward flow.**  There is `η > 0` such that no point
`z` with `R = P` that has a backward flow for the time `τ / P` with `Ric ≥ -η P` has its half
squared distance from a point `p` at distance at most `Λ / √P` quadratic up to `η` along the short
segments near `z`. -/
theorem exists_not_conical (τ Λ r : ℝ) (B : ℕ → ℝ) (hτ : 0 < τ) (hr : 0 < r) :
    ∃ η > (0 : ℝ), ∀ {M : Type u} [MetricSpace M] [ProperSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
        ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
      ∀ {z p : M} {P : ℝ}, 0 < P → Global.scal g z = P → dist p z * √P ≤ Λ →
        HasBackwardFlowAt g z P τ η B →
        (∀ (χ : Space 3 → M) (U : Set (Space 3)), IsOpen U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ U →
          (∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) χ y)) →
          MapsTo χ U (Metric.ball z (r / √P)) → ∀ c J, IsGeodesicOn (pullback g χ) U c J →
            IsPreconnected J → Icc (0 : ℝ) 1 ⊆ J → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
              dist (χ (c s)) (χ (c t)) =
                |s - t| * √(pullback g χ (c 0) (deriv c 0) (deriv c 0))) →
        (∀ x ∈ Metric.ball z (r / √P), ∀ w ∈ Metric.ball z (r / √P),
          ∀ b ∈ Metric.ball z (r / √P), dist x b + dist b w = dist x w →
          |dist x w * dist p b ^ 2 - dist b w * dist p x ^ 2 - dist x b * dist p w ^ 2 +
              dist x b * dist b w * dist x w| ≤ η / P * dist x w) → False := by
  obtain ⟨c₀, hc₀, hbd⟩ := exists_isNormalMapOn_bounds 3
  obtain ⟨ρ, hρ, hρr, hρ1, hρB⟩ : ∃ ρ > 0, ρ ≤ r ∧ ρ ≤ 1 ∧ B 0 * ρ ^ 4 ≤ c₀ := by
    have hB : 0 < |B 0| + 1 := by positivity
    refine ⟨min (min r 1) (c₀ / (|B 0| + 1)), lt_min (lt_min hr one_pos) (div_pos hc₀ hB),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    set ρ := min (min r 1) (c₀ / (|B 0| + 1))
    have h0 : 0 < ρ := lt_min (lt_min hr one_pos) (div_pos hc₀ hB)
    have h4 : ρ ^ 4 ≤ ρ := pow_le_of_le_one h0.le
      ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
    calc B 0 * ρ ^ 4 ≤ (|B 0| + 1) * ρ ^ 4 :=
          mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (pow_nonneg h0.le 4)
      _ ≤ (|B 0| + 1) * (c₀ / (|B 0| + 1)) :=
          mul_le_mul_of_nonneg_left (h4.trans (min_le_right _ _)) hB.le
      _ = c₀ := mul_div_cancel₀ _ hB.ne'
  obtain ⟨c, hc⟩ := hbd ρ B hρB
  set A := max ((|Λ| + ρ) ^ 2 / 2) (2 * (|Λ| + ρ))
  obtain ⟨η, hη, hno⟩ := Coord.exists_not_almost_quadratic τ ρ A hτ hρ B c
  refine ⟨η, hη, fun {M} _ _ _ _ {g} hd {z p P} hP hz hΛ hflow hmin hlaw => ?_⟩
  have hsP : 0 < √P := Real.sqrt_pos.2 hP
  set h := scaleMetric g P with hh
  have hdist : ∀ x y : M, (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
      ⟨h.toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 3) x y) = ENNReal.ofReal (√P * dist x y) := fun x y => by
    rw [hh, riemannianEDist_scaleMetric g hP x y, hd x y, ENNReal.ofReal_mul (Real.sqrt_nonneg P)]
  obtain ⟨ψ, hψ⟩ := exists_isNormalMapOn h z (r := ρ) (by
    have e : {y | (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨h.toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 3) z y) ≤ ENNReal.ofReal ρ} =
        Metric.closedBall z (ρ / √P) := Set.ext fun y => by
      rw [Set.mem_ofPred_eq, hdist, ENNReal.ofReal_le_ofReal_iff hρ.le, Metric.mem_closedBall',
        le_div_iff₀' hsP]
    show IsCompact {y | (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨h.toRiemannianMetric⟩
        Manifold.riemannianEDist (𝓡 3) z y) ≤ ENNReal.ofReal ρ}
    rw [e]
    exact ProperSpace.isCompact_closedBall z _)
  set U := Metric.ball (0 : Space 3) ρ
  obtain ⟨-, hgeom⟩ := hc h z ψ hψ fun m x hx => by
    rw [hdist, ENNReal.ofReal_lt_ofReal_iff hρ] at hx
    rw [hh, Global.derivSq_scaleMetric hP, inv_mul_le_iff₀ (pow_pos hP _)]
    refine (hflow.derivSq_le hP hτ.le m ?_).trans_eq (by rw [mul_comm, add_comm])
    rw [Metric.mem_ball', lt_div_iff₀' hsP]
    exact hx.trans_le hρ1
  have hzd : ∀ y ∈ U, √P * dist z (ψ y) ≤ ‖y‖ := fun y hy =>
    (ENNReal.ofReal_le_ofReal_iff (norm_nonneg y)).1 ((hdist z (ψ y)).symm.trans_le
      (hψ.riemannianEDist_le hy))
  have hmaps : ∀ s, ρ ≤ s → MapsTo ψ U (Metric.ball z (s / √P)) := fun s hs y hy => by
    rw [Metric.mem_ball', lt_div_iff₀' hsP]
    exact (hzd y hy).trans_lt ((mem_ball_zero_iff.1 hy).trans_le hs)
  have hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) ψ y) := fun y hy => (hgeom y hy).1
  obtain ⟨G, hG, hG0, hGb⟩ :=
    hflow ψ U Metric.isOpen_ball hψ.contMDiffOn hinj (hmaps 1 hρ1)
  obtain ⟨H, hHflow, hH0', hRic⟩ := exists_scaled_flow hP hG hGb
  -- at the time zero the scaled flow is the pulled back scaled metric
  have hH0 : EqOn (H 0) (fun y : Space 3 => comapForm ψ h y) U := fun y hy => by
    simp only [hH0', hG0 y hy]
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp only [smul_apply, smul_eq_mul, pullback, comapForm]
    exact (scaleMetric_inner (g := g) hP (ψ y) _ _).symm
  have hlow : ∀ y ∈ U, ∀ v : Space 3, 1 / 2 * ‖v‖ ^ 2 ≤ H 0 y v v := fun y hy v => by
    rw [hH0 hy]
    exact ((hgeom y hy).2.1 v).1
  have hsum : ∀ y ∈ U, ∀ k, ‖iteratedFDeriv ℝ k (H 0) y‖ ≤ c k := fun y hy k => by
    rw [((hH0.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy)).iteratedFDeriv ℝ k).eq_of_nhds]
    exact ((hgeom y hy).2.2 k).1
  have hscal : Coord.scal (H 0) 0 = 1 := by
    have h0 : (0 : Space 3) ∈ U := Metric.mem_ball_self hρ
    obtain ⟨hτ', hp⟩ := hψ.pullsBackNear_chart h0
    have he := chart_mem_atlas (Space 3) (ψ 0)
    have hs := mem_chart_source (Space 3) (ψ 0)
    have hp' : PullsBackNear (H 0) (chartMetric h.inner (chartAt (Space 3) (ψ 0)))
        (chartAt (Space 3) (ψ 0) ∘ ψ) 0 := by
      filter_upwards [hp, Metric.isOpen_ball.mem_nhds h0] with y hy hyU u v
      rw [hH0 hyU]
      exact hy u v
    rw [Coord.scal_pullback (hHflow.isMetricOn 0) (isMetricOn_chartMetric h he) h0
      ((chartAt (Space 3) (ψ 0)).map_source hs) (hτ'.of_le (WithTop.coe_le_coe.2 le_top)) hp']
    simp only [Function.comp_apply]
    rw [← Global.scal_eq h he hs, hψ.map_zero, hh, Global.scal_scaleMetric hP, hz,
      inv_mul_cancel₀ hP.ne']
  -- the half squared distance from `p` on the scale of `z`
  set F : Space 3 → ℝ := fun y => P * dist p (ψ y) ^ 2 / 2 with hF
  have hsq : ∀ y, F y = (√P * dist p (ψ y)) ^ 2 / 2 := fun y => by
    rw [mul_pow, Real.sq_sqrt hP.le]
  have hpd : ∀ y ∈ U, √P * dist p (ψ y) ≤ |Λ| + ρ := fun y hy => by
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle p z (ψ y)) hsP.le
    rw [mul_add, mul_comm √P (dist p z)] at h1
    linarith [hzd y hy, (mem_ball_zero_iff.1 hy), le_abs_self Λ]
  have hn : ∀ y, 0 ≤ √P * dist p (ψ y) := fun y => mul_nonneg hsP.le dist_nonneg
  have hlip : ∀ y ∈ U, ∀ w ∈ U, √P * dist (ψ y) (ψ w) ≤ 2 * dist y w := fun y hy w hw => by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
    have hseg := (convex_ball (0 : Space 3) ρ).segment_subset hy hw
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((hdist _ _).symm.trans_le ?_)
    refine Manifold.riemannianEDist_le_of_segment
      (fun v hv => (hψ.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds (hseg hv))).of_le
        (WithTop.coe_le_coe.2 le_top)) fun v hv => ?_
    rw [enorm_tangentSpace_eq h, dist_eq_norm, norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    refine ((hgeom v (hseg hv)).2.1 (w - y)).2.trans ?_
    nlinarith [sq_nonneg ‖w - y‖]
  refine hno H F hHflow hlow hsum hRic hscal (fun y hy => ?_) (fun y hy w hw => ?_) ?_
  · rw [hsq, abs_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (hn y) (hpd y hy) 2) (by norm_num)).trans
      (le_max_left _ _)
  · have h1 : |√P * dist p (ψ y) - √P * dist p (ψ w)| ≤ 2 * dist y w := by
      rw [← mul_sub, abs_mul, abs_of_pos hsP, dist_comm p, dist_comm p]
      exact (mul_le_mul_of_nonneg_left (abs_dist_sub_le (ψ y) (ψ w) p) hsP.le).trans
        (hlip y hy w hw)
    rw [hsq, hsq, ← sub_div, sq_sub_sq, abs_div, abs_mul, abs_two,
      abs_of_nonneg (add_nonneg (hn y) (hn w)), div_le_iff₀ two_pos]
    calc _ ≤ ((|Λ| + ρ) + (|Λ| + ρ)) * (2 * dist y w) :=
          mul_le_mul (add_le_add (hpd y hy) (hpd w hw)) h1 (abs_nonneg _) (by positivity)
      _ = 2 * (|Λ| + ρ) * dist y w * 2 := by ring
      _ ≤ A * dist y w * 2 := by gcongr; exact le_max_right _ _
  intro γ J hγ hJp hJ1 t ht
  have hG0' : ∀ y ∈ U, christoffel (H 0) y = christoffel (pullback g ψ) y := fun y hy => by
    funext u v
    rw [hH0', (hG.isMetricOn 0).christoffel_smul hP hy]
    have hev : G 0 =ᶠ[𝓝 y] pullback g ψ :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun w hw => hG0 w hw
    simp only [christoffel, christoffelLower, hev.eq_of_nhds, hev.fderiv_eq]
  have hγ' : IsGeodesicOn (pullback g ψ) U γ J := ⟨hγ.isOpen, hγ.mem, hγ.hasDerivAt, fun s hs => by
    rw [← hG0' _ (hγ.mem s hs)]
    exact hγ.hasDerivAt_deriv s hs⟩
  have hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := fun s hs => hγ.mem s (hJ1 hs)
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hq0 : 0 ≤ pullback g ψ (γ 0) (deriv γ 0) (deriv γ 0) := by
    have h1 := hlow (γ 0) (hγU 0 h0') (deriv γ 0)
    simp only [hH0', hG0 _ (hγU 0 h0'), smul_apply, smul_eq_mul] at h1
    exact (mul_nonneg_iff_of_pos_left hP).1 (le_trans (by positivity) h1)
  set L := √(pullback g ψ (γ 0) (deriv γ 0) (deriv γ 0)) with hL
  have hL2 : H 0 (γ 0) (deriv γ 0) (deriv γ 0) = P * L ^ 2 := by
    simp only [hH0', hG0 _ (hγU 0 h0'), hL, Real.sq_sqrt hq0, smul_apply, smul_eq_mul]
  have hd' := hmin ψ U Metric.isOpen_ball hψ.contMDiffOn hinj (hmaps r hρr) γ J hγ' hJp hJ1
  have e01 : dist (ψ (γ 0)) (ψ (γ 1)) = L := by
    rw [hd' 0 h0' 1 h1', zero_sub, abs_neg, abs_one, one_mul, hL]
  have e0t : dist (ψ (γ 0)) (ψ (γ t)) = t * L := by
    rw [hd' 0 h0' t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have et1 : dist (ψ (γ t)) (ψ (γ 1)) = (1 - t) * L := by
    rw [hd' t ht 1 h1', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
  rw [hL2]
  exact abs_half_sq_dist_interp_le hP hη.le (Real.sqrt_nonneg _) e0t et1 e01
    (hlaw _ (hmaps r hρr (hγU 0 h0')) _ (hmaps r hρr (hγU 1 h1')) _
      (hmaps r hρr (hγU t ht)) (by rw [e01, e0t, et1]; ring))

end Surgery

end Riemannian

end
