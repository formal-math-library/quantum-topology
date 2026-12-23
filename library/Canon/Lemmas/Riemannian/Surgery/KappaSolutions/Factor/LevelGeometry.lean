/-
The geometry of a slice on the level of a parallel potential.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.LevelDistance
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.ProductBoxes
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Factor.StripVolume
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry

/-!
# The level of a parallel potential at one time

Let `φ` be a parallel potential of a flow, let one slice be complete of non-negative curvature,
and let the level `c` carry a metric that in boxes makes the slice its product with a line.  The
level is then complete of non-negative curvature, the projection on it does not increase
distances and keeps the curvatures, and the volume of a ball is at most its diameter times the
volume of its projection.

* `Riemannian.IsParallelPotential.curvature_eq_of_proj_eq`: the curvatures are constant along
  the lines.
* `Riemannian.exists_levelProjection`: the projection on the level.
* `Riemannian.isComplete_level`, `Riemannian.hasNonnegSectionalCurvature_level`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)
open KappaSolutions (HasNonnegSectionalCurvature)

/-- Subtracting a constant keeps the gradient. -/
theorem HasUnitGradient.sub_const {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {φ : M → ℝ} (h : HasUnitGradient g φ) (c : ℝ) : HasUnitGradient g fun x => φ x - c :=
  fun e he y hy => by
    simpa only [Function.comp_def, fderiv_sub_const] using h e he y hy

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Space (n + 1)) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 (n + 1)) ∞ (Space (n + 1))
    (fun x : M => TangentSpace (𝓡 (n + 1)) x)}
  {φ : M → ℝ} {c t : ℝ}

/-- **The curvatures are constant along the lines.** -/
theorem IsParallelPotential.curvature_eq_of_proj_eq (hp : IsParallelPotential g φ)
    (hg : IsRicciFlowOn g (Iic 0)) (ht : t ≤ 0)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x) :=
        ⟨(g t).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 (n + 1)) x y = ENNReal.ofReal (dist x y))
    {P : M → M} (hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, φ y = u ∧ P y = P x) {x y : M} (hxy : P x = P y) :
    Global.scal (g t) x = Global.scal (g t) y ∧ curvatureNorm (g t) x = curvatureNorm (g t) y := by
  set F : M → ℝ × ℝ := fun z => (Global.scal (g t) z, curvatureNorm (g t) z)
  suffices F x = F y from ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  choose γ hγφ hγP using hsurj x
  have hγc : Isometry γ := Isometry.of_dist_eq fun u v =>
    (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 <| by
      rw [hsq, hγφ, hγφ, hγP, hγP, dist_self, Real.dist_eq, sq_abs]
      ring
  have hloc : IsLocallyConstant (F ∘ γ) := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
    obtain ⟨r, hr, B, e, he, k, hB, hsrc, hB0, hBe, hs, -, hprop⟩ := hp.exists_slice hg (hγφ u)
    have h00 : (0 : Space n × ℝ) ∈ B.source := by
      rw [hsrc]
      exact ⟨Metric.mem_ball_self hr, neg_lt_zero.2 hr, hr⟩
    filter_upwards [hγc.continuous.continuousAt.preimage_mem_nhds
      (B.open_target.mem_nhds (hB0 ▸ B.map_source h00))] with v hv
    set p := B.symm (γ v) with hpdef
    have hps : p ∈ B.source := B.map_target hv
    have hBp : B p = γ v := B.right_inv hv
    have hunit : ∀ q ∈ B.source, chartMetric (g t).inner e (e (B q))
        (fderiv ℝ (e ∘ B) q (0, 1)) (fderiv ℝ (e ∘ B) q (0, 1)) = 1 := fun q hq => by
      simpa using (hprop t ht q hq).1 0 0 1 1
    have hp0 : (p.1, (0 : ℝ)) ∈ B.source := by
      have := hsrc ▸ hps
      rw [hsrc]
      exact ⟨this.1, neg_lt_zero.2 hr, hr⟩
    have hz : p.1 = 0 := by
      have h1 : B (p.1, 0) = B 0 := eq_of_proj_eq hsq
        (by rw [hB.apply_eq _ hp0, add_zero, hB0, hγφ])
        (by rw [← proj_eq_of_box hd hsq he hsrc hB.apply_eq hBe hs hunit hps, hBp, hγP, hB0,
          hγP])
      exact congrArg Prod.fst (B.injOn hp0 h00 h1)
    have key : ∀ q ∈ B.source, q.1 = 0 →
        F (B q) = (Coord.scal (k t) 0, √(curvatureNormSq (k t) 0)) := fun q hq hq0 => by
      obtain ⟨-, h1, h2, -⟩ := hprop t ht q hq
      simp only [F, Global.scal_eq (g t) he (hBe (B.map_source hq)),
        curvatureNorm_eq_sqrt (g t) he (hBe (B.map_source hq)), h1, h2, hq0]
    show F (γ v) = F (γ u)
    rw [← hBp, ← hB0, key _ hps hz, key _ h00 rfl]
  have hx : γ (φ x) = x := eq_of_proj_eq hsq (hγφ _) (hγP _)
  have hy : γ (φ y) = y := eq_of_proj_eq hsq (hγφ _) ((hγP _).trans hxy)
  have := hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (φ x)) (mem_univ (φ y))
  simpa only [Function.comp_apply, hx, hy] using this

variable [ChartedSpace (Space n) {x // φ x = c}] [IsManifold (𝓡 n) ∞ {x // φ x = c}]
  {gS : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : {x // φ x = c} => TangentSpace (𝓡 n) x)}
  (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 (n + 1)) x) :=
      ⟨(g t).toRiemannianMetric⟩
    ∀ x y : M, Manifold.riemannianEDist (𝓡 (n + 1)) x y = ENNReal.ofReal (dist x y))
  (hbox : ∀ x : {x // φ x = c}, ∃ r > 0, ∃ B : OpenPartialHomeomorph (Space n × ℝ) M,
    ∃ e ∈ atlas (Space (n + 1)) M, ∃ es ∈ atlas (Space n) {x // φ x = c},
      Manifold.IsLevelBox φ c B ∧ B.source = Metric.ball 0 r ×ˢ Ioo (-r) r ∧
      B.target ⊆ e.source ∧ ContDiffOn ℝ ∞ (e ∘ B) B.source ∧ x ∈ es.source ∧
      es.target = Metric.ball 0 r ∧ es.source = Subtype.val ⁻¹' B.target ∧
      (∀ y, es y = (B.symm y).1) ∧ (∀ z ∈ Metric.ball 0 r, (es.symm z : M) = B (z, 0)) ∧
      ∀ p ∈ B.source,
        (∀ a b σ τ, chartMetric (g t).inner e (e (B p)) (fderiv ℝ (e ∘ B) p (a, σ))
            (fderiv ℝ (e ∘ B) p (b, τ)) = chartMetric gS.inner es p.1 a b + σ * τ) ∧
        Coord.scal (chartMetric (g t).inner e) (e (B p)) =
          Coord.scal (chartMetric gS.inner es) p.1 ∧
        curvatureNormSq (chartMetric (g t).inner e) (e (B p)) =
          curvatureNormSq (chartMetric gS.inner es) p.1 ∧
        ∀ u v, sectionalCurvature (chartMetric gS.inner es) p.1 u v =
          sectionalCurvature (chartMetric (g t).inner e) (e (B p))
            (fderiv ℝ (e ∘ B) p (u, 0)) (fderiv ℝ (e ∘ B) p (v, 0)))

include hbox in
/-- A curve in the level is as differentiable as in the manifold. -/
theorem contMDiffWithinAt_of_val {γ : ℝ → {x // φ x = c}} {s : Set ℝ} {u : ℝ}
    (hγ : ContMDiffWithinAt 𝓘(ℝ) (𝓡 (n + 1)) 1 (Subtype.val ∘ γ) s u) :
    ContMDiffWithinAt 𝓘(ℝ) (𝓡 n) 1 γ s u := by
  obtain ⟨r, -, B, e, -, es, hes, hB, -, -, -, hx, -, hsrc, hesf, -, -⟩ := hbox (γ u)
  have hxB : (γ u : M) ∈ B.target := by rwa [hsrc] at hx
  have h1 : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ, Space n) 1
      (fun v => (B.symm (γ v : M)).1) s u := by
    refine contDiff_fst.contMDiff.contMDiffAt.comp_contMDiffWithinAt u ?_
    exact ((hB.smooth_symm.contMDiffAt (B.open_target.mem_nhds hxB)).of_le
      (by simp)).comp_contMDiffWithinAt u hγ
  have hem := IsManifold.subset_maximalAtlas (I := 𝓡 n) (n := ∞) hes
  refine ((((contMDiffOn_symm_of_mem_maximalAtlas hem).contMDiffAt
    (es.open_target.mem_nhds ?_)).of_le (by simp)).comp_contMDiffWithinAt u h1
      ).congr_of_eventuallyEq ?_ ?_
  · rw [← hesf]
    exact es.map_source hx
  · filter_upwards [hγ.continuousWithinAt (B.open_target.mem_nhds hxB)] with v hv
    show γ v = es.symm ((B.symm (γ v : M)).1)
    rw [← hesf, es.left_inv (by rw [hsrc]; exact hv)]
  · show γ u = es.symm ((B.symm (γ u : M)).1)
    rw [← hesf, es.left_inv hx]

include hbox in
/-- The level has at its points the curvatures of the manifold. -/
theorem curvature_level_eq (p : {x // φ x = c}) :
    Global.scal (g t) p = Global.scal gS p ∧
      curvatureNorm (g t) p = curvatureNorm gS p := by
  obtain ⟨r, hr, B, e, he, es, hes, -, hsrc, hBe, -, hx, htgt, -, -, hsymm, hprop⟩ := hbox p
  have hz : es p ∈ Metric.ball 0 r := htgt ▸ es.map_source hx
  have hp : (es p, (0 : ℝ)) ∈ B.source := hsrc ▸ ⟨hz, neg_lt_zero.2 hr, hr⟩
  obtain ⟨-, h1, h2, -⟩ := hprop _ hp
  have hBp : B (es p, 0) = p := by rw [← hsymm _ hz, es.left_inv hx]
  rw [hBp] at h1 h2
  have hpe : (p : M) ∈ e.source := hBp ▸ hBe (B.map_source hp)
  exact ⟨by rw [Global.scal_eq (g t) he hpe, Global.scal_eq gS hes hx, h1],
    by rw [curvatureNorm_eq_sqrt (g t) he hpe, curvatureNorm_eq_sqrt gS hes hx, h2]⟩

include hbox in
/-- **The level is non-negatively curved.** -/
theorem hasNonnegSectionalCurvature_level (hK : HasNonnegSectionalCurvature (g t)) :
    HasNonnegSectionalCurvature gS := fun x u v huv => by
  obtain ⟨r, hr, B, e, he, es, hes, -, hsrc, hBe, -, hx, htgt, -, -, -, hprop⟩ := hbox x
  set κ := chartAt (Space n) x
  have hκ := chart_mem_atlas (Space n) x
  have hl : κ.symm (Global.chartPt x) ∈ es.source := by
    rw [Global.chartPt, κ.left_inv (mem_chart_source _ x)]
    exact hx
  have hm := Global.isMetricOn_chartG gS x
  have hpb := pullsBackNear_chartMetric gS hκ hes (Global.chartPt_mem x) hl
  have h0 : (es ∘ κ.symm) (Global.chartPt x) = es x := by
    simp only [Function.comp_apply, Global.chartPt, κ.left_inv (mem_chart_source _ x), κ]
  rw [← sectionalCurvature_pullback hm (isMetricOn_chartMetric gS hes) (Global.chartPt_mem x)
    (h0 ▸ es.map_source hx) ((contDiffAt_transition hκ hes (Global.chartPt_mem x) hl).of_le
      (WithTop.coe_le_coe.2 le_top)) hpb, h0]
  have hinj := injective_fderiv_of_pullsBack hm (Global.chartPt_mem x) hpb
  have hz : es x ∈ Metric.ball 0 r := htgt ▸ es.map_source hx
  have hp : (es x, (0 : ℝ)) ∈ B.source := hsrc ▸ ⟨hz, neg_lt_zero.2 hr, hr⟩
  obtain ⟨h1, -, -, h4⟩ := hprop _ hp
  rw [h4]
  refine hK.sectionalCurvature_nonneg he (e.map_source (hBe (B.map_source hp))) _ _ ?_
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 huv a b ?_
  refine hinj ?_
  rw [map_zero, map_add, map_smul, map_smul]
  set w : Space n := a • fderiv ℝ (es ∘ κ.symm) (Global.chartPt x) u +
    b • fderiv ℝ (es ∘ κ.symm) (Global.chartPt x) v with hw
  have h : chartMetric gS.inner es (es x) w w + 0 * 0 = 0 := by
    rw [← h1 w w 0 0]
    have : fderiv ℝ (e ∘ B) (es x, 0) (w, 0) = 0 := by
      rw [show ((w, 0) : Space n × ℝ) = a • (fderiv ℝ (es ∘ κ.symm) (Global.chartPt x) u, 0) +
        b • (fderiv ℝ (es ∘ κ.symm) (Global.chartPt x) v, 0) by simp [hw],
        map_add, map_smul, map_smul]
      exact hab
    simp [this]
  by_contra hne
  exact ((isMetricOn_chartMetric gS hes).pos _ (htgt.symm ▸ hz) w hne).ne' (by simpa using h)

variable [ProperSpace M] (hp : IsParallelPotential g φ) (hg : IsRicciFlowOn g (Iic 0))
  (ht : t ≤ 0) (hM : _root_.LocalModels.IsNonnegCurved M)
  (hval : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (Subtype.val : {x // φ x = c} → M))
  (hiso : ∀ (x : {x // φ x = c}) (v w : TangentSpace (𝓡 n) x), gS.inner x v w =
    (g t).inner (x : M) (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x v)
      (mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val x w))

include hd hbox hp ht hM hval hiso in
/-- The distance of the level is the restricted one. -/
theorem edist_level (x y : {x // φ x = c}) :
    letI : RiemannianBundle (fun x : {x // φ x = c} => TangentSpace (𝓡 n) x) :=
      ⟨gS.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (dist (x : M) y) :=
  (hp.unit t ht).riemannianEDist_level hp.smooth hd hM hval (fun x v => hiso x v v)
    (fun hγ _ => contMDiffWithinAt_of_val hbox hγ) x y

include hd hbox hp ht hM hval hiso in
/-- The balls of the level. -/
theorem ball_level (p : {x // φ x = c}) (r : ℝ) :
    ball gS p r = {q : {x // φ x = c} | dist (p : M) q < r} := by
  ext q
  rw [ball, mem_ofPred_eq, edist_level hd hbox hp ht hM hval hiso, ENNReal.ofReal_lt_ofReal_iff']
  exact ⟨fun h => h.1, fun h => ⟨h, dist_nonneg.trans_lt h⟩⟩

include hd hbox hp ht hM hval hiso in
/-- **The level is complete.** -/
theorem isComplete_level : IsComplete gS := fun u hu => by
  simp only [edist_level hd hbox hp ht hM hval hiso, ENNReal.ofReal_lt_ofReal_iff'] at hu ⊢
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (hu ε hε).imp fun N hN m hm k hk => (hN m hm k hk).1 :
      CauchySeq fun k => (u k : M))
  have hxc : φ x = c := tendsto_nhds_unique ((hp.smooth.continuous.tendsto x).comp hx)
    (tendsto_const_nhds.congr fun k => (u k).2.symm)
  exact ⟨⟨x, hxc⟩, fun ε hε => (Metric.tendsto_atTop.1 hx ε hε).imp
    fun N hN m hm => ⟨hN m hm, hε⟩⟩

include hd hbox hp hg ht hM in
/-- **The projection on the level.** -/
theorem exists_levelProjection [MeasurableSpace M] [BorelSpace M] :
    ∃ Q : M → {x // φ x = c}, (∀ p : {x // φ x = c}, Q p = p) ∧
      (∀ x y, dist (Q x : M) (Q y) ≤ dist x y) ∧
      (∀ x, Global.scal (g t) x = Global.scal gS (Q x) ∧
        curvatureNorm (g t) x = curvatureNorm gS (Q x)) ∧
      ∀ x r, Riemannian.volumeMeasure (g t) (Metric.ball x r) ≤
        ENNReal.ofReal (2 * r) *
          Riemannian.volumeMeasure gS {q : {x // φ x = c} | dist (Q x : M) q < r} := by
  obtain ⟨P, hP0, hPid, hsq', hsurj'⟩ :=
    ((hp.unit t ht).sub_const c).exists_splitting (hp.smooth.sub contMDiff_const) hd hM
  have hsq : ∀ x y, dist x y ^ 2 = (φ x - φ y) ^ 2 + dist (P x) (P y) ^ 2 := fun x y => by
    rw [hsq' x y, sub_sub_sub_cancel_right]
  have hsurj : ∀ x u, ∃ y, φ y = u ∧ P y = P x := fun x u =>
    (hsurj' x (u - c)).imp fun y hy => ⟨sub_left_injective hy.1, hy.2⟩
  have hPP : ∀ x, P (P x) = P x := fun x => hPid _ (hP0 x)
  set Q : M → {x // φ x = c} := fun x => ⟨P x, sub_eq_zero.1 (hP0 x)⟩
  have hle : ∀ x y, dist (P x) (P y) ≤ dist x y := fun x y =>
    (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1
      (by nlinarith [hsq x y, sq_nonneg (φ x - φ y)])
  refine ⟨Q, fun p => Subtype.ext (hPid _ (sub_eq_zero.2 p.2)), hle, fun x => ?_, fun x r => ?_⟩
  · have h1 := hp.curvature_eq_of_proj_eq hg ht hd hsq hsurj (hPP x)
    have h2 := curvature_level_eq hbox (Q x)
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  · have hA : IsOpen {q : {x // φ x = c} | dist (Q x : M) q < r} :=
      isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
    refine le_trans (measure_mono ?_) ((volumeMeasure_strip_le hd hsq hsurj (fun p => ?_)
      hA.measurableSet (φ x - r) (φ x + r)).trans_eq (by ring_nf))
    · intro z hz
      rw [Metric.mem_ball] at hz
      refine ⟨⟨Q z, (hle x z).trans_lt (dist_comm x z ▸ hz), (hPP z).symm⟩, ?_⟩
      have : |φ z - φ x| ≤ dist z x := abs_le_of_sq_le_sq
        (by nlinarith [hsq z x, sq_nonneg (dist (P z) (P x))]) dist_nonneg
      obtain ⟨h1, h2⟩ := abs_le.1 this
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨r', hr, B, e, he, es, hes, hB, hsrc, hBe, hs, hx, htgt, -, -, hsymm, hprop⟩ :=
        hbox p
      exact ⟨r', hr, B, e, he, es, hes, hB, hsrc, hBe, hs, hx, htgt, hsymm,
        fun q hq => (hprop q hq).1⟩

end Riemannian
