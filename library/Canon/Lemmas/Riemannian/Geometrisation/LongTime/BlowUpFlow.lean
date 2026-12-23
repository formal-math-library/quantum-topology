/-
The rescaled flow about a blow-up point.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.CurvatureFromVolume
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Backward
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow

/-!
# The flow about a blow-up point

The ball of radius `A / √Q` about a blow-up point consists of points that no surgery touched for
the time `A² / Q`, so the metrics of the history multiplied by `Q` are a Ricci flow on `[-A², 0]`
on it, with `R ≤ 8` and sectional curvature at least `-1 / A`.

* `Riemannian.Surgery.History.IsBubblingOff.curvature_family`: curvature along trajectories is
  that of the family.
* `Riemannian.Surgery.IsBlowUpPoint.exists_flow`: the flow.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open TopologicalSpace (Opens)
open Geometrisation (CurvatureMemOn)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {P : SurgeryParams}

/-- A lower bound of the sectional curvature holds for pullbacks by immersions. -/
theorem le_sectionalCurvature_pullback {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    {V : Set (Space 3)} (hV : IsOpen V) {φ : Space 3 → M}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : ∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) {z : Space 3} (hz : z ∈ V)
    {c : ℝ} (hc : CurvatureMemOn g {φ z} (Ici c)) {u v : Space 3}
    (huv : LinearIndependent ℝ ![u, v]) :
    c ≤ sectionalCurvature (pullback g φ) z u v := by
  have he := chart_mem_atlas (Space 3) (φ z)
  have hs := mem_chart_source (Space 3) (φ z)
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hV hφ hz he hs
  have hm := isMetricOn_pullback_of_injective_mfderiv g hV hφ hinj
  rw [← sectionalCurvature_pullback hm (isMetricOn_chartMetric g he) hz
    ((chartAt (Space 3) (φ z)).map_source hs) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp]
  refine hc (φ z) rfl _ he hs _ _ (LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 huv a b (injective_fderiv_of_pullsBack hm hz hp ?_))
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

namespace History

/-- A point is unscathed only back to non-negative times. -/
theorem IsBubblingOff.nonneg_of_isUnscathed {s : ℝ} :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ {x : S.space.carrier}, H.IsUnscathed s x → 0 ≤ s
  | _, .start _, h, _, hx => h.1 ▸ hx
  | _, .surgery _ _ _, h, _, hx =>
      hx.elim h.2.2.start_nonneg.trans fun hx' => h.1.nonneg_of_isUnscathed hx'.2

/-- **Curvature along trajectories is that of the family.** Through an immersion into unscathed
points the scalar curvature of the family is the scalar curvature seen back from the last stage,
and lower bounds of the sectional curvature seen back hold for the family. -/
theorem IsBubblingOff.curvature_family {s τ : ℝ} {V : Set (Space 3)} (hV : IsOpen V)
    {S : Stage.{u}} {H : History S} (hH : H.IsBubblingOff P) {φ : Space 3 → S.space.carrier}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V)
    (hinj : ∀ z ∈ V, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z))
    (hun : ∀ z ∈ V, H.IsUnscathed s (φ z)) (hτ : τ ∈ Icc s S.finish) {z : Space 3} (hz : z ∈ V) :
      Coord.scal (H.family φ τ) z = H.scalBack τ (φ z) ∧
      ∀ c : ℝ, H.valueBack (fun B u w => CurvatureMemOn (B.metric u) {w} (Ici c)) τ (φ z) →
        ∀ u v : Space 3, LinearIndependent ℝ ![u, v] →
          c ≤ sectionalCurvature (H.family φ τ) z u v := by
  induction H with
  | start S =>
    exact ⟨scal_pullback_of_contMDiffOn _ hV hφ hinj hz,
      fun c hc u v huv => le_sectionalCurvature_pullback _ hV hφ hinj hz hc huv⟩
  | @surgery A H B old ih =>
    rcases le_or_gt B.start τ with hB | hB
    · rw [family_eq_of_start_le hB, scalBack_of_start_le hB]
      refine ⟨scal_pullback_of_contMDiffOn _ hV hφ hinj hz, fun c hc u v huv => ?_⟩
      rw [valueBack_of_start_le _ hB] at hc
      exact le_sectionalCurvature_pullback _ hV hφ hinj hz hc huv
    obtain ⟨hA, hsurg, -⟩ := hH
    have hmem : ∀ w ∈ V, φ w ∈ old.source ∧ H.IsUnscathed s (old (φ w)) := fun w hw =>
      (hun w hw).resolve_left (hτ.1.trans_lt hB).not_ge
    have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hm : old.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨hsurg.contMDiffOn_old.mdifferentiableOn hne,
        hsurg.contMDiffOn_old_symm.mdifferentiableOn hne⟩
    have h := ih hA (φ := old ∘ φ) (hsurg.contMDiffOn_old.comp hφ fun w hw => (hmem w hw).1)
      (fun w hw => by
        rw [mfderiv_comp w (hm.mdifferentiableAt (hmem w hw).1)
          ((hφ.contMDiffAt (hV.mem_nhds hw)).mdifferentiableAt hne)]
        exact (hm.mfderiv_injective (hmem w hw).1).comp (hinj w hw))
      (fun w hw => (hmem w hw).2) ⟨hτ.1, hsurg.time_eq ▸ hB.le⟩
    simp only [scalBack, valueBack, family, if_neg hB.not_ge]
    exact h

end History

/-- **The flow about a blow-up point.** On the ball of radius `A / √Q` the metrics times `Q` are a
Ricci flow on `[-A², 0]` with `R ≤ 8` and sectional curvature at least `-1 / A`, equal to the
rescaled metric of the last stage at the time `0`, with `R = 1` at the point. -/
theorem IsBlowUpPoint.exists_flow {S : Stage.{u}} {H : History S} {v A t : ℝ}
    {y : S.space.carrier} {Q : ℝ} (hb : IsBlowUpPoint H v A t y Q) (hH : H.IsBubblingOff P)
    (ht : t ∈ Icc S.start S.finish) (hA : 0 < A) (hQ : 0 < Q) :
    ∃ (U : Opens S.space.carrier) (y' : U) (G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : U => TangentSpace (𝓡 3) x)),
      (U : Set S.space.carrier) = Riemannian.ball (scaleMetric (S.metric t) Q) y A ∧
      (y' : S.space.carrier) = y ∧ IsRicciFlowOn G (Icc (-A ^ 2) 0) ∧
      (∀ (x : U) a b, (scaleMetric (S.metric t) Q).inner x
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) x b) = (G 0).inner x a b) ∧
      Global.scal (G 0) y' = 1 ∧
      ∀ u ∈ Icc (-A ^ 2) 0, ∀ x : U, Global.scal (G u) x ≤ 8 ∧
        ∀ a b : Space 3, LinearIndependent ℝ ![a, b] →
          -A⁻¹ ≤ sectionalCurvature (Global.chartG (G u) x) (Global.chartPt x) a b := by
  obtain ⟨hscal, hnbhd, -⟩ := hb
  set s := t - A ^ 2 / Q with hs
  set U : Opens S.space.carrier :=
    ⟨Riemannian.ball (S.metric t) y (A / √Q), isOpen_ball _ _ _⟩
  have hsq : 0 < √Q := Real.sqrt_pos.2 hQ
  have hyU : y ∈ U := Riemannian.mem_ball_self _ _ (div_pos hA hsq)
  have hs0 : 0 ≤ s := hH.nonneg_of_isUnscathed (hnbhd y hyU).1
  have hst : s < t := sub_lt_self t (div_pos (pow_pos hA 2) hQ)
  obtain ⟨g, -, -, hg, -, -, -, hfamily⟩ :=
    hH.exists_isRicciFlowOn_opens_family U hs0 (hst.trans_le ht.2) fun z hz => (hnbhd z hz).1
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ : U → Space 3 → S.space.carrier :=
    fun a => Subtype.val ∘ (chartAt (Space 3) a).symm with hφdef
  have hφ : ∀ a, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ a) (chartAt (Space 3) a).target := fun a =>
    contMDiff_subtype_val.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (chart_mem_atlas _ a)))
  have hinj : ∀ a, ∀ z ∈ (chartAt (Space 3) a).target,
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (φ a) z) := fun a z hz => by
    have hd := mdifferentiable_of_mem_atlas (I := 𝓡 3) (chart_mem_atlas (Space 3) a)
    rw [hφdef, mfderiv_comp z ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt hne)
      (hd.mdifferentiableAt_symm hz)]
    exact (injective_mfderiv_subtypeVal _).comp (hd.symm.mfderiv_injective hz)
  have hread : ∀ τ ∈ Icc s S.finish, ∀ a : U, EqOn (chartMetric (g τ).inner (chartAt (Space 3) a))
      (H.family (φ a) τ) (chartAt (Space 3) a).target := fun τ hτ a z hz =>
    ((hfamily τ hτ (φ a) (chartAt (Space 3) a).symm z (Eventually.of_forall fun _ => rfl)
      ((mdifferentiable_of_mem_atlas (I := 𝓡 3)
        (chart_mem_atlas (Space 3) a)).mdifferentiableAt_symm hz)).trans rfl).symm
  have htime : ∀ u ∈ Icc (-A ^ 2) 0, t + u / Q ∈ Icc s t := fun u hu => by
    have h1 : -(A ^ 2 / Q) ≤ u / Q := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hu.1 hQ.le
    exact ⟨by linarith, by linarith [div_nonpos_of_nonpos_of_nonneg hu.2 hQ.le]⟩
  have hcurv : ∀ τ ∈ Icc s t, ∀ x : U, Global.scal (g τ) x = H.scalBack τ x ∧
      ∀ a b : Space 3, LinearIndependent ℝ ![a, b] →
        -(Q / A) ≤ sectionalCurvature (Global.chartG (g τ) x) (Global.chartPt x) a b := by
    intro τ hτ x
    have hτ' : τ ∈ Icc s S.finish := ⟨hτ.1, hτ.2.trans ht.2⟩
    set e := chartAt (Space 3) x
    have hx : e x ∈ e.target := e.map_source (mem_chart_source _ x)
    have hl : φ x (e x) = (x : S.space.carrier) :=
      congrArg Subtype.val (e.left_inv (mem_chart_source _ x))
    have hm := Global.isMetricOn_chartG (g τ) x
    have heq : chartMetric (g τ).inner e =ᶠ[𝓝 (e x)] H.family (φ x) τ :=
      eventually_of_mem (e.open_target.mem_nhds hx) (hread τ hτ' x)
    have hun : ∀ w ∈ e.target, H.IsUnscathed s (φ x w) := fun w _ =>
      (hnbhd _ (e.symm w : U).2).1
    have hfam : IsMetricOn (H.family (φ x) τ) e.target := by
      simpa [max_eq_right hτ.1] using
        (hH.isFlowOn_family e.open_target (hφ x) (hinj x) hun).isMetricOn τ
    obtain ⟨h1, h2⟩ := hH.curvature_family e.open_target (hφ x) (hinj x) hun hτ' hx
    rw [hl] at h1 h2
    refine ⟨(Coord.scal_eq_of_eventuallyEq hm hx hfam hx heq).trans h1, fun a b hab => ?_⟩
    have h3 := sectionalCurvature_pullback (τ := id) hm hfam hx (U' := e.target) hx contDiffAt_id
      (Coord.pullsBackNear_id_of_eventuallyEq heq) a b
    simp only [fderiv_id, ContinuousLinearMap.id_apply, id] at h3
    exact le_of_le_of_eq (h2 _ ((hnbhd x x.2).2 τ hτ).2 a b hab) h3
  refine ⟨U, ⟨y, hyU⟩, fun u => scaleMetric (g (t + u / Q)) Q, ?_, rfl, ?_, fun x a b => ?_, ?_,
    fun u hu x => ?_⟩
  · show Riemannian.ball (S.metric t) y (A / √Q) = _
    conv_rhs => rw [show A = √Q * (A / √Q) by field_simp]
    rw [ball_scaleMetric hQ]
  · have h1 := ((hg.comp_sub (-t)).rescale (inv_pos.2 hQ)).mono (J := Icc (-A ^ 2) 0)
      (fun u hu => by
        simp only [mem_preimage, sub_neg_eq_add]
        rw [add_comm, inv_mul_eq_div]
        exact ⟨(htime u hu).1, (htime u hu).2.trans ht.2⟩) ordConnected_Icc
      (nontrivial_of_mem_mem_ne (left_mem_Icc.2 (by nlinarith)) (right_mem_Icc.2 (by nlinarith))
        (by nlinarith))
    simpa only [inv_inv, sub_neg_eq_add, inv_mul_eq_div, add_comm] using h1
  · have hsub : (0 : ℝ) / Q = 0 := zero_div Q
    simp only [hsub, add_zero, scaleMetric_inner hQ]
    congr 1
    set e := chartAt (Space 3) x
    have hxs : x ∈ e.source := mem_chart_source _ x
    obtain ⟨hm, hhm⟩ := exists_metric_comap (S.metric t)
      (contMDiff_subtype_val : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → S.space.carrier))
      fun z => injective_mfderiv_subtypeVal z
    have key : chartMetric (g t).inner e (e x) = chartMetric hm.inner e (e x) := by
      rw [hread t ⟨hst.le, ht.2⟩ x (e.map_source hxs), History.family_eq_of_start_le ht.1]
      have hd := mdifferentiable_of_mem_atlas (I := 𝓡 3) (chart_mem_atlas (Space 3) x)
      have hchain : mfderiv (𝓡 3) (𝓡 3) (φ x) (e x) =
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → S.space.carrier) (e.symm (e x))).comp
            (mfderiv (𝓡 3) (𝓡 3) e.symm (e x)) :=
        mfderiv_comp (e x) ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt hne)
          (hd.mdifferentiableAt_symm (e.map_source hxs))
      ext p q
      show (S.metric t).inner (φ x (e x)) (mfderiv (𝓡 3) (𝓡 3) (φ x) (e x) p)
        (mfderiv (𝓡 3) (𝓡 3) (φ x) (e x) q) = hm.inner (e.symm (e x)) _ _
      rw [hchain]
      exact (hhm _ _ _).symm
    rw [← chartMetric_form_mfderiv (g t).inner (chart_mem_atlas _ x) hxs a b, key,
      chartMetric_form_mfderiv hm.inner (chart_mem_atlas _ x) hxs a b, hhm]
  · simp only [zero_div, add_zero]
    rw [Global.scal_scaleMetric hQ, (hcurv t ⟨hst.le, le_rfl⟩ _).1,
      History.scalBack_of_start_le ht.1, hscal, inv_mul_cancel₀ hQ.ne']
  · obtain ⟨h1, h2⟩ := hcurv _ (htime u hu) x
    refine ⟨?_, fun a b hab => ?_⟩
    · rw [Global.scal_scaleMetric hQ, h1, inv_mul_le_iff₀ hQ, mul_comm]
      exact ((hnbhd x x.2).2 _ (htime u hu)).1
    · rw [Global.chartG_scaleMetric hQ, (Global.isMetricOn_chartG _ x).sectionalCurvature_smul
        (Global.chartPt_mem x) hQ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h2 a b hab) (inv_nonneg.2 hQ.le))
      field_simp

end Riemannian.Surgery
