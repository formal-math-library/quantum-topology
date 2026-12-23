/-
Compact limits of positive curvature give components of positive curvature.
-/
import Canon.Lemmas.Riemannian.Geometrisation.EinsteinThree
import Canon.Lemmas.Riemannian.Geometrisation.MetricPointedLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedDistance
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Precompactness
import Canon.Lemmas.Riemannian.ThreeDim.Components

/-!
# Compact limits of positive curvature

If a pointed limit is compact, connected and of positive curvature then the approximating maps
eventually fill the components of the base points, so these are components of positive Ricci
curvature with comparable scalar curvatures.

* `Riemannian.KappaSolutions.HasPositiveSectionalCurvature.ricciTensor_pos`.
* `Riemannian.IsPointedLimit.eventually_range_eq_connectedComponent`: from a compact connected
  limit the maps eventually fill components.
* `Riemannian.IsPointedLimit.eventually_isPositiveComponentPoint`.
* `Riemannian.KappaSolutions.HasPositiveSectionalCurvature.exists_eventually_positiveComponent`.
-/

open Bundle Set Filter Metric Matrix
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

open Coord (Space)

namespace KappaSolutions.HasPositiveSectionalCurvature

variable {H : Type*} [TopologicalSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
  [IsManifold (𝓡 3) ∞ H]
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}

/-- Positive sectional curvature gives positive Ricci curvature. -/
theorem ricciTensor_pos (hpos : HasPositiveSectionalCurvature h) (z : H)
    (v : TangentSpace (𝓡 3) z) (hv : v ≠ 0) : 0 < ricciTensor h z v v := by
  set m := Global.chartG h z
  set y := Global.chartPt (n := 3) z
  have hm := Global.isMetricOn_chartG h z
  have hy := Global.chartPt_mem (n := 3) z
  let v' : Space 3 := v
  have hv' : v' ≠ 0 := hv
  show 0 < ricci m y v' v'
  obtain ⟨P, d, hP, -⟩ := ThreeDim.exists_ricci_frame hm hy
  have hbb : ∀ p q, m y (Coord.column P p) (Coord.column P q) = if p = q then 1 else 0 :=
    fun p q => by rw [Coord.apply_column, hP, Matrix.one_apply]
  have hli : LinearIndependent ℝ (Coord.column P) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    simpa [hbb] using congrArg (fun x => m y x (Coord.column P p)) hc
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  rw [hm.ricci_eq_sum hy b (fun i j hij => by
    rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact (hbb i j).trans (if_neg hij))]
  have hsec : ∀ u w, LinearIndependent ℝ ![u, w] → 0 < m y (curvature m y u w w) u :=
    fun u w huw => by
      have h1 := hpos z u w huw
      rw [sectionalCurvature, lt_div_iff₀ (gram_pos _ (hm.symm y) (hm.pos y hy) huw),
        ← hm.apply_curvature_swap hy u w w u, zero_mul] at h1
      exact h1
  have hnn : ∀ i, 0 ≤ m y (curvature m y (b i) v' v') (b i) / m y (b i) (b i) := fun i =>
    div_nonneg (hm.apply_curvature_nonneg hy (fun u w huw => (hpos z u w huw).le) _ _)
      (hm.pos y hy _ (b.ne_zero i)).le
  obtain ⟨p, hp⟩ : ∃ p, LinearIndependent ℝ ![b p, v'] := by
    by_contra hno
    push Not at hno
    have hmul : ∀ p, ∃ s : ℝ, b p = s • v' := fun p => by
      have h1 : ¬ LinearIndependent ℝ ![v', b p] := fun h => hno p (LinearIndependent.pair_symm_iff.1 h)
      rw [LinearIndependent.pair_iff' hv', not_forall] at h1
      obtain ⟨s, hs⟩ := h1
      exact ⟨s, (not_not.1 hs).symm⟩
    obtain ⟨s, hs⟩ := hmul 0
    obtain ⟨r, hr⟩ := hmul 1
    have h2 := congrArg (fun u => b.repr u 1) (show r • b 0 = s • b 1 by rw [hs, hr, smul_comm])
    simp at h2
    exact b.ne_zero 0 (by rw [hs, ← h2, zero_smul])
  exact Finset.sum_pos' (fun i _ => hnn i)
    ⟨p, Finset.mem_univ p, div_pos (hsec _ _ hp) (hm.pos y hy _ (b.ne_zero p))⟩

end KappaSolutions.HasPositiveSectionalCurvature

variable {ι : Type*} {H : Type*} [MetricSpace H] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) H]
  [IsManifold (𝓡 3) ∞ H] [CompactSpace H] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, T2Space (M i)]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (M i)] [∀ i, IsManifold (𝓡 3) ∞ (M i)]
  {l : Filter ι}
  {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M i => TangentSpace (𝓡 3) x)}
  {x : ∀ i, M i}
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : H => TangentSpace (𝓡 3) x)}
  {p : H} {F : ∀ i, H → M i}

/-- From a compact connected limit the maps eventually fill the components of the base points. -/
theorem IsPointedLimit.eventually_range_eq_connectedComponent [PreconnectedSpace H]
    (hF : IsPointedLimit l g x h p F) :
    ∀ᶠ i in l, range (F i) = connectedComponent (x i) := by
  obtain ⟨O, -, hO, -, hev⟩ := hF.eventually_exists_openPartialHomeomorph (isCompact_univ (X := H))
  filter_upwards [hev, hF.base] with i ⟨Φ, hΦs, hΦF, _⟩ hb
  have hs : Φ.source = univ := hΦs.trans (univ_subset_iff.1 hO)
  have hc : Continuous (F i) := hΦF ▸ continuous_iff_continuousAt.2 fun y =>
    Φ.continuousAt (hs ▸ mem_univ y)
  have himg : Φ.target = range (F i) := by
    rw [← Φ.image_source_eq_target, hs, image_univ, hΦF]
  have hcl : IsClopen (range (F i)) :=
    ⟨(isCompact_range hc).isClosed, himg ▸ Φ.open_target⟩
  rw [← hb]
  exact ((isPreconnected_range hc).subset_connectedComponent (mem_range_self p)).antisymm
    (hcl.connectedComponent_subset (mem_range_self p))

/-- **Compact components of positive curvature pass to the approximants.** If the limit is
compact, connected and of positive Ricci curvature, with scalar curvature within the factor `C₀`
of that at the base point and size `C₀ / √(R p)`, the base points eventually lie in components of
positive curvature of constant `4 C₀`. -/
theorem IsPointedLimit.eventually_isPositiveComponentPoint [ConnectedSpace H]
    (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hp : 0 < Global.scal h p)
    (hbd : ∀ z, (∀ v : TangentSpace (𝓡 3) z, v ≠ 0 → 0 < ricciTensor h z v v) ∧
      Global.scal h p ≤ C₀ * Global.scal h z ∧ Global.scal h z ≤ C₀ * Global.scal h p ∧
      dist p z < C₀ / √(Global.scal h p)) :
    ∀ᶠ i in l, Surgery.IsPositiveComponentPoint (g i) (4 * C₀) (x i) := by
  have : ProperSpace H := ⟨fun y r => isClosed_closedBall.isCompact⟩
  set R₀ := Global.scal h p
  set m := R₀ / C₀
  have hm : 0 < m := div_pos hp hC₀
  have hmy : ∀ y, m ≤ Global.scal h y := fun y => (div_le_iff₀' hC₀).2 (hbd y).2.1
  obtain ⟨O, -, hKO, hOc, hev⟩ := hF.eventually_exists_openPartialHomeomorph
    (isCompact_univ (X := H))
  filter_upwards [hF.eventually_range_eq_connectedComponent, hev,
    hF.eventually_abs_comapForm_sub_le hOc (show (0 : ℝ) < 3 by norm_num),
    hF.eventually_ricciTensor_pos isCompact_univ (fun y _ => (hbd y).1),
    hF.eventually_abs_scal_sub_lt isCompact_univ (half_pos hm),
    hF.base] with i hrange ⟨Φ, hΦs, hΦF, hΦ⟩ hform hric hsc hb
  intro z hz
  obtain ⟨y, rfl⟩ := hrange ▸ hz
  have hsrc : ∀ w : H, w ∈ Φ.source := fun w => hΦs ▸ hKO (mem_univ w)
  have hcmp : ∀ w, Global.scal h w ≤ 2 * Global.scal (g i) (F i w) ∧
      Global.scal (g i) (F i w) ≤ 2 * Global.scal h w := fun w => by
    have := abs_lt.1 (hsc w (mem_univ w))
    constructor <;> linarith [hmy w]
  obtain ⟨-, hpy, hyp, hyd⟩ := hbd y
  have hpp := hcmp p
  have hyy := hcmp y
  have hgp : 0 < Global.scal (g i) (F i p) := by linarith
  rw [← hb]
  refine ⟨hric y (mem_univ y), ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hyy.1 hC₀.le]
  · nlinarith [mul_le_mul_of_nonneg_left hpp.1 hC₀.le]
  show _ < ENNReal.ofReal _
  have h1 := riemannianEDist_map_le (g := h) (h := g i) (Φ := Φ) (p := p)
    (R := ENNReal.ofReal (C₀ / √R₀)) (q := y) hΦ zero_le_two
    (fun w _ v => by
      have h2 := (abs_le.1 (hform w (subset_closure (hΦs ▸ hsrc w)) v)).2
      show comapForm (Φ : H → M i) (g i) w v v ≤ 2 ^ 2 * h.inner w v v
      rw [hΦF]
      linarith)
    (fun w _ => hsrc w)
    (by rw [hd]; exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hyd)).2 hyd)
  rw [hd, hΦF, ← ENNReal.ofReal_mul zero_le_two] at h1
  refine h1.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (Real.sqrt_pos.2 hgp))).2 ?_)
  calc 2 * dist p y < 2 * (C₀ / √R₀) := by linarith
    _ ≤ 4 * C₀ / √(Global.scal (g i) (F i p)) := by
      have h2 : √(Global.scal (g i) (F i p)) ≤ 2 * √R₀ :=
        (Real.sqrt_le_sqrt (hpp.2.trans (by linarith : 2 * R₀ ≤ 2 ^ 2 * R₀))).trans_eq
          (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)])
      rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.2 hp) (Real.sqrt_pos.2 hgp)]
      calc 2 * C₀ * √(Global.scal (g i) (F i p)) ≤ 2 * C₀ * (2 * √R₀) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = 4 * C₀ * √R₀ := by ring

namespace KappaSolutions.HasPositiveSectionalCurvature

/-- **Compact limit of positive curvature.** The base points eventually lie in components of
positive curvature, with one constant. -/
theorem exists_eventually_positiveComponent [ConnectedSpace H]
    (hpos : HasPositiveSectionalCurvature h) (hF : IsPointedLimit l g x h p F)
    (hd : letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) := ⟨h.toRiemannianMetric⟩
      ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b))
    (hscal : ∀ y, 0 < Global.scal h y) :
    ∃ C, ∀ᶠ i in l, Surgery.IsPositiveComponentPoint (g i) C (x i) := by
  have hcont := (Global.contMDiff_scal h).continuous.continuousOn (s := univ)
  obtain ⟨y₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image hcont
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := H)).isBounded
  set m := Global.scal h y₀
  have hm : 0 < m := hscal y₀
  have hBy : ∀ y, Global.scal h y ≤ B := fun y => hB (mem_image_of_mem _ (mem_univ y))
  have hB0 : 0 < B := hm.trans_le (hBy y₀)
  have h₁ : 0 ≤ B / m := (div_pos hB0 hm).le
  have h₂ : 0 < (max R 0 + 1) * √B := mul_pos (by positivity) (Real.sqrt_pos.2 hB0)
  refine ⟨_, hF.eventually_isPositiveComponentPoint hd
    (C₀ := B / m + (max R 0 + 1) * √B) (by linarith) (hscal p) fun z =>
      ⟨fun v hv => hpos.ricciTensor_pos z v hv, ?_, ?_, ?_⟩⟩
  · calc Global.scal h p ≤ B / m * m := (hBy p).trans_eq (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul (by linarith) (isMinOn_iff.1 hmin z (mem_univ z)) hm.le (by linarith)
  · calc Global.scal h z ≤ B / m * m := (hBy z).trans_eq (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ _ := mul_le_mul (by linarith) (isMinOn_iff.1 hmin p (mem_univ p)) hm.le (by linarith)
  · rw [lt_div_iff₀ (Real.sqrt_pos.2 (hscal p))]
    calc dist p z * √(Global.scal h p) ≤ max R 0 * √B :=
          mul_le_mul ((hR (mem_univ p) (mem_univ z)).trans (le_max_left _ _))
            (Real.sqrt_le_sqrt (hBy p)) (Real.sqrt_nonneg _) (le_max_right _ _)
      _ < (max R 0 + 1) * √B := mul_lt_mul_of_pos_right (lt_add_one _) (Real.sqrt_pos.2 hB0)
      _ ≤ _ := by linarith

end KappaSolutions.HasPositiveSectionalCurvature

end Riemannian
