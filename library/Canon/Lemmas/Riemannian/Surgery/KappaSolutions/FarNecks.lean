/-
Far points of a noncompact kappa solution are centres of necks.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.LimitOrientation
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Line
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.BlowUpAtInfinity.Splitting
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.LineCylinder
import Canon.Lemmas.Riemannian.Surgery.Necks.PointedNecks

/-!
# Far points of kappa solutions

In a noncompact three-dimensional kappa solution `R d(o, ·)²` tends to infinity, so blow-ups at
far points contain lines and are round cylinders: far points are centres of necks of any quality,
whose scales are small compared with their distance from `o`.

* `Riemannian.KappaSolutions.IsKappaSolution.tendsto_scal_mul_sq_dist`.
* `Riemannian.KappaSolutions.IsKappaSolution.exists_far_necks`.
-/

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian

open Coord (Space)

namespace KappaSolutions

open Surgery (IsNeck)

variable {κ : ℝ} {M : Type u} [MetricSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}

/-- Rescaled at a sequence of points, a solution has a limit along a subsequence. -/
theorem IsKappaSolution.exists_limit_at_points (hK4 : HasPrecompactness.{u} κ)
    (h : IsKappaSolution κ g) (ho : Manifold.IsOrientableB (𝓡 3) M) (x : ℕ → M) :
    ∃ (φ : ℕ → ℕ) (H : Type) (_ : MetricSpace H) (_ : ConnectedSpace H) (_ : ProperSpace H)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H) (_ : IsManifold (𝓡 3) ∞ H)
      (_ : MeasurableSpace H) (_ : BorelSpace H)
      (hH : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : H => TangentSpace (𝓡 3) x)) (p : H) (F : ℕ → H → M),
      StrictMono φ ∧ IsKappaSolution κ hH ∧
      (letI : RiemannianBundle (fun x : H => TangentSpace (𝓡 3) x) :=
          ⟨(hH 0).toRiemannianMetric⟩
        ∀ a b : H, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
      IsPointedLimit atTop
        (fun i => scaleMetric (g 0) (Global.scal (g 0) (x (φ i)))) (fun i => x (φ i)) (hH 0) p F := by
  have hc : ∀ i, 0 < Global.scal (g 0) (x i) := fun i => h.scal_pos_everywhere le_rfl (x i)
  obtain ⟨φ, H, i₁, i₂, i₃, i₄, i₅, i₆, i₇, hH, p, F, hφ, hsol, hd, hF⟩ := hK4 (fun _ => M)
    (fun i t => scaleMetric (g (t / Global.scal (g 0) (x i))) (Global.scal (g 0) (x i))) x
    (fun i => h.rescale (hc i)) (fun _ => ho) fun i => by
      rw [zero_div, Global.scal_scaleMetric (hc i), inv_mul_cancel₀ (hc i).ne']
  exact ⟨φ, H, i₁, i₂, i₃, i₄, i₅, i₆, i₇, hH, p, F, hφ, hsol, hd, by simpa only [zero_div] using hF⟩

/-- **Curvature falls slower than `d⁻²`.** Along points tending to infinity `R d(o, ·)²` tends to
infinity. -/
theorem IsKappaSolution.tendsto_scal_mul_sq_dist (hK4 : HasPrecompactness.{u} κ)
    (h : IsKappaSolution κ g) (ho : Manifold.IsOrientableB (𝓡 3) M)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (o : M) {x : ℕ → M} (hfar : Tendsto (fun k => dist o (x k)) atTop atTop) :
    Tendsto (fun k => Global.scal (g 0) (x k) * dist o (x k) ^ 2) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  by_contra hA
  obtain ⟨σ, hσ, hsmall⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hA).mono fun k hk => (not_le.1 hk).le)
  obtain ⟨φ, H, i₁, i₂, i₃, i₄, i₅, i₆, i₇, hH, p, F, hφ, hsol, hdH, hF⟩ :=
    h.exists_limit_at_points hK4 ho (x ∘ σ)
  set y := fun i => x (σ (φ i))
  set c := fun i => Global.scal (g 0) (y i)
  have hc : ∀ i, 0 < c i := fun i => h.scal_pos_everywhere le_rfl _
  obtain ⟨K, hK, hcov⟩ := hF.exhausts (√A + 1)
  obtain ⟨B, hB⟩ := hK.bddAbove_image ((Global.contMDiff_scal (hH 0)).continuous.continuousOn)
  have hR : 0 < Global.scal (g 0) o := h.scal_pos_everywhere le_rfl o
  -- so the curvature at the points stays away from zero
  have hlow : ∀ᶠ i in atTop, Global.scal (g 0) o ≤ (|B| + 1) * c i := by
    filter_upwards [hcov, hF.eventually_abs_scal_sub_lt hK one_pos] with i hi hi'
    obtain ⟨q, hq, hqo⟩ : o ∈ F i '' K := hi (show o ∈ ball _ (y i) (√A + 1) by
      rw [Riemannian.ball, mem_ofPred_eq, edist_scaleMetric (hc i) dist_nonneg (hd (y i) o)]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      rw [← Real.sqrt_sq (dist_nonneg (x := y i) (y := o)), ← Real.sqrt_mul (hc i).le,
        dist_comm]
      exact (Real.sqrt_le_sqrt (hsmall (φ i))).trans_lt (lt_add_one _))
    have h1 := hi' q hq
    rw [hqo] at h1
    change |Global.scal (scaleMetric (g 0) (c i)) o - Global.scal (hH 0) q| < 1 at h1
    rw [Global.scal_scaleMetric (hc i)] at h1
    have h2 : (c i)⁻¹ * Global.scal (g 0) o < |B| + 1 := by
      linarith [(abs_lt.1 h1).2, hB (mem_image_of_mem _ hq), le_abs_self B]
    rw [inv_mul_lt_iff₀ (hc i)] at h2
    linarith
  -- so the distances stay bounded
  obtain ⟨i, hi, hi'⟩ := ((((hfar.comp hσ.tendsto_atTop).comp hφ.tendsto_atTop)).eventually_gt_atTop
    √(|A| * (|B| + 1) / Global.scal (g 0) o) |>.and hlow).exists
  have h1 : dist o (y i) ^ 2 ≤ |A| * (|B| + 1) / Global.scal (g 0) o := by
    rw [le_div_iff₀ hR]
    calc dist o (y i) ^ 2 * Global.scal (g 0) o
        ≤ dist o (y i) ^ 2 * ((|B| + 1) * c i) := mul_le_mul_of_nonneg_left hi' (sq_nonneg _)
      _ = (|B| + 1) * (c i * dist o (y i) ^ 2) := by ring
      _ ≤ (|B| + 1) * |A| :=
          mul_le_mul_of_nonneg_left ((hsmall (φ i)).trans (le_abs_self A)) (by positivity)
      _ = |A| * (|B| + 1) := mul_comm _ _
  exact (hi.trans_le (Real.le_sqrt_of_sq_le h1)).false

/-- **Far points are centres of necks**, of every quality and in both directions, of scale small
compared with the distance from `o`. -/
theorem IsKappaSolution.exists_far_necks (hK4 : HasPrecompactness.{u} κ)
    (hK2 : HasCylinderRigidity κ) (h : IsKappaSolution κ g)
    (ho : Manifold.IsOrientableB (𝓡 3) M)
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) :=
        ⟨(g 0).toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    (o : M) {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ R₀, ∀ x, R₀ ≤ dist o x → ∃ (Q : ℝ) (φ φ₂ : Space 3 → M),
      IsNeck (g 0) ε Q φ ∧ IsNeck (g 0) ε Q φ₂ ∧ (∀ z, φ₂ z = φ (Neck.unitInversion z)) ∧
      (∃ a, ‖a‖ = 1 ∧ φ a = x) ∧ A ≤ √Q * dist o x := by
  by_contra hcon
  push Not at hcon
  choose x hfar hbad using fun k : ℕ => hcon k
  have hfar' : Tendsto (fun k => dist o (x k)) atTop atTop :=
    tendsto_atTop_mono hfar tendsto_natCast_atTop_atTop
  obtain ⟨φ, H, i₁, i₂, i₃, i₄, i₅, i₆, i₇, hH, p, F, hφ, hsol, hdH, hF⟩ :=
    h.exists_limit_at_points hK4 ho x
  set c := fun i => Global.scal (g 0) (x (φ i))
  have hc : ∀ i, 0 < c i := fun i => h.scal_pos_everywhere le_rfl _
  have hscale : Tendsto (fun i => √(c i) * dist o (x (φ i))) atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp ((h.tendsto_scal_mul_sq_dist hK4 ho hd o
      hfar').comp hφ.tendsto_atTop)).congr fun i => ?_
    show √(c i * dist o (x (φ i)) ^ 2) = _
    rw [Real.sqrt_mul (hc i).le, Real.sqrt_sq dist_nonneg]
  obtain ⟨σ, hσ, -⟩ := (h.nonneg 0 le_rfl).exists_line_of_isPointedLimit (h.isComplete 0 le_rfl)
    hd hdH hc hF o (hfar'.comp hφ.tendsto_atTop) hscale
  have hoH : Manifold.IsOrientableB (𝓡 3) H := hF.isOrientableB fun _ => ho
  obtain ⟨Q, ρ, hρ, hsurj, hinj⟩ := exists_isCylinderMap_of_line hK2 hsol hoH hdH hσ
  obtain ⟨w, hw, hwp⟩ : p ∈ ρ '' {0}ᶜ := hsurj.ge (mem_univ p)
  set r := ‖w‖
  have hr : 0 < r := norm_pos_iff.2 hw
  -- two cylinder maps with the base point on the middle sphere
  have hρ₁ : Surgery.IsCylinderMap (hH 0) Q (ρ ∘ fun z => r • z) := hρ.comp fun z hz => by
    simpa using Neck.isCylinderIsometryAt_dilation hr.ne' (LinearIsometryEquiv.refl ℝ _) hz
  have hρ₂ := hρ₁.comp fun z hz => Neck.isCylinderIsometryAt_unitInversion hz
  have hinj₁ : InjOn (ρ ∘ fun z => r • z) {0}ᶜ := fun a ha b hb hab =>
    smul_right_injective (Space 3) hr.ne' (hinj (smul_ne_zero hr.ne' ha) (smul_ne_zero hr.ne' hb)
      hab)
  have hinj₂ : InjOn ((ρ ∘ fun z => r • z) ∘ Neck.unitInversion) {0}ᶜ := fun a ha b hb hab => by
    rw [← Neck.unitInversion_unitInversion a, ← Neck.unitInversion_unitInversion b,
      hinj₁ (Neck.unitInversion_ne_zero ha) (Neck.unitInversion_ne_zero hb) hab]
  have hu : ‖r⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  have hu0 : r⁻¹ • w ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have hup : (ρ ∘ fun z => r • z) (r⁻¹ • w) = p := by
    simp [smul_inv_smul₀ hr.ne', hwp]
  obtain ⟨hn₁, hn₂⟩ : (∀ᶠ i in atTop, IsNeck (scaleMetric (g 0) (c i)) ε Q
      fun z => F i ((ρ ∘ fun z => r • z) z)) ∧ ∀ᶠ i in atTop,
      IsNeck (scaleMetric (g 0) (c i)) ε Q
        fun z => F i (((ρ ∘ fun z => r • z) ∘ Neck.unitInversion) z) :=
    ⟨hρ₁.eventually_isNeck_comp hF (hinj₁.mono fun _ => Surgery.ne_zero_of_mem_shell) hε,
      hρ₂.eventually_isNeck_comp hF (hinj₂.mono fun _ => Surgery.ne_zero_of_mem_shell) hε⟩
  obtain ⟨i, h₁, h₂, hbase, hlarge⟩ := (hn₁.and (hn₂.and (hF.base.and
    ((hscale.const_mul_atTop (Real.sqrt_pos.2 hρ.scale_pos)).eventually_ge_atTop A)))).exists
  refine (hbad (φ i) (c i * Q) _ _ (h₁.of_scaleMetric (hc i)) (h₂.of_scaleMetric (hc i))
    (fun z => rfl) ⟨r⁻¹ • w, hu, (congrArg (F i) hup).trans hbase⟩).not_ge ?_
  rw [Real.sqrt_mul (hc i).le]
  linarith

end KappaSolutions

end Riemannian
