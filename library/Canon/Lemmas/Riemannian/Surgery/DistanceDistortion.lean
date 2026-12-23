/-
The change of distances along a Ricci flow.
-/
import Canon.Lemmas.Riemannian.Geodesic.IndexForm
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceTime

/-!
# Distance distortion

Backwards in time the distance between two points grows at most linearly, at the rate given by
the bound on the integral of the Ricci curvature along a minimal geodesic.

* `Riemannian.IsRicciFlowOn.riemannianEDist_le_add`: if the slices on `[a, b]` are complete with
  bounded curvature and `Ric ≤ (n - 1) C` within distance `r` of `x` and of `y`, then
  `d_a(x, y) ≤ d_b(x, y) + 2 (n - 1) (C r + 1 / r) (b - a)`.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval

set_option maxSynthPendingDepth 3

namespace Riemannian

open AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Coord (Space)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

section Velocity

variable {g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {γ : ℝ → M}

/-- The square of the speed of a geodesic for a second metric, read in a chart. -/
theorem inner_velocity_eq {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M)
    {J : Set ℝ} (hm : MapsTo γ J e.source)
    (hJ : IsGeodesicOn (chartMetric g₀.inner e) e.target (e ∘ γ) J) {s : ℝ} (hs : s ∈ J) :
    ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 γ s ∧
      h.inner (γ s) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1) =
        chartMetric h.inner e (e (γ s)) (deriv (e ∘ γ) s) (deriv (e ∘ γ) s) := by
  obtain ⟨hc, -⟩ := hJ.contDiffOn (isMetricOn_chartMetric g₀ he)
  have hsymm : ContMDiffAt (𝓡 n) (𝓡 n) 1 e.symm (e (γ s)) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) he)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source (hm hs)))).of_le (by simp)
  have hγc : ContMDiffAt 𝓘(ℝ) (𝓡 n) 1 γ s := by
    refine (hsymm.comp s ((contMDiffOn_iff_contDiffOn.2
      (hc.of_le (by simp))).contMDiffAt (hJ.isOpen.mem_nhds hs))).congr_of_eventuallyEq ?_
    filter_upwards [hJ.isOpen.mem_nhds hs] with t ht
    simp [e.left_inv (hm ht)]
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 n) γ s := hγc.mdifferentiableAt one_ne_zero
  have hv : mfderiv (𝓡 n) (𝓡 n) e (γ s) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1) = deriv (e ∘ γ) s := by
    have h1 : mfderiv 𝓘(ℝ) (𝓡 n) (e ∘ γ) s (1 : ℝ) = deriv (e ∘ γ) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    rw [← h1, mfderiv_comp s (mdifferentiableAt_atlas he (hm hs)) hγ]
    rfl
  refine ⟨hγc, ?_⟩
  rw [← hv]
  exact (chartMetric_apply_mfderiv h he (hm hs) _ _).symm

/-- Along a geodesic the square of the speed for a second metric is continuous. -/
theorem continuousOn_inner_velocity {a b : ℝ} (hγ : ∀ s ∈ Icc a b, IsGeodesicAt g₀ γ s) :
    ContinuousOn
      (fun s => h.inner (γ s) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1) (mfderiv 𝓘(ℝ) (𝓡 n) γ s 1))
      (Icc a b) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  set e := chartAt (Space n) (γ s)
  have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
  set O := {t | IsGeodesicAt g₀ γ t ∧ γ t ∈ e.source}
  have hO : IsOpen O := isOpen_setOf_isGeodesicAt e
  have hJ := IsGeodesicAt.isGeodesicOn_chart hO (fun t ht => ht.1) he fun t ht => ht.2
  obtain ⟨hc, hv⟩ := hJ.contDiffOn (isMetricOn_chartMetric g₀ he)
  have hG := (isMetricOn_chartMetric h he).contDiffOn.continuousOn.comp hc.continuousOn
    fun t ht => hJ.mem t ht
  exact (((hG.clm_apply hv.continuousOn).clm_apply hv.continuousOn).congr fun t ht =>
    (inner_velocity_eq h he (fun t ht => ht.2) hJ ht).2).continuousAt
      (hO.mem_nhds ⟨hγ s hs, mem_chart_source _ _⟩)

end Velocity

namespace IsRicciFlowOn

variable {a b B : ℝ}

/-- The distances at two times of a flow of bounded curvature are comparable. -/
theorem riemannianEDist_le_exp_mul (hg : IsRicciFlowOn g (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ z, Global.derivSq (g t) 0 z ≤ B) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y) ≤ ENNReal.ofReal (Real.exp (n * √B * |t - s|)) *
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g s).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y) := by
  refine riemannianEDist_le_mul_of_inner_le (g s) (g t) (Real.exp_pos _) (fun z v => ?_) x y
  refine (Shi.inner_le_exp_mul hg (fun r hr => hB r hr z) hs ht v).trans_eq ?_
  rw [← Real.exp_nat_mul]
  push_cast
  ring_nf

/-- The distance a short time before a given time grows at most at the rate given by a bound on
the integral of the Ricci curvature along a minimal geodesic. -/
theorem eventually_riemannianEDist_le (hg : IsRicciFlowOn g (Icc a b)) {s : ℝ} (hs : s ∈ Ioc a b)
    {x y : M} {L : ℝ} (hL : 0 ≤ L) {γ : ℝ → M} (hγ0 : γ 0 = x) (hγL : γ L = y)
    (hγ : ∀ u ∈ Icc 0 L, IsUnitGeodesicAt (g s) γ u) {c ε : ℝ} (hε : 0 < ε)
    (hc : (∫ u in (0)..L, ricciAlong (g s) γ u) ≤ c) :
    ∀ᶠ t in 𝓝[<] s,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y) ≤ ENNReal.ofReal (L + (c + ε) * (s - t)) := by
  have hsI : s ∈ Icc a b := Ioc_subset_Icc_self hs
  -- the curvature is bounded along the geodesic
  obtain ⟨B, hB⟩ : ∃ B, ∀ t ∈ Icc a b, ∀ u ∈ Icc 0 L, Global.derivSq (g t) 0 (γ u) ≤ B := by
    have hK : IsCompact (Icc a b ×ˢ (γ '' Icc 0 L)) := isCompact_Icc.prod
      (isCompact_Icc.image_of_continuousOn fun u hu => (hγ u hu).1.continuousAt.continuousWithinAt)
    obtain ⟨B, hB⟩ := hK.bddAbove_image
      ((hg.continuousOn_derivSq 0).mono (prod_mono subset_rfl (subset_univ _)))
    exact ⟨B, fun t ht u hu => hB ⟨(t, γ u), ⟨ht, mem_image_of_mem γ hu⟩, rfl⟩⟩
  set κ := (n : ℝ) * √B
  have hκ : 0 ≤ κ := by positivity
  set v : ∀ u, TangentSpace (𝓡 n) (γ u) := fun u => mfderiv 𝓘(ℝ) (𝓡 n) γ u 1
  set f : ℝ → ℝ → ℝ := fun t u => √((g t).inner (γ u) (v u) (v u))
  have hgeo : ∀ u ∈ Icc 0 L, ∃ e ∈ atlas (Space n) M, ∃ J : Set ℝ, u ∈ J ∧ MapsTo γ J e.source ∧
      IsGeodesicOn (chartMetric (g s).inner e) e.target (e ∘ γ) J := fun u hu => (hγ u hu).1
  have hone : ∀ u ∈ Icc 0 L, (g s).inner (γ u) (v u) (v u) = 1 := fun u hu => by
    obtain ⟨e, he, J, huJ, hm, hJ⟩ := hgeo u hu
    exact (inner_velocity_eq (g s) he hm hJ huJ).2.trans ((hγ u hu).2 e he (hm huJ))
  have hγc : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 L) := fun u hu => by
    obtain ⟨e, he, J, huJ, hm, hJ⟩ := hgeo u hu
    exact (inner_velocity_eq (g s) he hm hJ huJ).1.contMDiffWithinAt
  have hfc : ∀ t, ContinuousOn (f t) (Icc 0 L) := fun t =>
    Real.continuous_sqrt.comp_continuousOn
      (continuousOn_inner_velocity (g t) fun u hu => (hγ u hu).1)
  -- the rate at each point of the geodesic
  have hlim : ∀ u ∈ Icc 0 L, Tendsto (fun t => (f t u - 1) / (s - t)) (𝓝[<] s)
      (𝓝 (ricciAlong (g s) γ u)) := fun u hu => by
    have hd : HasDerivWithinAt (fun t => f t u) (-ricciAlong (g s) γ u) (Icc a b) s := by
      refine ((hg.hasDerivWithinAt_inner s hsI (γ u) (v u) (v u)).sqrt
        (by rw [hone u hu]; exact one_ne_zero)).congr_deriv ?_
      rw [hone u hu, Real.sqrt_one]
      simp only [ricciAlong, v]
      ring
    have h1 := ((hasDerivWithinAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hs.1) fun t ht =>
        show t ∈ Icc a b \ {s} from ⟨⟨ht.1, ht.2.le.trans hs.2⟩, ht.2.ne⟩))).neg
    rw [neg_neg] at h1
    refine h1.congr fun t => ?_
    rw [slope_def_field, show f s u = 1 by simp [f, hone u hu], ← div_neg, neg_sub]
  have hbound : ∀ t ∈ Ico a s, ∀ u ∈ Icc 0 L,
      |(f t u - 1) / (s - t)| ≤ κ * Real.exp (κ * (b - a)) := by
    intro t ht u hu
    have hh : 0 < s - t := sub_pos.2 ht.2
    have htI : t ∈ Icc a b := ⟨ht.1, ht.2.le.trans hs.2⟩
    have hexp : Real.exp (2 * κ * (s - t)) = Real.exp (κ * (s - t)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have hup : f t u ≤ Real.exp (κ * (s - t)) := by
      rw [← Real.sqrt_sq (Real.exp_pos (κ * (s - t))).le, ← hexp]
      refine Real.sqrt_le_sqrt
        ((Shi.inner_le_exp_mul hg (fun r hr => hB r hr u hu) hsI htI (v u)).trans_eq ?_)
      rw [hone u hu, mul_one, abs_sub_comm, abs_of_pos hh]
    have hlow : 1 ≤ Real.exp (κ * (s - t)) * f t u := by
      rw [← Real.sqrt_one, ← Real.sqrt_sq (Real.exp_pos (κ * (s - t))).le, ← hexp,
        ← Real.sqrt_mul (Real.exp_pos _).le]
      refine Real.sqrt_le_sqrt ?_
      rw [← hone u hu]
      refine (Shi.inner_le_exp_mul hg (fun r hr => hB r hr u hu) htI hsI (v u)).trans_eq ?_
      rw [abs_of_pos hh]
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    set w := κ * (s - t)
    have hw : 0 ≤ w := mul_nonneg hκ hh.le
    have hwb : Real.exp w ≤ Real.exp (κ * (b - a)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hs.2, ht.1]) hκ)
    have h1 : Real.exp w - 1 ≤ w * Real.exp w := by
      have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-w)) (Real.exp_pos w).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      linarith
    have h2 : |f t u - 1| ≤ Real.exp w - 1 := by
      rw [abs_le]
      constructor <;> nlinarith [Real.one_le_exp hw, Real.sqrt_nonneg
        ((g t).inner (γ u) (v u) (v u))]
    calc |f t u - 1| ≤ w * Real.exp w := h2.trans h1
      _ ≤ w * Real.exp (κ * (b - a)) := mul_le_mul_of_nonneg_left hwb hw
      _ = κ * Real.exp (κ * (b - a)) * (s - t) := by ring
  have hIoc : Ι (0 : ℝ) L = Ioc 0 L := uIoc_of_le hL
  have hint : Tendsto (fun t => ∫ u in (0)..L, (f t u - 1) / (s - t)) (𝓝[<] s)
      (𝓝 (∫ u in (0)..L, ricciAlong (g s) γ u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => κ * Real.exp (κ * (b - a))) (Eventually.of_forall fun t => ?_) ?_
      intervalIntegrable_const (ae_of_all _ fun u hu => hlim u ?_)
    · rw [hIoc]
      exact (((hfc t).sub continuousOn_const).div_const _).mono Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ico_mem_nhdsLT hs.1] with t ht
      refine ae_of_all _ fun u hu => ?_
      rw [hIoc] at hu
      exact (Real.norm_eq_abs _).trans_le (hbound t ht u (Ioc_subset_Icc_self hu))
    · rw [hIoc] at hu
      exact Ioc_subset_Icc_self hu
  filter_upwards [hint.eventually (gt_mem_nhds (hc.trans_lt (lt_add_of_pos_right c hε))),
    self_mem_nhdsWithin] with t ht hts
  have hh : 0 < s - t := sub_pos.2 hts
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
  have hi : IntervalIntegrable (f t) volume 0 L := (hfc t).intervalIntegrable_of_Icc hL
  have hlen : Manifold.pathELength (𝓡 n) γ 0 L = ENNReal.ofReal (∫ u in (0)..L, f t u) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, intervalIntegral.integral_of_le hL,
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
        ((hfc t).integrableOn_Icc) (ae_of_all _ fun u => Real.sqrt_nonneg _)]
    exact setLIntegral_congr_fun measurableSet_Icc fun u _ => enorm_tangentSpace_eq (g t) _
  refine (Manifold.riemannianEDist_le_pathELength hγc hγ0 hγL hL).trans ?_
  rw [hlen]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const, div_lt_iff₀ hh] at ht
  simp only [smul_eq_mul, sub_zero, mul_one] at ht
  linarith

/-- **Distance distortion.** On a flow of complete metrics of bounded curvature with
`Ric ≤ (n - 1) C` within distance `r` of `x` and of `y`, the distance of `x` and `y` grows
backwards at most at the rate `2 (n - 1) (C r + 1 / r)`. -/
theorem riemannianEDist_le_add [T2Space M] (hn : 1 ≤ n) (hg : IsRicciFlowOn g (Icc a b))
    (hcompl : ∀ t ∈ Icc a b, IsComplete (g t))
    (hB : ∀ t ∈ Icc a b, ∀ z, Global.derivSq (g t) 0 z ≤ B) (hab : a ≤ b) {x y : M} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hRic : ∀ t ∈ Icc a b, ∀ z,
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x z ≤ ENNReal.ofReal r ∨
        Manifold.riemannianEDist (𝓡 n) y z ≤ ENNReal.ofReal r) →
      ∀ v, ricciTensor (g t) z v v ≤ (n - 1) * C * (g t).inner z v v) :
    (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g a).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y) ≤
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g b).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y) +
        ENNReal.ofReal (2 * (n - 1) * (C * r + r⁻¹) * (b - a)) := by
  set d : ℝ → ℝ≥0∞ := fun t =>
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g t).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 n) x y
  show d a ≤ d b + _
  rcases eq_or_ne (d b) ⊤ with htop | htop
  · rw [htop, top_add]
    exact le_top
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  set κ := (n : ℝ) * √B
  have hfin : ∀ t ∈ Icc a b, d t ≠ ⊤ := fun t ht => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) (hg.riemannianEDist_le_exp_mul hB hbI ht x y)
  set D : ℝ → ℝ := fun t => (d t).toReal
  have hcomp : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, D t ≤ Real.exp (κ * |t - s|) * D s :=
    fun s hs t ht => by
      rw [← ENNReal.toReal_ofReal (Real.exp_pos (κ * |t - s|)).le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin s hs))
        (hg.riemannianEDist_le_exp_mul hB hs ht x y)
  have hcont : ContinuousOn D (Icc a b) := by
    intro s hs
    have hexp : ∀ q : ℝ, Tendsto (fun t => Real.exp (q * |t - s|) * D s) (𝓝[Icc a b] s)
        (𝓝 (D s)) := fun q => by
      have h1 : Continuous fun t => Real.exp (q * |t - s|) * D s := by fun_prop
      simpa using (h1.tendsto s).mono_left (nhdsWithin_le_nhds (s := Icc a b))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hexp (-κ)) (hexp κ) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), abs_sub_comm]
      exact hcomp t ht s hs
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hcomp s hs t ht
  set c := 2 * ((n : ℝ) - 1) * (C * r + r⁻¹)
  have hn1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  have hc : 0 ≤ c := by positivity
  suffices hD : D a ≤ D b + c * (b - a) by
    refine (ENNReal.le_ofReal_iff_toReal_le (hfin a (left_mem_Icc.2 hab))
      (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hc (sub_nonneg.2 hab)))).2 hD |>.trans_eq ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hc (sub_nonneg.2 hab)),
      ENNReal.ofReal_toReal htop]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (b - a + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  set φ : ℝ → ℝ := fun t => D t + (c + ε) * t
  set S := Icc a b ∩ φ ⁻¹' Iic (φ b)
  have hS : IsClosed S := (hcont.add (by fun_prop)).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_Iic
  have hSb : BddBelow S := bddBelow_Icc.mono inter_subset_left
  have hm : sInf S ∈ S := hS.csInf_mem ⟨b, hbI, le_refl (φ b)⟩ hSb
  set m := sInf S
  have hma : m = a := by
    by_contra hne
    have hmI : m ∈ Ioc a b := ⟨lt_of_le_of_ne hm.1.1 (Ne.symm hne), hm.1.2⟩
    have hev : ∀ᶠ t in 𝓝[<] m, t ∈ Icc a b → D t ≤ D m + (c + ε) * (m - t) := by
      rcases eq_or_lt_of_le (show 0 ≤ D m from ENNReal.toReal_nonneg) with h0 | h0
      · filter_upwards [self_mem_nhdsWithin] with t htm htI
        refine (hcomp m hm.1 t htI).trans ?_
        rw [← h0, mul_zero, zero_add]
        exact mul_nonneg (by linarith) (sub_nonneg.2 (le_of_lt htm))
      · let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
          ⟨(g m).toRiemannianMetric⟩
        obtain ⟨γ, δ', hδ', hγ0, hγL, hγ, hmin⟩ := exists_minimal_geodesic (g m) h0
          (show Manifold.riemannianEDist (𝓡 n) x y = ENNReal.ofReal (D m) from
            (ENNReal.ofReal_toReal (hfin m hm.1)).symm)
          (isCompact_setOf_riemannianEDist_le (g m) (hcompl m hm.1) x _)
        have hγ' : ∀ u ∈ Icc 0 (D m), IsUnitGeodesicAt (g m) γ u := fun u hu =>
          hγ u ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hle : (∫ u in (0)..(D m), ricciAlong (g m) γ u) ≤ c := by
          refine integral_ricciAlong_le_of_nonneg hn hr h0 hC hγ'
            (by simpa using hmin 0 (D m) le_rfl h0.le le_rfl) fun u hu hend => ?_
          obtain ⟨e, he, J, huJ, hmJ, hJ⟩ := (hγ' u hu).1
          have h1 : (g m).inner (γ u) (mfderiv 𝓘(ℝ) (𝓡 n) γ u 1)
              (mfderiv 𝓘(ℝ) (𝓡 n) γ u 1) = 1 :=
            (inner_velocity_eq (g m) he hmJ hJ huJ).2.trans ((hγ' u hu).2 e he (hmJ huJ))
          refine (hRic m hm.1 (γ u) ?_ _).trans_eq (by rw [h1, mul_one])
          rcases hend with hend | hend
          · left
            rw [← hγ0, hmin 0 u le_rfl hu.1 hu.2, sub_zero]
            exact ENNReal.ofReal_le_ofReal hend
          · right
            rw [← hγL, Manifold.riemannianEDist_comm, hmin u (D m) hu.1 hu.2 le_rfl]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        filter_upwards [eventually_riemannianEDist_le hg hmI h0.le hγ0 hγL hγ' hε hle,
          self_mem_nhdsWithin] with t ht htm _
        exact ENNReal.toReal_le_of_le_ofReal
          (add_nonneg h0.le (mul_nonneg (by linarith) (sub_pos.2 htm).le)) ht
    obtain ⟨t, ht, htI⟩ := (hev.and (Ico_mem_nhdsLT hmI.1)).exists
    have htI' : t ∈ Icc a b := ⟨htI.1, htI.2.le.trans hmI.2⟩
    have : φ t ≤ φ b := le_trans (by have := ht htI'; simp only [φ]; linarith) hm.2
    exact absurd (csInf_le hSb ⟨htI', this⟩) (not_le.2 htI.2)
  have h1 : φ a ≤ φ b := hma ▸ hm.2
  have h2 : ε * (b - a) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  simp only [φ] at h1
  linarith

end IsRicciFlowOn

end Riemannian
