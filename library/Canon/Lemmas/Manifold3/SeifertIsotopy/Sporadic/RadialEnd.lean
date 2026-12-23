/-
Curves of a level turned into radii at discs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelDisc
import Canon.Lemmas.Port.Analysis.SmoothTransition

/-!
# Radial ends

A regular embedded curve of a level that first meets a small disc at a point where it crosses the
circle inwards can be ended inside the disc: in polar coordinates the radius goes on falling to
zero and the angle is turned to any real number, so the new end is a radius at unit speed, after
any number of turns.

## Main definitions

* `Manifold3.SeifertIsotopy.IsLevelCurve`

## Main results

* `Manifold3.SeifertIsotopy.IsLevelCurve.exists_radialEnd_angle`
* `Manifold3.SeifertIsotopy.IsLevelCurve.exists_radialEnd`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {T R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M} {A : ℝ → M} {J : Set ℝ}

/-- A smooth regular curve without double points in the level `T`, over an open set of times. -/
structure IsLevelCurve (h : M → ℝ) (T : ℝ) (A : ℝ → M) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ A J
  level : ∀ u ∈ J, h (A u) = T
  velocity : ∀ u ∈ J, curveVelocity A u ≠ 0
  injOn : InjOn A J

/-- A smooth logarithm of a curve of the plane near a time, with a given value there. -/
theorem exists_log_lift {z : ℝ → ℂ} {v : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hz : ContDiffOn ℝ ∞ z S) (hvS : v ∈ S) (hv : z v ≠ 0) :
    ∃ N ∈ 𝓝 v, ∀ w ∈ N, ∀ Lw : ℂ, Complex.exp Lw = z w →
      ∃ L : ℝ → ℂ, (∀ u ∈ N, ContDiffAt ℝ ∞ L u ∧ Complex.exp (L u) = z u) ∧ L w = Lw ∧
        ∀ u, L u - L w = Complex.log (z u / z v) - Complex.log (z w / z v) := by
  have hone : z v / z v ∈ Complex.slitPlane := by
    rw [div_self hv]
    exact Complex.one_mem_slitPlane
  set g : ℝ → ℂ := fun u => z u / z v
  have hg : ∀ u ∈ S, ContDiffAt ℝ ∞ g u := fun u hu =>
    (hz.contDiffAt (hS.mem_nhds hu)).div_const (z v)
  have hslit : ∀ᶠ u in 𝓝 v, g u ∈ Complex.slitPlane :=
    (hg v hvS).continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hone)
  have hsm : ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ g u := by
    filter_upwards [hS.mem_nhds hvS] with u hu
    exact hg u hu
  refine ⟨_, hslit.and hsm, fun w hw Lw hLw => ?_⟩
  set L₀ : ℝ → ℂ := fun u => Complex.log (g u) + Complex.log (z v)
  have hexp : ∀ u, g u ∈ Complex.slitPlane → Complex.exp (L₀ u) = z u := fun u hu => by
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hu), Complex.exp_log hv]
    exact div_mul_cancel₀ _ hv
  refine ⟨fun u => L₀ u + (Lw - L₀ w), fun u hu => ⟨?_, ?_⟩, by ring,
    fun u => by simp only [L₀, g]; ring⟩
  · exact (((Complex.contDiffAt_log hu.1).restrict_scalars ℝ).comp u hu.2).add contDiffAt_const
      |>.add contDiffAt_const
  · rw [Complex.exp_add, hexp u hu.1, Complex.exp_sub, hLw, hexp w hw.1, div_self, mul_one]
    rw [← hexp w hw.1]
    exact Complex.exp_ne_zero _

namespace IsLevelCurve

/-- The part of a curve before its crossing of a circle stays off a slightly larger disc. -/
theorem exists_gap [T2Space M] (hA : IsLevelCurve h T A J) (hq : IsLevelDisc h T q Q O R)
    {a b ρ : ℝ} (hab : Icc a b ⊆ J) (hρ : ρ < R)
    (hout : ∀ u ∈ Icc a b, A u ∉ q '' closedBall 0 ρ) :
    ∃ ρ', ρ < ρ' ∧ ρ' < R ∧ ∀ u ∈ Icc a b, A u ∉ q '' closedBall 0 ρ' := by
  have hK : IsClosed (A '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hA.smooth.continuousOn.mono hab)).isClosed
  set G := ball (0 : ℂ) R ∩ q ⁻¹' (A '' Icc a b)ᶜ
  have hG : IsOpen G := hq.continuousOn.isOpen_inter_preimage isOpen_ball hK.isOpen_compl
  have hsub : closedBall (0 : ℂ) ρ ⊆ G := fun z hz =>
    ⟨closedBall_subset_ball hρ hz, fun ⟨u, hu, he⟩ => hout u hu ⟨z, hz, he.symm⟩⟩
  by_cases hρ0 : ρ < 0
  · refine ⟨ρ / 2, by linarith, by linarith [hq.pos], fun u _ => ?_⟩
    rw [closedBall_eq_empty.2 (by linarith), image_empty]
    exact notMem_empty _
  obtain ⟨ε, hε, hεG⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_cthickening_subset_open hG hsub
  refine ⟨ρ + min ε (R - ρ) / 2, by linarith [lt_min hε (sub_pos.2 hρ)],
    by linarith [min_le_right ε (R - ρ)], fun u hu ⟨z, hz, he⟩ => ?_⟩
  have hzG : z ∈ G := by
    refine hεG ?_
    rw [cthickening_closedBall hε.le (not_lt.1 hρ0)]
    exact closedBall_subset_closedBall
      (by linarith [min_le_left ε (R - ρ), lt_min hε (sub_pos.2 hρ)]) hz
  exact hzG.2 ⟨u, hu, he.symm⟩

/-- **A radial end.** The curve crosses the circle of radius `ρ` inwards at `v` and is outside it
since `a`. From some time `w` before `v` it may be continued in the disc in polar coordinates,
starting with any logarithm of its point, to reach the centre at some time `c` as a radius at unit
speed whose angle is any real number. On the way its angle is nearly between the first and the
last. -/
theorem exists_radialEnd_angle [T2Space M] (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {a v w₀ ρ ρ₁ : ℝ} (ha : a ≤ w₀) (hw₀ : w₀ < v)
    (hav : Icc a v ⊆ J) (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) (hρR : ρ₁ ≤ R) (hvO : A v ∈ O)
    (hvρ : ‖Q (A v)‖ = ρ) (hd : deriv (fun u => ‖Q (A u)‖) v < 0)
    (hout : ∀ u ∈ Ico a v, A u ∉ q '' closedBall 0 ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Ioo w₀ v, A w ∈ O ∧ Q (A w) ≠ 0 ∧ ∀ Lw : ℂ, Complex.exp Lw = Q (A w) → ∀ θs : ℝ,
      ∃ (A' : ℝ → M) (J' : Set ℝ) (c κ : ℝ) (Λ : ℝ → ℂ), IsLevelCurve h T A' J' ∧ v < c ∧
        Icc a c ⊆ J' ∧ 0 < κ ∧ (∀ u ≤ w, A' u = A u) ∧ A' c = q 0 ∧
        (∀ u ∈ Icc w c, A' u ∈ q '' ball 0 ρ₁) ∧ ContinuousOn Λ (Ico w c) ∧ Λ w = Lw ∧
        (∀ u ∈ Ico w c, A' u = q (Complex.exp (Λ u)) ∧ (Λ u).re < Real.log ρ₁) ∧
        (∀ u ∈ Icc (c - κ) c, A' u = q (((c - u : ℝ) : ℂ) * Complex.exp (θs * Complex.I))) ∧
        (∀ u ∈ Ico (c - κ) c, (Λ u).im = θs) ∧
        ∀ u ∈ Ico w c, (Λ u).im ∈ Icc (min Lw.im θs - δ) (max Lw.im θs + δ) := by
  classical
  set z : ℝ → ℂ := fun u => Q (A u)
  set f : ℝ → ℝ := fun u => ‖z u‖
  set N₀ := J ∩ A ⁻¹' O
  have hN₀ : IsOpen N₀ := hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hq.isOpen
  have hzs : ContDiffOn ℝ ∞ z N₀ := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp (hA.smooth.mono inter_subset_left) fun u hu => hu.2)
  have hvN : v ∈ N₀ := ⟨hav (right_mem_Icc.2 (ha.trans hw₀.le)), hvO⟩
  have hzv : z v ≠ 0 := fun h0 => by simp [z] at h0; simp [h0] at hvρ; linarith
  have hzsv := hzs.contDiffAt (hN₀.mem_nhds hvN)
  have hfs : ∀ u, u ∈ N₀ → z u ≠ 0 → ContDiffAt ℝ ∞ f u := fun u hu h0 =>
    (contDiffAt_norm ℝ h0).comp u (hzs.contDiffAt (hN₀.mem_nhds hu))
  have hfd : ∀ᶠ u in 𝓝 v, deriv f u < 0 := by
    have hN : IsOpen (N₀ ∩ z ⁻¹' {0}ᶜ) :=
      hzs.continuousOn.isOpen_inter_preimage hN₀ isOpen_compl_singleton
    have hNs : ContDiffOn ℝ ∞ f (N₀ ∩ z ⁻¹' {0}ᶜ) := fun u hu =>
      (hfs u hu.1 hu.2).contDiffWithinAt
    exact ((hNs.continuousOn_deriv_of_isOpen hN (by simp)).continuousAt
      (hN.mem_nhds ⟨hvN, hzv⟩)).eventually (gt_mem_nhds hd)
  have hturn : {u | |(Complex.log (z u / z v)).im| < δ / 2} ∈ 𝓝 v := by
    have hc : ContinuousAt (fun u => |(Complex.log (z u / z v)).im|) v :=
      (Complex.continuous_im.continuousAt.comp (ContinuousAt.clog (hzsv.continuousAt.div_const _)
        (by rw [div_self hzv]; exact Complex.one_mem_slitPlane))).abs
    exact hc.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [div_self hzv] using half_pos hδ))
  obtain ⟨Nl, hNl, hlift⟩ := exists_log_lift hN₀ hzs hvN hzv
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (hN₀.mem_nhds hvN) hNl)
    (inter_mem hfd (inter_mem (hzsv.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hzv))
      hturn)))
  have hnear : ∀ u, |u - v| < η → u ∈ N₀ ∧ u ∈ Nl ∧ deriv f u < 0 ∧ z u ≠ 0 := fun u hu => by
    obtain ⟨⟨h1, h2⟩, h3, h4, -⟩ := hball (by rwa [Metric.mem_ball, Real.dist_eq])
    exact ⟨h1, h2, h3, h4⟩
  have hsmall : ∀ u, |u - v| < η → |(Complex.log (z u / z v)).im| < δ / 2 := fun u hu =>
    (hball (by rwa [Metric.mem_ball, Real.dist_eq])).2.2.2
  -- an open interval to the left of `a` and a larger radius
  set v₁ := max w₀ (v - η / 2)
  have hv₁ : w₀ ≤ v₁ ∧ v - η / 2 ≤ v₁ ∧ v₁ < v :=
    ⟨le_max_left _ _, le_max_right _ _, max_lt hw₀ (by linarith)⟩
  have hKc : IsCompact (q '' closedBall 0 ρ) := hq.isCompact_image (by linarith)
  obtain ⟨a', ha'a, ha'sub⟩ : ∃ a' < a, Icc a' a ⊆ J ∩ A ⁻¹' (q '' closedBall 0 ρ)ᶜ := by
    have hop : IsOpen (J ∩ A ⁻¹' (q '' closedBall 0 ρ)ᶜ) :=
      hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hKc.isClosed.isOpen_compl
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hop.mem_nhds
      ⟨hav (left_mem_Icc.2 (ha.trans hw₀.le)), hout a ⟨le_rfl, ha.trans_lt hw₀⟩⟩)
    refine ⟨a - ε / 2, by linarith, fun u hu => hεs ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hav' : ∀ u ∈ Icc a' v, u ∈ J := fun u hu => (le_total u a).elim
    (fun h' => (ha'sub ⟨hu.1, h'⟩).1) fun h' => hav ⟨h', hu.2⟩
  have hout' : ∀ u ∈ Ico a' v, A u ∉ q '' closedBall 0 ρ := fun u hu => (le_total u a).elim
    (fun h' => (ha'sub ⟨hu.1, h'⟩).2) fun h' => hout u ⟨h', hu.2⟩
  obtain ⟨ρ', hρρ', hρ'R, hgap⟩ := hA.exists_gap hq (a := a') (b := v₁)
    (fun u hu => hav' u ⟨hu.1, hu.2.trans hv₁.2.2.le⟩) (show ρ < R by linarith)
    fun u hu => hout' u ⟨hu.1, hu.2.trans_lt hv₁.2.2⟩
  have hfmono : StrictAntiOn f (Icc (v - η / 2) v) := by
    have hin : ∀ u ∈ Icc (v - η / 2) v, |u - v| < η := fun u hu => by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u hu => ?_) fun u hu =>
      (hnear u (hin u (interior_subset hu))).2.2.1
    obtain ⟨h1, -, -, h2⟩ := hnear u (hin u hu)
    exact (hfs u h1 h2).continuousAt.continuousWithinAt
  obtain ⟨w, hwI, hfw⟩ : ∃ w ∈ Ioo v₁ v, f w < min ρ' ρ₁ := by
    have h1 : f v < min ρ' ρ₁ := by
      show ‖Q (A v)‖ < _
      rw [hvρ]
      exact lt_min hρρ' hρ₁
    obtain ⟨r, hr1, hr2⟩ := (((hfs v hvN hzv).continuousAt.eventually
      (gt_mem_nhds h1)).filter_mono (nhdsWithin_le_nhds (s := Iio v))).and
      (Ioo_mem_nhdsLT hv₁.2.2) |>.exists
    exact ⟨r, hr2, hr1⟩
  have hwη : |w - v| < η := by rw [abs_lt]; constructor <;> linarith [hwI.1, hwI.2]
  have hwIcc : w ∈ Icc (v - η / 2) v := ⟨by linarith [hwI.1], hwI.2.le⟩
  have hfρ : ρ < f w := by
    have := hfmono hwIcc (right_mem_Icc.2 (by linarith)) hwI.2
    rwa [show f v = ρ from hvρ] at this
  have houtw : ∀ u ∈ Ico a' w, A u ∉ q '' closedBall 0 (f w) := fun u hu ⟨y, hy, he⟩ => by
    rcases le_or_gt u v₁ with h' | h'
    · exact hgap u ⟨hu.1, h'⟩ ⟨y, closedBall_subset_closedBall
        (hfw.le.trans (min_le_left _ _)) hy, he⟩
    · have hu' : u ∈ Icc (v - η / 2) v := ⟨by linarith, by linarith [hu.2, hwI.2]⟩
      have hz : z u = y := by
        show Q (A u) = y
        rw [← he, hq.left_inv y (closedBall_subset_ball
          (hfw.trans_le ((min_le_right _ _).trans hρR)) hy)]
      have h2 : f w < ‖y‖ := hz ▸ hfmono hu' hwIcc hu.2
      rw [mem_closedBall_zero_iff] at hy
      linarith
  refine ⟨w, ⟨hv₁.1.trans_lt hwI.1, hwI.2⟩, (hnear w hwη).1.2, (hnear w hwη).2.2.2,
    fun Lw hLw θs => ?_⟩
  obtain ⟨L, hL, hLwv, hLd⟩ := hlift w (hnear w hwη).2.1 Lw hLw
  -- the angle
  set c₁ := (ρ + 2 * f w) / 3
  set c₂ := (2 * ρ + f w) / 3
  have hc12 : ρ < c₂ ∧ c₂ < c₁ ∧ c₁ < f w := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [c₁, c₂] <;> linarith
  set sA : ℝ → ℝ := fun u => Real.smoothTransition ((c₁ - f u) / (c₁ - c₂))
  obtain ⟨w₃, hw₃, hfw₃⟩ : ∃ w₃ ∈ Ioo (max w (v - ρ / 4)) v, f w₃ < c₂ := by
    have h1 : f v < c₂ := (show f v = ρ from hvρ).trans_lt hc12.1
    obtain ⟨r, hr1, hr2⟩ := (((hfs v hvN hzv).continuousAt.eventually
      (gt_mem_nhds h1)).filter_mono (nhdsWithin_le_nhds (s := Iio v))).and
      (Ioo_mem_nhdsLT (max_lt hwI.2 (by linarith : v - ρ / 4 < v))) |>.exists
    exact ⟨r, hr2, hr1⟩
  have hww₃ : w < w₃ := (le_max_left _ _).trans_lt hw₃.1
  have hρw₃ : v - ρ / 4 < w₃ := (le_max_right _ _).trans_lt hw₃.1
  set sR : ℝ → ℝ := fun u => Real.smoothTransition ((u - w₃) / (v - w₃))
  have hsR0 : ∀ u ≤ w₃, sR u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hw₃.2]))
  have hsR1 : ∀ u, v ≤ u → sR u = 1 := fun u hu => Real.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (by linarith [hw₃.2])]; linarith)
  have hsRs : ContDiff ℝ ∞ sR :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  set c := w₃ + ρ / 2
  have hvc : v < c := by simp only [c]; linarith
  set rad : ℝ → ℝ := fun u => (1 - sR u) * f u + sR u * (c - u)
  set ang : ℝ → ℝ := fun u =>
    (1 - sR u) * ((1 - sA u) * (L u).im + sA u * θs) + sR u * θs
  set Z : ℝ → ℂ := fun u => (rad u : ℂ) * Complex.exp ((ang u : ℂ) * Complex.I)
  -- smoothness in polar coordinates
  have hin : ∀ u ∈ Icc w v, |u - v| < η := fun u hu => by
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hwI.1]
  have hnb : ∀ᶠ u in 𝓝 w, |u - v| < η :=
    (continuous_id.sub continuous_const).abs.continuousAt.eventually (gt_mem_nhds hwη)
  have hsmooth : ∀ u, |u - v| < η ∨ v < u → ContDiffAt ℝ ∞ rad u ∧ ContDiffAt ℝ ∞ ang u := by
    rintro u (hu | hu)
    · obtain ⟨h1, h2, -, h3⟩ := hnear u hu
      have hsA : ContDiffAt ℝ ∞ sA u := Real.smoothTransition.contDiffAt.comp u
        (((contDiffAt_const.sub (hfs u h1 h3))).div_const _)
      exact ⟨((contDiffAt_const.sub hsRs.contDiffAt).mul (hfs u h1 h3)).add
          (hsRs.contDiffAt.mul (contDiffAt_const.sub contDiffAt_id)),
        ((contDiffAt_const.sub hsRs.contDiffAt).mul (((contDiffAt_const.sub hsA).mul
          ((Complex.imCLM.contDiff.contDiffAt).comp u (hL u h2).1)).add
            (hsA.mul contDiffAt_const))).add (hsRs.contDiffAt.mul contDiffAt_const)⟩
    · refine ⟨(contDiffAt_const.sub contDiffAt_id : ContDiffAt ℝ ∞ (fun r : ℝ => c - r) u)
          |>.congr_of_eventuallyEq ?_,
        (contDiffAt_const (c := θs)).congr_of_eventuallyEq ?_⟩ <;>
      · filter_upwards [Ioi_mem_nhds hu] with r hr
        simp [rad, ang, hsR1 r (le_of_lt hr)]
  have hradd : ∀ u, w ≤ u → deriv rad u < 0 := fun u hu => by
    rcases le_or_gt u v with huv | huv
    · obtain ⟨h1, -, h2, h3⟩ := hnear u (hin u ⟨hu, huv⟩)
      have hfu := ((hfs u h1 h3).differentiableAt (by simp)).hasDerivAt
      have hs := ((hsRs.differentiable (by simp)) u).hasDerivAt
      have hder : HasDerivAt rad ((1 - sR u) * deriv f u - sR u + deriv sR u * (c - u - f u)) u :=
        ((hs.const_sub 1).mul hfu).add (hs.mul ((hasDerivAt_id u).const_sub c))
          |>.congr_deriv (by simp only [id_eq]; ring)
      rw [hder.deriv]
      have hsmono : 0 ≤ deriv sR u := Monotone.deriv_nonneg (fun r s hrs =>
        Real.smoothTransition.monotone (by
          gcongr
          linarith [hw₃.2])) 
      have hs01 : 0 ≤ sR u ∧ sR u ≤ 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      rcases le_or_gt u w₃ with h4 | h4
      · have hs0 : deriv sR u = 0 := by
          rcases h4.eq_or_lt with h5 | h5
          · have hmin : IsLocalMin sR u := Eventually.of_forall fun r => by
              rw [hsR0 u h4]; exact Real.smoothTransition.nonneg _
            exact hmin.deriv_eq_zero
          · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
            filter_upwards [Iio_mem_nhds h5] with r hr
            exact hsR0 r (le_of_lt hr)
        rw [hs0, hsR0 u h4]
        linarith
      · have hfge : ρ ≤ f u := by
          rw [show ρ = f v from hvρ.symm]
          exact hfmono.antitoneOn ⟨by linarith [hwI.1], huv⟩ (right_mem_Icc.2 (by linarith)) huv
        have h5 : deriv sR u * (c - u - f u) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hsmono (by simp only [c]; linarith)
        rcases hs01.1.eq_or_lt with h6 | h6
        · rw [← h6]
          linarith
        · nlinarith [hs01.2, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs01.2) h2.le]
    · have hev : rad =ᶠ[𝓝 u] fun r => c - r := by
        filter_upwards [Ioi_mem_nhds huv] with r hr
        simp [rad, hsR1 r (le_of_lt hr)]
      rw [hev.deriv_eq]
      simp
  set κ := min (ρ / 8) (c - v) / 2
  have hκ : 0 < κ := half_pos (lt_min (by linarith) (by linarith))
  have hκ' : κ < ρ / 8 ∧ κ < c - v := ⟨(half_lt_self (lt_min (by linarith) (by linarith))).trans_le
    (min_le_left _ _), (half_lt_self (lt_min (by linarith) (by linarith))).trans_le
    (min_le_right _ _)⟩
  have hsmK : ∀ u ∈ Icc w (c + κ), |u - v| < η ∨ v < u := fun u hu => by
    rcases le_or_gt u v with h' | h'
    · exact Or.inl (hin u ⟨hu.1, h'⟩)
    · exact Or.inr h'
  have hradmono : StrictAntiOn rad (Icc w (c + κ)) := strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun u hu => (hsmooth u (hsmK u hu)).1.continuousAt.continuousWithinAt)
    fun u hu => hradd u (interior_subset hu).1
  have hwK : w ∈ Icc w (c + κ) := left_mem_Icc.2 (by linarith [hwI.2])
  have hradw : rad w = f w := by simp [rad, hsR0 w hww₃.le]
  have hradend : ∀ u, v ≤ u → rad u = c - u ∧ ang u = θs := fun u hu => by
    simp [rad, ang, hsR1 u hu]
  have hbound : ∀ u ∈ Icc w (c + κ), -κ ≤ rad u ∧ rad u ≤ f w := fun u hu => by
    refine ⟨?_, hradw ▸ hradmono.antitoneOn hwK hu hu.1⟩
    have := hradmono.antitoneOn hu (right_mem_Icc.2 (by linarith [hwI.2, hu.1])) hu.2
    rw [(hradend (c + κ) (by linarith)).1] at this
    linarith
  have hZnorm : ∀ u, ‖Z u‖ = |rad u| := fun u => by
    simp [Z, Complex.norm_exp_ofReal_mul_I]
  have hfwR : f w < R := hfw.trans_le ((min_le_right _ _).trans hρR)
  have hZball : ∀ u ∈ Icc w (c + κ), Z u ∈ closedBall (0 : ℂ) (f w) := fun u hu => by
    rw [mem_closedBall_zero_iff, hZnorm, abs_le]
    exact ⟨by linarith [(hbound u hu).1], (hbound u hu).2⟩
  have hZw : ∀ᶠ u in 𝓝 w, |u - v| < η → Z u = z u := by
    have h1 : ∀ᶠ u in 𝓝 w, c₁ < f u := (hfs w (hnear w hwη).1 (hnear w hwη).2.2.2).continuousAt
      |>.eventually (lt_mem_nhds hc12.2.2)
    filter_upwards [h1, Iio_mem_nhds hww₃] with u hu hu3 hη'
    have hsA0 : sA u = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hc12.2.1]))
    obtain ⟨-, h2⟩ := hL u (hnear u hη').2.1
    simp only [Z, rad, ang, hsR0 u (le_of_lt hu3), hsA0, sub_zero, one_mul, zero_mul, add_zero]
    have hre : Real.exp (L u).re = f u := by
      show _ = ‖Q (A u)‖
      rw [show Q (A u) = Complex.exp (L u) from h2.symm, Complex.norm_exp]
    rw [← hre, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im, h2]
  set A' : ℝ → M := fun u => if u ≤ w then A u else q (Z u)
  have hA'eq : ∀ᶠ u in 𝓝 w, A' u = A u ∧ A u = q (Z u) := by
    have h1 : ∀ᶠ u in 𝓝 w, u ∈ N₀ := hN₀.mem_nhds (hnear w hwη).1
    filter_upwards [hZw, hnb, h1] with u hu hη' hu1
    have h2 : A u = q (Z u) := by
      rw [hu hη']
      exact ((hq.right_inv _ hu1.2 (hA.level u hu1.1)).2).symm
    refine ⟨?_, h2⟩
    simp only [A']
    split_ifs
    · rfl
    · exact h2.symm
  have hA'q : ∀ u ∈ Icc w (c + κ), A' u = q (Z u) := fun u hu => by
    rcases hu.1.eq_or_lt with h' | h'
    · obtain ⟨h1, h2⟩ := hA'eq.self_of_nhds
      rw [← h', h1, h2]
    · simp only [A', not_le.2 h', if_false]
  have hgt : ∀ u, w < u → A' =ᶠ[𝓝 u] fun r => q (Z r) := fun u hu =>
    eventually_of_mem (Ioi_mem_nhds hu) fun r hr => by
      simp only [A', not_le.2 (mem_Ioi.1 hr), if_false]
  have hle : ∀ u, u < c + κ → u ∈ Icc a' (c + κ) → u ≤ w → A' =ᶠ[𝓝 u] A := fun u _ _ hu => by
    rcases hu.eq_or_lt with h' | h'
    · exact h' ▸ hA'eq.mono fun r hr => hr.1
    · exact eventually_of_mem (Iio_mem_nhds h') fun r hr => by simp [A', le_of_lt (mem_Iio.1 hr)]
  have hZs : ∀ u ∈ Icc w (c + κ), ContDiffAt ℝ ∞ Z u := fun u hu => by
    obtain ⟨h1, h2⟩ := hsmooth u (hsmK u hu)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u h1).mul
      (Complex.contDiff_exp.contDiffAt.comp u
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp u h2).mul contDiffAt_const))
  have hZd : ∀ u ∈ Icc w (c + κ), deriv Z u ≠ 0 := fun u hu h0 => by
    obtain ⟨h1, h2⟩ := hsmooth u (hsmK u hu)
    have hd1 := (h1.differentiableAt (by simp)).hasDerivAt.ofReal_comp
    have hd2 := (((h2.differentiableAt (by simp)).hasDerivAt.ofReal_comp).mul_const
      Complex.I).cexp
    have hdZ : HasDerivAt Z _ u := hd1.mul hd2
    rw [hdZ.deriv] at h0
    have h3 : ((deriv rad u : ℝ) : ℂ) +
        (rad u : ℂ) * (((deriv ang u : ℝ) : ℂ) * Complex.I) = 0 := by
      refine mul_right_cancel₀ (Complex.exp_ne_zero ((ang u : ℂ) * Complex.I)) ?_
      rw [zero_mul, ← h0]
      ring
    have h4 := congrArg Complex.re h3
    simp at h4
    exact (hradd u hu.1).ne h4
  have hJsub : ∀ u ∈ Ioo a' (c + κ), u ≤ w → u ∈ J := fun u hu hu' =>
    hav' u ⟨hu.1.le, by linarith [hwI.2]⟩
  have hK' : ∀ u ∈ Ioo a' (c + κ), w < u → u ∈ Icc w (c + κ) := fun u hu hu' => ⟨hu'.le, hu.2.le⟩
  have hcurve : IsLevelCurve h T A' (Ioo a' (c + κ)) := by
    refine ⟨isOpen_Ioo, fun u hu => ContMDiffAt.contMDiffWithinAt ?_, fun u hu => ?_,
      fun u hu => ?_, fun u hu r hr he => ?_⟩
    · rcases le_or_gt u w with h' | h'
      · exact ((hA.smooth.contMDiffAt (hA.isOpen.mem_nhds (hJsub u hu h')))).congr_of_eventuallyEq
          (hle u hu.2 ⟨hu.1.le, hu.2.le⟩ h')
      · exact ((hq.smooth.contMDiffAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball hfwR (hZball u (hK' u hu h'))))).comp u
          (hZs u (hK' u hu h')).contMDiffAt).congr_of_eventuallyEq (hgt u h')
    · rcases le_or_gt u w with h' | h'
      · rw [(hle u hu.2 ⟨hu.1.le, hu.2.le⟩ h').self_of_nhds]
        exact hA.level u (hJsub u hu h')
      · rw [(hgt u h').self_of_nhds]
        exact (hq.mem _ (closedBall_subset_ball hfwR (hZball u (hK' u hu h')))).1
    · rcases le_or_gt u w with h' | h'
      · rw [curveVelocity_congr (hle u hu.2 ⟨hu.1.le, hu.2.le⟩ h')]
        exact hA.velocity u (hJsub u hu h')
      · rw [curveVelocity_congr (hgt u h')]
        exact hq.curveVelocity_comp_ne_zero ((hZs u (hK' u hu h')).differentiableAt (by simp))
          (hZd u (hK' u hu h')) (closedBall_subset_ball hfwR (hZball u (hK' u hu h')))
    · by_cases h1 : u < w <;> by_cases h2 : r < w
      · rw [show A' u = A u from if_pos h1.le, show A' r = A r from if_pos h2.le] at he
        exact hA.injOn (hJsub u hu h1.le) (hJsub r hr h2.le) he
      · rw [show A' u = A u from if_pos h1.le, hA'q r ⟨not_lt.1 h2, hr.2.le⟩] at he
        exact absurd ⟨_, hZball r ⟨not_lt.1 h2, hr.2.le⟩, he.symm⟩ (houtw u ⟨hu.1.le, h1⟩)
      · rw [show A' r = A r from if_pos h2.le, hA'q u ⟨not_lt.1 h1, hu.2.le⟩] at he
        exact absurd ⟨_, hZball u ⟨not_lt.1 h1, hu.2.le⟩, he⟩ (houtw r ⟨hr.1.le, h2⟩)
      · have huK : u ∈ Icc w (c + κ) := ⟨not_lt.1 h1, hu.2.le⟩
        have hrK : r ∈ Icc w (c + κ) := ⟨not_lt.1 h2, hr.2.le⟩
        rw [hA'q u huK, hA'q r hrK] at he
        have hZe := hq.injOn (closedBall_subset_ball hfwR (hZball u huK))
          (closedBall_subset_ball hfwR (hZball r hrK)) he
        have habs : |rad u| = |rad r| := by rw [← hZnorm, ← hZnorm, hZe]
        rcases abs_eq_abs.1 habs with h3 | h3
        · exact hradmono.injOn huK hrK h3
        · -- two opposite points of the line through the centre
          have key : ∀ s ∈ Icc w (c + κ), rad s ≤ κ → v ≤ s := fun s hs hs' => by
            by_contra hlt
            have h4 := hradmono hs (⟨hwI.2.le, by linarith⟩ : v ∈ Icc w (c + κ)) (not_le.1 hlt)
            rw [(hradend v le_rfl).1] at h4
            linarith
          have hu' := key u huK (by linarith [(hbound r hrK).1])
          have hr' := key r hrK (by linarith [(hbound u huK).1])
          simp only [Z, (hradend u hu').2, (hradend r hr').2] at hZe
          have h5 := Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) hZe)
          exact hradmono.injOn huK hrK h5
  have hposc : ∀ u ∈ Ico w c, 0 < rad u := fun u hu => by
    have hcK : c ∈ Icc w (c + κ) := ⟨by linarith [hwI.2], by linarith⟩
    have := hradmono ⟨hu.1, by linarith [hu.2]⟩ hcK hu.2
    rwa [(hradend c hvc.le).1, sub_self] at this
  have hκc : ∀ u ∈ Icc (c - κ) c, u ∈ Icc w (c + κ) ∧ v ≤ u := fun u hu =>
    ⟨⟨by linarith [hu.1, hwI.2], by linarith [hu.2]⟩, by linarith [hu.1]⟩
  refine ⟨A', Ioo a' (c + κ), c, κ, fun u => (Real.log (rad u) : ℂ) + (ang u : ℂ) * Complex.I,
    hcurve, hvc, fun u hu => ⟨ha'a.trans_le hu.1, by linarith [hu.2]⟩, hκ,
    fun u hu => by simp [A', hu], ?_, fun u hu => ?_, ?_, ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · rw [hA'q c ⟨by linarith [hwI.2], by linarith⟩]
    simp [Z, (hradend c hvc.le).1]
  · rw [hA'q u ⟨hu.1, by linarith [hu.2]⟩]
    refine mem_image_of_mem q (mem_ball_zero_iff.2 ?_)
    exact (mem_closedBall_zero_iff.1 (hZball u ⟨hu.1, by linarith [hu.2]⟩)).trans_lt
      (hfw.trans_le (min_le_right _ _))
  · intro u hu
    obtain ⟨h1, h2⟩ := hsmooth u (hsmK u ⟨hu.1, by linarith [hu.2]⟩)
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (h1.continuousAt.log (hposc u hu).ne')).add
      ((Complex.continuous_ofReal.continuousAt.comp h2.continuousAt).mul
        continuousAt_const)).continuousWithinAt
  · have hsA0 : sA w = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hc12.2.1]))
    have hre : f w = Real.exp Lw.re := by
      show ‖Q (A w)‖ = _
      rw [← hLw, Complex.norm_exp]
    simp [hradw, ang, hsR0 w hww₃.le, hsA0, hLwv, hre, Complex.re_add_im]
  · refine ⟨?_, ?_⟩
    · rw [hA'q u ⟨hu.1, by linarith [hu.2]⟩, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (hposc u hu)]
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log (hposc u hu) (((hbound u ⟨hu.1, by linarith [hu.2]⟩).2).trans_lt
        (hfw.trans_le (min_le_right _ _)))
  · obtain ⟨h1, h2⟩ := hκc u hu
    rw [hA'q u h1]
    simp only [Z, (hradend u h2).1, (hradend u h2).2]
  · obtain ⟨-, h2⟩ := hκc u ⟨hu.1, hu.2.le⟩
    simp [(hradend u h2).2]
  · have him : ((Real.log (rad u) : ℂ) + (ang u : ℂ) * Complex.I).im = ang u := by simp
    rw [him]
    have hθ : θs ∈ Icc (min Lw.im θs - δ) (max Lw.im θs + δ) :=
      ⟨by linarith [min_le_right Lw.im θs], by linarith [le_max_right Lw.im θs]⟩
    rcases le_or_gt u v with huv | huv
    · have hdiff := congrArg Complex.im (hLd u)
      simp only [hLwv, Complex.sub_im] at hdiff
      have h1 := abs_lt.1 (hsmall u (hin u ⟨hu.1, huv⟩))
      have h2 := abs_lt.1 (hsmall w hwη)
      have hL' : (L u).im ∈ Icc (min Lw.im θs - δ) (max Lw.im θs + δ) :=
        ⟨by linarith [min_le_left Lw.im θs], by linarith [le_max_left Lw.im θs]⟩
      have hconv : ∀ {x l : ℝ}, x ∈ Icc (min Lw.im θs - δ) (max Lw.im θs + δ) → 0 ≤ l → l ≤ 1 →
          (1 - l) * x + l * θs ∈ Icc (min Lw.im θs - δ) (max Lw.im θs + δ) := fun hx h0 hl =>
        convex_Icc _ _ hx hθ (sub_nonneg.2 hl) h0 (sub_add_cancel _ _)
      exact hconv (hconv hL' (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    · rw [(hradend u huv.le).2]
      exact hθ

/-- **A radial end**, the angle on the way left open. -/
theorem exists_radialEnd [T2Space M] (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {a v w₀ ρ ρ₁ : ℝ} (ha : a ≤ w₀) (hw₀ : w₀ < v)
    (hav : Icc a v ⊆ J) (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) (hρR : ρ₁ ≤ R) (hvO : A v ∈ O)
    (hvρ : ‖Q (A v)‖ = ρ) (hd : deriv (fun u => ‖Q (A u)‖) v < 0)
    (hout : ∀ u ∈ Ico a v, A u ∉ q '' closedBall 0 ρ) :
    ∃ w ∈ Ioo w₀ v, A w ∈ O ∧ Q (A w) ≠ 0 ∧ ∀ Lw : ℂ, Complex.exp Lw = Q (A w) → ∀ θs : ℝ,
      ∃ (A' : ℝ → M) (J' : Set ℝ) (c κ : ℝ) (Λ : ℝ → ℂ), IsLevelCurve h T A' J' ∧ v < c ∧
        Icc a c ⊆ J' ∧ 0 < κ ∧ (∀ u ≤ w, A' u = A u) ∧ A' c = q 0 ∧
        (∀ u ∈ Icc w c, A' u ∈ q '' ball 0 ρ₁) ∧ ContinuousOn Λ (Ico w c) ∧ Λ w = Lw ∧
        (∀ u ∈ Ico w c, A' u = q (Complex.exp (Λ u)) ∧ (Λ u).re < Real.log ρ₁) ∧
        (∀ u ∈ Icc (c - κ) c, A' u = q (((c - u : ℝ) : ℂ) * Complex.exp (θs * Complex.I))) ∧
        ∀ u ∈ Ico (c - κ) c, (Λ u).im = θs := by
  obtain ⟨w, hw, hwO, hw0, hend⟩ :=
    hA.exists_radialEnd_angle hq ha hw₀ hav hρ hρ₁ hρR hvO hvρ hd hout one_pos
  refine ⟨w, hw, hwO, hw0, fun Lw hLw θs => ?_⟩
  obtain ⟨A', J', c, κ, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := hend Lw hLw θs
  exact ⟨A', J', c, κ, Λ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end IsLevelCurve

end Manifold3.SeifertIsotopy
