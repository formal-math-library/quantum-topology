/-
A leaf and its edge in the window in which an edge of a clasper is cut.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Lemmas.FurtherTheory.ClasperFission.EdgeBall
import Canon.Lemmas.Manifold.BallStretch

/-!
# A leaf in a window

When an edge of a clasper is cut, one of the new leaves lies in the window over an annulus about
`-1`, in a tilted plane, and its edge leads to the side `Re ζ = -5` of the window.

## Main results

* `Published5.exists_leafMap`: the standard annulus with its band is carried there by an embedding.
* `Published5.boxWindow`: the window as a part of the box around the band of an edge.
-/

open Set Clasper
open scoped Manifold ContDiff
open FurtherTheory.ClasperFission (contDiff_capBetween smoothPosAt_updIm_of_hasDerivAt
  smoothPosAt_updRe_of_hasDerivAt strictMono_capBetween)

noncomputable section

namespace Published5

/-- A diffeomorphism of the plane that draws the standard annulus towards its outer boundary. -/
theorem exists_ringMap : ∃ R : ℂ → ℂ, ContDiff ℝ ∞ R ∧ (∀ z, 0 < (fderiv ℝ R z).det) ∧
    Function.Bijective R ∧ (∀ z, 39 / 20 ≤ ‖z‖ → R z = z) ∧
    (∀ z, ‖z‖ ≤ 39 / 20 → ‖R z‖ ≤ 39 / 20) ∧ ∀ z, 19 / 10 ≤ ‖R z‖ ↔ 1 / 2 ≤ ‖z‖ := by
  obtain ⟨R, -, h2, h3, h4, h5⟩ :=
    Manifold.exists_radialStretch (E := ℂ) (ε := 1 / 2) (a := 19 / 10) (b := 39 / 20)
      (by norm_num) (by norm_num) (by norm_num)
  have hR : ContDiff ℝ ∞ R := R.contMDiff.contDiff
  have hR' : ContDiff ℝ ∞ R.symm := R.symm.contMDiff.contDiff
  have hdet : ∀ z, (fderiv ℝ R z).det ≠ 0 := fun z h0 => by
    have h6 : (R.symm ∘ R : ℂ → ℂ) = id := funext R.symm_apply_apply
    have h7 : fderiv ℝ (R.symm ∘ R : ℂ → ℂ) z = ContinuousLinearMap.id ℝ ℂ := by
      rw [h6, fderiv_id]
    rw [fderiv_comp z (hR'.differentiable (by simp) _) (hR.differentiable (by simp) _)] at h7
    have h8 : ((fderiv ℝ R.symm (R z)).comp (fderiv ℝ R z)).det =
        (fderiv ℝ R.symm (R z)).det * (fderiv ℝ R z).det := LinearMap.det_comp _ _
    rw [h7, h0, mul_zero] at h8
    exact one_ne_zero ((LinearMap.det_id (M := ℂ) (A := ℝ)).symm.trans h8)
  have hcont : Continuous fun z => (fderiv ℝ R z).det :=
    ContinuousLinearMap.continuous_det.comp (hR.continuous_fderiv (by simp))
  refine ⟨R, hR, fun z => ?_, R.bijective, h3, h4, fun z => ⟨fun h => ?_, h5 z⟩⟩
  · by_contra hz
    have h6 : 0 < (fderiv ℝ R 3).det := by
      have h7 : (R : ℂ → ℂ) =ᶠ[nhds 3] id := by
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt
          (show (39 / 20 : ℝ) < ‖(3 : ℂ)‖ by norm_num)] with w hw
        exact h3 w hw.le
      rw [h7.fderiv_eq, fderiv_id]
      exact one_pos.trans_eq LinearMap.det_id.symm
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨z, not_lt.1 hz⟩ ⟨3, h6.le⟩
    exact hdet w hw
  · by_contra hz
    rw [h2 z (not_le.1 hz).le, norm_smul] at h
    norm_num at h
    linarith

/-- The half turn of the plane about the point `-1 / 2` is positive. -/
theorem smoothPosAt_halfTurn (p : ℝ × ℂ) :
    SmoothPosAt (Prod.map id fun z : ℂ => -(z + 1)) p := by
  refine smoothPosAt_productMap contDiff_id (by simp) (contDiff_id.add contDiff_const).neg ?_
  have h : HasFDerivAt (fun z : ℂ => -(z + 1)) (-ContinuousLinearMap.id ℝ ℂ) p.2 :=
    ((hasFDerivAt_id p.2).add_const 1).neg
  have h1 : (-ContinuousLinearMap.id ℝ ℂ).det = 1 := by
    have h2 : ((-ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        (-1 : ℝ) • LinearMap.id := by ext; simp
    rw [ContinuousLinearMap.det, h2, LinearMap.det_smul, LinearMap.det_id,
      Complex.finrank_real_complex]
    norm_num
  rw [h.fderiv, h1]
  exact one_pos

/-- A strip of half width `21 / 10` that is tilted stays near the horizontal plane. -/
theorem abs_tilt_le {x y : ℝ} (h : |y| ≤ 21 / 10) :
    |Real.smoothTransition x * (y / 4)| ≤ 21 / 40 := by
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [Real.smoothTransition.le_one x, Real.smoothTransition.nonneg x, abs_nonneg y]

/-- **The leaf in the window.**  An embedding carries the standard annulus to a tilted annulus about
`-1` and the standard band to a strip that leads from it to the place `Re ζ = -6` and is flat near
its end. -/
theorem exists_leafMap : ∃ S : ℝ × ℂ → ℝ × ℂ, (∀ p, SmoothPosAt S p) ∧ Function.Injective S ∧
    S '' stdAnnulus = {p | p.1 = p.2.im / 4 ∧ ((0 : ℝ), -(p.2 + 1)) ∈ stdDisc ∧
      19 / 10 ≤ ‖p.2 + 1‖} ∧
    S '' stdBand = {p | p.1 = Real.smoothTransition (p.2.re + 4) * (p.2.im / 4) ∧
      -6 ≤ p.2.re ∧ p.2.re ≤ -3 ∧ |p.2.im| ≤ 21 / 10} ∧
    ∀ p : ℝ × ℂ, 63 / 20 ≤ p.2.re →
      S p = (p.1, ((26 - 10 * p.2.re : ℝ) : ℂ) + ((-p.2.im : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨R, hR, hR', hRb, hR1, hR2, hR3⟩ := exists_ringMap
  obtain ⟨X, hX, hX', hX1, hX2⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 2)
    (b := 63 / 20) (α₀ := 1) (α₁ := 10) (β₀ := 0) (β₁ := -27) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hXm : StrictMono X := strictMono_of_deriv_pos hX'
  have hX3 : X 2 = 2 := by rw [hX1 _ le_rfl]; norm_num
  have hX4 : X (16 / 5) = 5 := by rw [hX2 _ (by norm_num)]; norm_num
  let g : ℂ → ℝ := fun ζ => Real.smoothTransition (ζ.re + 4) * (ζ.im / 4)
  let S : ℝ × ℂ → ℝ × ℂ := updFst (fun q => q.1 + g q.2) ∘ Prod.map id (fun z : ℂ => -(z + 1)) ∘
    updRe (fun q => X q.2.re) ∘ Prod.map id R
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := contDiff_complex_re.comp contDiff_snd
  have hg : ContDiff ℝ ∞ g :=
    (Real.smoothTransition.contDiff.comp (contDiff_complex_re.add contDiff_const)).mul
      (contDiff_complex_im.div_const _)
  have hS1 : ∀ p : ℝ × ℂ, (S p).1 = p.1 + g (S p).2 := fun p => rfl
  have hS2 : ∀ p : ℝ × ℂ, (S p).2 = -(((X (R p.2).re : ℝ) : ℂ) +
    (((R p.2).im : ℝ) : ℂ) * Complex.I + 1) := fun p => rfl
  have hD0 : ∀ w : ℂ, ‖w‖ ≤ 39 / 20 → ((0 : ℝ), w) ∈ stdDisc := fun w hw =>
    ⟨rfl, hw.trans (by norm_num), fun k => (Complex.re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul]
      exact hw.trans (by norm_num))⟩
  have hD : ∀ z, ((0 : ℝ), R z) ∈ stdDisc ↔ ((0 : ℝ), z) ∈ stdDisc := fun z => by
    rcases le_total (39 / 20) ‖z‖ with h | h
    · rw [hR1 _ h]
    · exact iff_of_true (hD0 _ (hR2 _ h)) (hD0 _ h)
  have hre2 : ∀ {w : ℂ}, ((0 : ℝ), w) ∈ stdDisc → w.re ≤ 2 := fun h => by
    simpa [slotDir] using h.2.2 0
  refine ⟨S, fun p => ?_, ?_, ?_, ?_, fun p hp => ?_⟩
  · have h1 : ∀ q, SmoothPosAt (updFst fun q => q.1 + g q.2) q := fun q =>
      smoothPosAt_updFst_of_hasDerivAt one_pos
        (contDiff_fst.add (hg.comp contDiff_snd)).contDiffAt
        ((hasDerivAt_id' q.1).add_const (g q.2))
    refine (h1 _).comp ((smoothPosAt_halfTurn _).comp
      ((smoothPosAt_updRe_of_hasDerivAt (hX' (R p.2).re) (hX.comp hre).contDiffAt ?_).comp
        (smoothPosAt_productMap contDiff_id (by simp) hR (hR' _))))
    simpa using (hX.differentiable (by simp) _).hasDerivAt
  · refine Function.Injective.comp (fun p q h => ?_) (Function.Injective.comp (fun p q h => ?_)
      (Function.Injective.comp (fun p q h => ?_) fun p q h => ?_))
    · have h2 : p.2 = q.2 := (congrArg Prod.snd h :)
      have h1 : p.1 + g p.2 = q.1 + g q.2 := (congrArg Prod.fst h :)
      rw [h2] at h1
      exact Prod.ext (add_right_cancel h1) h2
    · exact Prod.ext (congrArg Prod.fst h :)
        (add_right_cancel (neg_injective (congrArg Prod.snd h :)))
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
      have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
      simp only [updRe_fst, updRe_snd_re, updRe_snd_im] at h1 h2 h3
      exact prod_complex_ext h1 (hXm.injective h2) h3
    · exact Prod.ext (congrArg Prod.fst h :) (hRb.injective (congrArg Prod.snd h :))
  · have hkey : ∀ q : ℝ × ℂ, q.1 = 0 → ((0 : ℝ), R q.2) ∈ stdDisc →
        (S q).2 = -(R q.2 + 1) ∧ (S q).1 = (S q).2.im / 4 := fun q h1 h2 => by
      have h3 : (S q).2 = -(R q.2 + 1) := by
        rw [hS2, hX1 _ (hre2 h2), one_mul, add_zero, Complex.re_add_im]
      refine ⟨h3, ?_⟩
      have h4 : 1 ≤ (S q).2.re + 4 := by
        rw [h3, Complex.neg_re, Complex.add_re, Complex.one_re]
        linarith [hre2 h2]
      rw [hS1, h1, zero_add]
      exact (congrArg (· * _) (Real.smoothTransition.one_of_one_le h4)).trans (one_mul _)
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      obtain ⟨h3, h4⟩ := hkey q h1.1 ((hD _).2 ⟨rfl, h1.2⟩)
      have h5 : (S q).2 + 1 = -R q.2 := by rw [h3]; ring
      refine ⟨h4, ?_, ?_⟩
      · rw [h5, neg_neg]
        exact (hD _).2 ⟨rfl, h1.2⟩
      · rw [h5, norm_neg]
        exact (hR3 _).2 h2
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨z, hz⟩ := hRb.surjective (-(p.2 + 1))
      rw [← hz] at h2
      rw [← norm_neg, ← hz] at h3
      obtain ⟨h4, h5⟩ := hkey (0, z) rfl h2
      have h6 : (S (0, z)).2 = p.2 := by rw [h4, hz]; ring
      exact ⟨(0, z), ⟨(hD _).1 h2, (hR3 _).1 h3⟩, Prod.ext (by rw [h5, h6, h1]) h6⟩
  · have hkey : ∀ q : ℝ × ℂ, 2 ≤ q.2.re → (S q).2.re = -(X q.2.re + 1) ∧ (S q).2.im = -q.2.im :=
      fun q hq => by
        have h1 : R q.2 = q.2 := hR1 _ (by linarith [Complex.re_le_norm q.2])
        rw [hS2, h1]
        simp
    ext p
    constructor
    · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
      obtain ⟨h5, h6⟩ := hkey q h2
      have h7 := hXm.monotone h2
      have h8 := hXm.monotone h3
      rw [hX3] at h7
      rw [hX4] at h8
      refine ⟨?_, by rw [h5]; linarith, by rw [h5]; linarith, by rwa [h6, abs_neg]⟩
      rw [hS1, h1, zero_add]
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨t, ht, hXt⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 16 / 5)
        hX.continuous.continuousOn (show -p.2.re - 1 ∈ Icc _ _ by
          rw [hX3, hX4]
          exact ⟨by linarith, by linarith⟩)
      obtain ⟨h5, h6⟩ :=
        hkey (0, ((t : ℝ) : ℂ) + ((-p.2.im : ℝ) : ℂ) * Complex.I) (by simpa using ht.1)
      rw [re_ofReal_add_ofReal_mul_I, hXt] at h5
      rw [im_ofReal_add_ofReal_mul_I, neg_neg] at h6
      have h7 : (S (0, ((t : ℝ) : ℂ) + ((-p.2.im : ℝ) : ℂ) * Complex.I)).2 = p.2 :=
        Complex.ext (by rw [h5]; ring) h6
      refine ⟨_, ⟨rfl, ?_, ?_, ?_⟩, Prod.ext ?_ h7⟩
      · simpa using ht.1
      · simpa using ht.2
      · simpa using h4
      · rw [hS1, h7, h1, zero_add]
  · have h1 : R p.2 = p.2 := hR1 _ (by linarith [Complex.re_le_norm p.2])
    have h2 : (S p).2 = ((26 - 10 * p.2.re : ℝ) : ℂ) + ((-p.2.im : ℝ) : ℂ) * Complex.I := by
      rw [hS2, h1, hX2 _ hp]
      push_cast
      ring
    refine Prod.ext ?_ h2
    rw [hS1, h2]
    show p.1 + Real.smoothTransition _ * _ = _
    rw [re_ofReal_add_ofReal_mul_I, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
      add_zero]

/-! ### The window in the box around a band -/

/-- The coordinates of a window in the box around the standard band. -/
def boxWindow : ℝ × ℂ → ℝ × ℂ :=
  updIm (fun q => capBetween (43 / 20) (1 / 25) q.2.im) ∘ updRe fun q => 13 / 5 + q.2.re / 10

theorem boxWindow_re (p : ℝ × ℂ) : (boxWindow p).2.re = 13 / 5 + p.2.re / 10 := by
  simp only [boxWindow, Function.comp_apply, updIm_snd_re, updRe_snd_re]

theorem boxWindow_im (p : ℝ × ℂ) :
    (boxWindow p).2.im = capBetween (43 / 20) (1 / 25) p.2.im := by
  simp only [boxWindow, Function.comp_apply, updIm_snd_im, updRe_snd_im]

theorem smoothPosAt_boxWindow (p : ℝ × ℂ) : SmoothPosAt boxWindow p := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := contDiff_complex_re.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := contDiff_complex_im.comp contDiff_snd
  have h1 : ∀ q, SmoothPosAt (updIm fun q => capBetween (43 / 20) (1 / 25) q.2.im) q := fun q => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_capBetween (a := 43 / 20) (η := 1 / 25) (by norm_num)
      (by norm_num) q.2.im
    exact smoothPosAt_updIm_of_hasDerivAt hd (contDiff_capBetween.comp him).contDiffAt
      (by simpa using h)
  refine (h1 _).comp (smoothPosAt_updRe_of_hasDerivAt (d := 1 / 10) (by norm_num)
    (contDiff_const.add (hre.div_const _)).contDiffAt ?_)
  simpa using ((hasDerivAt_id p.2.re).div_const 10).const_add (13 / 5)

theorem injective_boxWindow : Function.Injective boxWindow := fun p q h => by
  have h2 := congrArg (fun x : ℝ × ℂ => x.2.re) h
  have h3 := congrArg (fun x : ℝ × ℂ => x.2.im) h
  simp only [boxWindow_re, boxWindow_im] at h2 h3
  exact prod_complex_ext (congrArg Prod.fst h :) (by linarith)
    ((strictMono_capBetween (by norm_num) (by norm_num)).injective h3)

theorem boxWindow_mem_stdOverlap {p : ℝ × ℂ} (h : |p.1| < 1) (h' : |p.2.re| < 9) :
    boxWindow p ∈ stdOverlap := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h'
  refine ⟨h, by rw [boxWindow_re]; linarith, by rw [boxWindow_re]; linarith, ?_⟩
  rw [boxWindow_im]
  exact (abs_capBetween_le (by norm_num) (by norm_num)).1.trans_lt (by norm_num)

/-- The half turn of the band is that of the window. -/
theorem stdFlip_boxWindow (p : ℝ × ℂ) :
    stdFlip false (boxWindow p) = boxWindow (p.1, -p.2) := by
  refine prod_complex_ext rfl ?_ ?_
  · have h : (stdFlip false (boxWindow p)).2.re = 26 / 5 - (boxWindow p).2.re := by simp [stdFlip]
    rw [h, boxWindow_re, boxWindow_re, Complex.neg_re]
    ring
  · have h : (stdFlip false (boxWindow p)).2.im = -(boxWindow p).2.im := by simp [stdFlip]
    rw [h, boxWindow_im, boxWindow_im, Complex.neg_im, capBetween_neg]

/-- The band in the window. -/
theorem boxWindow_mem_stdBand_iff (p : ℝ × ℂ) :
    boxWindow p ∈ stdBand ↔ p.1 = 0 ∧ |p.2.re| ≤ 6 ∧ |p.2.im| ≤ 21 / 10 := by
  have h : |capBetween (43 / 20) (1 / 25) p.2.im| ≤ 21 / 10 ↔ |p.2.im| ≤ 21 / 10 := by
    have hm := strictMono_capBetween (a := 43 / 20) (η := 1 / 25) (by norm_num) (by norm_num)
    have e : capBetween (43 / 20) (1 / 25) (21 / 10) = 21 / 10 :=
      capBetween_of_abs_le (by norm_num) (by norm_num [abs_le])
    have h1 := hm.le_iff_le (a := p.2.im) (b := 21 / 10)
    have h2 := hm.le_iff_le (a := -(21 / 10)) (b := p.2.im)
    rw [e] at h1
    rw [capBetween_neg, e] at h2
    rw [abs_le, abs_le, h1, h2]
  show _ ∧ 2 ≤ (boxWindow p).2.re ∧ (boxWindow p).2.re ≤ 16 / 5 ∧ |(boxWindow p).2.im| ≤ 21 / 10 ↔ _
  rw [boxWindow_re, boxWindow_im, h, abs_le (a := p.2.re)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by linarith, by linarith, h3⟩

/-- A narrow part of the box is covered by the coordinates. -/
theorem exists_boxWindow_eq {q : ℝ × ℂ} (hq : |q.2.im| ≤ 43 / 20) : ∃ p, boxWindow p = q := by
  refine ⟨(q.1, ((10 * (q.2.re - 13 / 5) : ℝ) : ℂ) + (q.2.im : ℂ) * Complex.I),
    prod_complex_ext rfl ?_ ?_⟩
  · rw [boxWindow_re, re_ofReal_add_ofReal_mul_I]
    ring
  · rw [boxWindow_im, im_ofReal_add_ofReal_mul_I, capBetween_of_abs_le (by norm_num) hq]

/-! ### The leaf in the box -/

/-- A tilted ring about `-1` and its image under the half turn about the vertical axis are
disjoint. -/
theorem tiltedRing_disjoint {p : ℝ × ℂ} (h1 : p.1 = p.2.im / 4) (h2 : ‖p.2 + 1‖ ≤ 29 / 10)
    (h3 : 19 / 10 ≤ ‖p.2 + 1‖) (h4 : p.1 = (-p.2).im / 4) (h5 : ‖-p.2 + 1‖ ≤ 29 / 10)
    (h6 : 19 / 10 ≤ ‖-p.2 + 1‖) : False := by
  have h7 : p.2.im = 0 := by
    rw [Complex.neg_im] at h4
    linarith
  rw [← Complex.abs_re_eq_norm.2 (by simp [h7])] at h2 h3 h5 h6
  simp only [Complex.add_re, Complex.neg_re, Complex.one_re] at h2 h3 h5 h6
  have h8 := abs_le.1 h2
  have h9 := abs_le.1 h5
  rcases le_abs.1 h3 with h | h
  · rcases le_abs.1 h6 with h' | h' <;> linarith
  · linarith

/-- The map `Λ` draws a leaf with its band into the box around the band of an edge, so that near the
end of the box the band is that of the edge, and the leaf drawn in the same way from the other end
is disjoint from it. -/
structure IsEndLeaf (Λ : ℝ × ℂ → ℝ × ℂ) : Prop where
  smoothPosAt : ∀ p, SmoothPosAt Λ p
  injective : Function.Injective Λ
  mem : ∀ p ∈ stdAnnulus ∪ stdBand, Λ p ∈ stdOverlap
  re_lt : ∀ p ∈ stdAnnulus ∪ stdBand, (Λ p).2.re < 16 / 5
  band_end : ∀ p ∈ stdAnnulus ∪ stdBand, (Λ p).2.re ≤ 2 → p ∈ stdBand ∧ p.2.re = 16 / 5
  ne_stdFlip : ∀ p ∈ stdAnnulus ∪ stdBand, ∀ q ∈ stdAnnulus ∪ stdBand, Λ q ≠ stdFlip false (Λ p)
  eq_stdFlip : ∀ p : ℝ × ℂ, 63 / 20 ≤ p.2.re → |p.2.im| ≤ 43 / 20 → Λ p = stdFlip false p

/-- **The leaf in the box.** -/
theorem exists_isEndLeaf : ∃ Λ : ℝ × ℂ → ℝ × ℂ, IsEndLeaf Λ ∧
    Λ '' stdAnnulus = boxWindow '' {p | p.1 = p.2.im / 4 ∧ ((0 : ℝ), -(p.2 + 1)) ∈ stdDisc ∧
      19 / 10 ≤ ‖p.2 + 1‖} ∧
    Λ '' stdBand = boxWindow '' {p | p.1 = Real.smoothTransition (p.2.re + 4) * (p.2.im / 4) ∧
      -6 ≤ p.2.re ∧ p.2.re ≤ -3 ∧ |p.2.im| ≤ 21 / 10} := by
  obtain ⟨S, hS, hSi, hA, hB, hE⟩ := exists_leafMap
  have hA' : ∀ p ∈ stdAnnulus, (S p).1 = (S p).2.im / 4 ∧ ((0 : ℝ), -((S p).2 + 1)) ∈ stdDisc ∧
      19 / 10 ≤ ‖(S p).2 + 1‖ := fun p hp => hA.subset (mem_image_of_mem S hp)
  have hB' : ∀ p ∈ stdBand, (S p).1 = Real.smoothTransition ((S p).2.re + 4) * ((S p).2.im / 4) ∧
      -6 ≤ (S p).2.re ∧ (S p).2.re ≤ -3 ∧ |(S p).2.im| ≤ 21 / 10 :=
    fun p hp => hB.subset (mem_image_of_mem S hp)
  have hb : ∀ p ∈ stdAnnulus ∪ stdBand, |(S p).1| < 1 ∧ -6 ≤ (S p).2.re ∧ (S p).2.re ≤ 19 / 10 ∧
      (p ∈ stdAnnulus → -39 / 10 ≤ (S p).2.re) := by
    have hann : ∀ p ∈ stdAnnulus, |(S p).1| < 1 ∧ -39 / 10 ≤ (S p).2.re ∧ (S p).2.re ≤ 19 / 10 :=
      fun p hp => by
        obtain ⟨h1, ⟨-, h2, -⟩, -⟩ := hA' p hp
        rw [norm_neg] at h2
        have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
        have h4 := (Complex.abs_im_le_norm _).trans h2
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          add_zero] at h3 h4
        rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact ⟨by linarith, by linarith, by linarith⟩
    rintro p (hp | hp)
    · obtain ⟨h1, h2, h3⟩ := hann p hp
      exact ⟨h1, by linarith, h3, fun _ => h2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hB' p hp
      exact ⟨h1 ▸ (abs_tilt_le h4).trans_lt (by norm_num), h2, by linarith,
        fun h => (hann p h).2.1⟩
  have hlam : ∀ p : ℝ × ℂ, 63 / 20 ≤ p.2.re → |p.2.im| ≤ 43 / 20 →
      boxWindow (S p) = stdFlip false p := fun p h1 h2 => by
    have h3 := hE p h1
    refine prod_complex_ext ?_ ?_ ?_
    · exact (congrArg Prod.fst h3 :)
    · rw [boxWindow_re, h3, re_ofReal_add_ofReal_mul_I]
      simp [stdFlip]
      ring
    · rw [boxWindow_im, h3, im_ofReal_add_ofReal_mul_I,
        capBetween_of_abs_le (by norm_num) (by rwa [abs_neg])]
      simp [stdFlip]
  refine ⟨boxWindow ∘ S, ⟨fun p => (smoothPosAt_boxWindow _).comp (hS p),
    injective_boxWindow.comp hSi, fun p hp => ?_, fun p hp => ?_, fun p hp h => ?_,
    fun p hp q hq e => ?_, hlam⟩, by rw [image_comp, hA], by rw [image_comp, hB]⟩
  · obtain ⟨h1, h2, h3, -⟩ := hb p hp
    exact boxWindow_mem_stdOverlap h1 (abs_lt.2 ⟨by linarith, by linarith⟩)
  · rw [Function.comp_apply, boxWindow_re]
    linarith [(hb p hp).2.2.1]
  · rw [Function.comp_apply, boxWindow_re] at h
    obtain ⟨-, h2, -, h3⟩ := hb p hp
    have hp' : p ∈ stdBand := hp.resolve_left fun hp' => by linarith [h3 hp']
    obtain ⟨h4, -, -, -⟩ := hB' p hp'
    have h5 : (S p).2.re = -6 := le_antisymm (by linarith) h2
    have h6 := hE (0, ((16 / 5 : ℝ) : ℂ) + ((-(S p).2.im : ℝ) : ℂ) * Complex.I) (by
      rw [re_ofReal_add_ofReal_mul_I]
      norm_num)
    rw [re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I] at h6
    have h7 : p = (0, ((16 / 5 : ℝ) : ℂ) + ((-(S p).2.im : ℝ) : ℂ) * Complex.I) := by
      refine hSi ?_
      rw [h6]
      refine prod_complex_ext ?_ ?_ ?_
      · rw [h4, h5, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]
      · rw [h5, re_ofReal_add_ofReal_mul_I]
        norm_num
      · rw [im_ofReal_add_ofReal_mul_I, neg_neg]
    refine ⟨hp', ?_⟩
    rw [h7, re_ofReal_add_ofReal_mul_I]
  · rw [Function.comp_apply, Function.comp_apply, stdFlip_boxWindow] at e
    have e1 := injective_boxWindow e
    have hre : (S q).2.re = -(S p).2.re := congrArg (fun x : ℝ × ℂ => x.2.re) e1
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · obtain ⟨h1, ⟨-, h2, -⟩, h3⟩ := hA' p hp
      obtain ⟨h4, ⟨-, h5, -⟩, h6⟩ := hA' q hq
      rw [norm_neg] at h2 h5
      rw [e1] at h4 h5 h6
      exact tiltedRing_disjoint h1 h2 h3 h4 h5 h6
    · linarith [(hB' q hq).2.2.1, (hb p (.inl hp)).2.2.1]
    · linarith [(hB' p hp).2.2.1, (hb q (.inl hq)).2.2.1]
    · linarith [(hB' p hp).2.2.1, (hB' q hq).2.2.1]

end Published5

end
