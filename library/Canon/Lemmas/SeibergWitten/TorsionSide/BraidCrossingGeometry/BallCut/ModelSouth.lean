/-
The model of a box at the southern meridian.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelMap

/-!
# The model at the southern meridian

Near the southern meridian the direction is written by its inverse `u' = η / (ρ - c)`, and the
model sends the point into the tube of the crossing circle, to a disc coordinate whose angle is
minus that of the model and whose radius is a multiple of `‖u'‖`.  Through a map that fills the
tube along its parallel it continues smoothly across the meridian, which goes to the core.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.southDirection`, `BallCut.modelSouth`, `BallCut.southMap`:
  the inverse direction, its domain and the coordinates in the filling.

## Main results

* `SeibergWitten.TorsionSide.BallCut.apply_modelMap_eq_southMap`: they give the model.
* `SeibergWitten.TorsionSide.BallCut.bijective_fderiv_southMap`: they are a chart.
-/

open Set Filter Complex ComplexConjugate Kirby.CrossingCircle
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The reflection of the sphere in `Re ζ = 0`. -/
def flipNorth (v : ℂ × ℂ) : ℂ × ℂ :=
  (-conj v.1, v.2)

/-- The inverse direction. -/
def southDirection (p : ℝ × ℂ) : ℂ :=
  (latLong (flipNorth (toBall p))).2

/-- Its domain. -/
def modelSouth (e R : ℝ) : Set (ℝ × ℂ) :=
  {p | (toBall p).1.re < 0 ∧ |turnAngle R (modelLatitude p)| < 2 * Real.pi ∧
    32 * ‖southDirection p‖ < modelRatio e R (modelLatitude p)}

/-- `z` or its conjugate, for `s = 1` or `-1`. -/
def signConj (s : ℝ) (z : ℂ) : ℂ :=
  (z.re : ℂ) + ((s * z.im : ℝ) : ℂ) * I

/-- The coordinates in the filling, for the signs `s₁` and `s₂` of its formula. -/
def southMap (e R s₁ s₂ : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (-s₁ * turnAngle R (modelLatitude p),
    (8 / √((65 / 32 * modelRatio e R (modelLatitude p)) ^ 2 - 63 * ‖southDirection p‖ ^ 2)) •
      signConj s₂ (southDirection p))

theorem sq_norm_flipNorth (p : ℝ × ℂ) :
    ‖(flipNorth (toBall p)).1‖ ^ 2 + ‖(flipNorth (toBall p)).2‖ ^ 2 = 1 := by
  simpa [flipNorth] using sq_norm_toBall p

theorem flipNorth_flipNorth (v : ℂ × ℂ) : flipNorth (flipNorth v) = v := by
  simp [flipNorth]

theorem contDiff_flipNorth : ContDiff ℝ ∞ flipNorth :=
  (conjCLE.contDiff.comp contDiff_fst).neg.prodMk contDiff_snd

theorem latLong_flipNorth_fst {v : ℂ × ℂ} : (latLong (flipNorth v)).1 = (latLong v).1 := by
  simp [latLong, flipNorth, poleDist]

theorem flipNorth_pos {p : ℝ × ℂ} (hp : (toBall p).1.re < 0) :
    0 < poleDist (flipNorth (toBall p)) + (flipNorth (toBall p)).1.re := by
  simp only [flipNorth, neg_re, conj_re, poleDist]
  linarith [Real.sqrt_nonneg (‖(toBall p).2‖ ^ 2 + (-(toBall p).1.re) ^ 2)]

theorem poleDist_pos {p : ℝ × ℂ} (hp : (toBall p).1.re < 0) : 0 < poleDist (toBall p) :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (by nlinarith))

/-- On the southern half the gain is constant. -/
theorem modelLatitude_of_neg {p : ℝ × ℂ} (hp : (toBall p).1.re < 0) :
    modelLatitude p = spread (33 / 32) (latLong (flipNorth (toBall p))).1 := by
  rw [modelLatitude, axisGain_of_le, latLong_flipNorth_fst]
  · rfl
  · exact (div_neg_of_neg_of_pos hp (poleDist_pos hp)).le.trans (by norm_num)

variable {e R : ℝ}

theorem isOpen_modelSouth (hR : 0 < R)
    (hM : ∀ f, |turnAngle R f| < 2 * Real.pi → ContinuousAt (modelRatio e R) f) :
    IsOpen (modelSouth e R) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  obtain ⟨hc, hσ, hu⟩ := hp
  have hre : ContinuousAt (fun p => (toBall p).1.re) p :=
    (reCLM.continuous.comp contDiff_toBall.continuous.fst).continuousAt
  have hS : ContinuousAt (fun p => southDirection p) p :=
    (((contDiffAt_latLong (flipNorth_pos hc)).comp p
      (contDiff_flipNorth.comp contDiff_toBall).contDiffAt).continuousAt).snd
  have hlat : ContinuousAt modelLatitude p := by
    refine ContinuousAt.congr ?_ (eventually_of_mem (hre.eventually (Iio_mem_nhds hc))
      fun q hq => (modelLatitude_of_neg hq).symm)
    exact ((contDiff_spread.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt).comp
      (((contDiffAt_latLong (flipNorth_pos hc)).comp p
        (contDiff_flipNorth.comp contDiff_toBall).contDiffAt).continuousAt.fst)
  filter_upwards [hre.eventually (Iio_mem_nhds hc),
    (((contDiff_turnAngle hR).continuous.continuousAt.comp hlat).abs).eventually (Iio_mem_nhds hσ),
    (continuousAt_const.mul hS.norm).eventually_lt ((hM _ hσ).comp hlat) hu] with q h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem signConj_norm {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℂ) : ‖signConj s z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def, signConj, normSq_add_mul_I, normSq_apply]
  rcases hs with rfl | rfl <;> ring_nf

theorem signConj_exp {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    signConj s z = ‖z‖ • exp ((s * arg z : ℝ) * I) := by
  rcases hs with rfl | rfl
  · rw [signConj, one_mul, one_mul, re_add_im, Complex.real_smul, norm_mul_exp_arg_mul_I]
  · have h := congrArg conj (norm_mul_exp_arg_mul_I z)
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I] at h
    rw [Complex.real_smul, neg_one_mul, ofReal_neg, neg_mul, ← mul_neg, h, signConj]
    apply Complex.ext <;> simp

/-- **The model in the filling.**  `c` is the tube of the core and `E` the map that fills. -/
theorem apply_modelMap_eq_southMap {α : Type*} {E c : ℝ × ℂ → α} {s₁ s₂ : ℤˣ}
    (hc : ∀ t w, c (t + 2 * Real.pi, w) = c (t, w))
    (hE : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → E (tubeCoord (t, w)) =
      c (((s₁ : ℤ) : ℝ) * arg w, ‖w‖ • exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * I)))
    {p : ℝ × ℂ} (hp : p ∈ modelNorth) (hs : p ∈ modelSouth e R) :
    E (modelMap e R p) = c (southMap e R ((s₁ : ℤ) : ℝ) ((s₂ : ℤ) : ℝ) p) := by
  obtain ⟨hre, hσ, hu⟩ := hs
  set ρ := poleDist (toBall p) with hρ
  set η := (toBall p).2
  set u' := southDirection p with hu'
  have hρc : 0 < ρ - (toBall p).1.re := by linarith [Real.sqrt_nonneg (‖η‖ ^ 2 + (toBall p).1.re ^ 2),
    show ρ = √(‖η‖ ^ 2 + (toBall p).1.re ^ 2) from rfl]
  have hu'eq : u' = (ρ - (toBall p).1.re)⁻¹ • η := by
    simp [hu', southDirection, latLong, flipNorth, poleDist, ρ, η, sub_eq_add_neg]
  have hprod : (ρ + (toBall p).1.re) * (ρ - (toBall p).1.re) = ‖η‖ ^ 2 := by
    rw [hρ, poleDist, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
    ring
  have hη : 0 < ‖η‖ := by
    by_contra! h
    have h0 : ‖η‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0] at hprod
    nlinarith [show (0 : ℝ) < ρ + (toBall p).1.re from hp]
  have hn : 0 < ‖u'‖ := by
    rw [hu'eq, norm_smul, norm_inv, Real.norm_of_nonneg hρc.le]
    exact mul_pos (inv_pos.2 hρc) hη
  have hlong : (latLong (toBall p)).2 = (‖u'‖ ^ 2)⁻¹ • u' := by
    simp only [latLong, ← hρ, hu'eq, norm_smul, smul_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [← hprod]
    have hsum : (0 : ℝ) < ρ + (toBall p).1.re := hp
    field_simp
  have hgain : axisGain (northShare (latLong (toBall p)).2) = 33 / 32 := by
    rw [northShare_latLong hp, axisGain_of_le]
    exact (div_neg_of_neg_of_pos hre (poleDist_pos hre)).le.trans (by norm_num)
  set f := modelLatitude p
  set σ := turnAngle R f
  set M := modelRatio e R f
  set m := 65 / 32 * M with hm
  have hM : 0 < M := lt_of_le_of_lt (by positivity) hu
  have hm0 : 0 < m := by positivity
  have hW : M • (gainMap (latLong (toBall p))).2 = (m / ‖u'‖ ^ 2) • u' := by
    rw [gainMap, hgain]
    simp only [hlong, smul_smul, hm]
    congr 1
    ring
  have hsz : √(1 + ‖(m / ‖u'‖ ^ 2) • u'‖ ^ 2) = √(‖u'‖ ^ 2 + m ^ 2) / ‖u'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      show 1 + (m / ‖u'‖ ^ 2 * ‖u'‖) ^ 2 = (‖u'‖ ^ 2 + m ^ 2) / ‖u'‖ ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le]
  set r := ‖u'‖ / √(‖u'‖ ^ 2 + m ^ 2) with hr
  have hroot : 0 < √(‖u'‖ ^ 2 + m ^ 2) := by positivity
  have hr0 : 0 < r := by positivity
  have hr16 : r < 1 / 16 := by
    rw [hr, div_lt_iff₀ hroot]
    nlinarith [Real.le_sqrt_of_sq_le (show m ^ 2 ≤ ‖u'‖ ^ 2 + m ^ 2 by nlinarith)]
  set d : ℂ := r • exp (σ * I)
  have hd : ‖d‖ = r := by simp [d, norm_exp_ofReal_mul_I, abs_of_pos hr0]
  have haim : aimPoint σ (M • (gainMap (latLong (toBall p))).2) =
      (d, √(1 - ‖d‖ ^ 2) • exp (arg u' * I)) := by
    rw [hW, aimPoint, hsz]
    refine Prod.ext ?_ ?_
    · show (√(‖u'‖ ^ 2 + m ^ 2) / ‖u'‖)⁻¹ • exp (σ * I) = d
      rw [inv_div]
    · show (√(‖u'‖ ^ 2 + m ^ 2) / ‖u'‖)⁻¹ • (m / ‖u'‖ ^ 2) • u' = _
      conv_lhs => arg 2; arg 2; rw [← norm_mul_exp_arg_mul_I u', ← Complex.real_smul]
      rw [smul_smul, smul_smul, hd, show 1 - r ^ 2 = (m / √(‖u'‖ ^ 2 + m ^ 2)) ^ 2 by
        rw [hr, div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring,
        Real.sqrt_sq (by positivity)]
      congr 1
      field_simp
  have hdiff : 0 < m ^ 2 - 63 * ‖u'‖ ^ 2 := by nlinarith
  set l := 8 * ‖u'‖ / √(m ^ 2 - 63 * ‖u'‖ ^ 2) with hl
  have hl0 : 0 < l := by positivity
  set W : ℂ := l • exp (((-σ : ℝ) : ℂ) * I)
  have hWd : discCoord W = d := by
    have hcj : conj W = l • exp (σ * I) := by
      simp only [W, Complex.real_smul, map_mul, conj_ofReal, ← exp_conj, conj_I]
      push_cast
      rw [neg_mul_neg]
    have hroot' : √(1 + l ^ 2) = √(‖u'‖ ^ 2 + m ^ 2) / √(m ^ 2 - 63 * ‖u'‖ ^ 2) := by
      rw [← Real.sqrt_div' _ hdiff.le, hl, div_pow, Real.sq_sqrt hdiff.le, one_add_div hdiff.ne']
      congr 2
      ring
    rw [discCoord, hcj, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg hl0.le, hroot', smul_smul, smul_smul]
    show _ = r • exp (σ * I)
    congr 1
    rw [hl, hr]
    generalize hgen : √(m ^ 2 - 63 * ‖u'‖ ^ 2) = a
    have hd' : (0 : ℝ) < a := hgen ▸ Real.sqrt_pos.2 hdiff
    field_simp
  have hmap : modelMap e R p = tubeCoord (arg u', W) := by
    rw [modelMap, gainMap_latLong_fst hp, show turnAngle R f = σ from rfl,
      show modelRatio e R f = M from rfl, haim, ofBall_eq_halfPlane (hd ▸ hr16), tubeCoord, hWd]
  have hWn : ‖W‖ = l := by
    rw [show W = l • exp (((-σ : ℝ) : ℂ) * I) from rfl, norm_smul, norm_exp_ofReal_mul_I,
      Real.norm_of_nonneg hl0.le, mul_one]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, arg W = -σ + k * (2 * Real.pi) := by
    have hnorm := norm_mul_exp_arg_mul_I W
    rw [hWn] at hnorm
    have he : exp (arg W * I) = exp (((-σ : ℝ) : ℂ) * I) :=
      mul_left_cancel₀ (ofReal_ne_zero.2 hl0.ne') (hnorm.trans (Complex.real_smul ..))
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 he
    exact ⟨k, by simpa using congrArg Complex.im hk⟩
  have hper : ∀ w, Function.Periodic (fun t => c (t, w)) (2 * Real.pi) := fun w t => hc t w
  have hcoef : (8 / √(m ^ 2 - 63 * ‖u'‖ ^ 2)) • signConj ((s₂ : ℤ) : ℝ) u' =
      l • exp ((((s₂ : ℤ) : ℝ) * arg u' : ℝ) * I) := by
    rw [signConj_exp (by rcases Int.units_eq_one_or s₂ with h | h <;> simp [h]), smul_smul, hl]
    congr 1
    ring
  rw [hmap, hE _ _ (norm_pos_iff.1 (hWn ▸ hl0)), hWn, hk, ← hcoef, mul_add]
  show c (((s₁ : ℤ) : ℝ) * -σ + _, _) = c (-((s₁ : ℤ) : ℝ) * σ, _)
  rw [show ((s₁ : ℤ) : ℝ) * -σ + ((s₁ : ℤ) : ℝ) * (k * (2 * Real.pi)) =
      -((s₁ : ℤ) : ℝ) * σ + (((s₁ : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact ((hper _).int_mul _) _

theorem contDiffAt_southMap (hR : 0 < R) {p : ℝ × ℂ} (hp : p ∈ modelSouth e R) (s₁ s₂ : ℝ)
    (hM : ContDiffAt ℝ ∞ (modelRatio e R) (modelLatitude p)) :
    ContDiffAt ℝ ∞ (southMap e R s₁ s₂) p := by
  obtain ⟨hre, -, hu⟩ := hp
  have hll : ContDiffAt ℝ ∞ (fun q => latLong (flipNorth (toBall q))) p :=
    ContDiffAt.comp (g := latLong) (f := flipNorth ∘ toBall) p (contDiffAt_latLong (flipNorth_pos hre))
      (contDiff_flipNorth.comp contDiff_toBall).contDiffAt
  have hneg : ∀ᶠ q in 𝓝 p, (toBall q).1.re < 0 :=
    (reCLM.continuous.comp contDiff_toBall.continuous.fst).continuousAt.eventually
      (Iio_mem_nhds hre)
  have hlat : ContDiffAt ℝ ∞ modelLatitude p := by
    refine ((contDiff_spread.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.comp p
      hll.fst).congr_of_eventuallyEq (hneg.mono fun q hq => modelLatitude_of_neg hq)
  have hS : ContDiffAt ℝ ∞ southDirection p := hll.snd
  have hMp : ContDiffAt ℝ ∞ (fun q => modelRatio e R (modelLatitude q)) p := hM.comp p hlat
  have hden : 0 < (65 / 32 * modelRatio e R (modelLatitude p)) ^ 2 - 63 * ‖southDirection p‖ ^ 2 := by
    nlinarith [norm_nonneg (southDirection p)]
  refine ((contDiffAt_const.mul ((contDiff_turnAngle hR).contDiffAt.comp p hlat))).prodMk
    ((contDiffAt_const.div (((contDiffAt_const.mul hMp).pow 2).sub (contDiffAt_const.mul
      (hS.norm_sq ℝ)) |>.sqrt hden.ne') (Real.sqrt_pos.2 hden).ne').smul ?_)
  exact (ofRealCLM.contDiff.contDiffAt.comp p (reCLM.contDiff.contDiffAt.comp p hS)).add
    ((ofRealCLM.contDiff.contDiffAt.comp p (contDiffAt_const.mul
      (imCLM.contDiff.contDiffAt.comp p hS))).mul contDiffAt_const)

/-- **The coordinates are a chart.** -/
theorem bijective_fderiv_southMap (hR : 0 < R) {p : ℝ × ℂ} (hp : p ∈ modelSouth e R) {s₁ s₂ : ℝ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hM : ∀ f, |turnAngle R f| < 2 * Real.pi → ContDiffAt ℝ ∞ (modelRatio e R) f) :
    Function.Bijective (fderiv ℝ (southMap e R s₁ s₂) p) := by
  have hopen := isOpen_modelSouth hR fun f hf => (hM f hf).continuousAt
  set g : ℝ → ℝ := fun x => -s₁ * turnAngle R (spread (33 / 32) x)
  have hg : ContDiff ℝ ∞ (fun x => turnAngle R (spread (33 / 32) x)) :=
    (contDiff_turnAngle hR).comp (contDiff_spread.comp (contDiff_const.prodMk contDiff_id))
  have hgd : ∀ x, 0 < deriv (fun x => turnAngle R (spread (33 / 32) x)) x := fun x => by
    have hh : HasDerivAt (spread (33 / 32)) (deriv (spread (33 / 32)) x) x :=
      ((contDiff_spread.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) x).hasDerivAt
    have h := (((contDiff_turnAngle hR).differentiable (by simp)) _).hasDerivAt.comp x hh
    rw [show (fun x => turnAngle R (spread (33 / 32) x)) = turnAngle R ∘ spread (33 / 32) from rfl,
      h.deriv]
    exact mul_pos (deriv_turnAngle_pos hR _) (deriv_spread_pos (by norm_num) (by norm_num) x)
  have hgs : Function.Surjective fun x => turnAngle R (spread (33 / 32) x) :=
    (bijective_turnAngle hR).2.comp (bijective_spread (by norm_num) (by norm_num)).2
  set ψ := (MonotoneInterpolation.homeomorph _ hgd hgs).symm
  have hψ : ContDiff ℝ ∞ ψ := MonotoneInterpolation.contDiff_homeomorph_symm hg hgd hgs
  set back : ℝ × ℂ → ℝ × ℂ := fun y => (ψ (-s₁ * y.1),
    (65 / 32 * modelRatio e R (spread (33 / 32) (ψ (-s₁ * y.1))) / √(64 + 63 * ‖y.2‖ ^ 2)) •
      signConj s₂ y.2) with hback
  have hll : ∀ q ∈ modelSouth e R, unLatLong (latLong (flipNorth (toBall q))) =
      flipNorth (toBall q) := fun q hq => unLatLong_latLong (sq_norm_flipNorth q) (flipNorth_pos hq.1)
  have hleft : ∀ q ∈ modelSouth e R,
      back (southMap e R s₁ s₂ q) = latLong (flipNorth (toBall q)) := by
    intro q hq
    have hx : ψ (-s₁ * (southMap e R s₁ s₂ q).1) = (latLong (flipNorth (toBall q))).1 := by
      rw [show -s₁ * (southMap e R s₁ s₂ q).1 = turnAngle R (modelLatitude q) by
        rcases hs₁ with rfl | rfl <;> simp [southMap], modelLatitude_of_neg hq.1]
      exact (MonotoneInterpolation.homeomorph _ hgd hgs).symm_apply_apply _
    have hu := hq.2.2
    simp only [hback, hx, ← modelLatitude_of_neg hq.1]
    set m := 65 / 32 * modelRatio e R (modelLatitude q)
    set u' := southDirection q
    have hM0 : 0 < modelRatio e R (modelLatitude q) := lt_of_le_of_lt (by positivity) hu
    have hm : 0 < m := mul_pos (by norm_num) hM0
    have hum : 65 * ‖u'‖ < m :=
      calc 65 * ‖u'‖ = 65 / 32 * (32 * ‖u'‖) := by ring
        _ < m := mul_lt_mul_of_pos_left hu (by norm_num)
    have hdiff : 0 < m ^ 2 - 63 * ‖u'‖ ^ 2 := by nlinarith [norm_nonneg u']
    have hy : (southMap e R s₁ s₂ q).2 = (8 / √(m ^ 2 - 63 * ‖u'‖ ^ 2)) • signConj s₂ u' := rfl
    have hroot : √(64 + 63 * ‖(southMap e R s₁ s₂ q).2‖ ^ 2) =
        8 * m / √(m ^ 2 - 63 * ‖u'‖ ^ 2) := by
      rw [hy, norm_smul, signConj_norm hs₂, Real.norm_of_nonneg (by positivity),
        show 64 + 63 * (8 / √(m ^ 2 - 63 * ‖u'‖ ^ 2) * ‖u'‖) ^ 2 =
          (8 * m) ^ 2 / (m ^ 2 - 63 * ‖u'‖ ^ 2) by
        rw [mul_pow, div_pow, Real.sq_sqrt hdiff.le]; field_simp; ring,
        Real.sqrt_div' _ hdiff.le, Real.sqrt_sq (by positivity)]
    have hdir : (m / √(64 + 63 * ‖(southMap e R s₁ s₂ q).2‖ ^ 2)) •
        signConj s₂ (southMap e R s₁ s₂ q).2 = u' := by
      have hsc : ∀ a : ℝ, signConj s₂ (a • signConj s₂ u') = a • u' := fun a => by
        apply Complex.ext <;> rcases hs₂ with rfl | rfl <;> simp [signConj]
      rw [hroot, hy, hsc, smul_smul]
      convert one_smul ℝ u' using 2
      field_simp
    rw [hdir]
    rfl
  refine bijective_of_injective (injective_fderiv_of_eventually_leftInverse
    (K := ofBall ∘ flipNorth ∘ unLatLong ∘ back) ?_
    ((contDiffAt_southMap hR hp s₁ s₂ (hM _ hp.2.1)).differentiableAt (by simp))
    (eventually_of_mem (hopen.mem_nhds hp) fun q hq => by
      simp only [Function.comp_apply, hleft q hq, hll q hq, flipNorth_flipNorth, ofBall_toBall]))
  have hp' := hp
  obtain ⟨hre, hσ, -⟩ := hp'
  set y := southMap e R s₁ s₂ p
  have hback_p := hleft p hp
  have hx : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => ψ (-s₁ * y.1)) y :=
    hψ.contDiffAt.comp y (contDiffAt_const.mul contDiffAt_fst)
  have hxy : spread (33 / 32) (ψ (-s₁ * y.1)) = modelLatitude p := by
    rw [show -s₁ * y.1 = turnAngle R (modelLatitude p) by
      rcases hs₁ with rfl | rfl <;> simp [y, southMap], modelLatitude_of_neg hre]
    exact congrArg _ ((MonotoneInterpolation.homeomorph _ hgd hgs).symm_apply_apply _)
  have hMy : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => modelRatio e R (spread (33 / 32) (ψ (-s₁ * y.1)))) y :=
    ContDiffAt.comp (g := modelRatio e R) y (hxy.symm ▸ hM _ hσ)
      ((contDiff_spread.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.comp y hx)
  have hcoef : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ =>
      65 / 32 * modelRatio e R (spread (33 / 32) (ψ (-s₁ * y.1))) / √(64 + 63 * ‖y.2‖ ^ 2)) y :=
    (contDiffAt_const.mul hMy).div ((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_snd.norm_sq ℝ))).sqrt (by positivity)) (Real.sqrt_pos.2 (by positivity)).ne'
  have hconj : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => signConj s₂ y.2) y :=
    ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_snd)).add ((ofRealCLM.contDiff.comp
      (contDiff_const.mul (imCLM.contDiff.comp contDiff_snd))).mul contDiff_const)).contDiffAt
  have hin : ContDiffAt ℝ ∞ (flipNorth ∘ unLatLong ∘ back) y :=
    (contDiff_flipNorth.comp contDiff_unLatLong).contDiffAt.comp y (hx.prodMk (hcoef.smul hconj))
  refine ContDiffAt.differentiableAt (n := ∞) ?_ (by simp)
  refine ContDiffAt.comp (g := ofBall) y (contDiffAt_ofBall ?_) hin
  simp only [Function.comp_apply, y, hback_p, hll p hp, flipNorth_flipNorth]
  exact toBall_re_lt_one p

end SeibergWitten.TorsionSide.BallCut

end
