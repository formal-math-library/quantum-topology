/-
The strip data of a pair of bands in a cylinder, and the model pictures of the two-strand twist
lemma as pairs of strips.
-/
import Canon.Lemmas.Skein.TwoStrand.TurnBacks
import Canon.Lemmas.Skein.StripMove

/-!
# Pairs of strips about an axis

A pair of bands which run opposite to each other at the distance `R y` from the first axis of
`ℝ³`, have the half-width `η y` and are turned about the axis by the angle `Θ y`, is a pair of
strips in the sense of `Skein.StripTube.strip`.  This file gives its centre lines and half-width
vectors, writes the straight pair, the twisted pair and the legs of the turn-backs of the
two-strand twist lemma in this form, cuts the pinched pair along the cube of half-side `24 μ`,
and checks the conditions of `Skein.StripTube.IsStripMove` for moving one such pair to another.

## Main definitions and results

* `Skein.TwoStrand.pairCentre`, `Skein.TwoStrand.pairWidth`, `Skein.TwoStrand.pairStrips`: the
  data of a pair and the pair over the heights `|y| ≤ δ`.
* `Skein.TwoStrand.mem_pairStrips_zero`, `Skein.TwoStrand.pairStrips_eq_image`: the flat pair in
  coordinates; the turned pair is its image under the twist.
* `Skein.TwoStrand.straightPair_eq_pairStrips`, `Skein.TwoStrand.twistedPair_eq_pairStrips`.
* `Skein.TwoStrand.pairStrips_pinch_inter`, `Skein.TwoStrand.pairStrips_pinch_diff`,
  `Skein.TwoStrand.turnBacks_eq_union'`: the pinched pair inside and outside the cube.
* `Skein.TwoStrand.isStripMove_pair`: moving a pair.
-/

open Set
open Complex (I exp)
open scoped ContDiff

noncomputable section

namespace Skein.TwoStrand

open StripTube

/-- The centre lines of a pair of bands which run at the distance `R y` from the axis, opposite
to each other, the pair being turned about the axis by the angle `Θ y`. -/
def pairCentre (R Θ : ℝ → ℝ) (k : Fin 2) (y : ℝ) : ℂ :=
  exp (Θ y * I) * ((![1, -1] k * R y : ℝ) : ℂ)

/-- The half-width vectors of a pair of bands of half-width `η y` which, for `Θ = 0`, lie in the
plane `p 2 = 0`, the pair being turned about the axis by the angle `Θ y`. -/
def pairWidth (η Θ : ℝ → ℝ) (_k : Fin 2) (y : ℝ) : ℂ :=
  exp (Θ y * I) * (η y : ℂ)

/-- The pair of strips with the data `R`, `η`, `Θ` over the heights `|y| ≤ δ`. -/
def pairStrips (R η Θ : ℝ → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ k, StripTube.strip (pairCentre R Θ k) (pairWidth η Θ k)) ∩ slab (Icc (-δ) δ)

/-! ### Smoothness (also jointly in a parameter) -/

/-- The centre lines of a pair of bands are smooth jointly in the height and a parameter on which
the distance from the axis and the angle depend smoothly. -/
theorem contDiff_pairCentre {R Θ : ℝ → ℝ → ℝ} (hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 p.2)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 p.2) (k : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => pairCentre (R p.1) (Θ p.1) k p.2 :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hΘ).mul contDiff_const)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hR))

/-- The centre lines of a pair of bands are smooth if the distance from the axis and the angle are.
-/
theorem contDiff_pairCentre_single {R Θ : ℝ → ℝ} (hR : ContDiff ℝ ∞ R) (hΘ : ContDiff ℝ ∞ Θ)
    (k : Fin 2) : ContDiff ℝ ∞ (pairCentre R Θ k) :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hΘ).mul contDiff_const)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hR))

/-! ### The pair as a set -/

/-- For `Θ = 0` the first centre line of a pair runs at `R y`. -/
theorem pairCentre_zero_zero (R : ℝ → ℝ) (y : ℝ) : pairCentre R 0 0 y = (R y : ℂ) := by
  simp [pairCentre]

/-- For `Θ = 0` the second centre line of a pair runs at `-R y`. -/
theorem pairCentre_zero_one (R : ℝ → ℝ) (y : ℝ) : pairCentre R 0 1 y = -(R y : ℂ) := by
  simp [pairCentre]

/-- For `Θ = 0` the half-width vectors of a pair are the real numbers `η y`. -/
theorem pairWidth_zero (η : ℝ → ℝ) (k : Fin 2) (y : ℝ) : pairWidth η 0 k y = (η y : ℂ) := by
  simp [pairWidth]

/-- The flat pair (`Θ = 0`) in coordinates, at a point over which the half-width is positive
and less than the distance from the axis. -/
theorem mem_pairStrips_zero_of {R η : ℝ → ℝ} {δ : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : |p 0| ≤ δ → 0 < η (p 0) ∧ η (p 0) < R (p 0)) :
    p ∈ pairStrips R η 0 δ ↔ |p 0| ≤ δ ∧ p 2 = 0 ∧ |(|p 1|) - R (p 0)| ≤ η (p 0) := by
  simp only [pairStrips, mem_inter_iff, mem_iUnion, mem_slab, mem_strip, Fin.exists_fin_two,
    pairCentre_zero_zero, pairCentre_zero_one, pairWidth_zero, mem_Icc, ← abs_le]
  constructor
  · rintro ⟨h1, h0⟩
    obtain ⟨hη, hR⟩ := h h0
    exact ⟨h0, (abs_abs_sub_le_iff_cx hη hR).2 h1⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨hη, hR⟩ := h h0
    exact ⟨(abs_abs_sub_le_iff_cx hη hR).1 h1, h0⟩

/-- The flat pair (`Θ = 0`) in coordinates. -/
theorem mem_pairStrips_zero {R η : ℝ → ℝ} {δ : ℝ}
    (h : ∀ y ∈ Icc (-δ) δ, 0 < η y ∧ η y < R y) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pairStrips R η 0 δ ↔ |p 0| ≤ δ ∧ p 2 = 0 ∧ |(|p 1|) - R (p 0)| ≤ η (p 0) :=
  mem_pairStrips_zero_of fun h0 => h _ (abs_le.1 h0)

/-- The turned pair is the image of the flat pair under the twist. -/
theorem pairStrips_eq_image (R η Θ : ℝ → ℝ) (δ : ℝ) :
    pairStrips R η Θ δ = Surface.axisTwist Θ '' pairStrips R η 0 δ := by
  have hinj : Function.Injective (Surface.axisTwist Θ) :=
    Function.LeftInverse.injective (Surface.axisTwist_neg_axisTwist Θ)
  have hslab : Surface.axisTwist Θ '' slab (Icc (-δ) δ) = slab (Icc (-δ) δ) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [mem_slab, Surface.axisTwist_apply_zero]
    · intro hp
      refine ⟨Surface.axisTwist (fun t => -Θ t) p, ?_, Surface.axisTwist_axisTwist_neg Θ p⟩
      rwa [mem_slab, Surface.axisTwist_apply_zero]
  have hstrip : ∀ k, Surface.axisTwist Θ '' StripTube.strip (pairCentre R 0 k) (pairWidth η 0 k) =
      StripTube.strip (pairCentre R Θ k) (pairWidth η Θ k) := fun k => by
    rw [axisTwist_image_strip]
    congr 1
    · funext y
      simp [pairCentre]
    · funext y
      simp [pairWidth]
  rw [pairStrips, pairStrips, image_inter hinj, image_iUnion, hslab]
  simp only [hstrip]

/-- The straight pair of strips is the pair of strips with constant distance `h` from the axis,
constant half-width `w` and no turning. -/
theorem straightPair_eq_pairStrips {h w δ : ℝ} (hw : 0 < w) (hwh : w < h) :
    straightPair h w δ = pairStrips (fun _ => h) (fun _ => w) 0 δ := by
  ext p
  rw [mem_pairStrips_zero fun _ _ => ⟨hw, hwh⟩, mem_straightPair]

/-- The twisted pair of strips is the pair of strips with constant distance `h` from the axis and
constant half-width `w`, turned by the twist angle. -/
theorem twistedPair_eq_pairStrips {h w a δ : ℝ} (hw : 0 < w) (hwh : w < h) :
    twistedPair h w a δ = pairStrips (fun _ => h) (fun _ => w) (Surface.twistAngle a) δ := by
  rw [pairStrips_eq_image, ← straightPair_eq_pairStrips hw hwh, twistedPair]

/-- The squared norm of the cross-section coordinate of a point is the sum of the squares of its
last two coordinates. -/
theorem norm_cx_sq (p : EuclideanSpace ℝ (Fin 3)) : ‖cx p‖ ^ 2 = p 1 ^ 2 + p 2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [cx]
  ring

/-- The closed solid cylinder of half-length `δ` and radius `ρ ≥ 0` about the first axis is the
solid cylinder of radius `ρ` over the heights `|y| ≤ δ`. -/
theorem cylinder_eq_cyl {δ ρ : ℝ} (hρ : 0 ≤ ρ) : cylinder δ ρ = cyl (Icc (-δ) δ) ρ := by
  ext p
  show |p 0| ≤ δ ∧ p 1 ^ 2 + p 2 ^ 2 ≤ ρ ^ 2 ↔ p 0 ∈ Icc (-δ) δ ∧ ‖cx p‖ ≤ ρ
  rw [mem_Icc, ← abs_le, ← norm_cx_sq, sq_le_sq₀ (norm_nonneg _) hρ]

/-! ### The pinched pair and the cube of half-side `24 μ` -/

/-- The cube of half-side `24 μ` in coordinates. -/
theorem mem_smul_standardBall_iff {μ : ℝ} (hμ : 0 < μ) {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ ((8 * μ) • ·) '' standardBall ↔ ∀ k, |p k| ≤ 24 * μ := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  constructor
  · rintro ⟨q, hq, rfl⟩ k
    show |8 * μ * q k| ≤ 24 * μ
    rw [abs_mul, abs_of_pos h8]
    nlinarith [hq k]
  · intro hp
    refine ⟨(8 * μ)⁻¹ • p, fun k => ?_, smul_inv_smul₀ h8.ne' p⟩
    show |(8 * μ)⁻¹ * p k| ≤ 3
    rw [abs_mul, abs_of_pos (inv_pos.2 h8), inv_mul_le_iff₀ h8]
    linarith [hp k]

/-- The cube of half-side `24 μ` lies in the solid cylinder of radius `ρ ≥ 34 μ` about the first
axis over the heights `|y| ≤ δ`, for `δ ≥ 24 μ`. -/
theorem smul_standardBall_subset_cyl {μ δ ρ : ℝ} (hμ : 0 < μ) (hδ : 24 * μ ≤ δ)
    (hρ : 34 * μ ≤ ρ) : ((8 * μ) • ·) '' standardBall ⊆ cyl (Icc (-δ) δ) ρ := by
  intro p hp
  rw [mem_smul_standardBall_iff hμ] at hp
  refine ⟨abs_le.1 ((hp 0).trans hδ), ?_⟩
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  refine le_trans ?_ hρ
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_cx_sq]
  nlinarith

/-- A point lies on the turned pair when the inverse twist carries it to the flat pair. -/
theorem mem_pairStrips_iff {R η Θ : ℝ → ℝ} {δ : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ pairStrips R η Θ δ ↔ Surface.axisTwist (fun t => -Θ t) p ∈ pairStrips R η 0 δ := by
  rw [pairStrips_eq_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rwa [Surface.axisTwist_neg_axisTwist]
  · intro hp
    exact ⟨_, hp, Surface.axisTwist_axisTwist_neg _ p⟩

/-- Where the angle is a multiple of a full turn, the twist fixes the point. -/
theorem axisTwist_of_exp_eq_one {θ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h : exp (θ (p 0) * I) = 1) : Surface.axisTwist θ p = p := by
  rw [axisTwist_eq, h, one_mul, pt_cx]

/-- The twists commute with the enlargements, the angle function being rescaled. -/
theorem smul_axisTwist (θ : ℝ → ℝ) (c : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    c • Surface.axisTwist (fun u => θ (c * u)) q = Surface.axisTwist θ (c • q) := by
  have h0 : (c • q) 0 = c * q 0 := rfl
  have h1 : (c • q) 1 = c * q 1 := rfl
  have h2 : (c • q) 2 = c * q 2 := rfl
  rw [Surface.axisTwist_apply, Surface.axisTwist_apply, h0, h1, h2]
  ext i
  fin_cases i
  · simp
  · simp
    ring
  · simp
    ring

/-- The coordinates of a twisted point of the plane `p 2 = 0` are at most its distance from the
axis. -/
theorem abs_axisTwist_le (θ : ℝ → ℝ) {q : EuclideanSpace ℝ (Fin 3)} (h2 : q 2 = 0) :
    |Surface.axisTwist θ q 1| ≤ |q 1| ∧ |Surface.axisTwist θ q 2| ≤ |q 1| := by
  have h := axisTwist_sq_add_sq θ q
  rw [h2] at h
  constructor
  · exact sq_le_sq.1 (by nlinarith [sq_nonneg (Surface.axisTwist θ q 2)])
  · exact sq_le_sq.1 (by nlinarith [sq_nonneg (Surface.axisTwist θ q 1)])

/-- Inside the cube the pinched, turned pair is the straight pair of the standard ball, turned
and enlarged by the factor `8 μ`. -/
theorem pairStrips_pinch_inter {h w μ δ : ℝ} (hμ : 0 < μ) (hδ : 24 * μ ≤ δ) (Θ : ℝ → ℝ) :
    pairStrips (pinch h μ) (taper w μ) Θ δ ∩ ((8 * μ) • ·) '' standardBall =
      ((8 * μ) • ·) '' (Surface.axisTwist (fun u => Θ (8 * μ * u)) ''
        straightPair 1 (1 / 16) 3) := by
  have h8 : (0 : ℝ) < 8 * μ := by positivity
  have hflat : ∀ {p : EuclideanSpace ℝ (Fin 3)}, |p 0| ≤ 24 * μ →
      (p ∈ pairStrips (pinch h μ) (taper w μ) 0 δ ↔ p 2 = 0 ∧ |(|p 1|) - 8 * μ| ≤ μ / 2) := by
    intro p hp
    have e1 : pinch h μ (p 0) = 8 * μ := pinch_of_abs_le hμ (by linarith)
    have e2 : taper w μ (p 0) = μ / 2 := taper_of_abs_le hμ (by linarith)
    rw [mem_pairStrips_zero_of (fun _ => by rw [e1, e2]; constructor <;> linarith), e1, e2]
    exact ⟨fun ⟨_, h2, h1⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨by linarith, h2, h1⟩⟩
  ext p
  rw [mem_inter_iff, mem_smul_standardBall_iff hμ, mem_pairStrips_iff]
  constructor
  · rintro ⟨hp, hcube⟩
    set p' := Surface.axisTwist (fun t => -Θ t) p with hp'
    have h0 : p' 0 = p 0 := Surface.axisTwist_apply_zero _ p
    obtain ⟨h2, h1⟩ := (hflat (by rw [h0]; exact hcube 0)).1 hp
    refine ⟨Surface.axisTwist (fun u => Θ (8 * μ * u)) ((8 * μ)⁻¹ • p'),
      ⟨(8 * μ)⁻¹ • p', ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · show |(8 * μ)⁻¹ * p' 0| ≤ 3
      rw [abs_mul, abs_of_pos (inv_pos.2 h8), inv_mul_le_iff₀ h8, h0]
      linarith [hcube 0]
    · show (8 * μ)⁻¹ * p' 2 = 0
      rw [h2, mul_zero]
    · show |(|(8 * μ)⁻¹ * p' 1|) - 1| ≤ 1 / 16
      rw [abs_mul, abs_of_pos (inv_pos.2 h8),
        show (8 * μ)⁻¹ * |p' 1| - 1 = (8 * μ)⁻¹ * (|p' 1| - 8 * μ) by field_simp, abs_mul,
        abs_of_pos (inv_pos.2 h8), inv_mul_le_iff₀ h8]
      linarith
    · show (8 * μ) • Surface.axisTwist (fun u => Θ (8 * μ * u)) ((8 * μ)⁻¹ • p') = p
      rw [smul_axisTwist, smul_inv_smul₀ h8.ne', hp', Surface.axisTwist_axisTwist_neg]
  · rintro ⟨_, ⟨q, ⟨h0, h2, h1⟩, rfl⟩, rfl⟩
    show Surface.axisTwist (fun t => -Θ t)
        ((8 * μ) • Surface.axisTwist (fun u => Θ (8 * μ * u)) q) ∈ _ ∧
      ∀ k, |((8 * μ) • Surface.axisTwist (fun u => Θ (8 * μ * u)) q) k| ≤ 24 * μ
    rw [smul_axisTwist, Surface.axisTwist_neg_axisTwist]
    have e0 : ((8 * μ) • q) 0 = 8 * μ * q 0 := rfl
    have e1 : ((8 * μ) • q) 1 = 8 * μ * q 1 := rfl
    have e2 : ((8 * μ) • q) 2 = 8 * μ * q 2 := rfl
    have hq0 : |((8 * μ) • q) 0| ≤ 24 * μ := by
      rw [e0, abs_mul, abs_of_pos h8]
      nlinarith
    have hq2 : ((8 * μ) • q) 2 = 0 := by rw [e2, h2, mul_zero]
    have hq1 : |(|((8 * μ) • q) 1|) - 8 * μ| ≤ μ / 2 := by
      rw [e1, abs_mul, abs_of_pos h8, show 8 * μ * |q 1| - 8 * μ = 8 * μ * (|q 1| - 1) by ring,
        abs_mul, abs_of_pos h8]
      nlinarith
    refine ⟨(hflat hq0).2 ⟨hq2, hq1⟩, fun k => ?_⟩
    obtain ⟨ha, hb⟩ := abs_axisTwist_le Θ hq2
    have hq1' := (abs_le.1 hq1).2
    fin_cases k
    · show |Surface.axisTwist Θ ((8 * μ) • q) 0| ≤ 24 * μ
      rwa [Surface.axisTwist_apply_zero]
    · show |Surface.axisTwist Θ ((8 * μ) • q) 1| ≤ 24 * μ
      linarith
    · show |Surface.axisTwist Θ ((8 * μ) • q) 2| ≤ 24 * μ
      linarith

/-- Outside the cube the pinched pair, turned by an angle which is a multiple of a full turn
there, is the pair of legs of the turn-backs. -/
theorem pairStrips_pinch_diff {h w μ δ : ℝ} (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hwh : w < h)
    (hμh : 40 * μ ≤ h) {Θ : ℝ → ℝ} (hΘ : ∀ y, 24 * μ ≤ |y| → exp (Θ y * I) = 1) :
    pairStrips (pinch h μ) (taper w μ) Θ δ \ ((8 * μ) • ·) '' standardBall =
      {p | 24 * μ < |p 0| ∧ |p 0| ≤ δ ∧ p 2 = 0 ∧
        |(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0)} := by
  have hlt : ∀ y : ℝ, 0 < taper w μ y ∧ taper w μ y < pinch h μ y := fun y => by
    refine ⟨taper_pos hμ hμw y, ?_⟩
    rcases le_total |y| (33 * μ) with h33 | h33
    · rw [taper_of_abs_le hμ h33]
      linarith [le_pinch (by linarith : 8 * μ ≤ h) y]
    · rw [pinch_of_le_abs hμ h33]
      linarith [taper_le hμw y]
  ext p
  rw [mem_sdiff, mem_smul_standardBall_iff hμ, mem_pairStrips_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hcube⟩
    set p' := Surface.axisTwist (fun t => -Θ t) p with hp'
    have h0 : p' 0 = p 0 := Surface.axisTwist_apply_zero _ p
    have hpp : Surface.axisTwist Θ p' = p := Surface.axisTwist_axisTwist_neg _ p
    obtain ⟨hδ, h2, h1⟩ := (mem_pairStrips_zero_of fun _ => hlt _).1 hp
    have h24 : 24 * μ < |p 0| := by
      by_contra hcon
      rw [not_lt] at hcon
      refine hcube fun k => ?_
      rw [pinch_of_abs_le hμ (by rw [h0]; linarith), taper_of_abs_le hμ (by rw [h0]; linarith)]
        at h1
      obtain ⟨ha, hb⟩ := abs_axisTwist_le Θ h2
      rw [hpp] at ha hb
      have h1' := (abs_le.1 h1).2
      fin_cases k
      · exact hcon
      · show |p 1| ≤ 24 * μ
        linarith
      · show |p 2| ≤ 24 * μ
        linarith
    have e : p' = p := by
      rw [← hpp]
      exact (axisTwist_of_exp_eq_one (hΘ _ (by rw [h0]; exact h24.le))).symm
    rw [e] at hδ h2 h1
    exact ⟨h24, hδ, h2, h1⟩
  · rintro ⟨h24, hδ, h2, h1⟩
    have e : Surface.axisTwist (fun t => -Θ t) p = p := by
      have hpp := Surface.axisTwist_neg_axisTwist Θ p
      rwa [axisTwist_of_exp_eq_one (hΘ _ h24.le)] at hpp
    rw [e]
    exact ⟨(mem_pairStrips_zero_of fun _ => hlt _).2 ⟨hδ, h2, h1⟩,
      fun hcube => absurd (hcube 0) (not_le.2 h24)⟩

/-- The turn-backs are the caps of the orbit picture, enlarged, together with the legs outside
the cube. -/
theorem turnBacks_eq_union' {h w μ δ : ℝ} (hμ : 0 < μ) (hδ : 24 * μ ≤ δ) :
    turnBacks h w μ δ = ((8 * μ) • ·) '' capPair ∪
      {p | 24 * μ < |p 0| ∧ |p 0| ≤ δ ∧ p 2 = 0 ∧
        |(|p 1|) - pinch h μ (p 0)| ≤ taper w μ (p 0)} := by
  rw [turnBacks_eq_union hμ hδ]
  ext p
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro (hp | ⟨h24, h0, h2, h1⟩)
    · exact Or.inl hp
    · rcases h24.lt_or_eq with hlt | heq
      · exact Or.inr ⟨hlt, h0, h2, h1⟩
      · refine Or.inl ((mem_smul_capPair_iff hμ).2 ⟨h2, by linarith, heq.symm.le, ?_⟩)
        rw [pinch_of_abs_le hμ (by linarith), taper_of_abs_le hμ (by linarith)] at h1
        have e : 8 * μ * profile (p 0 / (8 * μ)) = 8 * μ := by
          rw [profile_of_le_abs, mul_one]
          rw [abs_div_eight_mul hμ, ← heq]
          rw [le_div_iff₀ (by positivity)]
          linarith
        rw [abs_profile_sub_corner_le_iff hμ, e,
          abs_mul_smoothAbs_sub_le_iff hμ (by linarith)]
        exact h1
  · rintro (hp | ⟨h24, h0, h2, h1⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨h24.le, h0, h2, h1⟩

/-! ### Strip moves of a pair -/

/-- The half-width vectors of the moved strips. -/
theorem exp_mul_pairWidth (η Θ₀ Θ : ℝ → ℝ) :
    (fun (k : Fin 2) (y : ℝ) => exp ((Θ y - Θ₀ y : ℝ) * I) * pairWidth η Θ₀ k y) =
      pairWidth η Θ := by
  funext k y
  unfold pairWidth
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The centre lines of a pair run at the distance `|R y|` from the axis. -/
theorem norm_pairCentre (R Θ : ℝ → ℝ) (k : Fin 2) (y : ℝ) : ‖pairCentre R Θ k y‖ = |R y| := by
  unfold pairCentre
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  fin_cases k <;> simp

/-- The half-width vectors of a pair have the length `|η y|`. -/
theorem norm_pairWidth (η Θ : ℝ → ℝ) (k : Fin 2) (y : ℝ) : ‖pairWidth η Θ k y‖ = |η y| := by
  unfold pairWidth
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- The two centre lines of a pair are opposite to each other. -/
theorem norm_pairCentre_sub {R Θ : ℝ → ℝ} {i j : Fin 2} (hij : i ≠ j) (y : ℝ) :
    ‖pairCentre R Θ i y - pairCentre R Θ j y‖ = 2 * |R y| := by
  unfold pairCentre
  rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show 1 * R y - -1 * R y = 2 * R y by ring, abs_mul, abs_two]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -1 * R y - 1 * R y = -(2 * R y) by ring, abs_neg, abs_mul, abs_two]
  · exact absurd rfl hij

/-- **Moving a pair.**  The pair with the data `R₀`, `η`, `Θ₀` is moved to the pair with the
data `R`, `η`, `Θ` by `StripTube.stripMap`: the tubes of radius `w₂` about the old centre lines
are disjoint and lie in the cylinder of radius `ρ`, the strips are thinner than `w₁`, the new
centre lines stay at least the half-width away from the axis and at most `ρ - w₂`, and outside
the heights `|y| ≤ δ` nothing changes. -/
theorem isStripMove_pair {δ ρ w₁ w₂ : ℝ} {R₀ η Θ₀ R Θ : ℝ → ℝ} (h1 : 0 < w₁) (h12 : w₁ < w₂)
    (hη : ∀ y ∈ Icc (-δ) δ, 0 ≤ η y ∧ η y < w₁) (hR₀ : ∀ y ∈ Icc (-δ) δ, w₂ ≤ R₀ y)
    (hR₀ρ : ∀ y ∈ Icc (-δ) δ, R₀ y + w₂ ≤ ρ) (hR : ∀ y ∈ Icc (-δ) δ, η y < R y)
    (hRρ : ∀ y ∈ Icc (-δ) δ, R y + w₂ ≤ ρ)
    (hends : ∀ y, y ∉ Icc (-δ) δ → R y = R₀ y ∧ exp ((Θ y - Θ₀ y : ℝ) * I) = 1) :
    IsStripMove (Icc (-δ) δ) ρ w₁ w₂ (pairCentre R₀ Θ₀) (pairWidth η Θ₀) (pairCentre R Θ)
      fun _ y => Θ y - Θ₀ y where
  pos := h1
  lt := h12
  width := fun i y hy => by
    rw [norm_pairWidth, abs_of_nonneg (hη y hy).1]
    exact (hη y hy).2
  sep₀ := fun i j hij y hy => by
    rw [norm_pairCentre_sub hij, abs_of_nonneg (by linarith [hR₀ y hy])]
    linarith [hR₀ y hy]
  inside₀ := fun i y hy => by
    rw [norm_pairCentre, abs_of_nonneg (by linarith [hR₀ y hy])]
    exact hR₀ρ y hy
  ends := fun i y hy => by
    obtain ⟨e1, e2⟩ := hends y hy
    refine ⟨?_, e2⟩
    have e3 : exp (Θ y * I) = exp (Θ₀ y * I) := by
      have : exp (Θ y * I) = exp ((Θ y - Θ₀ y : ℝ) * I) * exp (Θ₀ y * I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [this, e2, one_mul]
    unfold pairCentre
    rw [e1, e3]
  inside := fun i y hy => by
    rw [norm_pairCentre, abs_of_nonneg (by linarith [hR y hy, (hη y hy).1])]
    exact hRρ y hy
  sep := fun i j hij y hy => by
    rw [norm_pairWidth, norm_pairWidth, norm_pairCentre_sub hij,
      abs_of_nonneg (hη y hy).1, abs_of_nonneg (by linarith [hR y hy, (hη y hy).1])]
    linarith [hR y hy]

end Skein.TwoStrand
