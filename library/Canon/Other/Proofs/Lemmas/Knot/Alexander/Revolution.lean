import Canon.Other.Proofs.Lemmas.Knot.Alexander.Roundable
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Surfaces of revolution

A surface of revolution whose squared radius has simple zeros at the two ends and is positive
between is roundable. The standard cap closes a vertical cylinder off within height one.

## Main definitions

* `Canon.Alexander.capProfile`: the squared radius of the standard cap;
* `Canon.Alexander.cylinder`, `Canon.Alexander.capAbove`, `Canon.Alexander.capBelow`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Alexander

/-- A squared radius with simple zeros at two heights and positive between is that of the image
of the round sphere under a diffeomorphism which is affine in the height and keeps the sides. -/
theorem exists_diffeomorph_revolution {q k : ℝ → ℝ} {m M : ℝ} (hmM : m < M)
    (hk : ContDiff ℝ ∞ k) (hpos : ∀ z, 0 < k z) (hq : ∀ z, q z = (z - m) * (M - z) * k z) :
    ∃ Φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ p, (Φ p).2 = (m + M) / 2 + (M - m) / 2 * p.2) ∧
      (∀ p, p.1 = 0 → (Φ p).1 = 0) ∧
      ∀ p, ∃ c : ℝ, 0 < c ∧ ‖(Φ p).1‖ ^ 2 - q (Φ p).2 = c * (sqNorm p - 1) := by
  set a : ℝ := (M - m) / 2 with ha
  set c : ℝ := (m + M) / 2 with hc
  have ha0 : 0 < a := by rw [ha]; linarith
  set r : ℝ → ℝ := fun z => a * √(k z) with hrdef
  have hr0 : ∀ z, 0 < r z := fun z => mul_pos ha0 (Real.sqrt_pos.2 (hpos z))
  have hr : ContDiff ℝ ∞ r := contDiff_const.mul (hk.sqrt fun z => (hpos z).ne')
  set f : ℂ × ℝ → ℂ × ℝ := fun p => (r (c + a * p.2) • p.1, c + a * p.2) with hf
  set g : ℂ × ℝ → ℂ × ℝ := fun p => ((r p.2)⁻¹ • p.1, (p.2 - c) / a) with hg
  have hgf : ∀ p, g (f p) = p := fun p => by
    simp only [hf, hg, smul_smul, inv_mul_cancel₀ (hr0 _).ne', one_smul]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ ha0.ne']
  have hfg : ∀ p, f (g p) = p := fun p => by
    have h : c + a * ((p.2 - c) / a) = p.2 := by field_simp; ring
    simp only [hf, hg, h, smul_smul, mul_inv_cancel₀ (hr0 _).ne', one_smul]
  have hfs : ContDiff ℝ ∞ f :=
    ((hr.comp (contDiff_const.add (contDiff_const.mul contDiff_snd))).smul contDiff_fst).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hgs : ContDiff ℝ ∞ g :=
    (((hr.comp contDiff_snd).inv fun p => (hr0 _).ne').smul contDiff_fst).prodMk
      ((contDiff_snd.sub contDiff_const).div_const _)
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hfs.contMDiff, hgs.contMDiff⟩, fun p => rfl,
    fun p hp => show r (c + a * p.2) • p.1 = 0 by rw [hp, smul_zero], fun p =>
    ⟨a ^ 2 * k (c + a * p.2), mul_pos (pow_pos ha0 2) (hpos _), ?_⟩⟩
  show ‖r (c + a * p.2) • p.1‖ ^ 2 - q (c + a * p.2) = _
  rw [norm_smul, Real.norm_of_nonneg (hr0 _).le, mul_pow, hrdef, mul_pow,
    Real.sq_sqrt (hpos _).le, hq, sqNorm, show (c + a * p.2 - m) * (M - (c + a * p.2)) =
      a ^ 2 * (1 - p.2 ^ 2) by simp only [c, a]; ring]
  ring

/-- A surface of revolution about the vertical axis, given by the square of its radius, is
roundable when that square has simple zeros at the two ends and is positive between. -/
theorem isRoundable_revolution {q k : ℝ → ℝ} {m M : ℝ} (hmM : m < M) (hk : ContDiff ℝ ∞ k)
    (hpos : ∀ z, 0 < k z) (hq : ∀ z, q z = (z - m) * (M - z) * k z) :
    IsRoundable {p : ℂ × ℝ | ‖p.1‖ ^ 2 = q p.2} := by
  obtain ⟨Φ, -, -, hΦ⟩ := exists_diffeomorph_revolution hmM hk hpos hq
  refine ⟨Φ, ?_⟩
  ext y
  obtain ⟨p, rfl⟩ := Φ.surjective y
  obtain ⟨c, hc, e⟩ := hΦ p
  show Φ p ∈ Φ '' roundSphere ↔ ‖(Φ p).1‖ ^ 2 = q (Φ p).2
  rw [show Φ p ∈ Φ '' roundSphere ↔ p ∈ roundSphere from Φ.injective.mem_set_image, ← sub_eq_zero (a := ‖(Φ p).1‖ ^ 2), e, mul_eq_zero,
    or_iff_right hc.ne', sub_eq_zero]
  rfl

/-- The weight of the cylinder in the standard cap. -/
def capWeight (z : ℝ) : ℝ := 1 - Real.smoothTransition (2 * z)

/-- The squared radius of the standard cap at height `z`: one for `z ≤ 0`, decreasing after, zero
at height one. -/
def capProfile (z : ℝ) : ℝ := capWeight z + (1 - capWeight z) * (1 - z)

/-- The weight is smooth. -/
lemma contDiff_capWeight : ContDiff ℝ ∞ capWeight :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

/-- The cap profile is smooth. -/
lemma contDiff_capProfile : ContDiff ℝ ∞ capProfile :=
  contDiff_capWeight.add
    ((contDiff_const.sub contDiff_capWeight).mul (contDiff_const.sub contDiff_id))

/-- Below height zero the profile is one. -/
lemma capProfile_of_nonpos {z : ℝ} (hz : z ≤ 0) : capProfile z = 1 := by
  simp [capProfile, capWeight, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * z ≤ 0)]

/-- Above height one half the weight vanishes. -/
lemma capWeight_of_half_le {z : ℝ} (hz : 1 / 2 ≤ z) : capWeight z = 0 := by
  simp [capWeight, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * z)]

/-- The weight is at most one, and at least zero. -/
lemma capWeight_mem_Icc (z : ℝ) : capWeight z ∈ Icc (0 : ℝ) 1 := by
  constructor <;> simp only [capWeight] <;>
    linarith [Real.smoothTransition.nonneg (2 * z), Real.smoothTransition.le_one (2 * z)]

/-- Above height zero the profile decreases. -/
lemma deriv_capProfile_neg {z : ℝ} (hz : 0 < z) : deriv capProfile z < 0 := by
  have hw := ((contDiff_capWeight).differentiable (by simp) z).hasDerivAt
  have h : HasDerivAt capProfile
      (deriv capWeight z + (-deriv capWeight z * (1 - z) + (1 - capWeight z) * -1)) z :=
    hw.add ((hw.const_sub 1).mul ((hasDerivAt_id z).const_sub 1))
  rw [h.deriv]
  have hanti : deriv capWeight z ≤ 0 :=
    Antitone.deriv_nonpos fun a b hab =>
      sub_le_sub_left (Real.smoothTransition.monotone (by linarith)) _
  have h1 : 0 < 1 - capWeight z := by
    simp only [capWeight, sub_sub_cancel]
    exact Real.smoothTransition.pos_of_pos (by linarith)
  nlinarith

/-- The second factor of the cap profile. -/
def capFactor (z : ℝ) : ℝ := capWeight z * (1 - z)⁻¹ + (1 - capWeight z)

/-- The cap profile has a simple zero at one. -/
lemma capProfile_eq_mul (z : ℝ) : capProfile z = (1 - z) * capFactor z := by
  rcases eq_or_ne z 1 with rfl | hz
  · simp [capProfile, capWeight_of_half_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
  · rw [capProfile, capFactor, mul_add, mul_left_comm,
      mul_inv_cancel₀ (sub_ne_zero.2 hz.symm)]
    ring

/-- The second factor is positive. -/
lemma capFactor_pos (z : ℝ) : 0 < capFactor z := by
  rcases le_or_gt (1 / 2) z with hz | hz
  · simp [capFactor, capWeight_of_half_le hz]
  · obtain ⟨h0, h1⟩ := capWeight_mem_Icc z
    have hi : 0 < (1 - z)⁻¹ := inv_pos.2 (by linarith)
    rcases h1.lt_or_eq with h1 | h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h0 hi.le) (sub_pos.2 h1)
    · simp only [capFactor, h1, one_mul, sub_self, add_zero]
      exact hi

/-- The second factor is smooth. -/
lemma contDiff_capFactor : ContDiff ℝ ∞ capFactor := contDiff_iff_contDiffAt.2 fun z => by
  rcases lt_or_ge (1 / 2) z with hz | hz
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    simp [capFactor, capWeight_of_half_le (le_of_lt hy)]
  · exact (contDiff_capWeight.contDiffAt.mul
      ((contDiffAt_const.sub contDiffAt_id).inv (by simp only [id]; linarith))).add
      (contDiffAt_const.sub contDiff_capWeight.contDiffAt)

/-- The profile is at most one, and equals one only below height zero. -/
lemma capProfile_lt_one {z : ℝ} (hz : 0 < z) : capProfile z < 1 := by
  have h : StrictAntiOn capProfile (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) contDiff_capProfile.continuous.continuousOn
      fun x hx => deriv_capProfile_neg (by simpa using hx)
  simpa [capProfile_of_nonpos le_rfl] using h (mem_Ici.2 le_rfl) (mem_Ici.2 hz.le) hz

/-- The profile is at most one. -/
lemma capProfile_le_one (z : ℝ) : capProfile z ≤ 1 :=
  (le_or_gt z 0).elim (fun h => (capProfile_of_nonpos h).le) fun h => (capProfile_lt_one h).le

/-- The profile is antitone. -/
lemma antitone_capProfile : Antitone capProfile := fun x y hxy => by
  rcases le_or_gt x 0 with hx | hx
  · rw [capProfile_of_nonpos hx]
    exact capProfile_le_one y
  · exact ((strictAntiOn_of_deriv_neg (convex_Ici x) contDiff_capProfile.continuous.continuousOn
      fun z hz => deriv_capProfile_neg (hx.trans (by simpa using hz))).antitoneOn)
      (mem_Ici.2 le_rfl) (mem_Ici.2 hxy) hxy

/-- The unit vertical cylinder over a set of heights. -/
def cylinder (I : Set ℝ) : Set (ℂ × ℝ) := {p | ‖p.1‖ = 1 ∧ p.2 ∈ I}

/-- The standard cap which closes the cylinder off from height `b` upwards. -/
def capAbove (b : ℝ) : Set (ℂ × ℝ) := {p | b ≤ p.2 ∧ ‖p.1‖ ^ 2 = capProfile (p.2 - b)}

/-- The standard cap which closes the cylinder off from height `a` downwards. -/
def capBelow (a : ℝ) : Set (ℂ × ℝ) := {p | p.2 ≤ a ∧ ‖p.1‖ ^ 2 = capProfile (a - p.2)}

/-- A cap lies within height one of its rim, and inside the closed cylinder. -/
lemma mem_capAbove_bounds {b : ℝ} {p : ℂ × ℝ} (hp : p ∈ capAbove b) :
    p.2 ∈ Icc b (b + 1) ∧ ‖p.1‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := hp
  have h3 : p.2 - b ≤ 1 := by
    by_contra h
    rw [capProfile_eq_mul] at h2
    nlinarith [capFactor_pos (p.2 - b), sq_nonneg ‖p.1‖]
  refine ⟨⟨h1, by linarith⟩, ?_⟩
  obtain ⟨h0, hw⟩ := capWeight_mem_Icc (p.2 - b)
  have : ‖p.1‖ ^ 2 ≤ 1 := by rw [h2, capProfile]; nlinarith
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 this

/-- A cap lies within height one of its rim, and inside the closed cylinder. -/
lemma mem_capBelow_bounds {a : ℝ} {p : ℂ × ℝ} (hp : p ∈ capBelow a) :
    p.2 ∈ Icc (a - 1) a ∧ ‖p.1‖ ≤ 1 := by
  have h : (p.1, -p.2) ∈ capAbove (-a) := ⟨by linarith [hp.1], by
    rw [hp.2]; congr 1; ring⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_capAbove_bounds h
  exact ⟨⟨by linarith, by linarith⟩, h3⟩

end Canon.Alexander

end
