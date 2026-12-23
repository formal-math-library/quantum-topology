import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Model
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceEmbedding
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.Basic
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Other.Proofs.Skein.LocalizedSkeinModule

/-!
# The thickened twice-punctured disc around the chord of the model pretzel knot

The solid torus `|z₂| < 3/5` meets the model knot in its chord, which in the coordinates
`u - chordShift (Im z₂)`, `Re z₂` is vertical in the height `Im z₂`. So the solid torus less the
chord is the image of the thickened twice-punctured disc by an orientation-preserving embedding:
the left puncture goes to the end `Re z₂ > 0`, the right one to the chord, and greater heights
have greater `Im z₂`.

## Main definitions

* `Canon.PretzelTwoThree.handlebodyVector`, `Canon.PretzelTwoThree.handlebodyInv`
* `Canon.PretzelTwoThree.handlebodyEmbedding`

## Main results

* `Canon.PretzelTwoThree.mem_sphereImage_modelKnot_iff`
* `Canon.PretzelTwoThree.range_handlebodyEmbedding`
* `Canon.PretzelTwoThree.isOrientationPreserving_handlebodyEmbedding`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology ComplexConjugate
open Canon.Skein (twicePuncturedDisc thickeningOrientation mem_twicePuncturedDisc)
open Canon.Skein.TwicePuncturedDisc (discModel spaceModel discToSpace discToSpace_mem discRegion
  contMDiff_discToSpace differential_discToSpace discOrientation_orient
  spaceToDisc discToSpace_spaceToDisc spaceOrientation)

namespace Canon.PretzelTwoThree

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The map of the disc of radius four to the unit disc that sends the punctures to `0` and
`4/5`. -/
def discCoord (z : ℂ) : ℂ := (2 * z + 4) / (z + 8)

/-- The map back to the disc of radius four. -/
def discCoordInv (v : ℂ) : ℂ := (8 * v - 4) / (2 - v)

lemma add_eight_ne_zero {z : ℂ} (h : ‖z‖ < 4) : z + 8 ≠ 0 := fun e => by
  rw [eq_neg_of_add_eq_zero_left e, norm_neg] at h
  norm_num at h

lemma two_sub_ne_zero {v : ℂ} (h : ‖v‖ < 1) : (2 : ℂ) - v ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h
  norm_num at h

lemma norm_discCoord_lt_one {z : ℂ} (h : ‖z‖ < 4) : ‖discCoord z‖ < 1 := by
  rw [discCoord, norm_div, div_lt_one (norm_pos_iff.2 (add_eight_ne_zero h))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h2 : ‖z‖ ^ 2 < 4 ^ 2 := pow_lt_pow_left₀ h (norm_nonneg z) two_ne_zero
  rw [Complex.sq_norm, Complex.normSq_apply] at h2 ⊢
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

lemma discCoord_eq_zero_iff {z : ℂ} (h : ‖z‖ < 4) : discCoord z = 0 ↔ z = -2 := by
  rw [discCoord, div_eq_zero_iff, or_iff_left (add_eight_ne_zero h)]
  constructor <;> intro e <;> linear_combination (norm := ring_nf) (1 / 2 : ℂ) * e
  rw [e]; ring

lemma discCoordInv_discCoord {z : ℂ} (h : ‖z‖ < 4) : discCoordInv (discCoord z) = z := by
  have h8 := add_eight_ne_zero h
  have h2 : (2 : ℂ) * (z + 8) - (2 * z + 4) ≠ 0 := by ring_nf; norm_num
  rw [discCoordInv, discCoord]
  field_simp
  ring

lemma discCoord_discCoordInv {v : ℂ} (h : ‖v‖ < 1) : discCoord (discCoordInv v) = v := by
  have h2 := two_sub_ne_zero h
  have h8 : (8 : ℂ) * v - 4 + (2 - v) * 8 ≠ 0 := by ring_nf; norm_num
  rw [discCoordInv, discCoord]
  field_simp
  ring

lemma norm_discCoordInv_lt {v : ℂ} (h : ‖v‖ < 1) : ‖discCoordInv v‖ < 4 := by
  rw [discCoordInv, norm_div, div_lt_iff₀ (norm_pos_iff.2 (two_sub_ne_zero h))]
  refine (sq_lt_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h2 : ‖v‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h (norm_nonneg v) two_ne_zero
  rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp
  nlinarith

/-- The distance from the left puncture in the unit disc to the height on the annulus. -/
def annulusHeight (ρ : ℝ) : ℝ := (5 * ρ - 4) / (4 - 3 * ρ)

/-- The height on the annulus back to the distance. -/
def annulusRadius (y : ℝ) : ℝ := 4 * (1 + y) / (5 + 3 * y)

lemma annulusRadius_annulusHeight {ρ : ℝ} (h : ρ < 1) :
    annulusRadius (annulusHeight ρ) = ρ := by
  have h4 : (4 : ℝ) - 3 * ρ ≠ 0 := by linarith
  have e1 : 1 + (5 * ρ - 4) / (4 - 3 * ρ) = 2 * ρ / (4 - 3 * ρ) := by
    rw [one_add_div h4]; ring_nf
  have e2 : 5 + 3 * ((5 * ρ - 4) / (4 - 3 * ρ)) = 8 / (4 - 3 * ρ) := by
    rw [mul_div_assoc', add_div' _ _ _ h4]; ring_nf
  rw [annulusRadius, annulusHeight, e1, e2, mul_div_assoc', div_div_div_cancel_right₀ h4]
  ring

lemma annulusHeight_annulusRadius {y : ℝ} (h : -1 < y) :
    annulusHeight (annulusRadius y) = y := by
  have h5 : (5 : ℝ) + 3 * y ≠ 0 := by linarith
  have e1 : 5 * (4 * (1 + y) / (5 + 3 * y)) - 4 = 8 * y / (5 + 3 * y) := by
    rw [mul_div_assoc', div_sub' h5]; ring_nf
  have e2 : 4 - 3 * (4 * (1 + y) / (5 + 3 * y)) = 8 / (5 + 3 * y) := by
    rw [mul_div_assoc', sub_div' h5]; ring_nf
  rw [annulusHeight, annulusRadius, e1, e2, div_div_div_cancel_right₀ h5]
  ring

lemma annulusHeight_sq_lt_one {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : annulusHeight ρ ^ 2 < 1 := by
  rw [annulusHeight, div_pow, div_lt_one (by nlinarith)]
  nlinarith

lemma annulusRadius_mem {y : ℝ} (h : y ^ 2 < 1) : annulusRadius y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 h)
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

/-- The turn along the inner circle of the chord at the height `s`. -/
def chordPhase (s : ℝ) : ℂ := Complex.exp ((2 * π * chordShift s : ℝ) * Complex.I)

lemma norm_chordPhase (s : ℝ) : ‖chordPhase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma chordPhase_mul_conj (s : ℝ) : chordPhase s * conj (chordPhase s) = 1 := by
  rw [Complex.mul_conj', norm_chordPhase]; norm_num

lemma contDiff_chordPhase : ContDiff ℝ ∞ chordPhase :=
  (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_chordShift)).mul
    contDiff_const).cexp)

/-- The height `Im z₂` at the height `t` of the disc. -/
def chordHeight (t : ℝ) : ℝ := 3 / 5 * (2 * t - 1)

lemma chordHeight_sq_lt {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : chordHeight t ^ 2 < 9 / 25 := by
  rw [chordHeight]; nlinarith [h.1, h.2]

/-- The coordinate `Re z₂` of a point of the thickened disc. -/
def sideCoord (p : (ℝ × ℝ) × ℝ) : ℝ :=
  -annulusHeight ‖discCoord (Complex.equivRealProdCLM.symm p.1)‖ * √(9 / 25 - chordHeight p.2 ^ 2)

/-- The coordinate `z₁` of a point of the thickened disc. -/
def circleCoord (p : (ℝ × ℝ) × ℝ) : ℂ :=
  (√(1 - sideCoord p ^ 2 - chordHeight p.2 ^ 2) : ℂ) *
    (-(discCoord (Complex.equivRealProdCLM.symm p.1) *
      (‖discCoord (Complex.equivRealProdCLM.symm p.1)‖ : ℂ)⁻¹) * chordPhase (chordHeight p.2))

/-- The point of the sphere in `ℂ²` at planar coordinates and a height in the thickened disc. -/
def handlebodyVector (p : (ℝ × ℝ) × ℝ) : E4 :=
  !₂[(circleCoord p).re, (circleCoord p).im, sideCoord p, chordHeight p.2]

/-- The coordinates in the thickened disc of a point of the sphere with `|z₂| < 3/5`. -/
def handlebodyInv (q : E4) : (ℝ × ℝ) × ℝ :=
  (Complex.equivRealProdCLM (discCoordInv (-((annulusRadius (-q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹) : ℂ) *
      ((Complex.equivRealProdCLM.symm (q 0, q 1)) *
        (‖Complex.equivRealProdCLM.symm (q 0, q 1)‖ : ℂ)⁻¹) * conj (chordPhase (q 3))))),
    (1 + 5 / 3 * q 3) / 2)

/-- The thickened disc with its right puncture filled in. -/
def filledRegion : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ^ 2 + p.1.2 ^ 2 < 16 ∧ p.1 ≠ (-2, 0) ∧ p.2 ∈ Ioo (0 : ℝ) 1}

lemma isOpen_filledRegion : IsOpen filledRegion :=
  (isOpen_lt (f := fun p : (ℝ × ℝ) × ℝ => p.1.1 ^ 2 + p.1.2 ^ 2) (by fun_prop)
    continuous_const).inter
    ((isOpen_ne.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd))

lemma discRegion_subset_filledRegion : discRegion ⊆ filledRegion := fun _ hp =>
  ⟨(mem_twicePuncturedDisc.1 hp.1).1, (mem_twicePuncturedDisc.1 hp.1).2.2, hp.2⟩

lemma discToSpace_mem_filledRegion (x : twicePuncturedDisc × openUnitInterval) :
    discToSpace x ∈ filledRegion :=
  discRegion_subset_filledRegion (discToSpace_mem x)

section Forward

variable {p : (ℝ × ℝ) × ℝ}

lemma norm_planar_lt (hp : p ∈ filledRegion) : ‖Complex.equivRealProdCLM.symm p.1‖ < 4 := by
  have h := hp.1
  refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith

lemma discCoord_ne_zero (hp : p ∈ filledRegion) :
    discCoord (Complex.equivRealProdCLM.symm p.1) ≠ 0 := fun e => by
  have h := (discCoord_eq_zero_iff (norm_planar_lt hp)).1 e
  refine hp.2.1 ?_
  have h' := congrArg Complex.equivRealProdCLM h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h'
  rw [h']
  simp

lemma sideCoord_sq_lt (hp : p ∈ filledRegion) :
    sideCoord p ^ 2 + chordHeight p.2 ^ 2 < 9 / 25 := by
  have h1 := chordHeight_sq_lt hp.2.2
  have h2 := annulusHeight_sq_lt_one (norm_pos_iff.2 (discCoord_ne_zero hp))
    (norm_discCoord_lt_one (norm_planar_lt hp))
  rw [sideCoord, mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [mul_lt_mul_of_pos_right h2 (sub_pos.2 h1)]

lemma norm_circleCoord (hp : p ∈ filledRegion) :
    ‖circleCoord p‖ = √(1 - sideCoord p ^ 2 - chordHeight p.2 ^ 2) := by
  rw [circleCoord, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _), norm_mul,
    norm_neg, norm_mul, norm_inv, Complex.norm_real, norm_norm, norm_chordPhase,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (discCoord_ne_zero hp)), mul_one, mul_one]

lemma handlebodyVector_sq (hp : p ∈ filledRegion) :
    handlebodyVector p 0 ^ 2 + handlebodyVector p 1 ^ 2 + handlebodyVector p 2 ^ 2 +
      handlebodyVector p 3 ^ 2 = 1 := by
  have h := sideCoord_sq_lt hp
  have hn := congrArg (· ^ 2) (norm_circleCoord hp)
  simp only [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (show (0 : ℝ) ≤
    1 - sideCoord p ^ 2 - chordHeight p.2 ^ 2 by linarith)] at hn
  simp only [handlebodyVector, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination hn

lemma handlebodyVector_three_ne_one (hp : p ∈ filledRegion) : handlebodyVector p 3 ≠ 1 :=
    fun e => by
  have h := chordHeight_sq_lt hp.2.2
  rw [show handlebodyVector p 3 = chordHeight p.2 from rfl] at e
  rw [e] at h
  norm_num at h

theorem handlebodyInv_handlebodyVector (hp : p ∈ filledRegion) :
    handlebodyInv (handlebodyVector p) = p := by
  set z := Complex.equivRealProdCLM.symm p.1
  have hv := discCoord_ne_zero hp
  have hv1 := norm_discCoord_lt_one (norm_planar_lt hp)
  have hs : √(9 / 25 - chordHeight p.2 ^ 2) ≠ 0 :=
    (sqrt_pos.2 (by linarith [chordHeight_sq_lt hp.2.2])).ne'
  have hr : √(1 - sideCoord p ^ 2 - chordHeight p.2 ^ 2) ≠ 0 :=
    (sqrt_pos.2 (by linarith [sideCoord_sq_lt hp])).ne'
  have hz1 : Complex.equivRealProdCLM.symm (handlebodyVector p 0, handlebodyVector p 1) =
      circleCoord p := by
    apply Complex.ext <;> simp [handlebodyVector]
  have hy : -sideCoord p * (√(9 / 25 - chordHeight p.2 ^ 2))⁻¹ = annulusHeight ‖discCoord z‖ := by
    simp only [sideCoord, neg_mul, neg_neg]
    rw [mul_inv_cancel_right₀ hs]
  refine Prod.ext ?_ ?_
  · show Complex.equivRealProdCLM _ = p.1
    rw [show handlebodyVector p 2 = sideCoord p from rfl,
      show handlebodyVector p 3 = chordHeight p.2 from rfl, hz1, norm_circleCoord hp, hy,
      annulusRadius_annulusHeight hv1]
    apply Complex.equivRealProdCLM.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    conv_rhs => rw [← discCoordInv_discCoord (norm_planar_lt hp)]
    congr 1
    have hn : (‖discCoord (Complex.equivRealProdCLM.symm p.1)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 hv
    have hr' : (√(1 - sideCoord p ^ 2 - chordHeight p.2 ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hr
    rw [circleCoord]
    field_simp
    linear_combination chordPhase_mul_conj (chordHeight p.2)
  · show (1 + 5 / 3 * chordHeight p.2) / 2 = p.2
    rw [chordHeight]; ring

end Forward

section Backward

variable {q : E4}

lemma norm_planar_eq (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1) :
    ‖Complex.equivRealProdCLM.symm (q 0, q 1)‖ = √(1 - q 2 ^ 2 - q 3 ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp
  linarith

lemma side_sq_lt_one (h : q 2 ^ 2 + q 3 ^ 2 < 9 / 25) :
    (-q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹) ^ 2 < 1 := by
  have h3 : 0 < 9 / 25 - q 3 ^ 2 := by nlinarith [sq_nonneg (q 2)]
  rw [mul_pow, inv_pow, Real.sq_sqrt h3.le, ← div_eq_mul_inv, div_lt_one h3]
  linarith

lemma planar_ne_zero (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1)
    (hq : q 2 ^ 2 + q 3 ^ 2 < 9 / 25) : Complex.equivRealProdCLM.symm (q 0, q 1) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_planar_eq h]
  exact (sqrt_pos.2 (by linarith)).ne'

/-- The coordinates in the disc before the map back to the disc of radius four. -/
lemma norm_unitCoord (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1)
    (hq : q 2 ^ 2 + q 3 ^ 2 < 9 / 25) :
    ‖-((annulusRadius (-q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹) : ℂ) *
      ((Complex.equivRealProdCLM.symm (q 0, q 1)) *
        (‖Complex.equivRealProdCLM.symm (q 0, q 1)‖ : ℂ)⁻¹) * conj (chordPhase (q 3)))‖ =
      annulusRadius (-q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹) := by
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_conj, norm_chordPhase, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, norm_norm,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (planar_ne_zero h hq)),
    Real.norm_of_nonneg (annulusRadius_mem (side_sq_lt_one hq)).1.le, mul_one, mul_one]

/-- A point of the solid torus off the chord has coordinates in the thickened disc. -/
theorem handlebodyInv_mem (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1)
    (hq : q 2 ^ 2 + q 3 ^ 2 < 9 / 25)
    (hne : q ≠ !₂[-√(1 - q 3 ^ 2) * cos (2 * π * chordShift (q 3)),
      -√(1 - q 3 ^ 2) * sin (2 * π * chordShift (q 3)), 0, q 3]) :
    handlebodyInv q ∈ discRegion := by
  set y := -q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹ with hy
  set z₁ := Complex.equivRealProdCLM.symm (q 0, q 1) with hz₁
  set v := -((annulusRadius y : ℂ) * (z₁ * (‖z₁‖ : ℂ)⁻¹) * conj (chordPhase (q 3)))
  have hv : ‖v‖ = annulusRadius y := norm_unitCoord h hq
  have hρ := annulusRadius_mem (side_sq_lt_one hq)
  have hs : q 3 ^ 2 < 9 / 25 := by nlinarith [sq_nonneg (q 2)]
  have hv1 : ‖v‖ < 1 := hv ▸ hρ.2
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, fun e => hne ?_, fun e => ?_⟩, ?_, ?_⟩
  · have h4 := pow_lt_pow_left₀ (norm_discCoordInv_lt hv1) (norm_nonneg _) two_ne_zero
    rw [Complex.sq_norm, Complex.normSq_apply] at h4
    show (discCoordInv v).re ^ 2 + (discCoordInv v).im ^ 2 < 16
    linarith
  · have e' : discCoordInv v = 2 := by
      apply Complex.equivRealProdCLM.injective
      exact e.trans (by simp)
    have hv2 : v = 4 / 5 := by
      rw [← discCoord_discCoordInv hv1, e', discCoord]; norm_num
    have hρ' : annulusRadius y = 4 / 5 := by rw [← hv, hv2]; norm_num
    have hy0 : y = 0 := by
      have := annulusHeight_annulusRadius (y := y)
        (abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 (side_sq_lt_one hq))).1
      rw [← this, hρ', annulusHeight]; norm_num
    have hq2 : q 2 = 0 := by
      rcases mul_eq_zero.1 (hy ▸ hy0 : -q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹ = 0) with a | a
      · exact neg_eq_zero.1 a
      · exact absurd (inv_eq_zero.1 a) (sqrt_pos.2 (by linarith)).ne'
    have hn : ‖z₁‖ = √(1 - q 3 ^ 2) := by rw [hz₁, norm_planar_eq h, hq2]; norm_num
    have hn0 : (‖z₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (planar_ne_zero h hq)
    have e1 : z₁ = -(‖z₁‖ : ℂ) * chordPhase (q 3) := by
      simp only [v, hρ'] at hv2
      have h5 : z₁ * (‖z₁‖ : ℂ)⁻¹ * conj (chordPhase (q 3)) = -1 := by
        push_cast at hv2
        linear_combination (-5 / 4 : ℂ) * hv2
      calc z₁ = z₁ * (‖z₁‖ : ℂ)⁻¹ * conj (chordPhase (q 3)) *
          ((‖z₁‖ : ℂ) * chordPhase (q 3)) := by
            field_simp
            linear_combination (-z₁) * chordPhase_mul_conj (q 3)
        _ = _ := by rw [h5]; ring
    rw [hn] at e1
    have c0 := congrArg Complex.re e1
    have c1 := congrArg Complex.im e1
    simp [chordPhase, Complex.exp_re, Complex.exp_im, hz₁] at c0 c1
    ext i
    fin_cases i <;> simp [c0, c1, hq2]
  · have e' : discCoordInv v = -2 := by
      apply Complex.equivRealProdCLM.injective
      exact e.trans (by simp)
    have hv0 : v = 0 := by rw [← discCoord_discCoordInv hv1, e', discCoord]; norm_num
    exact hρ.1.ne' (hv ▸ (norm_eq_zero.2 hv0))
  · show 0 < (1 + 5 / 3 * q 3) / 2
    nlinarith [sq_nonneg (q 3 - 3 / 5)]
  · show (1 + 5 / 3 * q 3) / 2 < 1
    nlinarith [sq_nonneg (q 3 + 3 / 5)]

theorem handlebodyVector_handlebodyInv (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1)
    (hq : q 2 ^ 2 + q 3 ^ 2 < 9 / 25) : handlebodyVector (handlebodyInv q) = q := by
  set y := -q 2 * (√(9 / 25 - q 3 ^ 2))⁻¹ with hy
  set z₁ := Complex.equivRealProdCLM.symm (q 0, q 1) with hz₁
  set v := -((annulusRadius y : ℂ) * (z₁ * (‖z₁‖ : ℂ)⁻¹) * conj (chordPhase (q 3))) with hvdef
  have hv : ‖v‖ = annulusRadius y := norm_unitCoord h hq
  have hρ := annulusRadius_mem (side_sq_lt_one hq)
  have hs : q 3 ^ 2 < 9 / 25 := by nlinarith [sq_nonneg (q 2)]
  have hs' : √(9 / 25 - q 3 ^ 2) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have hd : discCoord (Complex.equivRealProdCLM.symm (handlebodyInv q).1) = v := by
    show discCoord (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (discCoordInv v))) = v
    rw [ContinuousLinearEquiv.symm_apply_apply, discCoord_discCoordInv (hv ▸ hρ.2)]
  have hh : chordHeight (handlebodyInv q).2 = q 3 := by
    show chordHeight ((1 + 5 / 3 * q 3) / 2) = _
    rw [chordHeight]; ring
  have ha : sideCoord (handlebodyInv q) = q 2 := by
    rw [sideCoord, hd, hh, hv, annulusHeight_annulusRadius
      (abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 (side_sq_lt_one hq))).1, hy]
    simp only [neg_mul, neg_neg]
    rw [inv_mul_cancel_right₀ hs']
  have hρ' : (annulusRadius y : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hn0 : (‖z₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (planar_ne_zero h hq)
  have hc : circleCoord (handlebodyInv q) = z₁ := by
    rw [circleCoord, hd, hh, ha, hv, ← norm_planar_eq h, ← hz₁, hvdef]
    field_simp
    linear_combination z₁ * chordPhase_mul_conj (q 3)
  ext i
  fin_cases i <;> simp [handlebodyVector, hc, ha, hh, hz₁]

end Backward

/-- The chord: the point of the model knot in the solid torus at the height `s`. -/
def chordVector (s : ℝ) : E4 :=
  !₂[-√(1 - s ^ 2) * cos (2 * π * chordShift s), -√(1 - s ^ 2) * sin (2 * π * chordShift s), 0, s]

lemma lt_knotRadius_of_mem {θ : ℝ} (h : θ ∈ Icc (22 / 100 : ℝ) (78 / 100)) :
    3 / 5 < knotRadius θ := by
  have key : ∀ x ∈ Icc (22 / 100 : ℝ) (1 / 2), 3 / 5 < knotRadius x := fun x hx => by
    have hm : sin (π * (22 / 100)) ≤ sin (π * x) :=
      sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hx.2])
        (mul_le_mul_of_nonneg_left hx.1 pi_pos.le)
    have h1 := pi_gt_d6
    have h2 := pi_lt_d6
    have hb := (abs_le.1 (sin_bound (x := π * (22 / 100))
      (by rw [abs_of_pos (by positivity)]; linarith))).1
    rw [abs_of_pos (by positivity : (0 : ℝ) < π * (22 / 100))] at hb
    have h6 : (π * (22 / 100)) ^ 3 ≤ (692 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h7 : (π * (22 / 100)) ^ 4 ≤ (692 / 1000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 4
    have h8 : (π * (22 / 100)) ^ 5 ≤ (692 / 1000 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    rw [knotRadius]
    nlinarith
  rcases le_or_gt θ (1 / 2) with a | a
  · exact key θ ⟨h.1, a⟩
  · have e : knotRadius (1 - θ) = knotRadius θ := by
      rw [knotRadius, knotRadius, mul_sub, mul_one, sin_pi_sub]
    exact e ▸ key (1 - θ) ⟨by linarith [h.2], by linarith⟩

lemma modelVector_of_le {n : ℤ} {θ : ℝ} (h : θ ∈ Icc (0 : ℝ) (22 / 100)) :
    modelVector n θ = chordVector (knotRadius θ) := by
  have e1 : longAngle n θ = 1 / 2 + chordShift (knotRadius θ) := by
    simp only [longAngle, capShare]
    rw [step_of_le (by norm_num) (by linarith [h.2]), step_of_le (by norm_num) (by linarith [h.2]),
      step_of_le (by norm_num) (by linarith [h.2])]
    ring
  have e2 : shortAngle θ = 1 / 4 := by
    simp only [shortAngle, capShare]
    rw [step_of_le (by norm_num) (by linarith [h.2]), step_of_le (by norm_num) (by linarith [h.2]),
      step_of_le (by norm_num) (by linarith [h.2])]
    ring
  simp only [modelVector, torusVector, chordVector, e1, e2,
    show 2 * π * (1 / 2 + chordShift (knotRadius θ)) =
      2 * π * chordShift (knotRadius θ) + π by ring,
    show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, cos_add_pi, sin_add_pi, cos_pi_div_two,
    sin_pi_div_two, mul_neg, neg_mul, mul_zero, mul_one]

lemma modelVector_of_ge {n : ℤ} {θ : ℝ} (h : θ ∈ Icc (78 / 100 : ℝ) 1) :
    modelVector n θ = chordVector (-knotRadius θ) := by
  have e1 : 2 * π * longAngle n θ =
      2 * π * chordShift (-knotRadius θ) + π + (1 + n : ℤ) * (2 * π) := by
    simp only [longAngle, capShare, chordShift_neg]
    rw [step_of_ge (by norm_num) (by linarith [h.1]), step_of_ge (by norm_num) (by linarith [h.1]),
      step_of_ge (by norm_num) (by linarith [h.1])]
    push_cast; ring
  have e2 : 2 * π * shortAngle θ = π / 2 + π + (2 : ℤ) * (2 * π) := by
    simp only [shortAngle, capShare]
    rw [step_of_ge (by norm_num) (by linarith [h.1]), step_of_ge (by norm_num) (by linarith [h.1]),
      step_of_ge (by norm_num) (by linarith [h.1])]
    push_cast; ring
  simp only [modelVector, torusVector, chordVector, e1, e2, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi, cos_add_pi, sin_add_pi, cos_pi_div_two, sin_pi_div_two, mul_neg,
    neg_mul, mul_zero, mul_one, neg_zero, neg_sq]

/-- In the solid torus `|z₂| < 3/5` the model knot is the chord. -/
theorem mem_sphereImage_modelKnot_iff {n : ℤ} {q : SphereThree}
    (hq : q.1 2 ^ 2 + q.1 3 ^ 2 < 9 / 25) :
    q ∈ (modelKnot n).1.sphereImage ↔ q.1 = chordVector (q.1 3) := by
  rw [sphereImage_modelKnot]
  constructor
  · rintro ⟨t, rfl⟩
    set θ := Int.fract t
    have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hr : knotRadius θ ^ 2 < 9 / 25 := by
      have e : modelVector n θ 2 ^ 2 + modelVector n θ 3 ^ 2 = knotRadius θ ^ 2 := by
        simp only [modelVector, torusVector, PiLp.toLp_apply, Matrix.cons_val]
        linear_combination knotRadius θ ^ 2 * cos_sq_add_sin_sq (2 * π * shortAngle θ)
      exact e ▸ hq
    show modelVector n θ = chordVector (modelVector n θ 3)
    rcases le_or_gt θ (22 / 100) with a | a
    · rw [modelVector_of_le ⟨hθ.1, a⟩]; rfl
    rcases le_or_gt (78 / 100) θ with b | b
    · rw [modelVector_of_ge ⟨b, hθ.2⟩]; rfl
    · nlinarith [lt_knotRadius_of_mem ⟨a.le, b.le⟩]
  · intro e
    set s := q.1 3
    have hs : |s| < 3 / 5 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (q.1 2)]) (by norm_num)
    set x := arcsin (|s| / (19 / 20)) / π with hx
    have hmem : |s| / (19 / 20) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_nonneg (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 19 / 20)],
        by rw [div_le_one (by norm_num)]; linarith⟩
    have hx0 : 0 ≤ x := div_nonneg (arcsin_nonneg.2 (by positivity)) pi_pos.le
    have hR : knotRadius x = |s| := by
      rw [knotRadius, hx, mul_div_cancel₀ _ pi_ne_zero, sin_arcsin hmem.1 hmem.2]
      ring
    have hxs : x < 22 / 100 := by
      by_contra hne
      have hle : x ≤ 1 / 2 := by
        rw [hx, div_le_iff₀ pi_pos]; linarith [arcsin_le_pi_div_two (|s| / (19 / 20))]
      linarith [lt_knotRadius_of_mem ⟨not_lt.1 hne, by linarith⟩]
    rcases le_or_gt 0 s with a | a
    · refine ⟨x, Subtype.ext ?_⟩
      show modelVector n (Int.fract x) = _
      rw [Int.fract_eq_self.2 ⟨hx0, by linarith⟩, modelVector_of_le ⟨hx0, hxs.le⟩, hR,
        abs_of_nonneg a, ← e]
    · have hpos : 0 < x := by
        rw [hx]
        exact div_pos (arcsin_pos.2 (div_pos (abs_pos.2 a.ne) (by norm_num))) pi_pos
      refine ⟨1 - x, Subtype.ext ?_⟩
      show modelVector n (Int.fract (1 - x)) = _
      rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
        modelVector_of_ge ⟨by linarith, by linarith⟩, knotRadius, mul_sub, mul_one, sin_pi_sub,
        ← knotRadius, hR, abs_of_neg a, neg_neg, ← e]

lemma fst_eq_of_handlebodyVector_eq {p : (ℝ × ℝ) × ℝ} (hp : p ∈ filledRegion) {s : ℝ}
    (e : handlebodyVector p = chordVector s) : p.1 = (2, 0) := by
  have hs : s = chordHeight p.2 := (congrArg (fun v : E4 => v 3) e).symm
  have h := handlebodyInv_handlebodyVector hp
  rw [e] at h
  rw [← h]
  have hq : s ^ 2 < 1 := by rw [hs]; linarith [chordHeight_sq_lt hp.2.2]
  have hn : (√(1 - s ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (by linarith)).ne'
  have hz : Complex.equivRealProdCLM.symm (chordVector s 0, chordVector s 1) =
      -(√(1 - s ^ 2) : ℂ) * chordPhase s := by
    apply Complex.ext <;>
      simp [chordVector, chordPhase, Complex.exp_re, Complex.exp_im]
  have hnorm : ‖-(√(1 - s ^ 2) : ℂ) * chordPhase s‖ = √(1 - s ^ 2) := by
    rw [norm_mul, norm_neg, Complex.norm_real, norm_chordPhase, mul_one,
      Real.norm_of_nonneg (sqrt_nonneg _)]
  show Complex.equivRealProdCLM _ = _
  rw [show chordVector s 2 = 0 from rfl, show chordVector s 3 = s from rfl, hz, hnorm, neg_zero,
    zero_mul]
  have e1 : -(((annulusRadius 0 : ℝ) : ℂ) * (-(√(1 - s ^ 2) : ℂ) * chordPhase s *
      (√(1 - s ^ 2) : ℂ)⁻¹) * conj (chordPhase s)) = 4 / 5 := by
    rw [annulusRadius]
    push_cast
    field_simp
    linear_combination (5 : ℂ) * chordPhase_mul_conj s
  rw [e1, discCoordInv]
  norm_num

/-- The point of space at planar coordinates and a height in the thickened disc. -/
def handlebodyMap (p : (ℝ × ℝ) × ℝ) : E := stereographicExtension (handlebodyVector p)

lemma coe_toSphereThree_handlebodyMap {p : (ℝ × ℝ) × ℝ} (hp : p ∈ filledRegion) :
    (toSphereThree (handlebodyMap p)).1 = handlebodyVector p :=
  congrArg Subtype.val (toSphereThree_ofSphereThree
    (q := SphereThree.mk' _ (handlebodyVector_sq hp)) fun h =>
      handlebodyVector_three_ne_one hp ((SphereThree.eq_northPole_iff _).1 h))

lemma handlebodyMap_notMem {n : ℤ} {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) :
    toSphereThree (handlebodyMap p) ∉ (modelKnot n).1.sphereImage := by
  have hf := discRegion_subset_filledRegion hp
  have e := coe_toSphereThree_handlebodyMap hf
  rw [mem_sphereImage_modelKnot_iff (by rw [e]; exact sideCoord_sq_lt hf), e]
  exact fun h => (mem_twicePuncturedDisc.1 hp.1).2.1 (fst_eq_of_handlebodyVector_eq hf h)

/-- The embedding of the thickened twice-punctured disc in the complement of the model knot as
the solid torus `|z₂| < 3/5` less the chord. -/
def handlebodyEmbedding (n : ℤ) (x : twicePuncturedDisc × openUnitInterval) :
    (modelKnot n).sphereComplement :=
  ⟨toSphereThree (handlebodyMap (discToSpace x)), handlebodyMap_notMem (discToSpace_mem x)⟩

lemma coe_handlebodyEmbedding (n : ℤ) (x : twicePuncturedDisc × openUnitInterval) :
    (handlebodyEmbedding n x).1.1 = handlebodyVector (discToSpace x) :=
  coe_toSphereThree_handlebodyMap (discToSpace_mem_filledRegion x)

theorem injective_handlebodyEmbedding (n : ℤ) : Injective (handlebodyEmbedding n) := fun x y h => by
  have e := congrArg (fun p : (modelKnot n).sphereComplement => handlebodyInv p.1.1) h
  simp only [coe_handlebodyEmbedding,
    handlebodyInv_handlebodyVector (discToSpace_mem_filledRegion _)] at e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

/-- The range is the part of the complement with `|z₂| < 3/5`. -/
theorem range_handlebodyEmbedding (n : ℤ) :
    range (handlebodyEmbedding n) =
      {p : (modelKnot n).sphereComplement | p.1.1 2 ^ 2 + p.1.1 3 ^ 2 < 9 / 25} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    show (handlebodyEmbedding n x).1.1 2 ^ 2 + (handlebodyEmbedding n x).1.1 3 ^ 2 < _
    rw [coe_handlebodyEmbedding]
    exact sideCoord_sq_lt (discToSpace_mem_filledRegion x)
  · intro hp
    have hS := SphereThree.sq_sum_eq_one p.1
    have hmem := handlebodyInv_mem hS hp fun e => p.2 ((mem_sphereImage_modelKnot_iff hp).2 e)
    refine ⟨spaceToDisc (handlebodyInv p.1.1), Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_handlebodyEmbedding, discToSpace_spaceToDisc hmem,
      handlebodyVector_handlebodyInv hS hp]

/-- The coordinates in the thickened disc of the point at the angles `u`, `w` on the torus of
radius `r`. -/
lemma handlebodyInv_torusVector {u w r : ℝ} (hr : r ^ 2 < 1) :
    handlebodyInv (torusVector u w r) = (Complex.equivRealProdCLM (discCoordInv
      (-((annulusRadius (-(r * cos (2 * π * w)) * (√(9 / 25 - (r * sin (2 * π * w)) ^ 2))⁻¹) : ℂ) *
        Complex.exp ((2 * π * (u - chordShift (r * sin (2 * π * w))) : ℝ) * Complex.I)))),
      (1 + 5 / 3 * (r * sin (2 * π * w))) / 2) := by
  have hρ : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by linarith)
  have hz : Complex.equivRealProdCLM.symm (torusVector u w r 0, torusVector u w r 1) =
      (√(1 - r ^ 2) : ℂ) * Complex.exp ((2 * π * u : ℝ) * Complex.I) := by
    apply Complex.ext <;> simp [torusVector, Complex.exp_re, Complex.exp_im]
  have hconj : conj (chordPhase (r * sin (2 * π * w))) =
      Complex.exp ((-(2 * π * chordShift (r * sin (2 * π * w))) : ℝ) * Complex.I) := by
    rw [chordPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hne : (√(1 - r ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  simp only [handlebodyInv, show torusVector u w r 2 = r * cos (2 * π * w) from rfl,
    show torusVector u w r 3 = r * sin (2 * π * w) from rfl, hz, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I, mul_one, hconj]
  rw [mul_comm (√(1 - r ^ 2) : ℂ), mul_inv_cancel_right₀ hne, mul_assoc, ← Complex.exp_add,
    ← add_mul, ← Complex.ofReal_add]
  ring_nf

section Smooth

variable {p : (ℝ × ℝ) × ℝ}

lemma contDiffAt_handlebodyVector (hp : p ∈ filledRegion) : ContDiffAt ℝ ∞ handlebodyVector p := by
  have hz : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => Complex.equivRealProdCLM.symm y.1) p :=
    (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).contDiffAt
  have hv : ContDiffAt ℝ ∞
      (fun y : (ℝ × ℝ) × ℝ => discCoord (Complex.equivRealProdCLM.symm y.1)) p := by
    simp only [discCoord, div_eq_mul_inv]
    exact ((contDiffAt_const.mul hz).add contDiffAt_const).mul
      ((hz.add contDiffAt_const).inv (add_eight_ne_zero (norm_planar_lt hp)))
  have hn := hv.norm ℝ (discCoord_ne_zero hp)
  have hs : ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ℝ => chordHeight y.2) p :=
    (contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub contDiff_const)).contDiffAt
  have ha : ContDiffAt ℝ ∞ sideCoord p := by
    refine ContDiffAt.mul (ContDiffAt.neg ?_) ((contDiffAt_const.sub (hs.pow 2)).sqrt
      (sub_pos.2 (chordHeight_sq_lt hp.2.2)).ne')
    simp only [annulusHeight, div_eq_mul_inv]
    exact ((contDiffAt_const.mul hn).sub contDiffAt_const).mul
      ((contDiffAt_const.sub (contDiffAt_const.mul hn)).inv
        (by linarith [norm_discCoord_lt_one (norm_planar_lt hp)]))
  have hw : ContDiffAt ℝ ∞ circleCoord p := by
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp p (((contDiffAt_const.sub (ha.pow 2)).sub
      (hs.pow 2)).sqrt ?_)).mul (((hv.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hn).inv
        ?_)).neg).mul (contDiff_chordPhase.contDiffAt.comp p hs))
    · exact (sub_pos.2 (by linarith [sideCoord_sq_lt hp] :
        chordHeight p.2 ^ 2 < 1 - sideCoord p ^ 2)).ne'
    · exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (discCoord_ne_zero hp))
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp p hw
  · exact Complex.imCLM.contDiff.contDiffAt.comp p hw
  · exact ha
  · exact hs

lemma contDiffAt_handlebodyInv {q : E4} (h : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1)
    (hq : q 2 ^ 2 + q 3 ^ 2 < 9 / 25) : ContDiffAt ℝ ∞ handlebodyInv q := by
  have hc : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun y : E4 => y i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt
  have hz : ContDiffAt ℝ ∞ (fun y : E4 => Complex.equivRealProdCLM.symm (y 0, y 1)) q :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp q ((hc 0).prodMk (hc 1))
  have hs : 0 < 9 / 25 - q 3 ^ 2 := by nlinarith [sq_nonneg (q 2)]
  have hy : ContDiffAt ℝ ∞ (fun y : E4 => -y 2 * (√(9 / 25 - y 3 ^ 2))⁻¹) q :=
    (hc 2).neg.mul (((contDiffAt_const.sub ((hc 3).pow 2)).sqrt hs.ne').inv (sqrt_pos.2 hs).ne')
  have hρ : ContDiffAt ℝ ∞ (fun y : E4 => annulusRadius (-y 2 * (√(9 / 25 - y 3 ^ 2))⁻¹)) q := by
    simp only [annulusRadius, div_eq_mul_inv]
    refine (contDiffAt_const.mul (contDiffAt_const.add hy)).mul
      ((contDiffAt_const.add (contDiffAt_const.mul hy)).inv ?_)
    have := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (side_sq_lt_one hq))).1
    linarith
  have hv := (((Complex.ofRealCLM.contDiff.contDiffAt.comp q hρ).mul (hz.mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q (hz.norm ℝ (planar_ne_zero h hq))).inv
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (planar_ne_zero h hq)))))).mul
    (Complex.conjCLE.contDiff.contDiffAt.comp q
      (contDiff_chordPhase.contDiffAt.comp q (hc 3)))).neg
  refine (Complex.equivRealProdCLM.contDiff.contDiffAt.comp q ?_).prodMk
    ((contDiffAt_const.add (contDiffAt_const.mul (hc 3))).div_const _)
  simp only [discCoordInv, div_eq_mul_inv]
  refine ((contDiffAt_const.mul hv).sub contDiffAt_const).mul
    ((contDiffAt_const.sub hv).inv (two_sub_ne_zero ?_))
  exact (norm_unitCoord h hq).trans_lt (annulusRadius_mem (side_sq_lt_one hq)).2

lemma contDiffAt_handlebodyMap (hp : p ∈ filledRegion) : ContDiffAt ℝ ∞ handlebodyMap p :=
  (contDiffAt_stereographicExtension (handlebodyVector_three_ne_one hp)).comp p
    (contDiffAt_handlebodyVector hp)

lemma injective_fderiv_handlebodyMap (hp : p ∈ filledRegion) :
    Injective (fderiv ℝ handlebodyMap p) := by
  have hG : ContDiffAt ℝ ∞ (fun w : E => handlebodyInv (toSphereThree w).1) (handlebodyMap p) :=
    ContDiffAt.comp (g := handlebodyInv) (f := fun w : E => (toSphereThree w).1) (handlebodyMap p)
      (by
        rw [coe_toSphereThree_handlebodyMap hp]
        exact contDiffAt_handlebodyInv (handlebodyVector_sq hp) (sideCoord_sq_lt hp))
      contDiff_coe_toSphereThree.contDiffAt
  have he : (fun w : E => handlebodyInv (toSphereThree w).1) ∘ handlebodyMap =ᶠ[𝓝 p] id :=
    Filter.eventuallyEq_of_mem (isOpen_filledRegion.mem_nhds hp) fun y hy => by
      simp only [comp_apply, coe_toSphereThree_handlebodyMap hy,
        handlebodyInv_handlebodyVector hy, id_eq]
  have hcomp := fderiv_comp p (hG.differentiableAt (by simp))
    ((contDiffAt_handlebodyMap hp).differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_id] at hcomp
  intro a b e
  have := congrArg (fderiv ℝ (fun w : E => handlebodyInv (toSphereThree w).1) (handlebodyMap p)) e
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at this

end Smooth

theorem contMDiff_handlebodyEmbedding (n : ℤ) :
    ContMDiff discModel (𝓡 3) ∞ (handlebodyEmbedding n) := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
    ((contMDiff_toSphereThree _).comp x
      ((contDiffAt_handlebodyMap (discToSpace_mem_filledRegion x)).contMDiffAt.comp x
        (contMDiff_discToSpace x)))

lemma hasDerivAt_fderiv_line {f : (ℝ × ℝ) × ℝ → E} {x v : (ℝ × ℝ) × ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    HasDerivAt (fun τ : ℝ => f (x + τ • v) i) (fderiv ℝ f x v i) 0 := by
  have hline : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))

/-- The coordinates over the middle of the disc. -/
def middleCoord : (ℝ × ℝ) × ℝ := ((0, 0), 1 / 2)

lemma middleCoord_mem : middleCoord ∈ discRegion :=
  ⟨mem_twicePuncturedDisc.2 ⟨by norm_num [middleCoord], by norm_num [middleCoord],
    by norm_num [middleCoord]⟩, by norm_num [middleCoord], by norm_num [middleCoord]⟩

lemma preservesOrientation_fderiv_middle :
    PreservesOrientation (fderiv ℝ handlebodyMap middleCoord).toLinearMap spaceOrientation
      (euclideanOrientation 3) := by
  have hd := (contDiffAt_handlebodyMap
    (discRegion_subset_filledRegion middleCoord_mem)).differentiableAt (by simp)
  have hphase : chordPhase 0 = 1 := by simp [chordPhase, chordShift_of_abs_le]
  have hsqrt : √((9 : ℝ) / 25) = 3 / 5 := by
    rw [show (9 : ℝ) / 25 = (3 / 5) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    -- along the first axis of the disc
  have hx : ∀ᶠ τ in 𝓝 (0 : ℝ), handlebodyMap (middleCoord + τ • ((1, 0), 0)) =
      !₂[-√(1 - (-annulusHeight ((2 * τ + 4) / (τ + 8)) * (3 / 5)) ^ 2), 0,
        -annulusHeight ((2 * τ + 4) / (τ + 8)) * (3 / 5)] := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
    rw [mem_Ioi] at hτ
    have hz : Complex.equivRealProdCLM.symm (middleCoord + τ • (((1 : ℝ), (0 : ℝ)), (0 : ℝ))).1 =
        (τ : ℂ) := by apply Complex.ext <;> simp [middleCoord]
    have hpos : 0 < (2 * τ + 4) / (τ + 8) := div_pos (by linarith) (by linarith)
    have hvτ : discCoord (τ : ℂ) = (((2 * τ + 4) / (τ + 8) : ℝ) : ℂ) := by
      rw [discCoord]; push_cast; ring
    have h0 : chordHeight (middleCoord + τ • (((1 : ℝ), (0 : ℝ)), (0 : ℝ))).2 = 0 := by
      simp [middleCoord, chordHeight]
    have hne : (((2 * τ + 4) / (τ + 8) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    simp only [handlebodyMap, handlebodyVector, stereographicExtension, circleCoord, sideCoord,
      h0, hz, hvτ, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_inv_cancel₀ hne, hphase,
      sub_zero, hsqrt, zero_pow two_ne_zero, PiLp.toLp_apply, Matrix.cons_val]
    ext i
    fin_cases i <;> simp
  -- along the second axis of the disc
  have hy : ∀ᶠ τ in 𝓝 (0 : ℝ), handlebodyMap (middleCoord + τ • ((0, 1), 0)) =
      !₂[-(√(1 - (-annulusHeight √((16 + 4 * τ ^ 2) / (64 + τ ^ 2)) * (3 / 5)) ^ 2) *
          ((32 + 2 * τ ^ 2) / (64 + τ ^ 2) * (√((16 + 4 * τ ^ 2) / (64 + τ ^ 2)))⁻¹)),
        -(√(1 - (-annulusHeight √((16 + 4 * τ ^ 2) / (64 + τ ^ 2)) * (3 / 5)) ^ 2) *
          (12 * τ / (64 + τ ^ 2) * (√((16 + 4 * τ ^ 2) / (64 + τ ^ 2)))⁻¹)),
        -annulusHeight √((16 + 4 * τ ^ 2) / (64 + τ ^ 2)) * (3 / 5)] := by
    refine .of_forall fun τ => ?_
    have hz : Complex.equivRealProdCLM.symm (middleCoord + τ • (((0 : ℝ), (1 : ℝ)), (0 : ℝ))).1 =
        (τ : ℂ) * Complex.I := by apply Complex.ext <;> simp [middleCoord]
    have h64 : (64 + τ ^ 2 : ℝ) ≠ 0 := by positivity
    have h8 : (τ : ℂ) * Complex.I + 8 ≠ 0 := fun e => by simpa using congrArg Complex.re e
    have hv : discCoord ((τ : ℂ) * Complex.I) =
        (((32 + 2 * τ ^ 2) / (64 + τ ^ 2) : ℝ) : ℂ) +
          ((12 * τ / (64 + τ ^ 2) : ℝ) : ℂ) * Complex.I := by
      have ha : (32 + 2 * τ ^ 2) / (64 + τ ^ 2) * 8 - 12 * τ / (64 + τ ^ 2) * τ = 4 := by
        field_simp; ring
      have hb : (32 + 2 * τ ^ 2) / (64 + τ ^ 2) * τ + 12 * τ / (64 + τ ^ 2) * 8 = 2 * τ := by
        field_simp; ring
      rw [discCoord, div_eq_iff h8]
      generalize (32 + 2 * τ ^ 2) / (64 + τ ^ 2) = a at ha hb ⊢
      generalize 12 * τ / (64 + τ ^ 2) = b at ha hb ⊢
      apply Complex.ext <;> simp <;> linarith
    have hn : ‖discCoord ((τ : ℂ) * Complex.I)‖ = √((16 + 4 * τ ^ 2) / (64 + τ ^ 2)) := by
      rw [hv, Complex.norm_def, Complex.normSq_add_mul_I]
      congr 1
      field_simp
      ring
    have h0 : chordHeight (middleCoord + τ • (((0 : ℝ), (1 : ℝ)), (0 : ℝ))).2 = 0 := by
      simp [middleCoord, chordHeight]
    simp only [handlebodyMap, handlebodyVector, stereographicExtension, circleCoord, sideCoord,
      h0, hz, hn, hphase, sub_zero, hsqrt, zero_pow two_ne_zero, PiLp.toLp_apply, Matrix.cons_val]
    rw [hv]
    generalize (32 + 2 * τ ^ 2) / (64 + τ ^ 2) = a
    generalize 12 * τ / (64 + τ ^ 2) = b
    ext i
    fin_cases i <;> simp [← Complex.ofReal_inv]
  -- along the height
  have ht : ∀ᶠ τ in 𝓝 (0 : ℝ), handlebodyMap (middleCoord + τ • ((0, 0), 1)) =
      !₂[-√(1 - (3 / 5 * √(9 / 25 - (6 / 5 * τ) ^ 2)) ^ 2 - (6 / 5 * τ) ^ 2) /
          (1 - 6 / 5 * τ), 0,
        3 / 5 * √(9 / 25 - (6 / 5 * τ) ^ 2) / (1 - 6 / 5 * τ)] := by
    filter_upwards [Ioo_mem_nhds (show (-(1 / 12) : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 12 by norm_num)] with τ hτ
    have hz : Complex.equivRealProdCLM.symm (middleCoord + τ • (((0 : ℝ), (0 : ℝ)), (1 : ℝ))).1 =
        (0 : ℂ) := by apply Complex.ext <;> simp [middleCoord]
    have h0 : chordHeight (middleCoord + τ • (((0 : ℝ), (0 : ℝ)), (1 : ℝ))).2 = 6 / 5 * τ := by
      simp [middleCoord, chordHeight]; ring
    have hp : chordPhase (6 / 5 * τ) = 1 := by
      rw [chordPhase, chordShift_of_abs_le (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)]
      simp
    have hv : discCoord 0 = ((1 / 2 : ℝ) : ℂ) := by rw [discCoord]; norm_num
    have hn : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hH : annulusHeight (1 / 2) = -(3 / 5) := by norm_num [annulusHeight]
    simp only [handlebodyMap, handlebodyVector, stereographicExtension, circleCoord, sideCoord,
      h0, hz, hv, hn, hH, hp, PiLp.toLp_apply, Matrix.cons_val]
    ext i
    fin_cases i <;> simp
  have key : ∀ {v : (ℝ × ℝ) × ℝ} {F : ℝ → E},
      (∀ᶠ τ in 𝓝 (0 : ℝ), handlebodyMap (middleCoord + τ • v) = F τ) → ∀ (i : Fin 3) {d : ℝ},
      HasDerivAt (fun τ => F τ i) d 0 → fderiv ℝ handlebodyMap middleCoord v i = d :=
    fun hev i _ hd' => (hasDerivAt_fderiv_line hd i).unique
      (hd'.congr_of_eventuallyEq (hev.mono fun τ hτ => by simp only [hτ]))
  set r := √(1 - ((9 : ℝ) / 25) ^ 2) with hr
  have hq : HasDerivAt (fun τ : ℝ => -annulusHeight ((2 * τ + 4) / (τ + 8)) * (3 / 5))
      (-(18 / 125)) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => (2 * τ + 4) / (τ + 8)) (3 / 16) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2).add_const 4).div
        ((hasDerivAt_id (0 : ℝ)).add_const 8) (by norm_num)).congr_deriv (by norm_num)
    exact (((((h1.const_mul 5).sub_const 4).div ((h1.const_mul 3).const_sub 4)
      (by norm_num)).neg).mul_const _).congr_deriv (by norm_num)
  have a0 : -annulusHeight ((2 * (0 : ℝ) + 4) / (0 + 8)) * (3 / 5) = 9 / 25 := by
    norm_num [annulusHeight]
  have x0 := key hx 0 (d := -(9 / 25) * (18 / 125) / r) (by
    have h := (((hq.pow 2).const_sub 1).sqrt (by rw [Pi.pow_apply, a0]; norm_num)).neg
    simp only [Pi.pow_apply, a0, ← hr] at h
    exact h.congr_deriv (by field_simp; ring))
  have x1 := key hx 1 (d := 0) (hasDerivAt_const _ _)
  have x2 := key hx 2 (d := -(18 / 125)) hq
  have hρ : HasDerivAt (fun τ : ℝ => √((16 + 4 * τ ^ 2) / (64 + τ ^ 2))) 0 0 := by
    have hp2 : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact ((((hp2.const_mul 4).const_add 16).div (hp2.const_add 64) (by norm_num)).sqrt
      (by norm_num)).congr_deriv (by norm_num)
  have ρ0 : √((16 + 4 * (0 : ℝ) ^ 2) / (64 + (0 : ℝ) ^ 2)) = 1 / 2 := by
    rw [show (16 + 4 * (0 : ℝ) ^ 2) / (64 + (0 : ℝ) ^ 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hside : HasDerivAt
      (fun τ : ℝ => -annulusHeight √((16 + 4 * τ ^ 2) / (64 + τ ^ 2)) * (3 / 5)) 0 0 :=
    (((((hρ.const_mul 5).sub_const 4).div ((hρ.const_mul 3).const_sub 4)
      (by rw [ρ0]; norm_num)).neg).mul_const _).congr_deriv (by simp)
  have s0 : -annulusHeight √((16 + 4 * (0 : ℝ) ^ 2) / (64 + (0 : ℝ) ^ 2)) * (3 / 5) =
      9 / 25 := by rw [ρ0]; norm_num [annulusHeight]
  have hroot : HasDerivAt (fun τ : ℝ =>
      √(1 - (-annulusHeight √((16 + 4 * τ ^ 2) / (64 + τ ^ 2)) * (3 / 5)) ^ 2)) 0 0 :=
    (((hside.pow 2).const_sub 1).sqrt (by rw [Pi.pow_apply, s0]; norm_num)).congr_deriv (by simp)
  have hden : HasDerivAt (fun τ : ℝ => (64 + τ ^ 2)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add 64
  have hinv : HasDerivAt (fun τ : ℝ => (√((16 + 4 * τ ^ 2) / (64 + τ ^ 2)))⁻¹) 0 0 :=
    (hρ.inv (by rw [ρ0]; norm_num)).congr_deriv (by simp)
  have y0 := key hy 0 (d := 0) (by
    have h2 : HasDerivAt (fun τ : ℝ => (32 + 2 * τ ^ 2) / (64 + τ ^ 2)) 0 0 := by
      have hp2 : HasDerivAt (fun τ : ℝ => τ ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      exact (((hp2.const_mul 2).const_add 32).div hden (by norm_num)).congr_deriv (by simp)
    exact ((hroot.mul (h2.mul hinv)).neg).congr_deriv (by simp))
  have y1 := key hy 1 (d := -(r * (3 / 8))) (by
    have h2 : HasDerivAt (fun τ : ℝ => 12 * τ / (64 + τ ^ 2)) (3 / 16) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul 12).div hden (by norm_num)).congr_deriv (by norm_num)
    exact ((hroot.mul (h2.mul hinv)).neg).congr_deriv (by
      simp only [Pi.mul_apply, ρ0]
      rw [show -annulusHeight (1 / 2) * (3 / 5) = 9 / 25 by norm_num [annulusHeight], ← hr]
      ring))
  have y2 := key hy 2 (d := 0) hside
  have hw : HasDerivAt (fun τ : ℝ => (6 / 5 * τ) ^ 2) 0 0 := by
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (6 / 5 : ℝ)).pow 2).congr_deriv (by simp)
  have hS : HasDerivAt (fun τ : ℝ => 3 / 5 * √(9 / 25 - (6 / 5 * τ) ^ 2)) 0 0 :=
    (((hw.const_sub _).sqrt (by norm_num)).const_mul _).congr_deriv (by simp)
  have S0 : 3 / 5 * √(9 / 25 - (6 / 5 * (0 : ℝ)) ^ 2) = 9 / 25 := by
    norm_num [hsqrt]
  have hl : HasDerivAt (fun τ : ℝ => 1 - 6 / 5 * τ) (-(6 / 5)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (6 / 5)).const_sub 1
  have t0 := key ht 0 (d := -(6 / 5 * r)) (by
    have hR : HasDerivAt (fun τ : ℝ => √(1 - (3 / 5 * √(9 / 25 - (6 / 5 * τ) ^ 2)) ^ 2 -
        (6 / 5 * τ) ^ 2)) 0 0 := by
      refine ((((hS.pow 2).const_sub 1).sub hw).sqrt ?_).congr_deriv (by simp)
      simp only [Pi.sub_apply, Pi.pow_apply, S0]
      norm_num
    refine (hR.neg.div hl (by norm_num)).congr_deriv ?_
    simp only [Pi.neg_apply, mul_zero, zero_pow two_ne_zero, sub_zero, hsqrt]
    rw [show (3 : ℝ) / 5 * (3 / 5) = 9 / 25 by norm_num, ← hr]
    ring)
  have t1 := key ht 1 (d := 0) (hasDerivAt_const _ _)
  have t2 := key ht 2 (d := 54 / 125) (by
    refine (hS.div hl (by norm_num)).congr_deriv ?_
    simp only [mul_zero, zero_pow two_ne_zero, sub_zero, hsqrt]
    norm_num)
  refine Skein.Torus.preservesOrientation_of_det _ ?_
  simp only [ContinuousLinearMap.coe_coe, x0, x1, x2, y0, y1, y2, t0, t1, t2]
  have hr0 : 0 < r := sqrt_pos.2 (by norm_num)
  rw [Matrix.det_fin_three]
  simp
  field_simp
  rw [hr, Real.sq_sqrt (by norm_num)]
  norm_num

theorem isOrientationPreserving_handlebodyEmbedding (n : ℤ) :
    IsOrientationPreserving (thickeningOrientation Skein.TwicePuncturedDisc.orientation)
      (modelKnot n).complementOrientation (handlebodyEmbedding n) := by
  intro x
  have := Skein.TwicePuncturedDisc.pathConnectedSpace_twicePuncturedDisc
  have : PreconnectedSpace openUnitInterval :=
    Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))
  have hd : ∀ y, MDifferentiableAt discModel spaceModel discToSpace y := fun y =>
    contMDiff_discToSpace.mdifferentiableAt (by simp)
  have hm : ∀ y, DifferentiableAt ℝ handlebodyMap (discToSpace y) := fun y =>
    (contDiffAt_handlebodyMap (discToSpace_mem_filledRegion y)).differentiableAt (by simp)
  have hdiff : ∀ y, differential discModel (𝓡 3) (handlebodyMap ∘ discToSpace) y =
      fderiv ℝ handlebodyMap (discToSpace y) := fun y => by
    rw [differential_comp (hm y).hasFDerivAt.hasMFDerivAt.mdifferentiableAt (hd y),
      differential_discToSpace, ContinuousLinearMap.comp_id]
    exact mfderiv_eq_fderiv
  set y₀ := spaceToDisc middleCoord
  have hy₀ : discToSpace y₀ = middleCoord := discToSpace_spaceToDisc middleCoord_mem
  have h₀ : PreservesOrientationAt (thickeningOrientation Skein.TwicePuncturedDisc.orientation)
      (standardOrientation 3) (handlebodyMap ∘ discToSpace) y₀ := by
    unfold PreservesOrientationAt
    rw [discOrientation_orient, hdiff, hy₀]
    exact preservesOrientation_fderiv_middle
  have hG : PreservesOrientationAt (thickeningOrientation Skein.TwicePuncturedDisc.orientation)
      (standardOrientation 3) (handlebodyMap ∘ discToSpace) x := by
    refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ (fun y _ => ?_)
      (fun y _ => ?_) (mem_univ y₀) h₀ (mem_univ x)
    · exact ((contDiffAt_handlebodyMap (discToSpace_mem_filledRegion y)).of_le
          (by simp)).contMDiffAt.comp y
        (contMDiff_discToSpace.of_le (by simp) y)
    · rw [hdiff]
      exact ⟨injective_fderiv_handlebodyMap (discToSpace_mem_filledRegion y),
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
          (f := (fderiv ℝ handlebodyMap (discToSpace y)).toLinearMap)).1
          (injective_fderiv_handlebodyMap (discToSpace_mem_filledRegion y))⟩
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : (modelKnot n).sphereComplement → SphereThree) (handlebodyEmbedding n x) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp := (preservesOrientationAt_toSphereThree _).comp hG
    (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    ((hm x).hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x (hd x))
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) hcomp hval
    ((contMDiff_handlebodyEmbedding n).mdifferentiableAt (by simp))

end Canon.PretzelTwoThree

end
