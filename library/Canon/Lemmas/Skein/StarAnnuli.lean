/-
Star-shaped annuli of the plane as bands.
-/
import Canon.Lemmas.Skein.PlanarAnnuli
import Canon.Lemmas.Skein.Shadow.Lift
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Star-shaped annuli of the plane

An annulus of the plane that is star-shaped about a point `c` lies between two closed curves
given in polar coordinates about `c` by radius functions `r₁ < r₂` of the angle.  This file
sweeps out such annuli by bands, inside a prescribed star-shaped open region
`a < radius < b`, and joins two families of them by a smooth family of bands that stays in the
region.

The bands are written in polar coordinates, `(s, t) ↦ c + F (s, t) · exp (2πis)`
(`Skein.PlanarAnnuli.polarBand`).  For the star-shaped annuli the radius `F` runs through a
sigmoid, `F = a + (b - a) · σ(ℓ)`, with `ℓ` affine in `t`: so all values of the band, for every
value of the parameters, lie in the open region `a < radius < b`, and no clamping is needed.

## Main definitions and statements

* `Skein.PlanarAnnuli.starAnnulus c r₁ r₂`: the set of points `c + ρ · exp (2πis)` with
  `r₁ s ≤ ρ ≤ r₂ s`; for constant radii it is a round annulus
  (`Skein.PlanarAnnuli.starAnnulus_const`).
* `Skein.PlanarAnnuli.IsStarRegion c a b`, `Skein.PlanarAnnuli.IsStarRadii a b r₁ r₂`: pairwise
  disjoint star-shaped regions `a i < radius < b i` about the points `c i`, and radii of annuli
  in them; `Skein.PlanarAnnuli.isStarRegion_const`, `Skein.PlanarAnnuli.isStarRadii_const`:
  round regions and round annuli.
* `Skein.PlanarAnnuli.polarBand c F`, `Skein.PlanarAnnuli.isBandFamily_polarBand`: bands in
  polar coordinates.
* `Skein.PlanarAnnuli.starBand c a b r₁ r₂`: a band sweeping out `starAnnulus c r₁ r₂` with all
  its values in the region `a < radius < b`; `Skein.PlanarAnnuli.isBandFamily_starBand`,
  `Skein.PlanarAnnuli.bandSet_starBand`.
* `Skein.PlanarAnnuli.starHomotopy`: the family of bands joining two star-shaped annuli about
  the same point; `Skein.PlanarAnnuli.isBandFamily_starHomotopy`,
  `Skein.PlanarAnnuli.contDiff_starHomotopy`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PlanarAnnuli

open CircleBand

/-! ### Bands in polar coordinates -/

/-- The band `(s, t) ↦ c + F (s, t) · exp (2πis)`, given in polar coordinates about `c` by the
radius `F`. -/
def polarBand (c : ℂ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ := c + (F p : ℂ) * curve p.1

/-- The distance from the centre to a point of a polar band is the absolute value of the
radius. -/
theorem norm_polarBand_sub (c : ℂ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ‖polarBand c F p - c‖ = |F p| := by
  rw [polarBand, add_sub_cancel_left, norm_mul, norm_curve, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- A polar band with a smooth radius is smooth. -/
theorem contDiff_polarBand (c : ℂ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (polarBand c F) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hF).mul
    (contDiff_curve.comp contDiff_fst))

/-- A polar band is an immersion at the points where the radius does not vanish and has a
non-zero derivative in the second variable. -/
theorem injective_fderiv_polarBand (c : ℂ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {p : ℝ × ℝ}
    (h0 : F p ≠ 0) (h1 : fderiv ℝ F p (0, 1) ≠ 0) :
    Function.Injective (fderiv ℝ (polarBand c F) p) := by
  set L := fderiv ℝ (polarBand c F) p with hL_def
  set D := fderiv ℝ F p with hD_def
  have hL : HasFDerivAt (polarBand c F) L p :=
    ((contDiff_polarBand c hF).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hD : HasFDerivAt F D p := (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have e0 : HasDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2)
  have e0' : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
  have h1' : L (1, 0) = ((D (1, 0) : ℝ) : ℂ) * curve p.1 +
      (F p : ℂ) * (curve p.1 * (2 * Real.pi * Complex.I)) := by
    have e1 : HasDerivAt (polarBand c F ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (L (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt p.1
        (hL : HasFDerivAt (polarBand c F) L ((fun s : ℝ => ((s, p.2) : ℝ × ℝ)) p.1)) e0
    have eF : HasDerivAt (F ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (D (1, 0)) p.1 :=
      HasFDerivAt.comp_hasDerivAt p.1
        (hD : HasFDerivAt F D ((fun s : ℝ => ((s, p.2) : ℝ × ℝ)) p.1)) e0
    have e2 : HasDerivAt (fun s : ℝ => c + (F (s, p.2) : ℂ) * curve s)
        (((D (1, 0) : ℝ) : ℂ) * curve p.1 + (F p : ℂ) * (curve p.1 * (2 * Real.pi * Complex.I)))
        p.1 :=
      (eF.ofReal_comp.mul (hasDerivAt_curve p.1)).const_add c
    exact e1.unique e2
  have h2' : L (0, 1) = ((D (0, 1) : ℝ) : ℂ) * curve p.1 := by
    have e1 : HasDerivAt (polarBand c F ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (L (0, 1)) p.2 :=
      HasFDerivAt.comp_hasDerivAt p.2
        (hL : HasFDerivAt (polarBand c F) L ((fun t : ℝ => ((p.1, t) : ℝ × ℝ)) p.2)) e0'
    have eF : HasDerivAt (F ∘ fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (D (0, 1)) p.2 :=
      HasFDerivAt.comp_hasDerivAt p.2
        (hD : HasFDerivAt F D ((fun t : ℝ => ((p.1, t) : ℝ × ℝ)) p.2)) e0'
    have e2 : HasDerivAt (fun t : ℝ => c + (F (p.1, t) : ℂ) * curve p.1)
        (((D (0, 1) : ℝ) : ℂ) * curve p.1) p.2 :=
      (eF.ofReal_comp.mul_const (curve p.1)).const_add c
    exact e1.unique e2
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv', map_add, map_smul, map_smul, h1', h2'] at hv
  have hz : curve p.1 ≠ 0 := fun h => by
    have := norm_curve p.1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have key : curve p.1 * (((v.1 * D (1, 0) + v.2 * D (0, 1) : ℝ) : ℂ) +
      ((v.1 * F p * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [← hv]
    simp only [Complex.real_smul]
    push_cast
    ring
  have key' := (mul_eq_zero.1 key).resolve_left hz
  have hre := congrArg Complex.re key'
  have him := congrArg Complex.im key'
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hv1 : v.1 = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 him).resolve_right h2π)).resolve_right h0
  have hv2 : v.2 = 0 := by
    rw [hv1, zero_mul, zero_add] at hre
    exact (mul_eq_zero.1 hre).resolve_right h1
  exact Prod.ext hv1 hv2

/-- A radius of period `1` in the first variable is unchanged when the first variable is moved
by an integer. -/
theorem apply_add_intCast_of_periodic {F : ℝ × ℝ → ℝ} (hper : ∀ s t, F (s + 1, t) = F (s, t))
    (s t : ℝ) (k : ℤ) : F (s + k, t) = F (s, t) := by
  have h : Function.Periodic (fun s => F (s, t)) 1 := fun s => hper s t
  simpa using h.int_mul k s

/-- **Bands in polar coordinates.**  The polar bands about the centres `c i` with radii `F i`
form a family of bands of the plane if the radii are smooth, have period `1` in the first
variable, are positive on the strip and strictly monotone there in the second variable with a
non-zero derivative, and if the annuli swept out are pairwise disjoint. -/
theorem isBandFamily_polarBand {n : ℕ} {c : Fin n → ℂ} {F : Fin n → ℝ × ℝ → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hper : ∀ i s t, F i (s + 1, t) = F i (s, t))
    (hpos : ∀ i s t, |t| ≤ 1 → 0 < F i (s, t))
    (hderiv : ∀ i s t, |t| ≤ 1 → fderiv ℝ (F i) (s, t) (0, 1) ≠ 0)
    (hinj : ∀ i s t t', |t| ≤ 1 → |t'| ≤ 1 → F i (s, t) = F i (s, t') → t = t')
    (hd : ∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 →
      polarBand (c i) (F i) (s, t) = polarBand (c j) (F j) (s', t') → i = j) :
    IsBandFamily 𝓘(ℝ, ℂ) fun i => polarBand (c i) (F i) := by
  refine isBandFamily_iff_fderiv.2 ⟨fun i => contDiff_polarBand _ (hF i), fun i s t => ?_,
    fun i s t ht => ?_, fun i j s t s' t' ht ht' h => ?_⟩
  · show c i + _ * curve (s + 1) = c i + _ * curve s
    rw [periodic_curve s, hper]
  · exact injective_fderiv_polarBand _ (hF i) (hpos i s t ht).ne' (hderiv i s t ht)
  · have hij : i = j := hd i j s t s' t' ht ht' h
    subst hij
    have h' : polarBand (c i) (F i) (s, t) = polarBand (c i) (F i) (s', t') := h
    have hn : F i (s, t) = F i (s', t') := by
      have e := congrArg (fun w => ‖w - c i‖) h'
      simp only [norm_polarBand_sub] at e
      rwa [abs_of_pos (hpos i s t ht), abs_of_pos (hpos i s' t' ht')] at e
    have hne : (F i (s, t) : ℂ) ≠ 0 := by exact_mod_cast (hpos i s t ht).ne'
    have hc : curve s = curve s' := by
      have e : (F i (s, t) : ℂ) * curve s = (F i (s, t) : ℂ) * curve s' := by
        have e' := add_left_cancel h'
        rw [hn]
        rw [hn] at e'
        exact e'
      exact mul_left_cancel₀ hne e
    obtain ⟨k, hk⟩ := curve_eq_imp hc
    have htt : t = t' := by
      refine hinj i s t t' ht ht' ?_
      rw [hn, hk, apply_add_intCast_of_periodic (hper i)]
    exact ⟨rfl, htt, k, hk⟩

/-! ### Radii running through a sigmoid -/

/-- The radius `a + (b - a) σ(ℓ)`, where `σ` is the sigmoid and `ℓ` runs affinely in the second
variable `t` from `ℓ₁ s` at `t = -1` to `ℓ₂ s` at `t = 1`.  All its values lie strictly between
`a s` and `b s`. -/
def sigmoidRadius (a b ℓ₁ ℓ₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  a p.1 + (b p.1 - a p.1) * Real.sigmoid (radius (ℓ₁ p.1) (ℓ₂ p.1) p.2)

variable {a b ℓ₁ ℓ₂ : ℝ → ℝ}

/-- The sigmoid radius is smooth. -/
theorem contDiff_sigmoidRadius (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hℓ₁ : ContDiff ℝ ∞ ℓ₁) (hℓ₂ : ContDiff ℝ ∞ ℓ₂) :
    ContDiff ℝ ∞ (sigmoidRadius a b ℓ₁ ℓ₂) := by
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 := ha.comp contDiff_fst
  have hb' : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 := hb.comp contDiff_fst
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ℓ₁ p.1 := hℓ₁.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ℓ₂ p.1 := hℓ₂.comp contDiff_fst
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => radius (ℓ₁ p.1) (ℓ₂ p.1) p.2 := by
    unfold radius
    fun_prop
  exact ha'.add ((hb'.sub ha').mul ((contDiff_sigmoid.of_le le_top).comp hr))

/-- The sigmoid radius lies strictly between the bounds. -/
theorem sigmoidRadius_mem {s : ℝ} (hab : a s < b s) (t : ℝ) :
    a s < sigmoidRadius a b ℓ₁ ℓ₂ (s, t) ∧ sigmoidRadius a b ℓ₁ ℓ₂ (s, t) < b s := by
  have h0 := Real.sigmoid_pos (radius (ℓ₁ s) (ℓ₂ s) t)
  have h1 := Real.sigmoid_lt_one (radius (ℓ₁ s) (ℓ₂ s) t)
  have hpos : 0 < b s - a s := sub_pos.2 hab
  unfold sigmoidRadius
  constructor <;> nlinarith

/-- The sigmoid radius at `t = -1`. -/
theorem sigmoidRadius_neg_one (a b ℓ₁ ℓ₂ : ℝ → ℝ) (s : ℝ) :
    sigmoidRadius a b ℓ₁ ℓ₂ (s, -1) = a s + (b s - a s) * Real.sigmoid (ℓ₁ s) := by
  have h : radius (ℓ₁ s) (ℓ₂ s) (-1) = ℓ₁ s := by
    unfold radius
    ring
  simp only [sigmoidRadius, h]

/-- The sigmoid radius at `t = 1`. -/
theorem sigmoidRadius_one (a b ℓ₁ ℓ₂ : ℝ → ℝ) (s : ℝ) :
    sigmoidRadius a b ℓ₁ ℓ₂ (s, 1) = a s + (b s - a s) * Real.sigmoid (ℓ₂ s) := by
  have h : radius (ℓ₁ s) (ℓ₂ s) 1 = ℓ₂ s := by
    unfold radius
    ring
  simp only [sigmoidRadius, h]

/-- The sigmoid radius increases strictly in the second variable. -/
theorem sigmoidRadius_lt {s : ℝ} (hab : a s < b s) (hℓ : ℓ₁ s < ℓ₂ s) {t t' : ℝ} (h : t < t') :
    sigmoidRadius a b ℓ₁ ℓ₂ (s, t) < sigmoidRadius a b ℓ₁ ℓ₂ (s, t') := by
  have hr : radius (ℓ₁ s) (ℓ₂ s) t < radius (ℓ₁ s) (ℓ₂ s) t' := by
    unfold radius
    have : 0 < (ℓ₂ s - ℓ₁ s) / 2 := by linarith
    nlinarith
  have hσ := Real.sigmoid_lt hr
  have hpos : 0 < b s - a s := sub_pos.2 hab
  unfold sigmoidRadius
  nlinarith

/-- The sigmoid radius is injective in the second variable. -/
theorem sigmoidRadius_inj {s : ℝ} (hab : a s < b s) (hℓ : ℓ₁ s < ℓ₂ s) {t t' : ℝ}
    (h : sigmoidRadius a b ℓ₁ ℓ₂ (s, t) = sigmoidRadius a b ℓ₁ ℓ₂ (s, t')) : t = t' := by
  rcases lt_trichotomy t t' with h' | h' | h'
  · exact absurd h (sigmoidRadius_lt hab hℓ h').ne
  · exact h'
  · exact absurd h (sigmoidRadius_lt hab hℓ h').ne'

/-- The derivative of the sigmoid radius in the second variable. -/
theorem hasDerivAt_sigmoidRadius_snd (a b ℓ₁ ℓ₂ : ℝ → ℝ) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => sigmoidRadius a b ℓ₁ ℓ₂ (s, t))
      ((b s - a s) * (Real.sigmoid (radius (ℓ₁ s) (ℓ₂ s) t) *
        (1 - Real.sigmoid (radius (ℓ₁ s) (ℓ₂ s) t)) * ((ℓ₂ s - ℓ₁ s) / 2))) t := by
  have h1 : HasDerivAt (fun t : ℝ => radius (ℓ₁ s) (ℓ₂ s) t) ((ℓ₂ s - ℓ₁ s) / 2) t := by
    unfold radius
    simpa using ((hasDerivAt_id t).mul_const ((ℓ₂ s - ℓ₁ s) / 2)).const_add ((ℓ₁ s + ℓ₂ s) / 2)
  have h2 := (Real.hasDerivAt_sigmoid (radius (ℓ₁ s) (ℓ₂ s) t)).comp t h1
  exact (h2.const_mul (b s - a s)).const_add (a s)

/-- The derivative of the sigmoid radius in the second variable does not vanish. -/
theorem fderiv_sigmoidRadius_ne_zero (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hℓ₁ : ContDiff ℝ ∞ ℓ₁) (hℓ₂ : ContDiff ℝ ∞ ℓ₂) {s : ℝ} (hab : a s < b s)
    (hℓ : ℓ₁ s < ℓ₂ s) (t : ℝ) : fderiv ℝ (sigmoidRadius a b ℓ₁ ℓ₂) (s, t) (0, 1) ≠ 0 := by
  have hD : HasFDerivAt (sigmoidRadius a b ℓ₁ ℓ₂) (fderiv ℝ (sigmoidRadius a b ℓ₁ ℓ₂) (s, t))
      (s, t) :=
    ((contDiff_sigmoidRadius ha hb hℓ₁ hℓ₂).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e0 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  have e1 : HasDerivAt (sigmoidRadius a b ℓ₁ ℓ₂ ∘ fun t : ℝ => ((s, t) : ℝ × ℝ))
      (fderiv ℝ (sigmoidRadius a b ℓ₁ ℓ₂) (s, t) (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt t hD e0
  rw [e1.unique (hasDerivAt_sigmoidRadius_snd a b ℓ₁ ℓ₂ s t)]
  have h0 := Real.sigmoid_pos (radius (ℓ₁ s) (ℓ₂ s) t)
  have h1 := Real.sigmoid_lt_one (radius (ℓ₁ s) (ℓ₂ s) t)
  have h2 : 0 < (ℓ₂ s - ℓ₁ s) / 2 := by linarith
  have h3 : 0 < b s - a s := sub_pos.2 hab
  have h4 : 0 < 1 - Real.sigmoid (radius (ℓ₁ s) (ℓ₂ s) t) := sub_pos.2 h1
  positivity

/-- The sigmoid radius takes on the strip every value between its values at `t = -1` and at
`t = 1`. -/
theorem exists_sigmoidRadius_eq (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hℓ₁ : ContDiff ℝ ∞ ℓ₁) (hℓ₂ : ContDiff ℝ ∞ ℓ₂) (s : ℝ) {ρ : ℝ}
    (h1 : a s + (b s - a s) * Real.sigmoid (ℓ₁ s) ≤ ρ)
    (h2 : ρ ≤ a s + (b s - a s) * Real.sigmoid (ℓ₂ s)) :
    ∃ t : ℝ, |t| ≤ 1 ∧ sigmoidRadius a b ℓ₁ ℓ₂ (s, t) = ρ := by
  have hc : ContinuousOn (fun t : ℝ => sigmoidRadius a b ℓ₁ ℓ₂ (s, t)) (Icc (-1) 1) :=
    ((contDiff_sigmoidRadius ha hb hℓ₁ hℓ₂).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hmem : ρ ∈ Icc (sigmoidRadius a b ℓ₁ ℓ₂ (s, -1)) (sigmoidRadius a b ℓ₁ ℓ₂ (s, 1)) := by
    rw [sigmoidRadius_neg_one, sigmoidRadius_one]
    exact ⟨h1, h2⟩
  obtain ⟨t, ht, hρ⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc hmem
  exact ⟨t, abs_le.2 ht, hρ⟩

/-! ### Star-shaped annuli -/

/-- The annulus that is star-shaped about `c` and lies between the closed curves with the polar
radii `r₁ ≤ r₂` about `c`: the set of the points `c + ρ · exp (2πis)` with `r₁ s ≤ ρ ≤ r₂ s`.
The angle `s` is counted in full turns. -/
def starAnnulus (c : ℂ) (r₁ r₂ : ℝ → ℝ) : Set ℂ :=
  {w | ∃ s ρ : ℝ, r₁ s ≤ ρ ∧ ρ ≤ r₂ s ∧ w = c + (ρ : ℂ) * curve s}

/-- The point at the distance `ρ ≥ 0` from `c` in the direction of the angle `s` is at the
distance `ρ` from `c`. -/
theorem norm_add_mul_curve_sub (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) :
    ‖c + (ρ : ℂ) * curve s - c‖ = ρ := by
  rw [add_sub_cancel_left, norm_mul, norm_curve, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hρ]

/-- For constant radii the star-shaped annulus is the round annulus. -/
theorem starAnnulus_const (c : ℂ) {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) :
    starAnnulus c (fun _ => ρ₁) (fun _ => ρ₂) = {w | ρ₁ ≤ ‖w - c‖ ∧ ‖w - c‖ ≤ ρ₂} := by
  ext w
  constructor
  · rintro ⟨s, ρ, h1, h2, rfl⟩
    show ρ₁ ≤ ‖c + (ρ : ℂ) * curve s - c‖ ∧ ‖c + (ρ : ℂ) * curve s - c‖ ≤ ρ₂
    rw [norm_add_mul_curve_sub c (h0.trans h1)]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases eq_or_ne (w - c) 0 with h | h
    · refine ⟨0, ‖w - c‖, h1, h2, ?_⟩
      rw [h, norm_zero, Complex.ofReal_zero, zero_mul, add_zero]
      exact sub_eq_zero.1 h
    · have hpos : 0 < ‖w - c‖ := norm_pos_iff.2 h
      have hmem : (w - c) / (‖w - c‖ : ℂ) ∈ range curve := by
        rw [range_curve]
        show ‖(w - c) / (‖w - c‖ : ℂ)‖ = 1
        rw [norm_div, Complex.norm_real, norm_norm, div_self hpos.ne']
      obtain ⟨s, hs⟩ := hmem
      refine ⟨s, ‖w - c‖, h1, h2, ?_⟩
      rw [hs, mul_div_cancel₀ _ (by exact_mod_cast hpos.ne' : (‖w - c‖ : ℂ) ≠ 0)]
      ring

/-- The coordinate of a radius `r` between the bounds `a < r < b`, read through the sigmoid:
`log ((r - a) / (b - r))`. -/
def starLogit (a b r : ℝ) : ℝ := Real.log ((r - a) / (b - r))

/-- The sigmoid gives the radius back from its coordinate. -/
theorem add_mul_sigmoid_starLogit {a b r : ℝ} (h1 : a < r) (h2 : r < b) :
    a + (b - a) * Real.sigmoid (starLogit a b r) = r := by
  have hra : 0 < r - a := sub_pos.2 h1
  have hbr : 0 < b - r := sub_pos.2 h2
  rw [starLogit, Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hra hbr)]
  field_simp
  ring

/-- The coordinate increases strictly with the radius. -/
theorem starLogit_lt {a b r r' : ℝ} (h1 : a < r) (h : r < r') (h2 : r' < b) :
    starLogit a b r < starLogit a b r' := by
  have hab : 0 < b - a := by linarith
  have e := add_mul_sigmoid_starLogit h1 (h.trans h2)
  have e' := add_mul_sigmoid_starLogit (h1.trans h) h2
  refine Real.sigmoid_lt_iff.1 ?_
  nlinarith

/-- The coordinate of a smooth radius between smooth bounds is smooth. -/
theorem contDiff_starLogit {a b r : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hr : ContDiff ℝ ∞ r) (h : ∀ s, a s < r s ∧ r s < b s) :
    ContDiff ℝ ∞ fun s => starLogit (a s) (b s) (r s) := by
  unfold starLogit
  refine ContDiff.log ((hr.sub ha).div (hb.sub hr) fun s => (sub_pos.2 (h s).2).ne') fun s => ?_
  exact (div_pos (sub_pos.2 (h s).1) (sub_pos.2 (h s).2)).ne'

/-! ### Families of star-shaped annuli -/

/-- The sigmoid radius increases in the second variable. -/
theorem sigmoidRadius_le {s : ℝ} (hab : a s < b s) (hℓ : ℓ₁ s < ℓ₂ s) {t t' : ℝ} (h : t ≤ t') :
    sigmoidRadius a b ℓ₁ ℓ₂ (s, t) ≤ sigmoidRadius a b ℓ₁ ℓ₂ (s, t') := by
  rcases eq_or_lt_of_le h with h' | h'
  · rw [h']
  · exact (sigmoidRadius_lt hab hℓ h').le

section Family

variable {n : ℕ} {c : Fin n → ℂ} {a b ℓ₁ ℓ₂ r₁ r₂ R₁ R₂ : Fin n → ℝ → ℝ}

/-- The open regions `a i s < radius < b i s` about the centres `c i` are star-shaped regions of
the plane with smooth bounds, pairwise disjoint. -/
structure IsStarRegion (c : Fin n → ℂ) (a b : Fin n → ℝ → ℝ) : Prop where
  /-- The lower bounds are smooth. -/
  contDiff_lower : ∀ i, ContDiff ℝ ∞ (a i)
  /-- The upper bounds are smooth. -/
  contDiff_upper : ∀ i, ContDiff ℝ ∞ (b i)
  /-- The lower bounds are functions of the angle. -/
  periodic_lower : ∀ i s, a i (s + 1) = a i s
  /-- The upper bounds are functions of the angle. -/
  periodic_upper : ∀ i s, b i (s + 1) = b i s
  /-- The lower bounds are not negative. -/
  nonneg : ∀ i s, 0 ≤ a i s
  /-- The lower bounds are less than the upper bounds. -/
  lt : ∀ i s, a i s < b i s
  /-- Different regions are disjoint. -/
  disjoint : ∀ i j s s' ρ ρ', a i s < ρ → ρ < b i s → a j s' < ρ' → ρ' < b j s' →
    c i + (ρ : ℂ) * curve s = c j + (ρ' : ℂ) * curve s' → i = j

/-- The functions `r₁ i < r₂ i` are the polar radii of the two boundary curves of annuli lying
in the regions `a i < radius < b i`: they are smooth functions of the angle, strictly between
the bounds. -/
structure IsStarRadii (a b r₁ r₂ : Fin n → ℝ → ℝ) : Prop where
  /-- The inner radii are smooth. -/
  contDiff_inner : ∀ i, ContDiff ℝ ∞ (r₁ i)
  /-- The outer radii are smooth. -/
  contDiff_outer : ∀ i, ContDiff ℝ ∞ (r₂ i)
  /-- The inner radii are functions of the angle. -/
  periodic_inner : ∀ i s, r₁ i (s + 1) = r₁ i s
  /-- The outer radii are functions of the angle. -/
  periodic_outer : ∀ i s, r₂ i (s + 1) = r₂ i s
  /-- The inner radii are more than the lower bounds. -/
  lower_lt : ∀ i s, a i s < r₁ i s
  /-- The inner radii are less than the outer radii. -/
  lt : ∀ i s, r₁ i s < r₂ i s
  /-- The outer radii are less than the upper bounds. -/
  lt_upper : ∀ i s, r₂ i s < b i s

/-- Pairwise disjoint round open annuli `a i < ‖z - c i‖ < b i` are star-shaped regions. -/
theorem isStarRegion_const {c : Fin n → ℂ} {a b : Fin n → ℝ} (h0 : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i)
    (hd : ∀ i j z, a i < ‖z - c i‖ → ‖z - c i‖ < b i → a j < ‖z - c j‖ → ‖z - c j‖ < b j →
      i = j) :
    IsStarRegion c (fun i _ => a i) fun i _ => b i where
  contDiff_lower _ := contDiff_const
  contDiff_upper _ := contDiff_const
  periodic_lower _ _ := rfl
  periodic_upper _ _ := rfl
  nonneg i _ := h0 i
  lt i _ := hab i
  disjoint i j s s' ρ ρ' h1 h2 h1' h2' e := by
    have hn : ‖c i + (ρ : ℂ) * curve s - c i‖ = ρ :=
      norm_add_mul_curve_sub (c i) ((h0 i).trans h1.le) s
    have hn' : ‖c i + (ρ : ℂ) * curve s - c j‖ = ρ' := by
      rw [e]
      exact norm_add_mul_curve_sub (c j) ((h0 j).trans h1'.le) s'
    exact hd i j (c i + (ρ : ℂ) * curve s) (by rw [hn]; exact h1) (by rw [hn]; exact h2)
      (by rw [hn']; exact h1') (by rw [hn']; exact h2')

/-- Constant radii strictly between the bounds are radii of annuli in the regions: the round
annuli. -/
theorem isStarRadii_const {a b : Fin n → ℝ → ℝ} {ρ₁ ρ₂ : Fin n → ℝ}
    (h1 : ∀ i s, a i s < ρ₁ i) (h12 : ∀ i, ρ₁ i < ρ₂ i) (h2 : ∀ i s, ρ₂ i < b i s) :
    IsStarRadii a b (fun i _ => ρ₁ i) fun i _ => ρ₂ i where
  contDiff_inner _ := contDiff_const
  contDiff_outer _ := contDiff_const
  periodic_inner _ _ := rfl
  periodic_outer _ _ := rfl
  lower_lt := h1
  lt i _ := h12 i
  lt_upper := h2

/-- The union of the round annuli, as a union of star-shaped annuli with constant radii. -/
theorem iUnion_starAnnulus_const (c : Fin n → ℂ) {ρ₁ ρ₂ : Fin n → ℝ} (h0 : ∀ i, 0 ≤ ρ₁ i) :
    (⋃ i, starAnnulus (c i) (fun _ => ρ₁ i) fun _ => ρ₂ i) =
      {w | ∃ i, ρ₁ i ≤ ‖w - c i‖ ∧ ‖w - c i‖ ≤ ρ₂ i} := by
  ext w
  simp only [mem_iUnion, starAnnulus_const (c _) (h0 _)]
  rfl

/-- Every value of a polar band with a sigmoid radius lies in the open region between the
bounds. -/
theorem exists_polarBand_sigmoidRadius_eq (c : ℂ) {a b : ℝ → ℝ} (ℓ₁ ℓ₂ : ℝ → ℝ)
    (hab : ∀ s, a s < b s) (p : ℝ × ℝ) :
    ∃ ρ : ℝ, a p.1 < ρ ∧ ρ < b p.1 ∧
      polarBand c (sigmoidRadius a b ℓ₁ ℓ₂) p = c + (ρ : ℂ) * curve p.1 :=
  ⟨_, (sigmoidRadius_mem (hab p.1) p.2).1, (sigmoidRadius_mem (hab p.1) p.2).2, rfl⟩

/-- **Bands with sigmoid radii.**  In pairwise disjoint star-shaped regions, the polar bands
whose radii run through the sigmoid between smooth coordinates `ℓ₁ i < ℓ₂ i` form a family of
bands of the plane. -/
theorem IsStarRegion.isBandFamily_sigmoidBand (h : IsStarRegion c a b)
    (hℓ₁ : ∀ i, ContDiff ℝ ∞ (ℓ₁ i)) (hℓ₂ : ∀ i, ContDiff ℝ ∞ (ℓ₂ i))
    (pℓ₁ : ∀ i s, ℓ₁ i (s + 1) = ℓ₁ i s) (pℓ₂ : ∀ i s, ℓ₂ i (s + 1) = ℓ₂ i s)
    (hℓ : ∀ i s, ℓ₁ i s < ℓ₂ i s) :
    IsBandFamily 𝓘(ℝ, ℂ) fun i =>
      polarBand (c i) (sigmoidRadius (a i) (b i) (ℓ₁ i) (ℓ₂ i)) := by
  refine isBandFamily_polarBand
    (fun i => contDiff_sigmoidRadius (h.contDiff_lower i) (h.contDiff_upper i) (hℓ₁ i) (hℓ₂ i))
    (fun i s t => ?_) (fun i s t _ => ?_) (fun i s t _ => ?_) (fun i s t t' _ _ e => ?_)
    (fun i j s t s' t' _ _ e => ?_)
  · simp only [sigmoidRadius, h.periodic_lower, h.periodic_upper, pℓ₁, pℓ₂]
  · exact (h.nonneg i s).trans_lt (sigmoidRadius_mem (h.lt i s) t).1
  · exact fderiv_sigmoidRadius_ne_zero (h.contDiff_lower i) (h.contDiff_upper i) (hℓ₁ i)
      (hℓ₂ i) (h.lt i s) (hℓ i s) t
  · exact sigmoidRadius_inj (h.lt i s) (hℓ i s) e
  · exact h.disjoint i j s s' _ _ (sigmoidRadius_mem (h.lt i s) t).1
      (sigmoidRadius_mem (h.lt i s) t).2 (sigmoidRadius_mem (h.lt j s') t').1
      (sigmoidRadius_mem (h.lt j s') t').2 e

/-- The bands with sigmoid radii sweep out the star-shaped annuli between the curves of the
radii at `t = -1` and at `t = 1`. -/
theorem IsStarRegion.bandSet_sigmoidBand (h : IsStarRegion c a b)
    (hℓ₁ : ∀ i, ContDiff ℝ ∞ (ℓ₁ i)) (hℓ₂ : ∀ i, ContDiff ℝ ∞ (ℓ₂ i))
    (hℓ : ∀ i s, ℓ₁ i s < ℓ₂ i s) :
    bandSet (fun i => polarBand (c i) (sigmoidRadius (a i) (b i) (ℓ₁ i) (ℓ₂ i))) =
      ⋃ i, starAnnulus (c i) (fun s => a i s + (b i s - a i s) * Real.sigmoid (ℓ₁ i s))
        (fun s => a i s + (b i s - a i s) * Real.sigmoid (ℓ₂ i s)) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    refine ⟨i, s, sigmoidRadius (a i) (b i) (ℓ₁ i) (ℓ₂ i) (s, t), ?_, ?_, rfl⟩
    · exact (sigmoidRadius_neg_one (a i) (b i) (ℓ₁ i) (ℓ₂ i) s).symm.trans_le
        (sigmoidRadius_le (h.lt i s) (hℓ i s) (abs_le.1 ht).1)
    · exact (sigmoidRadius_le (h.lt i s) (hℓ i s) (abs_le.1 ht).2).trans_eq
        (sigmoidRadius_one (a i) (b i) (ℓ₁ i) (ℓ₂ i) s)
  · rintro ⟨i, s, ρ, h1, h2, rfl⟩
    obtain ⟨t, ht, hρ⟩ := exists_sigmoidRadius_eq (h.contDiff_lower i) (h.contDiff_upper i)
      (hℓ₁ i) (hℓ₂ i) s h1 h2
    refine ⟨i, s, t, ht, ?_⟩
    show c i + ((sigmoidRadius (a i) (b i) (ℓ₁ i) (ℓ₂ i) (s, t) : ℝ) : ℂ) * curve s = _
    rw [hρ]

/-- The band sweeping out the annulus star-shaped about `c` between the curves of polar radii
`r₁ < r₂`, all of whose values lie in the region `a < radius < b`. -/
def starBand (c : ℂ) (a b r₁ r₂ : ℝ → ℝ) : ℝ × ℝ → ℂ :=
  polarBand c (sigmoidRadius a b (fun s => starLogit (a s) (b s) (r₁ s))
    fun s => starLogit (a s) (b s) (r₂ s))

/-- The bands joining the star-shaped annulus of radii `r₁ < r₂` (at `u = 0`) to the one of
radii `R₁ < R₂` (at `u = 1`) about the same centre: the coordinates of the radii are
interpolated.  All values lie in the region `a < radius < b`, for every `u`. -/
def starHomotopy (c : ℂ) (a b r₁ r₂ R₁ R₂ : ℝ → ℝ) (u : ℝ) : ℝ × ℝ → ℂ :=
  polarBand c (sigmoidRadius a b
    (fun s => (1 - u) * starLogit (a s) (b s) (r₁ s) + u * starLogit (a s) (b s) (R₁ s))
    fun s => (1 - u) * starLogit (a s) (b s) (r₂ s) + u * starLogit (a s) (b s) (R₂ s))

/-- The family of bands starts at the band of the first annulus. -/
theorem starHomotopy_zero (c : ℂ) (a b r₁ r₂ R₁ R₂ : ℝ → ℝ) :
    starHomotopy c a b r₁ r₂ R₁ R₂ 0 = starBand c a b r₁ r₂ := by
  simp [starHomotopy, starBand]

/-- The family of bands ends at the band of the second annulus. -/
theorem starHomotopy_one (c : ℂ) (a b r₁ r₂ R₁ R₂ : ℝ → ℝ) :
    starHomotopy c a b r₁ r₂ R₁ R₂ 1 = starBand c a b R₁ R₂ := by
  simp [starHomotopy, starBand]

/-- Every value of the joining bands lies in the region between the bounds. -/
theorem exists_starHomotopy_eq (c : ℂ) {a b : ℝ → ℝ} (r₁ r₂ R₁ R₂ : ℝ → ℝ)
    (hab : ∀ s, a s < b s) (u : ℝ) (p : ℝ × ℝ) :
    ∃ ρ : ℝ, a p.1 < ρ ∧ ρ < b p.1 ∧
      starHomotopy c a b r₁ r₂ R₁ R₂ u p = c + (ρ : ℂ) * curve p.1 :=
  exists_polarBand_sigmoidRadius_eq c _ _ hab p

/-- The coordinates of the radii of annuli in a star-shaped region are smooth. -/
theorem IsStarRegion.contDiff_starLogit (h : IsStarRegion c a b) (hr : IsStarRadii a b r₁ r₂)
    (i : Fin n) :
    ContDiff ℝ ∞ (fun s => starLogit (a i s) (b i s) (r₁ i s)) ∧
      ContDiff ℝ ∞ fun s => starLogit (a i s) (b i s) (r₂ i s) :=
  ⟨PlanarAnnuli.contDiff_starLogit (h.contDiff_lower i) (h.contDiff_upper i)
      (hr.contDiff_inner i) fun s => ⟨hr.lower_lt i s, (hr.lt i s).trans (hr.lt_upper i s)⟩,
    PlanarAnnuli.contDiff_starLogit (h.contDiff_lower i) (h.contDiff_upper i)
      (hr.contDiff_outer i) fun s => ⟨(hr.lower_lt i s).trans (hr.lt i s), hr.lt_upper i s⟩⟩

/-- **The joining bands form a family of bands** at every time between `0` and `1`. -/
theorem IsStarRegion.isBandFamily_starHomotopy (h : IsStarRegion c a b)
    (hr : IsStarRadii a b r₁ r₂) (hR : IsStarRadii a b R₁ R₂) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily 𝓘(ℝ, ℂ) fun i =>
      starHomotopy (c i) (a i) (b i) (r₁ i) (r₂ i) (R₁ i) (R₂ i) u := by
  refine h.isBandFamily_sigmoidBand (fun i => ?_) (fun i => ?_) (fun i s => ?_) (fun i s => ?_)
    fun i s => ?_
  · exact (contDiff_const.mul (h.contDiff_starLogit hr i).1).add
      (contDiff_const.mul (h.contDiff_starLogit hR i).1)
  · exact (contDiff_const.mul (h.contDiff_starLogit hr i).2).add
      (contDiff_const.mul (h.contDiff_starLogit hR i).2)
  · simp only [h.periodic_lower, h.periodic_upper, hr.periodic_inner, hR.periodic_inner]
  · simp only [h.periodic_lower, h.periodic_upper, hr.periodic_outer, hR.periodic_outer]
  · have h1 := starLogit_lt (hr.lower_lt i s) (hr.lt i s) (hr.lt_upper i s)
    have h2 := starLogit_lt (hR.lower_lt i s) (hR.lt i s) (hR.lt_upper i s)
    obtain ⟨hu0, hu1⟩ := hu
    rcases le_or_gt u (1 / 2) with hu' | hu'
    · have e1 := mul_lt_mul_of_pos_left h1 (by linarith : 0 < 1 - u)
      have e2 := mul_le_mul_of_nonneg_left h2.le hu0
      linarith
    · have e1 := mul_le_mul_of_nonneg_left h1.le (by linarith : 0 ≤ 1 - u)
      have e2 := mul_lt_mul_of_pos_left h2 (by linarith : 0 < u)
      linarith

/-- **Star-shaped annuli as bands.**  The bands of annuli that are star-shaped about the centres
`c i` and lie in pairwise disjoint star-shaped regions form a family of bands of the plane. -/
theorem IsStarRegion.isBandFamily_starBand (h : IsStarRegion c a b)
    (hr : IsStarRadii a b r₁ r₂) :
    IsBandFamily 𝓘(ℝ, ℂ) fun i => starBand (c i) (a i) (b i) (r₁ i) (r₂ i) := by
  have e := h.isBandFamily_starHomotopy hr hr (u := 0) ⟨le_rfl, zero_le_one⟩
  simpa only [starHomotopy_zero] using e

/-- The bands of star-shaped annuli sweep out the annuli. -/
theorem IsStarRegion.bandSet_starBand (h : IsStarRegion c a b) (hr : IsStarRadii a b r₁ r₂) :
    bandSet (fun i => starBand (c i) (a i) (b i) (r₁ i) (r₂ i)) =
      ⋃ i, starAnnulus (c i) (r₁ i) (r₂ i) := by
  have e := h.bandSet_sigmoidBand (fun i => (h.contDiff_starLogit hr i).1)
    (fun i => (h.contDiff_starLogit hr i).2)
    fun i s => starLogit_lt (hr.lower_lt i s) (hr.lt i s) (hr.lt_upper i s)
  refine e.trans (iUnion_congr fun i => ?_)
  congr 1
  · funext s
    exact add_mul_sigmoid_starLogit (hr.lower_lt i s) ((hr.lt i s).trans (hr.lt_upper i s))
  · funext s
    exact add_mul_sigmoid_starLogit ((hr.lower_lt i s).trans (hr.lt i s)) (hr.lt_upper i s)

/-- The joining bands depend smoothly on the time and the two parameters. -/
theorem IsStarRegion.contDiff_starHomotopy (h : IsStarRegion c a b) (hr : IsStarRadii a b r₁ r₂)
    (hR : IsStarRadii a b R₁ R₂) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      starHomotopy (c i) (a i) (b i) (r₁ i) (r₂ i) (R₁ i) (R₂ i) q.1 q.2 := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 := contDiff_snd.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => a i q.2.1 := (h.contDiff_lower i).comp hs
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => b i q.2.1 := (h.contDiff_upper i).comp hs
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => starLogit (a i q.2.1) (b i q.2.1) (r₁ i q.2.1) :=
    (h.contDiff_starLogit hr i).1.comp hs
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => starLogit (a i q.2.1) (b i q.2.1) (r₂ i q.2.1) :=
    (h.contDiff_starLogit hr i).2.comp hs
  have H1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => starLogit (a i q.2.1) (b i q.2.1) (R₁ i q.2.1) :=
    (h.contDiff_starLogit hR i).1.comp hs
  have H2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => starLogit (a i q.2.1) (b i q.2.1) (R₂ i q.2.1) :=
    (h.contDiff_starLogit hR i).2.comp hs
  have hrad : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      radius ((1 - q.1) * starLogit (a i q.2.1) (b i q.2.1) (r₁ i q.2.1) +
          q.1 * starLogit (a i q.2.1) (b i q.2.1) (R₁ i q.2.1))
        ((1 - q.1) * starLogit (a i q.2.1) (b i q.2.1) (r₂ i q.2.1) +
          q.1 * starLogit (a i q.2.1) (b i q.2.1) (R₂ i q.2.1)) q.2.2 := by
    unfold radius
    fun_prop
  have hF : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      a i q.2.1 + (b i q.2.1 - a i q.2.1) * Real.sigmoid
        (radius ((1 - q.1) * starLogit (a i q.2.1) (b i q.2.1) (r₁ i q.2.1) +
            q.1 * starLogit (a i q.2.1) (b i q.2.1) (R₁ i q.2.1))
          ((1 - q.1) * starLogit (a i q.2.1) (b i q.2.1) (r₂ i q.2.1) +
            q.1 * starLogit (a i q.2.1) (b i q.2.1) (R₂ i q.2.1)) q.2.2) :=
    ha.add ((hb.sub ha).mul ((contDiff_sigmoid.of_le le_top).comp hrad))
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp hF).mul (contDiff_curve.comp hs))

end Family

end Skein.PlanarAnnuli
