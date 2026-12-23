/-
Annuli given in a chart of angle and radius as bands.
-/
import Canon.Lemmas.Skein.StarAnnuli
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Annuli in a chart of angle and radius

A *chart of angle and radius* is a map `(s, R) ↦ Φ (s, R)` of period `1` in the angle `s`, which
on an open region `a s < R < b s` is an injective immersion modulo the period.  Polar
coordinates about a point are the first example (`Skein.PlanarAnnuli.polarBand`); the
two-centre coordinates `(z - c₀) (z - c₁) = R · exp (2πis)` are another.  An annulus that crosses
every curve `s = const` of the chart once lies between two curves `R = r₁ s` and `R = r₂ s`.
This file sweeps out such annuli by bands, and joins two of them in the same region by a smooth
family of bands that stays in the region.  The chart may itself move with the time of the
family.

## Main definitions and statements

* `Skein.PlanarAnnuli.chartBand Φ F`: the band `(s, t) ↦ Φ (s, F (s, t))` with the radius `F`.
* `Skein.PlanarAnnuli.chartAnnulus Φ r₁ r₂`: the set of the points `Φ (s, R)` with
  `r₁ s ≤ R ≤ r₂ s`.
* `Skein.PlanarAnnuli.IsChartRegion Φ a b`: the charts `Φ i` are injective immersions modulo
  the period on the regions `a i s < R < b i s`, with disjoint images, at every time between
  `0` and `1`.
* `Skein.PlanarAnnuli.IsBandRadius a b F`: the radii `F i` of bands in the regions.
* `Skein.PlanarAnnuli.IsChartRegion.isBandFamily_chartBand`,
  `Skein.PlanarAnnuli.IsChartRegion.bandSet_chartBand`: the bands and what they sweep out.
* `Skein.PlanarAnnuli.chartHomotopy`: the family of bands joining two radii, with
  `Skein.PlanarAnnuli.IsChartRegion.isBandFamily_chartHomotopy` and
  `Skein.PlanarAnnuli.IsChartRegion.contDiff_chartHomotopy`.
* `Skein.PlanarAnnuli.radiusBand a b r₁ r₂`: the radius of the band between the curves
  `R = r₁ s` and `R = r₂ s`.
* `Skein.PlanarAnnuli.contDiffAt_of_forall_zero`: a continuous radius defined as the zero of a
  smooth function is smooth where the derivative of the function in the radius does not vanish.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.PlanarAnnuli

open CircleBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Bands in a chart -/

/-- The band `(s, t) ↦ Φ (s, F (s, t))` in the chart `Φ` of angle and radius, with the radius
`F`. -/
def chartBand (Φ : ℝ × ℝ → E) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E := Φ (p.1, F p)

/-- The annulus between the curves `R = r₁ s` and `R = r₂ s` of the chart `Φ` of angle and
radius: the set of the points `Φ (s, R)` with `r₁ s ≤ R ≤ r₂ s`. -/
def chartAnnulus (Φ : ℝ × ℝ → E) (r₁ r₂ : ℝ → ℝ) : Set E :=
  {w | ∃ s R : ℝ, r₁ s ≤ R ∧ R ≤ r₂ s ∧ w = Φ (s, R)}

/-- In polar coordinates about `c` the annulus between two curves is the star-shaped
annulus. -/
theorem chartAnnulus_polar (c : ℂ) (r₁ r₂ : ℝ → ℝ) :
    chartAnnulus (fun p : ℝ × ℝ => c + (p.2 : ℂ) * curve p.1) r₁ r₂ = starAnnulus c r₁ r₂ :=
  rfl

/-- The partial derivative of a smooth function of two variables in the second variable. -/
theorem hasDerivAt_snd {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => F (s, t)) (fderiv ℝ F (s, t) (0, 1)) t := by
  have hD : HasFDerivAt F (fderiv ℝ F (s, t)) (s, t) :=
    (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  have e0 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)
  exact HasFDerivAt.comp_hasDerivAt t hD e0

/-- The partial derivative in the second variable, from the derivative of the partial
function. -/
theorem fderiv_snd_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {s t d : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (s, t)) d t) : fderiv ℝ F (s, t) (0, 1) = d :=
  (hasDerivAt_snd hF s t).unique h

section Family

variable {n : ℕ} {Φ : Fin n → ℝ × ℝ × ℝ → E} {a b r₁ r₂ : Fin n → ℝ → ℝ}
  {F F₀ F₁ : Fin n → ℝ × ℝ → ℝ}

/-- The maps `Φ i`, functions of a time `u`, an angle `s` and a radius `R`, are *charts of
angle and radius on the regions* `a i s < R < b i s`: the bounds are smooth functions of the
angle; on the regions the maps are smooth and have period `1` in the angle, at every time; and
at every time between `0` and `1` they are immersions of the regions, injective modulo the
period, with pairwise disjoint images. -/
structure IsChartRegion (Φ : Fin n → ℝ × ℝ × ℝ → E) (a b : Fin n → ℝ → ℝ) : Prop where
  /-- The lower bounds are smooth. -/
  contDiff_lower : ∀ i, ContDiff ℝ ∞ (a i)
  /-- The upper bounds are smooth. -/
  contDiff_upper : ∀ i, ContDiff ℝ ∞ (b i)
  /-- The lower bounds are functions of the angle. -/
  periodic_lower : ∀ i s, a i (s + 1) = a i s
  /-- The upper bounds are functions of the angle. -/
  periodic_upper : ∀ i s, b i (s + 1) = b i s
  /-- The lower bounds are less than the upper bounds. -/
  lt : ∀ i s, a i s < b i s
  /-- The charts are smooth on the regions, jointly with the time. -/
  contDiffAt : ∀ i u s R, a i s < R → R < b i s → ContDiffAt ℝ ∞ (Φ i) (u, s, R)
  /-- The charts have period `1` in the angle. -/
  periodic : ∀ i u s R, a i s < R → R < b i s → Φ i (u, s + 1, R) = Φ i (u, s, R)
  /-- The charts are immersions of the regions. -/
  injective_fderiv : ∀ i u s R, u ∈ Icc (0 : ℝ) 1 → a i s < R → R < b i s →
    Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => Φ i (u, p)) (s, R))
  /-- The charts are injective on the regions modulo the period, with disjoint images. -/
  injective : ∀ i j u s s' R R', u ∈ Icc (0 : ℝ) 1 → a i s < R → R < b i s → a j s' < R' →
    R' < b j s' → Φ i (u, s, R) = Φ j (u, s', R') → i = j ∧ R = R' ∧ ∃ k : ℤ, s' = s + k

/-- Charts which do not depend on the time are charts of angle and radius on the regions as
soon as they are smooth immersions of the regions of period `1` in the angle, injective modulo
the period, with pairwise disjoint images. -/
theorem isChartRegion_of_static {Ψ : Fin n → ℝ × ℝ → E}
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (pa : ∀ i s, a i (s + 1) = a i s) (pb : ∀ i s, b i (s + 1) = b i s)
    (hab : ∀ i s, a i s < b i s)
    (hΨ : ∀ i s R, a i s < R → R < b i s → ContDiffAt ℝ ∞ (Ψ i) (s, R))
    (hper : ∀ i s R, a i s < R → R < b i s → Ψ i (s + 1, R) = Ψ i (s, R))
    (hd : ∀ i s R, a i s < R → R < b i s → Function.Injective (fderiv ℝ (Ψ i) (s, R)))
    (hinj : ∀ i j s s' R R', a i s < R → R < b i s → a j s' < R' → R' < b j s' →
      Ψ i (s, R) = Ψ j (s', R') → i = j ∧ R = R' ∧ ∃ k : ℤ, s' = s + k) :
    IsChartRegion (fun i (q : ℝ × ℝ × ℝ) => Ψ i q.2) a b where
  contDiff_lower := ha
  contDiff_upper := hb
  periodic_lower := pa
  periodic_upper := pb
  lt := hab
  contDiffAt i u s R h1 h2 :=
    ContDiffAt.comp (u, s, R) (hΨ i s R h1 h2 : ContDiffAt ℝ ∞ (Ψ i) (u, s, R).2)
      contDiffAt_snd
  periodic i _ s R h1 h2 := hper i s R h1 h2
  injective_fderiv i _ s R _ h1 h2 := hd i s R h1 h2
  injective i j _ s s' R R' _ h1 h2 h1' h2' e := hinj i j s s' R R' h1 h2 h1' h2' e

/-- The functions `F i` are *radii of bands in the regions* `a i s < R < b i s`: they are
smooth functions of the two parameters of a band, of period `1` in the first, all their values
lie in the regions, and on the strip they increase in the second parameter, with positive
derivative. -/
structure IsBandRadius (a b : Fin n → ℝ → ℝ) (F : Fin n → ℝ × ℝ → ℝ) : Prop where
  /-- The radii are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (F i)
  /-- The radii have period `1` in the first parameter. -/
  periodic : ∀ i s t, F i (s + 1, t) = F i (s, t)
  /-- The radii are more than the lower bounds. -/
  lower_lt : ∀ i s t, a i s < F i (s, t)
  /-- The radii are less than the upper bounds. -/
  lt_upper : ∀ i s t, F i (s, t) < b i s
  /-- On the strip the radii increase in the second parameter. -/
  deriv_pos : ∀ i s t, |t| ≤ 1 → 0 < fderiv ℝ (F i) (s, t) (0, 1)

/-- On the strip the radius of a band increases strictly in the second parameter. -/
theorem IsBandRadius.lt (hF : IsBandRadius a b F) (i : Fin n) (s : ℝ) {t t' : ℝ}
    (ht : -1 ≤ t) (h : t < t') (ht' : t' ≤ 1) : F i (s, t) < F i (s, t') := by
  have hc : ContinuousOn (fun t : ℝ => F i (s, t)) (Icc (-1) 1) :=
    ((hF.contDiff i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hmono : StrictMonoOn (fun t : ℝ => F i (s, t)) (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_snd (hF.contDiff i) s x).deriv]
    exact hF.deriv_pos i s x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  exact hmono ⟨ht, h.le.trans ht'⟩ ⟨ht.trans h.le, ht'⟩ h

/-- On the strip the radius of a band increases in the second parameter. -/
theorem IsBandRadius.le (hF : IsBandRadius a b F) (i : Fin n) (s : ℝ) {t t' : ℝ}
    (ht : -1 ≤ t) (h : t ≤ t') (ht' : t' ≤ 1) : F i (s, t) ≤ F i (s, t') := by
  rcases eq_or_lt_of_le h with h' | h'
  · rw [h']
  · exact (hF.lt i s ht h' ht').le

/-- On the strip the radius of a band is injective in the second parameter. -/
theorem IsBandRadius.inj (hF : IsBandRadius a b F) (i : Fin n) (s : ℝ) {t t' : ℝ}
    (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (h : F i (s, t) = F i (s, t')) : t = t' := by
  rcases lt_trichotomy t t' with h' | h' | h'
  · exact absurd h (hF.lt i s (abs_le.1 ht).1 h' (abs_le.1 ht').2).ne
  · exact h'
  · exact absurd h (hF.lt i s (abs_le.1 ht').1 h' (abs_le.1 ht).2).ne'

/-- The radius of a band does not change when the first parameter is moved by an integer. -/
theorem IsBandRadius.apply_add_intCast (hF : IsBandRadius a b F) (i : Fin n) (s t : ℝ)
    (k : ℤ) : F i (s + k, t) = F i (s, t) :=
  apply_add_intCast_of_periodic (hF.periodic i) s t k

/-- **Bands in a chart.**  In charts of angle and radius on regions, at a time between `0` and
`1`, the bands with radii in the regions form a family of bands. -/
theorem IsChartRegion.isBandFamily_chartBand (h : IsChartRegion Φ a b)
    (hF : IsBandRadius a b F) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily 𝓘(ℝ, E) fun i => chartBand (fun p : ℝ × ℝ => Φ i (u, p)) (F i) := by
  have hin : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((u, p.1, F i p) : ℝ × ℝ × ℝ) := fun i =>
    contDiff_const.prodMk (contDiff_fst.prodMk (hF.contDiff i))
  have hin' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, F i p) : ℝ × ℝ) := fun i =>
    contDiff_fst.prodMk (hF.contDiff i)
  refine isBandFamily_iff_fderiv.2 ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' e => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    exact ContDiffAt.comp p
      (h.contDiffAt i u p.1 (F i p) (hF.lower_lt i p.1 p.2) (hF.lt_upper i p.1 p.2))
      (hin i).contDiffAt
  · show Φ i (u, s + 1, F i (s + 1, t)) = Φ i (u, s, F i (s, t))
    rw [hF.periodic i s t]
    exact h.periodic i u s _ (hF.lower_lt i s t) (hF.lt_upper i s t)
  · have h1 := hF.lower_lt i s t
    have h2 := hF.lt_upper i s t
    have hΦ : DifferentiableAt ℝ (fun q : ℝ × ℝ => Φ i (u, q)) (s, F i (s, t)) :=
      (ContDiffAt.comp (s, F i (s, t)) (h.contDiffAt i u s _ h1 h2)
        (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
    have hι : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, F i p) : ℝ × ℝ))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (F i) (s, t))) (s, t) :=
      hasFDerivAt_fst.prodMk
        ((hF.contDiff i).differentiable (by simp)).differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (chartBand (fun p : ℝ × ℝ => Φ i (u, p)) (F i))
        ((fderiv ℝ (fun q : ℝ × ℝ => Φ i (u, q)) (s, F i (s, t))).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (F i) (s, t)))) (s, t) :=
      HasFDerivAt.comp (g := fun q : ℝ × ℝ => Φ i (u, q))
        (f := fun p : ℝ × ℝ => ((p.1, F i p) : ℝ × ℝ)) (s, t) hΦ.hasFDerivAt hι
    rw [hcomp.fderiv]
    refine (h.injective_fderiv i u s _ hu h1 h2).comp ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : v.1 = 0 := congrArg Prod.fst hv
    have hv2 : fderiv ℝ (F i) (s, t) v = 0 := congrArg Prod.snd hv
    have hv' : v = v.2 • ((0, 1) : ℝ × ℝ) := by
      ext
      · simpa using hv1
      · simp
    rw [hv', map_smul, smul_eq_mul] at hv2
    have hv2' : v.2 = 0 :=
      (mul_eq_zero.1 hv2).resolve_right (hF.deriv_pos i s t ht).ne'
    exact Prod.ext hv1 hv2'
  · obtain ⟨hij, hR, k, hk⟩ := h.injective i j u s s' _ _ hu (hF.lower_lt i s t)
      (hF.lt_upper i s t) (hF.lower_lt j s' t') (hF.lt_upper j s' t') e
    subst hij
    refine ⟨rfl, hF.inj i s ht ht' ?_, k, hk⟩
    rw [hR, hk, hF.apply_add_intCast]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The bands in a chart sweep out the annuli between the curves of their radii at `t = -1`
and at `t = 1`. -/
theorem IsBandRadius.bandSet_chartBand (hF : IsBandRadius a b F) (Ψ : Fin n → ℝ × ℝ → E) :
    bandSet (fun i => chartBand (Ψ i) (F i)) =
      ⋃ i, chartAnnulus (Ψ i) (fun s => F i (s, -1)) fun s => F i (s, 1) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, F i (s, t), hF.le i s le_rfl (abs_le.1 ht).1 (abs_le.1 ht).2,
      hF.le i s (abs_le.1 ht).1 (abs_le.1 ht).2 le_rfl, rfl⟩
  · rintro ⟨i, s, R, h1, h2, rfl⟩
    have hc : ContinuousOn (fun t : ℝ => F i (s, t)) (Icc (-1) 1) :=
      ((hF.contDiff i).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨t, ht, hR⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc ⟨h1, h2⟩
    refine ⟨i, s, t, abs_le.2 ht, ?_⟩
    have hR' : F i (s, t) = R := hR
    show Ψ i (s, F i (s, t)) = Ψ i (s, R)
    rw [hR']

/-! ### Joining two radii -/

/-- The radius joining the radius `F₀` (at `u = 0`) to the radius `F₁` (at `u = 1`) between the
bounds `a < b`: the coordinates of the two radii, read through the sigmoid, are interpolated.
All its values lie strictly between the bounds, for every `u`. -/
def interRadius (a b : ℝ → ℝ) (F₀ F₁ : ℝ × ℝ → ℝ) (u : ℝ) (p : ℝ × ℝ) : ℝ :=
  a p.1 + (b p.1 - a p.1) * Real.sigmoid
    ((1 - u) * starLogit (a p.1) (b p.1) (F₀ p) + u * starLogit (a p.1) (b p.1) (F₁ p))

/-- The joining radius lies strictly between the bounds. -/
theorem interRadius_mem {a b : ℝ → ℝ} (F₀ F₁ : ℝ × ℝ → ℝ) (u : ℝ) {p : ℝ × ℝ}
    (hab : a p.1 < b p.1) :
    a p.1 < interRadius a b F₀ F₁ u p ∧ interRadius a b F₀ F₁ u p < b p.1 := by
  have h0 := Real.sigmoid_pos
    ((1 - u) * starLogit (a p.1) (b p.1) (F₀ p) + u * starLogit (a p.1) (b p.1) (F₁ p))
  have h1 := Real.sigmoid_lt_one
    ((1 - u) * starLogit (a p.1) (b p.1) (F₀ p) + u * starLogit (a p.1) (b p.1) (F₁ p))
  have hpos : 0 < b p.1 - a p.1 := sub_pos.2 hab
  unfold interRadius
  constructor <;> nlinarith

/-- The joining radius starts at the first radius. -/
theorem interRadius_zero {a b : ℝ → ℝ} {F₀ : ℝ × ℝ → ℝ} (F₁ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (h1 : a p.1 < F₀ p) (h2 : F₀ p < b p.1) : interRadius a b F₀ F₁ 0 p = F₀ p := by
  simp only [interRadius, sub_zero, one_mul, zero_mul, add_zero]
  exact add_mul_sigmoid_starLogit h1 h2

/-- The joining radius ends at the second radius. -/
theorem interRadius_one {a b : ℝ → ℝ} (F₀ : ℝ × ℝ → ℝ) {F₁ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h1 : a p.1 < F₁ p) (h2 : F₁ p < b p.1) : interRadius a b F₀ F₁ 1 p = F₁ p := by
  simp only [interRadius, sub_self, one_mul, zero_mul, zero_add]
  exact add_mul_sigmoid_starLogit h1 h2

/-- The coordinate of a smooth radius of two parameters between smooth bounds is smooth. -/
theorem contDiff_starLogit_comp {a b : ℝ → ℝ} {F : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hF : ContDiff ℝ ∞ F)
    (h : ∀ p : ℝ × ℝ, a p.1 < F p ∧ F p < b p.1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => starLogit (a p.1) (b p.1) (F p) := by
  have ha' : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 := ha.comp contDiff_fst
  have hb' : ContDiff ℝ ∞ fun p : ℝ × ℝ => b p.1 := hb.comp contDiff_fst
  unfold starLogit
  refine ContDiff.log ((hF.sub ha').div (hb'.sub hF) fun p => (sub_pos.2 (h p).2).ne')
    fun p => ?_
  exact (div_pos (sub_pos.2 (h p).1) (sub_pos.2 (h p).2)).ne'

/-- The joining radius depends smoothly on the time and the two parameters. -/
theorem contDiff_interRadius {a b : ℝ → ℝ} {F₀ F₁ : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (h₀ : ∀ p : ℝ × ℝ, a p.1 < F₀ p ∧ F₀ p < b p.1)
    (h₁ : ∀ p : ℝ × ℝ, a p.1 < F₁ p ∧ F₁ p < b p.1) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => interRadius a b F₀ F₁ q.1 q.2 := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 := contDiff_fst
  have ha' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => a q.2.1 := ha.comp hs
  have hb' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => b q.2.1 := hb.comp hs
  have e0 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => starLogit (a q.2.1) (b q.2.1) (F₀ q.2) :=
    (contDiff_starLogit_comp ha hb hF₀ h₀).comp contDiff_snd
  have e1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => starLogit (a q.2.1) (b q.2.1) (F₁ q.2) :=
    (contDiff_starLogit_comp ha hb hF₁ h₁).comp contDiff_snd
  exact ha'.add ((hb'.sub ha').mul ((contDiff_sigmoid.of_le le_top).comp
    (((contDiff_const.sub hu).mul e0).add (hu.mul e1))))

/-- The derivative in the second parameter of the coordinate of a radius. -/
theorem hasDerivAt_starLogit_snd {a b : ℝ → ℝ} {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {s t : ℝ} (h1 : a s < F (s, t)) (h2 : F (s, t) < b s) :
    HasDerivAt (fun t : ℝ => starLogit (a s) (b s) (F (s, t)))
      (fderiv ℝ F (s, t) (0, 1) * ((b s - a s) / ((F (s, t) - a s) * (b s - F (s, t))))) t := by
  have hd := hasDerivAt_snd hF s t
  have hra : 0 < F (s, t) - a s := sub_pos.2 h1
  have hbr : 0 < b s - F (s, t) := sub_pos.2 h2
  have e1 : HasDerivAt (fun t : ℝ => (F (s, t) - a s) / (b s - F (s, t)))
      ((fderiv ℝ F (s, t) (0, 1) * (b s - F (s, t)) -
        (F (s, t) - a s) * -fderiv ℝ F (s, t) (0, 1)) / (b s - F (s, t)) ^ 2) t :=
    (hd.sub_const (a s)).div (hd.const_sub (b s)) hbr.ne'
  have e2 := e1.log (div_pos hra hbr).ne'
  unfold starLogit
  convert e2 using 1
  field_simp
  ring

/-- The derivative of the joining radius in the second parameter. -/
theorem hasDerivAt_interRadius_snd {a b : ℝ → ℝ} {F₀ F₁ : ℝ × ℝ → ℝ} (hF₀ : ContDiff ℝ ∞ F₀)
    (hF₁ : ContDiff ℝ ∞ F₁) (u : ℝ) {s t : ℝ} (h₀ : a s < F₀ (s, t) ∧ F₀ (s, t) < b s)
    (h₁ : a s < F₁ (s, t) ∧ F₁ (s, t) < b s) :
    HasDerivAt (fun t : ℝ => interRadius a b F₀ F₁ u (s, t))
      ((b s - a s) * (Real.sigmoid ((1 - u) * starLogit (a s) (b s) (F₀ (s, t)) +
          u * starLogit (a s) (b s) (F₁ (s, t))) *
        (1 - Real.sigmoid ((1 - u) * starLogit (a s) (b s) (F₀ (s, t)) +
          u * starLogit (a s) (b s) (F₁ (s, t)))) *
        ((1 - u) * (fderiv ℝ F₀ (s, t) (0, 1) *
            ((b s - a s) / ((F₀ (s, t) - a s) * (b s - F₀ (s, t))))) +
          u * (fderiv ℝ F₁ (s, t) (0, 1) *
            ((b s - a s) / ((F₁ (s, t) - a s) * (b s - F₁ (s, t)))))))) t := by
  have e0 := (hasDerivAt_starLogit_snd hF₀ h₀.1 h₀.2).const_mul (1 - u)
  have e1 := (hasDerivAt_starLogit_snd hF₁ h₁.1 h₁.2).const_mul u
  have e2 := (Real.hasDerivAt_sigmoid _).comp t (e0.add e1)
  exact (e2.const_mul (b s - a s)).const_add (a s)

/-- **The joining radius is the radius of a band** at every time between `0` and `1`. -/
theorem IsChartRegion.isBandRadius_interRadius (h : IsChartRegion Φ a b)
    (hF₀ : IsBandRadius a b F₀) (hF₁ : IsBandRadius a b F₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandRadius a b fun i => interRadius (a i) (b i) (F₀ i) (F₁ i) u where
  contDiff i :=
    (contDiff_interRadius (h.contDiff_lower i) (h.contDiff_upper i) (hF₀.contDiff i)
      (hF₁.contDiff i) (fun p => ⟨hF₀.lower_lt i p.1 p.2, hF₀.lt_upper i p.1 p.2⟩)
      fun p => ⟨hF₁.lower_lt i p.1 p.2, hF₁.lt_upper i p.1 p.2⟩).comp
      (contDiff_const.prodMk contDiff_id)
  periodic i s t := by
    simp only [interRadius, h.periodic_lower, h.periodic_upper, hF₀.periodic, hF₁.periodic]
  lower_lt i s t := (interRadius_mem (F₀ i) (F₁ i) u (p := (s, t)) (h.lt i s)).1
  lt_upper i s t := (interRadius_mem (F₀ i) (F₁ i) u (p := (s, t)) (h.lt i s)).2
  deriv_pos i s t ht := by
    have hc : ContDiff ℝ ∞ (interRadius (a i) (b i) (F₀ i) (F₁ i) u) :=
      (contDiff_interRadius (h.contDiff_lower i) (h.contDiff_upper i) (hF₀.contDiff i)
        (hF₁.contDiff i) (fun p => ⟨hF₀.lower_lt i p.1 p.2, hF₀.lt_upper i p.1 p.2⟩)
        fun p => ⟨hF₁.lower_lt i p.1 p.2, hF₁.lt_upper i p.1 p.2⟩).comp
        (contDiff_const.prodMk contDiff_id)
    have h₀ := hF₀.lower_lt i s t
    have h₀' := hF₀.lt_upper i s t
    have h₁ := hF₁.lower_lt i s t
    have h₁' := hF₁.lt_upper i s t
    rw [fderiv_snd_eq hc (hasDerivAt_interRadius_snd (hF₀.contDiff i) (hF₁.contDiff i) u
      ⟨h₀, h₀'⟩ ⟨h₁, h₁'⟩)]
    have hab : 0 < b i s - a i s := sub_pos.2 (h.lt i s)
    have hσ0 := Real.sigmoid_pos ((1 - u) * starLogit (a i s) (b i s) (F₀ i (s, t)) +
      u * starLogit (a i s) (b i s) (F₁ i (s, t)))
    have hσ1 := Real.sigmoid_lt_one ((1 - u) * starLogit (a i s) (b i s) (F₀ i (s, t)) +
      u * starLogit (a i s) (b i s) (F₁ i (s, t)))
    have hd₀ : 0 < fderiv ℝ (F₀ i) (s, t) (0, 1) *
        ((b i s - a i s) / ((F₀ i (s, t) - a i s) * (b i s - F₀ i (s, t)))) :=
      mul_pos (hF₀.deriv_pos i s t ht)
        (div_pos hab (mul_pos (sub_pos.2 h₀) (sub_pos.2 h₀')))
    have hd₁ : 0 < fderiv ℝ (F₁ i) (s, t) (0, 1) *
        ((b i s - a i s) / ((F₁ i (s, t) - a i s) * (b i s - F₁ i (s, t)))) :=
      mul_pos (hF₁.deriv_pos i s t ht)
        (div_pos hab (mul_pos (sub_pos.2 h₁) (sub_pos.2 h₁')))
    have hsum : 0 < (1 - u) * (fderiv ℝ (F₀ i) (s, t) (0, 1) *
          ((b i s - a i s) / ((F₀ i (s, t) - a i s) * (b i s - F₀ i (s, t))))) +
        u * (fderiv ℝ (F₁ i) (s, t) (0, 1) *
          ((b i s - a i s) / ((F₁ i (s, t) - a i s) * (b i s - F₁ i (s, t))))) := by
      obtain ⟨hu0, hu1⟩ := hu
      rcases le_or_gt u (1 / 2) with hu' | hu'
      · have e1 := mul_pos (by linarith : 0 < 1 - u) hd₀
        have e2 := mul_nonneg hu0 hd₁.le
        linarith
      · have e1 := mul_nonneg (by linarith : 0 ≤ 1 - u) hd₀.le
        have e2 := mul_pos (by linarith : 0 < u) hd₁
        linarith
    have h4 : 0 < 1 - Real.sigmoid ((1 - u) * starLogit (a i s) (b i s) (F₀ i (s, t)) +
      u * starLogit (a i s) (b i s) (F₁ i (s, t))) := sub_pos.2 hσ1
    positivity

/-- The bands joining, in a chart of angle and radius which may move with the time `u`, the
band of radius `F₀` at the time `0` to the band of radius `F₁` at the time `1`.  All values lie
in the region `a < R < b` of the chart, for every time. -/
def chartHomotopy (Φ : ℝ × ℝ × ℝ → E) (a b : ℝ → ℝ) (F₀ F₁ : ℝ × ℝ → ℝ) (u : ℝ)
    (p : ℝ × ℝ) : E :=
  Φ (u, p.1, interRadius a b F₀ F₁ u p)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every value of the joining bands is a value of the chart on the region. -/
theorem exists_chartHomotopy_eq (Φ : ℝ × ℝ × ℝ → E) {a b : ℝ → ℝ} (F₀ F₁ : ℝ × ℝ → ℝ)
    (hab : ∀ s, a s < b s) (u : ℝ) (p : ℝ × ℝ) :
    ∃ R : ℝ, a p.1 < R ∧ R < b p.1 ∧ chartHomotopy Φ a b F₀ F₁ u p = Φ (u, p.1, R) :=
  ⟨_, (interRadius_mem F₀ F₁ u (hab p.1)).1, (interRadius_mem F₀ F₁ u (hab p.1)).2, rfl⟩

/-- **The joining bands form a family of bands** at every time between `0` and `1`. -/
theorem IsChartRegion.isBandFamily_chartHomotopy (h : IsChartRegion Φ a b)
    (hF₀ : IsBandRadius a b F₀) (hF₁ : IsBandRadius a b F₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily 𝓘(ℝ, E) fun i => chartHomotopy (Φ i) (a i) (b i) (F₀ i) (F₁ i) u :=
  h.isBandFamily_chartBand (h.isBandRadius_interRadius hF₀ hF₁ hu) hu

/-- The joining bands depend smoothly on the time and the two parameters. -/
theorem IsChartRegion.contDiff_chartHomotopy (h : IsChartRegion Φ a b)
    (hF₀ : IsBandRadius a b F₀) (hF₁ : IsBandRadius a b F₁) (i : Fin n) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      chartHomotopy (Φ i) (a i) (b i) (F₀ i) (F₁ i) q.1 q.2 := by
  have hR := contDiff_interRadius (h.contDiff_lower i) (h.contDiff_upper i) (hF₀.contDiff i)
    (hF₁.contDiff i) (fun p => ⟨hF₀.lower_lt i p.1 p.2, hF₀.lt_upper i p.1 p.2⟩)
    fun p => ⟨hF₁.lower_lt i p.1 p.2, hF₁.lt_upper i p.1 p.2⟩
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      ((q.1, q.2.1, interRadius (a i) (b i) (F₀ i) (F₁ i) q.1 q.2) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk hR)
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  exact ContDiffAt.comp q
    (h.contDiffAt i q.1 q.2.1 _ (interRadius_mem (F₀ i) (F₁ i) q.1 (h.lt i q.2.1)).1
      (interRadius_mem (F₀ i) (F₁ i) q.1 (h.lt i q.2.1)).2) hin.contDiffAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At the time `0` the joining bands sweep out the annuli of the first radii, in the charts at
the time `0`. -/
theorem IsBandRadius.bandSet_chartHomotopy_zero (hF₀ : IsBandRadius a b F₀)
    (Φ : Fin n → ℝ × ℝ × ℝ → E) (F₁ : Fin n → ℝ × ℝ → ℝ) :
    bandSet (fun i => chartHomotopy (Φ i) (a i) (b i) (F₀ i) (F₁ i) 0) =
      ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (0, p)) (fun s => F₀ i (s, -1))
        fun s => F₀ i (s, 1) := by
  rw [← hF₀.bandSet_chartBand]
  congr 1
  funext i p
  show Φ i (0, p.1, interRadius (a i) (b i) (F₀ i) (F₁ i) 0 p) = Φ i (0, p.1, F₀ i p)
  rw [interRadius_zero (F₁ i) (hF₀.lower_lt i p.1 p.2) (hF₀.lt_upper i p.1 p.2)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At the time `1` the joining bands sweep out the annuli of the second radii, in the charts
at the time `1`. -/
theorem IsBandRadius.bandSet_chartHomotopy_one (hF₁ : IsBandRadius a b F₁)
    (Φ : Fin n → ℝ × ℝ × ℝ → E) (F₀ : Fin n → ℝ × ℝ → ℝ) :
    bandSet (fun i => chartHomotopy (Φ i) (a i) (b i) (F₀ i) (F₁ i) 1) =
      ⋃ i, chartAnnulus (fun p : ℝ × ℝ => Φ i (1, p)) (fun s => F₁ i (s, -1))
        fun s => F₁ i (s, 1) := by
  rw [← hF₁.bandSet_chartBand]
  congr 1
  funext i p
  show Φ i (1, p.1, interRadius (a i) (b i) (F₀ i) (F₁ i) 1 p) = Φ i (1, p.1, F₁ i p)
  rw [interRadius_one (F₀ i) (hF₁.lower_lt i p.1 p.2) (hF₁.lt_upper i p.1 p.2)]

/-! ### The band between two curves -/

/-- The radius of the band between the curves `R = r₁ s` and `R = r₂ s` of a chart of angle and
radius, with all its values in the region `a < R < b`. -/
def radiusBand (a b r₁ r₂ : ℝ → ℝ) : ℝ × ℝ → ℝ :=
  sigmoidRadius a b (fun s => starLogit (a s) (b s) (r₁ s))
    fun s => starLogit (a s) (b s) (r₂ s)

/-- The radius of the band between two curves is the first curve at `t = -1`. -/
theorem radiusBand_neg_one {a b r₁ : ℝ → ℝ} (r₂ : ℝ → ℝ) {s : ℝ} (h1 : a s < r₁ s)
    (h2 : r₁ s < b s) : radiusBand a b r₁ r₂ (s, -1) = r₁ s := by
  rw [radiusBand, sigmoidRadius_neg_one]
  exact add_mul_sigmoid_starLogit h1 h2

/-- The radius of the band between two curves is the second curve at `t = 1`. -/
theorem radiusBand_one {a b r₂ : ℝ → ℝ} (r₁ : ℝ → ℝ) {s : ℝ} (h1 : a s < r₂ s)
    (h2 : r₂ s < b s) : radiusBand a b r₁ r₂ (s, 1) = r₂ s := by
  rw [radiusBand, sigmoidRadius_one]
  exact add_mul_sigmoid_starLogit h1 h2

/-- **The band between two curves.**  In regions with smooth bounds, the radii of the bands
between curves `R = r₁ i s` and `R = r₂ i s` in the regions are radii of bands. -/
theorem isBandRadius_radiusBand (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (pa : ∀ i s, a i (s + 1) = a i s) (pb : ∀ i s, b i (s + 1) = b i s)
    (hr : IsStarRadii a b r₁ r₂) :
    IsBandRadius a b fun i => radiusBand (a i) (b i) (r₁ i) (r₂ i) := by
  have hab : ∀ i s, a i s < b i s := fun i s =>
    (hr.lower_lt i s).trans ((hr.lt i s).trans (hr.lt_upper i s))
  have h1 : ∀ i, ContDiff ℝ ∞ fun s => starLogit (a i s) (b i s) (r₁ i s) := fun i =>
    contDiff_starLogit (ha i) (hb i) (hr.contDiff_inner i) fun s =>
      ⟨hr.lower_lt i s, (hr.lt i s).trans (hr.lt_upper i s)⟩
  have h2 : ∀ i, ContDiff ℝ ∞ fun s => starLogit (a i s) (b i s) (r₂ i s) := fun i =>
    contDiff_starLogit (ha i) (hb i) (hr.contDiff_outer i) fun s =>
      ⟨(hr.lower_lt i s).trans (hr.lt i s), hr.lt_upper i s⟩
  have hℓ : ∀ i s, starLogit (a i s) (b i s) (r₁ i s) < starLogit (a i s) (b i s) (r₂ i s) :=
    fun i s => starLogit_lt (hr.lower_lt i s) (hr.lt i s) (hr.lt_upper i s)
  refine ⟨fun i => contDiff_sigmoidRadius (ha i) (hb i) (h1 i) (h2 i), fun i s t => ?_,
    fun i s t => (sigmoidRadius_mem (hab i s) t).1, fun i s t => (sigmoidRadius_mem (hab i s) t).2,
    fun i s t _ => ?_⟩
  · simp only [radiusBand, sigmoidRadius, pa, pb, hr.periodic_inner, hr.periodic_outer]
  · rw [radiusBand, fderiv_snd_eq (contDiff_sigmoidRadius (ha i) (hb i) (h1 i) (h2 i))
      (hasDerivAt_sigmoidRadius_snd (a i) (b i) _ _ s t)]
    have h0 := Real.sigmoid_pos (radius (starLogit (a i s) (b i s) (r₁ i s))
      (starLogit (a i s) (b i s) (r₂ i s)) t)
    have h1' := Real.sigmoid_lt_one (radius (starLogit (a i s) (b i s) (r₁ i s))
      (starLogit (a i s) (b i s) (r₂ i s)) t)
    have h2' : 0 < (starLogit (a i s) (b i s) (r₂ i s) -
        starLogit (a i s) (b i s) (r₁ i s)) / 2 := by linarith [hℓ i s]
    have h3 : 0 < b i s - a i s := sub_pos.2 (hab i s)
    have h4 : 0 < 1 - Real.sigmoid (radius (starLogit (a i s) (b i s) (r₁ i s))
      (starLogit (a i s) (b i s) (r₂ i s)) t) := sub_pos.2 h1'
    positivity

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The bands between two curves of a chart sweep out the annuli between the curves. -/
theorem IsStarRadii.bandSet_chartBand (hr : IsStarRadii a b r₁ r₂)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (pa : ∀ i s, a i (s + 1) = a i s) (pb : ∀ i s, b i (s + 1) = b i s)
    (Ψ : Fin n → ℝ × ℝ → E) :
    bandSet (fun i => chartBand (Ψ i) (radiusBand (a i) (b i) (r₁ i) (r₂ i))) =
      ⋃ i, chartAnnulus (Ψ i) (r₁ i) (r₂ i) := by
  rw [(isBandRadius_radiusBand ha hb pa pb hr).bandSet_chartBand]
  refine iUnion_congr fun i => ?_
  congr 1
  · funext s
    exact radiusBand_neg_one _ (hr.lower_lt i s) ((hr.lt i s).trans (hr.lt_upper i s))
  · funext s
    exact radiusBand_one _ ((hr.lower_lt i s).trans (hr.lt i s)) (hr.lt_upper i s)

end Family

/-! ### Radii defined as the zeros of a function -/

/-- **A continuous zero of a smooth function is smooth where the derivative in the radius does
not vanish.**  Let `G` be smooth at `(s₀, r s₀)` with a non-zero derivative in the second
variable there.  If `r` is continuous at `s₀` and `r s` is a zero of `G (s, ·)` for the `s` near
`s₀`, then `r` is smooth at `s₀`. -/
theorem contDiffAt_of_forall_zero {G : ℝ × ℝ → ℝ} {r : ℝ → ℝ} {s₀ : ℝ}
    (hG : ContDiffAt ℝ ∞ G (s₀, r s₀)) (hd : fderiv ℝ G (s₀, r s₀) (0, 1) ≠ 0)
    (hr : ContinuousAt r s₀) (hzero : ∀ᶠ s in 𝓝 s₀, G (s, r s) = 0) :
    ContDiffAt ℝ ∞ r s₀ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : (fderiv ℝ G (s₀, r s₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hd), ?_⟩
    ext
    simp [ContinuousLinearMap.inr]
  have hz0 : G (s₀, r s₀) = 0 := hzero.self_of_nhds
  have hev := hG.eventually_apply_eq_iff_implicitFunction hn hinv
  have htend : Tendsto (fun s => ((s, r s) : ℝ × ℝ)) (𝓝 s₀) (𝓝 (s₀, r s₀)) :=
    (continuousAt_id.prodMk hr).tendsto
  have hev' : ∀ᶠ s in 𝓝 s₀, hG.implicitFunction hn hinv s = r s := by
    filter_upwards [htend.eventually hev, hzero] with s h1 h2
    exact h1.1 (by rw [h2, hz0])
  exact (hG.contDiffAt_implicitFunction hn hinv).congr_of_eventuallyEq
    (hev'.mono fun s hs => hs.symm)

end Skein.PlanarAnnuli
