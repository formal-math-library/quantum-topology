/-
The slide lemma for strips whose cross-sections are not horizontal.
-/
import Canon.Lemmas.Skein.Curl.Slide
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# The slide lemma without horizontality

The lift-and-slide lemma `Skein.StripSlide.stripIsotopic_slide` asks that the transverse
derivative of the strip along its core be horizontal.  Here this hypothesis is removed: only the
plan of the transverse derivative matters, and it has to lie on the left of the plan of the core.

## Main definitions

* `Skein.KCF.levelStrip`: the strips `P (t, s) - r s ν(t) e₃`, where `ν(t)` is the vertical
  component of the transverse derivative of `P` at the point `(t, 0)` of the core.  They have the
  core of `P`, and the last one has a horizontal transverse derivative along the core.

## Main results

* `Skein.KCF.stripIsotopic_slide'`: the lift-and-slide lemma without horizontality.
* `Skein.KCF.stripIsotopic_flat_of_plan`: a strip whose core has an injective plan, never runs
  due `-x`, and has the transverse direction on its left, is joined to the flat strip.
* `Skein.KCF.exists_heading`: a smooth plane curve with nowhere vanishing velocity, which is
  `(1, 0)` for `t ≤ -2`, has a smooth heading which vanishes for `t ≤ -2`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery Skein.StripSlide

variable {P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ψ θ : ℝ → ℝ} {e : ℝ}

/-! ### Levelling the transverse derivative -/

/-- The strip `P` with the vertical component of its transverse derivative along the core removed
in the proportion `r`: the point `P (t, s)` is moved down by `r s ν(t)`, where `ν(t)` is the
third coordinate of the derivative of `P` at `(t, 0)` in the direction `(0, 1)`. -/
def levelStrip (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (q : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[P q 0, P q 1, P q 2 - r * (q.2 * fderiv ℝ P (q.1, 0) (0, 1) 2)]

/-- The coordinates of the transverse derivative of a smooth strip along its core are smooth. -/
theorem contDiff_transverse (hP : ContDiff ℝ ∞ P) (k : Fin 3) :
    ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ P (t, 0) (0, 1) k := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ P) := hP.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ P (t, 0) (0, 1) :=
    (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  exact contDiff_euclidean.1 h2 k

/-- The levelled strips depend smoothly on the parameter and on the point. -/
theorem contDiff_levelStrip (hP : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => levelStrip P p.1 p.2 := by
  have hc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => P p.2 k := fun k =>
    contDiff_euclidean.1 (hP.comp contDiff_snd) k
  have hν : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => fderiv ℝ P (p.2.1, 0) (0, 1) 2 :=
    (contDiff_transverse hP 2).comp (contDiff_fst.comp contDiff_snd)
  exact contDiff_vec (hc 0) (hc 1)
    ((hc 2).sub (contDiff_fst.mul ((contDiff_snd.comp contDiff_snd).mul hν)))

/-- The levelled strips have the core of `P`. -/
theorem levelStrip_core (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (r t : ℝ) :
    levelStrip P r (t, 0) = P (t, 0) := by
  ext k
  fin_cases k <;> simp [levelStrip]

/-- The first of the levelled strips is `P`. -/
theorem levelStrip_zero (P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : levelStrip P 0 = P := by
  funext q
  ext k
  fin_cases k <;> simp [levelStrip]

/-- Where the strip is flat, its transverse derivative along the core is horizontal. -/
theorem transverse_eq_zero_of_flat (hP : ContDiff ℝ ∞ P)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0]) {t : ℝ} (ht : 2 ≤ |t|) :
    fderiv ℝ P (t, 0) (0, 1) 2 = 0 := by
  have h1 := hasDerivAt_snd_coord (hP.differentiable (by simp) (t, 0)) 2
  have h2 : (fun σ => P (t, σ) 2) = fun _ => (0 : ℝ) := by
    funext σ
    simp [hflat t σ ht]
  rw [h2] at h1
  exact h1.unique (hasDerivAt_const 0 0)

/-- Where the strip is flat, the levelled strips are the flat strip. -/
theorem levelStrip_flat (hP : ContDiff ℝ ∞ P)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0]) (r : ℝ) {t : ℝ} (s : ℝ)
    (ht : 2 ≤ |t|) : levelStrip P r (t, s) = !₂[t, s / 4, 0] := by
  have h0 := transverse_eq_zero_of_flat hP hflat ht
  ext k
  fin_cases k <;> simp [levelStrip, h0, hflat t s ht]

/-- The transverse derivative of the levelled strips along the core: that of `P`, with the
vertical component multiplied by `1 - r`. -/
theorem hasDerivAt_levelStrip_snd (hP : ContDiff ℝ ∞ P) (r t : ℝ) (k : Fin 3) :
    HasDerivAt (fun σ => levelStrip P r (t, σ) k)
      (![fderiv ℝ P (t, 0) (0, 1) 0, fderiv ℝ P (t, 0) (0, 1) 1,
        (1 - r) * fderiv ℝ P (t, 0) (0, 1) 2] k) 0 := by
  have hq := hasDerivAt_snd_coord (hP.differentiable (by simp) (t, 0))
  fin_cases k
  · simpa [levelStrip] using hq 0
  · simpa [levelStrip] using hq 1
  · have h : HasDerivAt (fun σ => P (t, σ) 2 - r * (σ * fderiv ℝ P (t, 0) (0, 1) 2))
        (fderiv ℝ P (t, 0) (0, 1) 2 - r * (1 * fderiv ℝ P (t, 0) (0, 1) 2)) 0 :=
      (hq 2).sub (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_mul r)
    have hfun : (fun σ => levelStrip P r (t, σ) 2) =
        fun σ => P (t, σ) 2 - r * (σ * fderiv ℝ P (t, 0) (0, 1) 2) := by
      funext σ
      simp [levelStrip]
    show HasDerivAt (fun σ => levelStrip P r (t, σ) 2) ((1 - r) * fderiv ℝ P (t, 0) (0, 1) 2) 0
    rw [hfun]
    convert h using 1
    ring

/-- The levelled strips are smooth. -/
theorem contDiff_levelStrip_apply (hP : ContDiff ℝ ∞ P) (r : ℝ) :
    ContDiff ℝ ∞ (levelStrip P r) :=
  (contDiff_levelStrip hP).comp (contDiff_const.prodMk contDiff_id)

/-- The transverse derivative of the levelled strips along the core, as a derivative. -/
theorem fderiv_levelStrip (hP : ContDiff ℝ ∞ P) (r t : ℝ) (k : Fin 3) :
    fderiv ℝ (levelStrip P r) (t, 0) (0, 1) k =
      ![fderiv ℝ P (t, 0) (0, 1) 0, fderiv ℝ P (t, 0) (0, 1) 1,
        (1 - r) * fderiv ℝ P (t, 0) (0, 1) 2] k :=
  (hasDerivAt_snd_coord
    ((contDiff_levelStrip_apply hP r).differentiable (by simp) (t, 0)) k).unique
    (hasDerivAt_levelStrip_snd hP r t k)

/-- The levelled strips have an injective differential along the core, as soon as the plan of the
transverse derivative of `P` is on the left of the plan of the velocity of the core. -/
theorem injective_fderiv_levelStrip (hP : ContDiff ℝ ∞ P)
    (hleft : ∀ t, 0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0) (r t : ℝ) :
    Function.Injective (fderiv ℝ (levelStrip P r) (t, 0)) := by
  have hd : ∀ k, HasDerivAt (fun τ => levelStrip P r (τ, 0) k)
      (deriv (fun τ => P (τ, 0) k) t) t := fun k => by
    simp only [levelStrip_core]
    exact ((contDiff_core_coord hP k).differentiable (by simp) t).hasDerivAt
  refine injective_fderiv_of_partials
    ((contDiff_levelStrip_apply hP r).differentiable (by simp) _)
    (T := fun k => deriv (fun τ => P (τ, 0) k) t) hd (hasDerivAt_levelStrip_snd hP r t) ?_
  exact eq_zero_of_det_ne_zero (by simpa using (hleft t).ne')

/-- A strip, flat near its ends, whose core is an embedded arc of the standard cube with the plan
of the transverse derivative on the left of the plan of the velocity, is joined to the strip with
the same core and a horizontal transverse derivative along it. -/
theorem stripIsotopic_levelStrip (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ContDiff ℝ ∞ P)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0])
    (hleft : ∀ t, 0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0)
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, P (t, 0) ∈ standardBall)
    (hinj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, P (t, 0) = P (t', 0) → t = t') :
    StripIsotopic P ℓ (levelStrip P 1) ℓ := by
  have h := stripIsotopic_of_family (F := levelStrip P) ℓ (contDiff_levelStrip hP)
    (fun r t s ht => levelStrip_flat hP hflat r s ht)
    (fun r _ t ht => by rw [levelStrip_core]; exact hbox t ht)
    (fun r _ t ht t' ht' heq => by
      rw [levelStrip_core, levelStrip_core] at heq
      exact hinj t ht t' ht' heq)
    (fun r _ t _ => injective_fderiv_levelStrip hP hleft r t)
  rwa [levelStrip_zero] at h

/-! ### The slide lemma -/

/-- **The lift-and-slide lemma without horizontality.**  Let `P` be a smooth strip which is the
flat strip `(t, s / 4, 0)` for `2 ≤ |t|`.  Suppose that the core `t ↦ P (t, 0)` has planar
velocity `v (cos (ψ t), sin (ψ t))` with `v > 0`, for a smooth heading angle `ψ`; that the plan of
the transverse derivative of `P` along the core is on the left of the plan of the velocity; that
the core lies in the standard cube for `t ∈ [-3, 3]`; and that whenever the core passes twice
over the same point of the plane, the second passage differs in height from the first by a
quantity of the sign of `e = ±1`.  Then for every smooth angle `θ` with `θ = e ψ` for `2 ≤ |t|`,
the strip `P` is joined to the straight strip `(t, (s / 4) cos (θ t), (s / 4) sin (θ t))`. -/
theorem stripIsotopic_slide' (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ContDiff ℝ ∞ P) (hψ : ContDiff ℝ ∞ ψ) (hθ : ContDiff ℝ ∞ θ) (he : e = 1 ∨ e = -1)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0])
    (hθe : ∀ t, 2 ≤ |t| → θ t = e * ψ t)
    (hvel : ∀ t, ∃ v, 0 < v ∧ deriv (fun τ => P (τ, 0) 0) t = v * Real.cos (ψ t) ∧
      deriv (fun τ => P (τ, 0) 1) t = v * Real.sin (ψ t))
    (hleft : ∀ t, 0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0)
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, P (t, 0) ∈ standardBall)
    (hcross : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ →
      P (t₁, 0) 0 = P (t₂, 0) 0 → P (t₁, 0) 1 = P (t₂, 0) 1 →
      0 < e * (P (t₂, 0) 2 - P (t₁, 0) 2)) :
    StripIsotopic P ℓ
      (fun q => !₂[q.1, q.2 / 4 * Real.cos (θ q.1), q.2 / 4 * Real.sin (θ q.1)]) ℓ := by
  -- the core is injective
  have hlt : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3, t₁ < t₂ → P (t₁, 0) ≠ P (t₂, 0) := by
    intro t₁ h₁ t₂ h₂ h12 heq
    have := hcross t₁ h₁ t₂ h₂ h12 (by rw [heq]) (by rw [heq])
    rw [heq] at this
    simp at this
  have hinj : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ t' ∈ Icc (-3 : ℝ) 3, P (t, 0) = P (t', 0) → t = t' := by
    intro t ht t' ht' heq
    rcases lt_trichotomy t t' with h | h | h
    · exact (hlt t ht t' ht' h heq).elim
    · exact h
    · exact (hlt t' ht' t ht h heq.symm).elim
  refine (stripIsotopic_levelStrip ℓ hP hflat hleft hbox hinj).trans ?_
  refine stripIsotopic_slide ℓ (contDiff_levelStrip_apply hP 1) hψ hθ he
    (fun t s ht => levelStrip_flat hP hflat 1 s ht) hθe ?_ (fun t => ⟨?_, ?_⟩) ?_ ?_
  · simpa only [levelStrip_core] using hvel
  · rw [fderiv_levelStrip hP 1 t 2]
    simp
  · simp only [levelStrip_core]
    rw [fderiv_levelStrip hP 1 t 1, fderiv_levelStrip hP 1 t 0]
    simpa using hleft t
  · simpa only [levelStrip_core] using hbox
  · simpa only [levelStrip_core] using hcross

/-! ### Strips with an injective plan -/

/-- The half-angle formulas: a vector `(a, b)` of the plane which is not on the closed negative
half of the first axis has the argument `2 arctan (b / (|(a, b)| + a))`. -/
theorem cos_sin_two_arctan {a b : ℝ} (h : 0 < √(a ^ 2 + b ^ 2) + a) :
    a = √(a ^ 2 + b ^ 2) * Real.cos (2 * Real.arctan (b / (√(a ^ 2 + b ^ 2) + a))) ∧
      b = √(a ^ 2 + b ^ 2) * Real.sin (2 * Real.arctan (b / (√(a ^ 2 + b ^ 2) + a))) := by
  set N : ℝ := √(a ^ 2 + b ^ 2) with hN
  have hN2 : N ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hNpos : 0 < N := by
    rcases hN0.lt_or_eq with h0 | h0
    · exact h0
    · have ha : 0 < a := by linarith
      nlinarith
  set u : ℝ := b / (N + a) with hu
  have hu2 : 1 + u ^ 2 = 2 * N / (N + a) := by
    rw [hu]
    field_simp
    nlinarith
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hs : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt hpos.le
  have hs0 : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 hpos
  constructor
  · rw [Real.cos_two_mul, Real.cos_sq_arctan, hu2]
    field_simp
    ring
  · rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have : 2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2)) =
        2 * u / (√(1 + u ^ 2) * √(1 + u ^ 2)) := by
      field_simp
    rw [this, hs, hu2, hu]
    field_simp

/-- **The slide of a strip with an injective plan.**  A strip, flat for `2 ≤ |t|`, whose core
has an injective plan, never runs due `-x`, and has the plan of the transverse derivative on its
left, is joined to the flat strip. -/
theorem stripIsotopic_flat_of_plan (ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (hP : ContDiff ℝ ∞ P)
    (hflat : ∀ t s, 2 ≤ |t| → P (t, s) = !₂[t, s / 4, 0])
    (hvel : ∀ t, 0 < deriv (fun τ => P (τ, 0) 0) t ∨ deriv (fun τ => P (τ, 0) 1) t ≠ 0)
    (hleft : ∀ t, 0 < deriv (fun τ => P (τ, 0) 0) t * fderiv ℝ P (t, 0) (0, 1) 1 -
        deriv (fun τ => P (τ, 0) 1) t * fderiv ℝ P (t, 0) (0, 1) 0)
    (hbox : ∀ t ∈ Icc (-3 : ℝ) 3, P (t, 0) ∈ standardBall)
    (hinj : ∀ t₁ ∈ Icc (-3 : ℝ) 3, ∀ t₂ ∈ Icc (-3 : ℝ) 3,
      P (t₁, 0) 0 = P (t₂, 0) 0 → P (t₁, 0) 1 = P (t₂, 0) 1 → t₁ = t₂) :
    StripIsotopic P ℓ (fun q => !₂[q.1, q.2 / 4, 0]) ℓ := by
  have hX : ContDiff ℝ ∞ (deriv fun τ => P (τ, 0) 0) :=
    (contDiff_infty_iff_deriv.1 (contDiff_core_coord hP 0)).2
  have hY : ContDiff ℝ ∞ (deriv fun τ => P (τ, 0) 1) :=
    (contDiff_infty_iff_deriv.1 (contDiff_core_coord hP 1)).2
  set X : ℝ → ℝ := deriv fun τ => P (τ, 0) 0 with hXdef
  set Y : ℝ → ℝ := deriv fun τ => P (τ, 0) 1 with hYdef
  have hN : ∀ t, 0 < X t ^ 2 + Y t ^ 2 := fun t => by
    rcases hvel t with h | h
    · positivity
    · positivity
  have hD : ∀ t, 0 < √(X t ^ 2 + Y t ^ 2) + X t := fun t => by
    rcases hvel t with h | h
    · have := Real.sqrt_nonneg (X t ^ 2 + Y t ^ 2)
      linarith
    · have h1 : |X t| < √(X t ^ 2 + Y t ^ 2) := by
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
        have : 0 < Y t ^ 2 := by positivity
        linarith
      have := neg_abs_le (X t)
      linarith
  have hψ : ContDiff ℝ ∞ fun t => 2 * Real.arctan (Y t / (√(X t ^ 2 + Y t ^ 2) + X t)) := by
    have hsq : ContDiff ℝ ∞ fun t => √(X t ^ 2 + Y t ^ 2) :=
      ((hX.pow 2).add (hY.pow 2)).sqrt fun t => (hN t).ne'
    exact contDiff_const.mul
      (Real.contDiff_arctan.comp (hY.div (hsq.add hX) fun t => (hD t).ne'))
  have hvel' : ∀ t, ∃ v, 0 < v ∧
      X t = v * Real.cos (2 * Real.arctan (Y t / (√(X t ^ 2 + Y t ^ 2) + X t))) ∧
      Y t = v * Real.sin (2 * Real.arctan (Y t / (√(X t ^ 2 + Y t ^ 2) + X t))) := fun t =>
    ⟨√(X t ^ 2 + Y t ^ 2), Real.sqrt_pos.2 (hN t), cos_sin_two_arctan (hD t)⟩
  have hxf : ∀ t, 2 ≤ |t| → (fun τ => P (τ, 0) 0) t = t := fun t ht => by simp [hflat t 0 ht]
  have hyf : ∀ t, 2 ≤ |t| → (fun τ => P (τ, 0) 1) t = 0 := fun t ht => by simp [hflat t 0 ht]
  have hψ0 : ∀ t, 2 ≤ |t| → 2 * Real.arctan (Y t / (√(X t ^ 2 + Y t ^ 2) + X t)) = 0 := by
    intro t ht
    obtain ⟨hs, -⟩ := sin_cos_heading hψ.continuous hxf hyf hvel' ht
    refine (Real.sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 hs
    · have := Real.neg_pi_div_two_lt_arctan (Y t / (√(X t ^ 2 + Y t ^ 2) + X t))
      linarith
    · have := Real.arctan_lt_pi_div_two (Y t / (√(X t ^ 2 + Y t ^ 2) + X t))
      linarith
  have h := stripIsotopic_slide' (θ := fun _ => 0) (e := 1) ℓ hP hψ contDiff_const (Or.inl rfl)
    hflat (fun t ht => by simp [hψ0 t ht]) hvel' hleft hbox
    (fun t₁ h₁ t₂ h₂ h12 h0 h1 => absurd (hinj t₁ h₁ t₂ h₂ h0 h1) h12.ne)
  simpa using h

/-! ### The heading of a plane curve -/

/-- A smooth plane curve with nowhere vanishing velocity, which is `(1, 0)` for `t ≤ -2`, has a
smooth heading which is `0` for `t ≤ -2`. -/
theorem exists_heading {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hv : ∀ t, deriv x t ≠ 0 ∨ deriv y t ≠ 0)
    (h0 : ∀ t, t ≤ -2 → deriv x t = 1 ∧ deriv y t = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, t ≤ -2 → ψ t = 0) ∧
      ∀ t, ∃ v, 0 < v ∧ deriv x t = v * Real.cos (ψ t) ∧ deriv y t = v * Real.sin (ψ t) := by
  have hX : ContDiff ℝ ∞ (deriv x) := (contDiff_infty_iff_deriv.1 hx).2
  have hY : ContDiff ℝ ∞ (deriv y) := (contDiff_infty_iff_deriv.1 hy).2
  have hN : ∀ t, 0 < deriv x t ^ 2 + deriv y t ^ 2 := fun t => by
    rcases hv t with h | h
    · positivity
    · positivity
  obtain ⟨φ, hφ, hφd, hpol⟩ := Skein.TwicePuncturedDisc.exists_angle hX hY hN
  -- the angle is constant on the half-line `t ≤ -2`
  have hd0 : ∀ t, t < -2 → HasDerivAt φ 0 t := by
    intro t ht
    have hev : ∀ᶠ τ in 𝓝 t, τ ≤ -2 := by
      filter_upwards [Iio_mem_nhds ht] with τ hτ using le_of_lt hτ
    have h1 : deriv (deriv x) t = 0 := by
      have : deriv x =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [hev] with τ hτ using (h0 τ hτ).1
      rw [this.deriv_eq]
      simp
    have h2 : deriv (deriv y) t = 0 := by
      have : deriv y =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with τ hτ using (h0 τ hτ).2
      rw [this.deriv_eq]
      simp
    have := hφd t
    rwa [h1, h2, mul_zero, mul_zero, sub_zero, zero_div] at this
  have hconst : ∀ t, t ≤ -2 → φ t = φ (-2) := by
    intro t ht
    have := constant_of_has_deriv_right_zero (f := φ) (a := t) (b := -2)
      hφ.continuous.continuousOn (fun s hs => (hd0 s hs.2).hasDerivWithinAt) (-2)
      (right_mem_Icc.2 ht)
    exact this.symm
  -- the angle at `-2` is a multiple of `2π`
  obtain ⟨hc, hs⟩ : Real.cos (φ (-2)) = 1 ∧ Real.sin (φ (-2)) = 0 := by
    obtain ⟨h1, h2⟩ := hpol (-2)
    rw [(h0 (-2) le_rfl).1, (h0 (-2) le_rfl).2] at h1 h2
    norm_num at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨fun t => φ t - φ (-2), hφ.sub contDiff_const, fun t ht => by simp [hconst t ht],
    fun t => ⟨√(deriv x t ^ 2 + deriv y t ^ 2), Real.sqrt_pos.2 (hN t), ?_, ?_⟩⟩
  · rw [Real.cos_sub, hc, hs]
    simpa using (hpol t).1
  · rw [Real.sin_sub, hc, hs]
    simpa using (hpol t).2

end Skein.KCF
