/-
From a sawtooth curve to a small circle: families of cores in `ℝ³` modulo the lattice `ℤ² × 0`.
-/
import Canon.Lemmas.Skein.GridCoreFamily
import Canon.Lemmas.Skein.Sawtooth
import Canon.Lemmas.Skein.CircleSpan

/-!
# From a sawtooth curve to a small circle

Let `π : ℝ³ → M` be a map whose fibres are the cosets of the lattice `ℤ² × 0`.  A closed curve
`s ↦ (X s, h s, g s)`, where `g s = sawtooth r (s - s₀)` and the plane curve `(g, h)` is embedded
with `|h| ≤ 1/8`, is joined to the small circle `Skein.squashedCircle` by six families of cores:

1. the plane curve `(h, g)` being embedded, the first coordinate is free and is moved to
   `ρ (r - cos (2π (s - s₀)))`, `ρ = 1/16`;
2. the plane curve `(cos (2π (s - s₀)), g)` being embedded, the second coordinate is free and is
   moved to `-ρ sin (2π (s - s₀))`;
3. the first two coordinates now describe a round circle, so the third coordinate is free and is
   moved to `0`;
4. the circle is translated to the origin, turned, and squeezed onto `Skein.squashedCircle`.

## Main result

* `Skein.coreKnotSpan_sawtoothCurve_eq_squashedCircle`: the span of the classes of the framed knots
  along the sawtooth curve is the span of the classes of the framed knots along the small circle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### Elementary facts on the circle -/

/-- An integer of absolute value less than `1` is zero. -/
theorem int_eq_zero_of_abs_lt_one {m : ℤ} (h : |(m : ℝ)| < 1) : m = 0 :=
  Int.abs_lt_one_iff.1 (by exact_mod_cast h)

/-- The cosine of `2π (s - θ)` has period `1` in `s`. -/
theorem cos_two_pi_add_one_sub (θ s : ℝ) :
    Real.cos (2 * Real.pi * (s + 1 - θ)) = Real.cos (2 * Real.pi * (s - θ)) := by
  rw [show 2 * Real.pi * (s + 1 - θ) = 2 * Real.pi * (s - θ) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- The sine of `2π (s - θ)` has period `1` in `s`. -/
theorem sin_two_pi_add_one_sub (θ s : ℝ) :
    Real.sin (2 * Real.pi * (s + 1 - θ)) = Real.sin (2 * Real.pi * (s - θ)) := by
  rw [show 2 * Real.pi * (s + 1 - θ) = 2 * Real.pi * (s - θ) + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- The derivative of `s ↦ cos (2π (s - θ))`. -/
theorem hasDerivAt_cos_two_pi_sub (θ s : ℝ) :
    HasDerivAt (fun s => Real.cos (2 * Real.pi * (s - θ)))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * (s - θ)))) s := by
  have h : HasDerivAt (fun s => 2 * Real.pi * (s - θ)) (2 * Real.pi) s := by
    simpa using ((hasDerivAt_id s).sub_const θ).const_mul (2 * Real.pi)
  convert h.cos using 1
  ring

/-- The derivative of `s ↦ sin (2π (s - θ))`. -/
theorem hasDerivAt_sin_two_pi_sub (θ s : ℝ) :
    HasDerivAt (fun s => Real.sin (2 * Real.pi * (s - θ)))
      (2 * Real.pi * Real.cos (2 * Real.pi * (s - θ))) s := by
  have h : HasDerivAt (fun s => 2 * Real.pi * (s - θ)) (2 * Real.pi) s := by
    simpa using ((hasDerivAt_id s).sub_const θ).const_mul (2 * Real.pi)
  convert h.sin using 1
  ring

/-- Two parameters with the same cosine and the same sine of `2π (s - θ)` differ by an
integer. -/
theorem exists_int_of_cos_two_pi_eq_of_sin_two_pi_eq {θ s s' : ℝ}
    (hc : Real.cos (2 * Real.pi * (s - θ)) = Real.cos (2 * Real.pi * (s' - θ)))
    (hs : Real.sin (2 * Real.pi * (s - θ)) = Real.sin (2 * Real.pi * (s' - θ))) :
    ∃ k : ℤ, s' = s + k := by
  obtain ⟨k, hk⟩ :=
    Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc.symm hs.symm)
  refine ⟨k, ?_⟩
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h : 2 * Real.pi * (s' - s) = 2 * Real.pi * k := by linarith
  have h' := mul_left_cancel₀ hpi h
  linarith

/-- The velocity of the circle `((1/16) (c - cos (2π (s - θ))), -(1/16) sin (2π (s - θ)))`
does not vanish. -/
theorem smallCircle_velocity (c θ s : ℝ) :
    deriv (fun s => 1 / 16 * (c - Real.cos (2 * Real.pi * (s - θ)))) s ≠ 0 ∨
      deriv (fun s => -(1 / 16 * Real.sin (2 * Real.pi * (s - θ)))) s ≠ 0 := by
  have hd1 := (((hasDerivAt_cos_two_pi_sub θ s).const_sub c).const_mul (1 / 16 : ℝ)).deriv
  have hd2 : deriv (fun s => -(1 / 16 * Real.sin (2 * Real.pi * (s - θ)))) s =
      -(1 / 16 * (2 * Real.pi * Real.cos (2 * Real.pi * (s - θ)))) :=
    (((hasDerivAt_sin_two_pi_sub θ s).const_mul (1 / 16 : ℝ)).neg).deriv
  rw [hd1, hd2]
  have hpi := Real.pi_pos
  by_cases hs : Real.sin (2 * Real.pi * (s - θ)) = 0
  · have hc : Real.cos (2 * Real.pi * (s - θ)) ≠ 0 := by
      intro hc
      have h := Real.sin_sq_add_cos_sq (2 * Real.pi * (s - θ))
      rw [hs, hc] at h
      norm_num at h
    refine Or.inr ?_
    simp only [neg_ne_zero]
    positivity
  · refine Or.inl ?_
    simp only [neg_neg]
    positivity

/-- The circle `((1/16) (c - cos (2π (s - θ))), -(1/16) sin (2π (s - θ)))` is injective modulo
the integer lattice and its period. -/
theorem smallCircle_injective {c θ s s' : ℝ} {m n : ℤ}
    (hm : 1 / 16 * (c - Real.cos (2 * Real.pi * (s - θ))) -
      1 / 16 * (c - Real.cos (2 * Real.pi * (s' - θ))) = m)
    (hn : -(1 / 16 * Real.sin (2 * Real.pi * (s - θ))) -
      -(1 / 16 * Real.sin (2 * Real.pi * (s' - θ))) = n) : ∃ k : ℤ, s' = s + k := by
  have h1 := Real.abs_cos_le_one (2 * Real.pi * (s - θ))
  have h2 := Real.abs_cos_le_one (2 * Real.pi * (s' - θ))
  have h3 := Real.abs_sin_le_one (2 * Real.pi * (s - θ))
  have h4 := Real.abs_sin_le_one (2 * Real.pi * (s' - θ))
  rw [abs_le] at h1 h2 h3 h4
  have hm0 : m = 0 := by
    apply int_eq_zero_of_abs_lt_one
    rw [← hm, abs_lt]
    constructor <;> linarith
  have hn0 : n = 0 := by
    apply int_eq_zero_of_abs_lt_one
    rw [← hn, abs_lt]
    constructor <;> linarith
  rw [hm0, Int.cast_zero] at hm
  rw [hn0, Int.cast_zero] at hn
  exact exists_int_of_cos_two_pi_eq_of_sin_two_pi_eq (θ := θ) (by linarith) (by linarith)

/-! ### The squeezing function -/

/-- The derivative of `f / √(1 + u² f²)` is `f' / (1 + u² f²)^(3/2)`. -/
theorem hasDerivAt_div_sqrt_one_add (u : ℝ) {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun s => f s / Real.sqrt (1 + u ^ 2 * f s ^ 2))
      (f' / ((1 + u ^ 2 * f s ^ 2) * Real.sqrt (1 + u ^ 2 * f s ^ 2))) s := by
  have hq : 0 < 1 + u ^ 2 * f s ^ 2 := by positivity
  have h1 : HasDerivAt (fun s => 1 + u ^ 2 * f s ^ 2) (u ^ 2 * (2 * f s * f')) s := by
    have e : (fun s => 1 + u ^ 2 * f s ^ 2) = fun s => 1 + u ^ 2 * (f s * f s) := by
      funext x
      ring
    rw [e]
    exact (((hf.mul hf).const_mul (u ^ 2)).const_add 1).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s => f s / Real.sqrt (1 + u ^ 2 * f s ^ 2)) _ s :=
    hf.div (h1.sqrt hq.ne') (Real.sqrt_ne_zero'.2 hq)
  convert h3 using 1
  have hs : Real.sqrt (1 + u ^ 2 * f s ^ 2) ^ 2 = 1 + u ^ 2 * f s ^ 2 := Real.sq_sqrt hq.le
  have hs0 : Real.sqrt (1 + u ^ 2 * f s ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hq
  rw [div_eq_div_iff (mul_ne_zero hq.ne' hs0) (pow_ne_zero 2 hs0)]
  field_simp
  rw [hs]
  ring

/-- The function `t ↦ t / √(1 + u² t²)` is injective. -/
theorem div_sqrt_one_add_injective (u : ℝ) :
    Function.Injective fun t : ℝ => t / Real.sqrt (1 + u ^ 2 * t ^ 2) := by
  have key : ∀ t : ℝ, t / Real.sqrt (1 + u ^ 2 * t ^ 2) /
      Real.sqrt (1 - u ^ 2 * (t / Real.sqrt (1 + u ^ 2 * t ^ 2)) ^ 2) = t := by
    intro t
    have hq : 0 < 1 + u ^ 2 * t ^ 2 := by positivity
    have hs0 : Real.sqrt (1 + u ^ 2 * t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 hq
    have h1 : 1 - u ^ 2 * (t / Real.sqrt (1 + u ^ 2 * t ^ 2)) ^ 2 = (1 + u ^ 2 * t ^ 2)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hq.le]
      field_simp
      ring
    rw [h1, Real.sqrt_inv, div_div, mul_inv_cancel₀ hs0, div_one]
  intro t t' h
  have h' : t / Real.sqrt (1 + u ^ 2 * t ^ 2) = t' / Real.sqrt (1 + u ^ 2 * t' ^ 2) := h
  rw [← key t, ← key t', h']

/-- The function `t ↦ t / √(1 + u² t²)` does not increase absolute values. -/
theorem abs_div_sqrt_one_add_le (u t : ℝ) : |t / Real.sqrt (1 + u ^ 2 * t ^ 2)| ≤ |t| := by
  have hq : (1 : ℝ) ≤ 1 + u ^ 2 * t ^ 2 := by
    have : 0 ≤ u ^ 2 * t ^ 2 := by positivity
    linarith
  rw [abs_div, abs_of_pos (Real.sqrt_pos.2 (by linarith))]
  exact div_le_self (abs_nonneg t) (Real.one_le_sqrt.2 hq)

/-! ### The six families -/

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M} [T2Space M]
  (hπ : IsLatticeCover I π gridLattice) (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
  (A : Rˣ)

/-- **The first coordinate is free.**  If the plane curve `(h, g)`, `g = sawtooth r (s - s₀)`,
is embedded and `|h| ≤ 1/8`, the first coordinate `X` of the curve `(X, h, g)` may be replaced
by `(1/16) (r - cos (2π (s - s₀)))`. -/
theorem coreKnotSpan_sawtooth_eq_step_one {X h : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hh : ContDiff ℝ ∞ h) (hXp : ∀ s, X (s + 1) = X s) (hhp : ∀ s, h (s + 1) = h s)
    (hhb : ∀ s, |h s| ≤ 1 / 8) {r s₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hinj : ∀ s s', sawtooth r (s - s₀) = sawtooth r (s' - s₀) → h s = h s' →
      ∃ k : ℤ, s' = s + k)
    (hvel : ∀ s, deriv (fun s => sawtooth r (s - s₀)) s = 0 → deriv h s ≠ 0) :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[X s, h s, sawtooth r (s - s₀)] : EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A fun s =>
        (!₂[1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))), h s, sawtooth r (s - s₀)] :
          EuclideanSpace ℝ (Fin 3)) := by
  have hsaw := contDiff_sawtooth hr0.le hr1
  have key := coreKnotSpan_eq_of_coords hπ o R A
    (a := fun u s => (1 - u) * X s + u * (1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀)))))
    (b := fun _ s => h s) (c := fun _ s => sawtooth r (s - s₀))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [hXp, cos_two_pi_add_one_sub]) (fun _ s => hhp s)
    (fun _ s => by
      show sawtooth r (s + 1 - s₀) = sawtooth r (s - s₀)
      rw [show s + 1 - s₀ = s - s₀ + 1 by ring, sawtooth_add_one])
    (fun u _ s => by
      by_cases hg : deriv (fun s => sawtooth r (s - s₀)) s = 0
      · exact Or.inr (Or.inl (hvel s hg))
      · exact Or.inr (Or.inr hg))
    (fun u _ s s' ⟨m, n, _, hn⟩ hg => by
      have hn0 : n = 0 := by
        apply int_eq_zero_of_abs_lt_one
        rw [← hn]
        have h1 := abs_sub (h s) (h s')
        have h2 := hhb s
        have h3 := hhb s'
        linarith
      rw [hn0, Int.cast_zero, sub_eq_zero] at hn
      exact hinj s s' hg hn)
  simpa using key

/-- **The second coordinate is free.**  The plane curve `(cos (2π (s - s₀)), g)`,
`g = sawtooth r (s - s₀)`, being embedded, the second coordinate `h` of the curve
`((1/16) (r - cos (2π (s - s₀))), h, g)` may be replaced by `-(1/16) sin (2π (s - s₀))`. -/
theorem coreKnotSpan_sawtooth_eq_step_two {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hhp : ∀ s, h (s + 1) = h s) {r s₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))), h s, sawtooth r (s - s₀)] :
          EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A fun s =>
        (!₂[1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))),
          -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))), sawtooth r (s - s₀)] :
          EuclideanSpace ℝ (Fin 3)) := by
  have hsaw := contDiff_sawtooth hr0.le hr1
  have key := coreKnotSpan_eq_of_coords hπ o R A
    (a := fun _ s => 1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))))
    (b := fun u s => (1 - u) * h s - u * (1 / 16 * Real.sin (2 * Real.pi * (s - s₀))))
    (c := fun _ s => sawtooth r (s - s₀))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [cos_two_pi_add_one_sub])
    (fun u s => by simp only [hhp, sin_two_pi_add_one_sub])
    (fun _ s => by
      show sawtooth r (s + 1 - s₀) = sawtooth r (s - s₀)
      rw [show s + 1 - s₀ = s - s₀ + 1 by ring, sawtooth_add_one])
    (fun u _ s => by
      by_cases hs : Real.sin (2 * Real.pi * (s - s₀)) = 0
      · refine Or.inr (Or.inr ?_)
        show deriv (fun s => sawtooth r (s - s₀)) s ≠ 0
        rw [deriv_comp_sub_const]
        exact deriv_sawtooth_ne_zero hr0 hr1 hs
      · refine Or.inl ?_
        have hd := (((hasDerivAt_cos_two_pi_sub s₀ s).const_sub r).const_mul (1 / 16 : ℝ)).deriv
        show deriv (fun s => 1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀)))) s ≠ 0
        rw [hd]
        have hpi := Real.pi_pos
        simp only [neg_neg]
        positivity)
    (fun u _ s s' ⟨m, n, hm, _⟩ hg => by
      have hm0 : m = 0 := by
        apply int_eq_zero_of_abs_lt_one
        rw [← hm]
        have h1 := Real.abs_cos_le_one (2 * Real.pi * (s - s₀))
        have h2 := Real.abs_cos_le_one (2 * Real.pi * (s' - s₀))
        rw [abs_le] at h1 h2
        rw [abs_lt]
        constructor <;> linarith
      rw [hm0, Int.cast_zero] at hm
      have hc : Real.cos (2 * Real.pi * (s - s₀)) = Real.cos (2 * Real.pi * (s' - s₀)) := by
        linarith
      obtain ⟨k, hk⟩ := sawtooth_eq_imp hr0 hr1 hc hg
      exact ⟨k, by linarith⟩)
  simpa using key

/-- **The third coordinate is free.**  The first two coordinates of the curve
`((1/16) (r - cos (2π (s - s₀))), -(1/16) sin (2π (s - s₀)), g)` describe a small round circle,
so the third coordinate may be replaced by `0`. -/
theorem coreKnotSpan_sawtooth_eq_step_three {r s₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))),
          -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))), sawtooth r (s - s₀)] :
          EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A fun s =>
        (!₂[1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))),
          -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))), 0] : EuclideanSpace ℝ (Fin 3)) := by
  have hsaw := contDiff_sawtooth hr0.le hr1
  have key := coreKnotSpan_eq_of_coords hπ o R A
    (a := fun _ s => 1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))))
    (b := fun _ s => -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))))
    (c := fun u s => (1 - u) * sawtooth r (s - s₀))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [cos_two_pi_add_one_sub])
    (fun u s => by simp only [sin_two_pi_add_one_sub])
    (fun u s => by
      show (1 - u) * sawtooth r (s + 1 - s₀) = (1 - u) * sawtooth r (s - s₀)
      rw [show s + 1 - s₀ = s - s₀ + 1 by ring, sawtooth_add_one])
    (fun u _ s => (smallCircle_velocity r s₀ s).elim Or.inl fun h => Or.inr (Or.inl h))
    (fun u _ s s' ⟨m, n, hm, hn⟩ _ => smallCircle_injective hm hn)
  simpa using key

/-- **Translation.**  The small round circle is moved to the origin. -/
theorem coreKnotSpan_sawtooth_eq_step_four (r s₀ : ℝ) :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[1 / 16 * (r - Real.cos (2 * Real.pi * (s - s₀))),
          -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))), 0] : EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A fun s =>
        (!₂[1 / 16 * (0 - Real.cos (2 * Real.pi * (s - s₀))),
          -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))), 0] : EuclideanSpace ℝ (Fin 3)) := by
  have key := coreKnotSpan_eq_of_coords hπ o R A
    (a := fun u s => 1 / 16 * ((1 - u) * r - Real.cos (2 * Real.pi * (s - s₀))))
    (b := fun _ s => -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))))
    (c := fun _ _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [cos_two_pi_add_one_sub])
    (fun u s => by simp only [sin_two_pi_add_one_sub])
    (fun _ _ => rfl)
    (fun u _ s => (smallCircle_velocity ((1 - u) * r) s₀ s).elim Or.inl fun h => Or.inr (Or.inl h))
    (fun u _ s s' ⟨m, n, hm, hn⟩ _ => smallCircle_injective hm hn)
  simpa using key

/-- **Rotation.**  The small round circle about the origin is turned until it is run through
as `s ↦ (1/16) (cos (2π s), sin (2π s))`. -/
theorem coreKnotSpan_sawtooth_eq_step_five (s₀ : ℝ) :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[1 / 16 * (0 - Real.cos (2 * Real.pi * (s - s₀))),
          -(1 / 16 * Real.sin (2 * Real.pi * (s - s₀))), 0] : EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A fun s =>
        (!₂[1 / 16 * Real.cos (2 * Real.pi * s), 1 / 16 * Real.sin (2 * Real.pi * s), 0] :
          EuclideanSpace ℝ (Fin 3)) := by
  have key := coreKnotSpan_eq_of_coords hπ o R A
    (a := fun u s => 1 / 16 * (0 - Real.cos (2 * Real.pi * (s - ((1 - u) * s₀ + u / 2)))))
    (b := fun u s => -(1 / 16 * Real.sin (2 * Real.pi * (s - ((1 - u) * s₀ + u / 2)))))
    (c := fun _ _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun u s => by simp only [cos_two_pi_add_one_sub])
    (fun u s => by simp only [sin_two_pi_add_one_sub])
    (fun _ _ => rfl)
    (fun u _ s => (smallCircle_velocity 0 ((1 - u) * s₀ + u / 2) s).elim Or.inl
      fun h => Or.inr (Or.inl h))
    (fun u _ s s' ⟨m, n, hm, hn⟩ _ => smallCircle_injective hm hn)
  have hc : ∀ s : ℝ, Real.cos (2 * Real.pi * (s - ((1 - 1) * s₀ + 1 / 2))) =
      -Real.cos (2 * Real.pi * s) := fun s => by
    rw [show 2 * Real.pi * (s - ((1 - 1) * s₀ + 1 / 2)) = 2 * Real.pi * s - Real.pi by ring,
      Real.cos_sub_pi]
  have hs : ∀ s : ℝ, Real.sin (2 * Real.pi * (s - ((1 - 1) * s₀ + 1 / 2))) =
      -Real.sin (2 * Real.pi * s) := fun s => by
    rw [show 2 * Real.pi * (s - ((1 - 1) * s₀ + 1 / 2)) = 2 * Real.pi * s - Real.pi by ring,
      Real.sin_sub_pi]
  simp only [hc, hs] at key
  simpa using key

/-- **Squeezing.**  The small round circle about the origin is enlarged and squeezed onto the
curve `Skein.squashedCircle`. -/
theorem coreKnotSpan_sawtooth_eq_step_six :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[1 / 16 * Real.cos (2 * Real.pi * s), 1 / 16 * Real.sin (2 * Real.pi * s), 0] :
          EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A squashedCircle := by
  have hq : ∀ u t : ℝ, 0 < 1 + u ^ 2 * t ^ 2 := fun u t => by positivity
  have hc0 : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 * Real.cos (2 * Real.pi * p.2) ^ 2 ≠ 0 :=
    fun p => (hq _ _).ne'
  have hc1 : ∀ p : ℝ × ℝ, Real.sqrt (1 + p.1 ^ 2 * Real.cos (2 * Real.pi * p.2) ^ 2) ≠ 0 :=
    fun p => Real.sqrt_ne_zero'.2 (hq _ _)
  have hs0 : ∀ p : ℝ × ℝ, 1 + p.1 ^ 2 * Real.sin (2 * Real.pi * p.2) ^ 2 ≠ 0 :=
    fun p => (hq _ _).ne'
  have hs1 : ∀ p : ℝ × ℝ, Real.sqrt (1 + p.1 ^ 2 * Real.sin (2 * Real.pi * p.2) ^ 2) ≠ 0 :=
    fun p => Real.sqrt_ne_zero'.2 (hq _ _)
  have hcos : ∀ s : ℝ, HasDerivAt (fun s => Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * s))) s := fun s => by
    simpa using hasDerivAt_cos_two_pi_sub 0 s
  have hsin : ∀ s : ℝ, HasDerivAt (fun s => Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * s)) s := fun s => by
    simpa using hasDerivAt_sin_two_pi_sub 0 s
  have hl : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (1 - u) / 16 + u / 4 ∧ (1 - u) / 16 + u / 4 ≤ 1 / 4 :=
    fun u hu => ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  have hsmall : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, |t| ≤ 1 → |t'| ≤ 1 → ∀ m : ℤ,
      ((1 - u) / 16 + u / 4) * (t / Real.sqrt (1 + u ^ 2 * t ^ 2)) -
        ((1 - u) / 16 + u / 4) * (t' / Real.sqrt (1 + u ^ 2 * t' ^ 2)) = m → t = t' := by
    intro u hu t t' ht ht' m hm
    obtain ⟨hl0, hl1⟩ := hl u hu
    have h1 := (abs_div_sqrt_one_add_le u t).trans ht
    have h2 := (abs_div_sqrt_one_add_le u t').trans ht'
    rw [abs_le] at h1 h2
    have hm0 : m = 0 := by
      apply int_eq_zero_of_abs_lt_one
      rw [← hm, abs_lt]
      constructor <;> nlinarith
    rw [hm0, Int.cast_zero, sub_eq_zero] at hm
    exact div_sqrt_one_add_injective u (mul_left_cancel₀ hl0.ne' hm)
  have key := coreKnotSpan_eq_of_coords hπ o R A
    (a := fun u s => ((1 - u) / 16 + u / 4) *
      (Real.cos (2 * Real.pi * s) / Real.sqrt (1 + u ^ 2 * Real.cos (2 * Real.pi * s) ^ 2)))
    (b := fun u s => ((1 - u) / 16 + u / 4) *
      (Real.sin (2 * Real.pi * s) / Real.sqrt (1 + u ^ 2 * Real.sin (2 * Real.pi * s) ^ 2)))
    (c := fun _ _ => 0)
    (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption)) (by fun_prop)
    (fun u s => by simp only [mul_add, mul_one, Real.cos_add_two_pi])
    (fun u s => by simp only [mul_add, mul_one, Real.sin_add_two_pi])
    (fun _ _ => rfl)
    (fun u hu s => by
      obtain ⟨hl0, -⟩ := hl u hu
      have hd1 := ((hasDerivAt_div_sqrt_one_add u (hcos s)).const_mul
        ((1 - u) / 16 + u / 4)).deriv
      have hd2 := ((hasDerivAt_div_sqrt_one_add u (hsin s)).const_mul
        ((1 - u) / 16 + u / 4)).deriv
      have hpi := Real.pi_pos
      have hqc := hq u (Real.cos (2 * Real.pi * s))
      have hqs := hq u (Real.sin (2 * Real.pi * s))
      by_cases hs : Real.sin (2 * Real.pi * s) = 0
      · have hc : Real.cos (2 * Real.pi * s) ≠ 0 := by
          intro hc
          have h := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
          rw [hs, hc] at h
          norm_num at h
        refine Or.inr (Or.inl ?_)
        rw [hd2]
        positivity
      · refine Or.inl ?_
        rw [hd1]
        have : -(2 * Real.pi * Real.sin (2 * Real.pi * s)) ≠ 0 := by
          rw [neg_ne_zero]
          positivity
        positivity)
    (fun u hu s s' ⟨m, n, hm, hn⟩ _ => by
      have hc := hsmall u hu _ _ (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) m hm
      have hs := hsmall u hu _ _ (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) n hn
      exact exists_int_of_cos_two_pi_eq_of_sin_two_pi_eq (θ := 0) (by simpa using hc)
        (by simpa using hs))
  have e : squashedCircle = fun s =>
      (!₂[((1 - 1) / 16 + 1 / 4) * (Real.cos (2 * Real.pi * s) /
          Real.sqrt (1 + 1 ^ 2 * Real.cos (2 * Real.pi * s) ^ 2)),
        ((1 - 1) / 16 + 1 / 4) * (Real.sin (2 * Real.pi * s) /
          Real.sqrt (1 + 1 ^ 2 * Real.sin (2 * Real.pi * s) ^ 2)), 0] :
        EuclideanSpace ℝ (Fin 3)) := by
    funext s
    ext i
    fin_cases i <;> simp [squashedCircle, squash]
  rw [e, ← key]
  congr 1
  funext s
  simp

/-- **From a sawtooth curve to the small circle.**  Let `h` be a smooth function of period `1`
with `|h| ≤ 1/8` and `g s = sawtooth r (s - s₀)`, `0 < r < 1`, such that the closed plane curve
`(g, h)` is injective modulo its period and has nowhere vanishing velocity.  Then for every
smooth function `X` of period `1` the span of the classes of the framed knots along the curve
`(X, h, g)` is the span of the classes of the framed knots along `Skein.squashedCircle`. -/
theorem coreKnotSpan_sawtoothCurve_eq_squashedCircle {X h : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hh : ContDiff ℝ ∞ h) (hXp : ∀ s, X (s + 1) = X s) (hhp : ∀ s, h (s + 1) = h s)
    (hhb : ∀ s, |h s| ≤ 1 / 8) {r s₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hinj : ∀ s s', sawtooth r (s - s₀) = sawtooth r (s' - s₀) → h s = h s' →
      ∃ k : ℤ, s' = s + k)
    (hvel : ∀ s, deriv (fun s => sawtooth r (s - s₀)) s = 0 → deriv h s ≠ 0) :
    coreKnotSpan hπ o R A (fun s =>
        (!₂[X s, h s, sawtooth r (s - s₀)] : EuclideanSpace ℝ (Fin 3))) =
      coreKnotSpan hπ o R A squashedCircle := by
  rw [coreKnotSpan_sawtooth_eq_step_one hπ o R A hX hh hXp hhp hhb hr0 hr1 hinj hvel,
    coreKnotSpan_sawtooth_eq_step_two hπ o R A hh hhp hr0 hr1,
    coreKnotSpan_sawtooth_eq_step_three hπ o R A hr0 hr1,
    coreKnotSpan_sawtooth_eq_step_four hπ o R A r s₀,
    coreKnotSpan_sawtooth_eq_step_five hπ o R A s₀,
    coreKnotSpan_sawtooth_eq_step_six hπ o R A]

end Families

end Skein
