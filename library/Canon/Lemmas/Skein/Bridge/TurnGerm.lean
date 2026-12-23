/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Bridge.TurnSet
import Canon.Lemmas.Skein.Bridge.TurnWindow

/-!
# The turned crossing is a germ of bands

Let `b` be a family of bands whose two strips in a ball `φ` are the two bands of the standard
crossing, and `g` a smooth map of period `1` which is `b` over the core points off the ball and
the two turned strips (`Skein.Bridge.turnedOver`, `Skein.Bridge.turnedUnder`) in the two
windows.  Then `g` is a germ of bands with the cores of `b`, and at no point of a core is its
transversal opposite to the transversal of `b`.

Both maps are read at a core point through the values of their differentials on the lengthwise
vector `(1, 0)` and on the transversal vector `(0, 1)`.  The cores agree, so the lengthwise
values agree.  Over a core point off the ball the transversals agree as well.  Over a core point
in the ball, which lies in one of the two windows (`Skein.Bridge.exists_window_of_mem`), the
differentials are those of the strips in the ball (`Skein.Bridge.mfderiv_flat_over`,
`Skein.Bridge.mfderiv_turned_over`): the transversal of the flat strip is `(0, e / 4, 0)`, that
of the turned strip `(0, (e / 4) cos ρ, (sin ρ) / 4)` with `0 ≤ ρ ≤ π / 2`, and the lengthwise
vector has first coordinate `1`.  What is left is linear algebra in `ℝ³`.

## Main statements

* `Skein.Bridge.injective_and_pos_of_frame`: the linear algebra, for two linear maps of the
  plane read through an injective linear map of `ℝ³`.
* `Skein.Bridge.turned_core`: the turned crossing has the cores of the flat bands.
* `Skein.Bridge.isBandGerm_turned`: the turned crossing is a germ of bands, with transversals
  nowhere opposite to those of the flat bands.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bridge

/-! ### Linear algebra -/

section LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two linear maps `G`, `B` of the plane read through an injective linear map `D` of `ℝ³`: let
`B` send the lengthwise vector `(c, 0)` to `D u` and the transversal vector to `D wσ`, and let
`G` have the lengthwise value of `B` and send the transversal vector to `D wτ`, where `u` has a
nonzero coordinate which vanishes for `wσ` and `wτ`.  If `wτ ≠ 0` then `G` is injective, and if
`wτ` is a positive multiple of `wσ` whenever it is a multiple, then the transversal value of `G`
has a positive coefficient along that of `B` whenever it is a combination of the two values
of `B`. -/
theorem injective_and_pos_of_frame {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E} (hD : Injective D)
    {G B : ℝ × ℝ →L[ℝ] E} {c : ℝ} (hc : c ≠ 0) {u wσ wτ : EuclideanSpace ℝ (Fin 3)}
    (hB1 : B (c, 0) = D u) (hB2 : B (0, 1) = D wσ) (hG1 : G (1, 0) = B (1, 0))
    (hG2 : G (0, 1) = D wτ) {j : Fin 3} (hu : u j ≠ 0) (hwσ : wσ j = 0) (hwτ : wτ j = 0)
    (hwτ0 : wτ ≠ 0) (hpos : ∀ β : ℝ, wτ = β • wσ → 0 < β) :
    Injective G ∧ ∀ α β : ℝ, G (0, 1) = α • B (1, 0) + β • B (0, 1) → 0 < β := by
  have hB1' : B (1, 0) = D (c⁻¹ • u) := by
    rw [map_smul, ← hB1, ← map_smul]
    congr 1
    ext <;> simp [hc]
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, r⟩ h
    have hv : ((a, r) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + r • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, hG1, hB1', hG2, ← map_smul, ← map_smul, ← map_add,
      ← map_zero D] at h
    have h' := hD h
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwτ, mul_zero, add_zero,
      PiLp.zero_apply] at hj
    have ha : a = 0 := by
      rcases mul_eq_zero.mp hj with h0 | h0
      · exact h0
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (inv_eq_zero.mp h1) hc
        · exact absurd h1 hu
    subst ha
    rw [zero_smul, zero_add] at h'
    rcases smul_eq_zero.mp h' with hr | hw
    · rw [hr]
      rfl
    · exact absurd hw hwτ0
  · intro α β h
    rw [hG2, hB1', hB2, ← map_smul, ← map_smul, ← map_add] at h
    have h' := hD h
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwτ, hwσ, mul_zero, add_zero] at hj
    have hα : α = 0 := by
      rcases mul_eq_zero.mp hj.symm with h0 | h0
      · exact h0
      · rcases mul_eq_zero.mp h0 with h1 | h1
        · exact absurd (inv_eq_zero.mp h1) hc
        · exact absurd h1 hu
    subst hα
    rw [zero_smul, zero_add] at h'
    exact hpos β h'

/-- A linear map of the plane with the values of an injective one at the two vectors of the
basis is injective, and its value at the second vector has the coefficient `1` along the second
vector. -/
theorem injective_and_pos_of_eq {G B : ℝ × ℝ →L[ℝ] E} (hB : Injective B)
    (h1 : G (1, 0) = B (1, 0)) (h2 : G (0, 1) = B (0, 1)) :
    Injective G ∧ ∀ α β : ℝ, G (0, 1) = α • B (1, 0) + β • B (0, 1) → 0 < β := by
  have hGB : G = B := by
    ext
    · simpa using h1
    · simpa using h2
  subst hGB
  refine ⟨hB, fun α β h => ?_⟩
  rw [← map_smul, ← map_smul, ← map_add] at h
  have h' := congrArg Prod.snd (hB h)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, zero_add] at h'
  rw [← h']
  exact one_pos

/-- The transversal `((e / 4) cos ρ, (sin ρ) / 4)` of a strip turned by an angle `ρ` with
`0 ≤ cos ρ` is not zero, and it is a multiple of the flat transversal `(e / 4, 0)` by a positive
number only. -/
theorem turned_transversal {e ρ : ℝ} (he : |e| = 1) (hρ : 0 ≤ Real.cos ρ) :
    ¬(e / 4 * Real.cos ρ = 0 ∧ Real.sin ρ / 4 = 0) ∧
      ∀ β : ℝ, e / 4 * Real.cos ρ = β * (e / 4) → Real.sin ρ / 4 = β * 0 → 0 < β := by
  have he0 : e / 4 ≠ 0 := by
    intro h
    have h0 : e = 0 := by linarith
    rw [h0, abs_zero] at he
    exact zero_ne_one he
  have hsc := Real.sin_sq_add_cos_sq ρ
  constructor
  · rintro ⟨h1, h2⟩
    have hc : Real.cos ρ = 0 := (mul_eq_zero.mp h1).resolve_left he0
    have hs : Real.sin ρ = 0 := by linarith
    rw [hc, hs] at hsc
    norm_num at hsc
  · intro β h1 h2
    have hs : Real.sin ρ = 0 := by linarith
    have hc : Real.cos ρ = β := mul_left_cancel₀ he0 (h1.trans (mul_comm β (e / 4)))
    rw [← hc]
    refine lt_of_le_of_ne hρ fun h0 => ?_
    rw [← h0, hs] at hsc
    norm_num at hsc

end LinearAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b g : Fin n → ℝ × ℝ → M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-! ### The germ -/

/-- The turned crossing has the cores of the flat bands: off the ball it is the flat bands, and
in the two windows the middle lines of the turned strips are those of the flat strips. -/
theorem turned_core (hb : IsBandFamily J b) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hout : ∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall → g i (s, t) = b i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t))) (i : Fin n) (s : ℝ) :
    g i (s, 0) = b i (s, 0) := by
  by_cases h : b i (s, 0) ∈ φ '' standardBall
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    rcases exists_window_of_mem hb he₁ he₂ hover hunder hinter (by norm_num) h with
      ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, y, hy, k, hk⟩
    · have e2 := hover x hx 0 h0
      rw [mul_zero, hk] at e2
      have e3 := hgo x hx 0 (by norm_num)
      rw [hk, turnedOver_zero, ← e2] at e3
      rw [← apply_add_int_of_periodic (hper i) k s 0, e3]
      exact apply_add_int_of_periodic (hb.2.1 i) k s 0
    · have e2 := hunder y hy 0 h0
      rw [mul_zero, hk] at e2
      have e3 := hgu y hy 0 (by norm_num)
      rw [hk, turnedUnder_zero, ← e2] at e3
      rw [← apply_add_int_of_periodic (hper i) k s 0, e3]
      exact apply_add_int_of_periodic (hb.2.1 i) k s 0
  · exact hout i s 0 (by norm_num) h

/-- **The turned crossing is a germ of bands.**  Let the bands `b` meet the ball `φ` in the
standard crossing, carried by the two strips, and let `g` be smooth of period `1`, equal to `b`
over the core points off the ball and to the two turned strips in the two windows, for the
parameters `|t| ≤ 1 / 2` of the transversals.  Then `g` is a germ of bands with the cores of
`b`, and its transversals are nowhere opposite to those of `b`: where the transversal of `g` is
a combination of the lengthwise vector and of the transversal of `b`, the coefficient of the
latter is positive. -/
theorem isBandGerm_turned (hb : IsBandFamily J b)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) (_hinj : InjOn φ standardBall)
    (hder : ∀ p ∈ standardBall, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (g i)) (hper : ∀ i s t, g i (s + 1, t) = g i (s, t))
    (hout : ∀ i s t, |t| ≤ 1 / 2 → b i (s, 0) ∉ φ '' standardBall → g i (s, t) = b i (s, t))
    (hgo : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₁ (t₁ + c₁ * x, t) = φ (turnedOver e₁ (x, t)))
    (hgu : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ t, |t| ≤ 1 / 2 →
      g i₂ (t₂ + c₂ * y, t) = φ (turnedUnder e₂ (y, t))) :
    IsBandGerm J g ∧ (∀ i s, g i (s, 0) = b i (s, 0)) ∧
      ∀ i s, ∀ α β : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) J (g i) (s, 0) (0, 1) =
        α • mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (s, 0) (1, 0) +
          β • mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (s, 0) (0, 1) → 0 < β := by
  have hcore : ∀ i s, g i (s, 0) = b i (s, 0) :=
    turned_core hb he₁ he₂ hover hunder hinter hper hout hgo hgu
  have hgd : ∀ i (q : ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (g i) q := fun i q =>
    (hg i).mdifferentiableAt (by simp)
  have hbd : ∀ i (q : ℝ × ℝ), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (b i) q := fun i q =>
    (hb.1 i).mdifferentiableAt (by simp)
  have hφd : ∀ p, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p := fun p =>
    hφ.mdifferentiableAt (by simp)
  have key : ∀ i s, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (g i) (s, 0)) ∧
      ∀ α β : ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) J (g i) (s, 0) (0, 1) =
        α • mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (s, 0) (1, 0) +
          β • mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (s, 0) (0, 1) → 0 < β := by
    intro i s
    -- the cores agree, so the lengthwise values of the differentials agree
    have h10 : (mfderiv 𝓘(ℝ, ℝ × ℝ) J (g i) (s, 0) (1, 0) : E) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (s, 0) (1, 0) :=
      Manifold.mfderiv_apply_eq_of_eqOn_line uniqueDiffWithinAt_univ (mem_univ 0) (hgd i _)
        (hbd i _) fun u _ => by simpa using hcore i (s + u)
    by_cases h : b i (s, 0) ∈ φ '' standardBall
    · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases exists_window_of_mem hb he₁ he₂ hover hunder hinter (by norm_num) h with
        ⟨rfl, x, hx, k, hk⟩ | ⟨rfl, y, hy, k, hk⟩
      · -- in the window of the upper strip
        have hs : s = t₁ + c₁ * x + ((-k : ℤ) : ℝ) := by
          push_cast
          linarith
        obtain ⟨hB1, hB2⟩ := mfderiv_flat_over (hbd i _) (hφd _) (hb.2.1 i) he₁ hover hx hs
        have hG2 := mfderiv_turned_over (hgd i _) (hφd _) (hper i) hgo hx hs
        obtain ⟨hne, hpos⟩ := turned_transversal he₁ (cos_angle_nonneg x)
        refine injective_and_pos_of_frame (E := E)
          (hder _ (overStrip_mem_standardBall (p := (x, 0)) ⟨hx, h0⟩)) hc₁ hB1 hB2 h10 hG2
          (j := 0) (by simp) (by simp) (by simp) (fun hw => hne ?_) fun β hw => hpos β ?_ ?_
        · exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hw,
            by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hw⟩
        · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hw
        · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hw
      · -- in the window of the lower strip
        have hs : s = t₂ + c₂ * y + ((-k : ℤ) : ℝ) := by
          push_cast
          linarith
        obtain ⟨hB1, hB2⟩ := mfderiv_flat_under (hbd i _) (hφd _) (hb.2.1 i) he₂ hunder hy hs
        have hG2 := mfderiv_turned_under (hgd i _) (hφd _) (hper i) hgu hy hs
        obtain ⟨hne, hpos⟩ := turned_transversal he₂ (cos_angle_nonneg y)
        refine injective_and_pos_of_frame (E := E)
          (hder _ (underStrip_mem_standardBall (p := (y, 0)) ⟨hy, h0⟩)) hc₂ hB1 hB2 h10 hG2
          (j := 1) (by simp) (by simp) (by simp) (fun hw => hne ?_) fun β hw => hpos β ?_ ?_
        · exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hw,
            by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hw⟩
        · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hw
        · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hw
    · -- off the ball the transversals agree as well
      have h01 : (mfderiv 𝓘(ℝ, ℝ × ℝ) J (g i) (s, 0) (0, 1) : E) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) J (b i) (s, 0) (0, 1) :=
        Manifold.mfderiv_apply_eq_of_eqOn_line (s := Icc (-(1 / 2) : ℝ) (1 / 2))
          (uniqueDiffOn_Icc (by norm_num) 0 ⟨by norm_num, by norm_num⟩)
          ⟨by norm_num, by norm_num⟩ (hgd i _) (hbd i _)
          fun u hu => by simpa using hout i s u (abs_le.mpr hu) h
      exact injective_and_pos_of_eq (E := E) (hb.2.2.1 i s 0 (by norm_num)) h10 h01
  refine ⟨⟨hg, hper, fun i s => (key i s).1, fun i j s s' h => ?_, fun i s => ?_⟩, hcore,
    fun i s => (key i s).2⟩
  · rw [hcore, hcore] at h
    obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by norm_num) (by norm_num) h
    exact ⟨hij, hk⟩
  · rw [hcore]
    exact hb.2.2.2.2 i s 0 (by norm_num)

end Bridge

end Skein
