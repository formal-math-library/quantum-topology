/-
A crossing of a family of bands with some of its bands run backwards; the Hopf link.
-/
import Canon.Lemmas.Skein.FramedSkein.LinkingInvariance
import Canon.Lemmas.Skein.HopfCrossingChange

/-!
# Crossings with reversed strands

The sign of a crossing of a family of bands depends on the directions of the two strands: when
one of them is run backwards the crossing changes its sign.  A pair of families of bands of
`ℝ³` which differ by the change of a crossing is described by the windows in which they run
through the ball (`Skein.CrossingJump.IsCrossingPair`); running some of the bands of both
families backwards multiplies the speeds in the windows by the signs
(`Skein.CrossingJump.IsCrossingPair.reverse`), and the total linking integrals of the two
families differ by `8π` times the sign of the product of the two speeds
(`Skein.CrossingJump.IsCrossingPair.totalLinkingIntegral_eq`).

The two Hopf links of `Canon.Lemmas.Skein.HopfCrossingChange` form such a pair, with both speeds
positive (`Skein.HopfTriple.isCrossingPair_hopf`); with one of the two components reversed the
speeds have opposite signs and the total linking integral of the first link is `8π` less than
that of the second (`Skein.HopfTriple.totalLinkingIntegral_hopf_reverse`).
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace CrossingJump

open KauffmanSphere (E3)

variable {φ : E3 → E3} {n : ℕ} {b b' : Fin n → ℝ × ℝ → E3} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- The families of bands `b` and `b'` of `ℝ³` differ by the change of a crossing: `b` runs
through the oriented coordinate ball `φ` as the standard crossing, in the windows with the
parameters `t₁ c₁ e₁` and `t₂ c₂ e₂` of its bands `i₁` and `i₂`, the family `b'` runs through
the same windows as the crossing with the other strand on top, and outside the ball the two
families agree point by point. -/
structure IsCrossingPair (φ : E3 → E3) {n : ℕ} (b b' : Fin n → ℝ × ℝ → E3) (i₁ i₂ : Fin n)
    (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ) : Prop where
  /-- The first family runs through the ball as the standard crossing. -/
  crossing : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂
  /-- The second family is a family of bands. -/
  bands' : IsBandFamily 𝓘(ℝ, E3) b'
  /-- In the first window the second family is the lower band of the opposite crossing. -/
  upper' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b' i₁ (t₁ + c₁ * t, e₁ * s) = φ (oppositeUnderStrip (t, s))
  /-- In the second window the second family is the upper band of the opposite crossing. -/
  lower' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b' i₂ (t₂ + c₂ * t, e₂ * s) = φ (oppositeOverStrip (t, s))
  /-- Outside the ball the two families agree. -/
  outside : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall → b' i (s, t) = b i (s, t)

/-- A crossing with some of the bands run backwards: the speeds in the two windows are
multiplied by the signs of their bands. -/
theorem IsCrossing.reverse (h : IsCrossing φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsCrossing φ (fun i p => b i (ε i * p.1, p.2)) i₁ i₂ (ε i₁ * t₁) (ε i₁ * c₁) e₁
      (ε i₂ * t₂) (ε i₂ * c₂) e₂ := by
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have hεε : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have key : ∀ (i : Fin n) (t₀ c t : ℝ), ε i * (ε i * t₀ + ε i * c * t) = t₀ + c * t := by
    intro i t₀ c t
    calc ε i * (ε i * t₀ + ε i * c * t) = ε i * ε i * (t₀ + c * t) := by ring
      _ = t₀ + c * t := by rw [hεε, one_mul]
  refine ⟨h.ball, h.bands.mulSign hε, mul_ne_zero (hε0 _) h.c₁_ne, mul_ne_zero (hε0 _) h.c₂_ne,
    h.abs_e₁, h.abs_e₂, fun t ht s hs => ?_, fun t ht s hs => ?_, ?_⟩
  · change b i₁ (ε i₁ * (ε i₁ * t₁ + ε i₁ * c₁ * t), e₁ * s) = _
    rw [key]
    exact h.upper t ht s hs
  · change b i₂ (ε i₂ * (ε i₂ * t₂ + ε i₂ * c₂ * t), e₂ * s) = _
    rw [key]
    exact h.lower t ht s hs
  · rw [bandSet_mulSign b hε]
    exact h.inter

namespace IsCrossingPair

/-- The total linking integrals of the two families of a crossing pair differ by `8π` times the
sign of the product of the two speeds. -/
theorem totalLinkingIntegral_eq (h : IsCrossingPair φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) :
    totalLinkingIntegral b = totalLinkingIntegral b' + 8 * Real.pi * Real.sign (c₁ * c₂) :=
  h.crossing.totalLinkingIntegral_eq h.bands'.2.1 h.upper' h.lower' h.outside

/-- A crossing pair with some of the bands of both families run backwards: the speeds in the two
windows are multiplied by the signs of their bands. -/
theorem reverse (h : IsCrossingPair φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    IsCrossingPair φ (fun i p => b i (ε i * p.1, p.2)) (fun i p => b' i (ε i * p.1, p.2)) i₁ i₂
      (ε i₁ * t₁) (ε i₁ * c₁) e₁ (ε i₂ * t₂) (ε i₂ * c₂) e₂ := by
  have hεε : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> rw [h] <;> norm_num
  have key : ∀ (i : Fin n) (t₀ c t : ℝ), ε i * (ε i * t₀ + ε i * c * t) = t₀ + c * t := by
    intro i t₀ c t
    calc ε i * (ε i * t₀ + ε i * c * t) = ε i * ε i * (t₀ + c * t) := by ring
      _ = t₀ + c * t := by rw [hεε, one_mul]
  refine ⟨h.crossing.reverse hε, h.bands'.mulSign hε, fun t ht s hs => ?_, fun t ht s hs => ?_,
    fun i s t ht hn => h.outside i (ε i * s) t ht hn⟩
  · change b' i₁ (ε i₁ * (ε i₁ * t₁ + ε i₁ * c₁ * t), e₁ * s) = _
    rw [key]
    exact h.upper' t ht s hs
  · change b' i₂ (ε i₂ * (ε i₂ * t₂ + ε i₂ * c₂ * t), e₂ * s) = _
    rw [key]
    exact h.lower' t ht s hs

/-- The two families of a crossing pair, in the words of a crossing change whose two speeds are
subject to the conditions `P` and `Q`. -/
theorem exists_orientedBall (h : IsCrossingPair φ b b' i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂)
    (P Q : ℝ → Prop) (hP : P c₁) (hQ : Q c₂) :
    ∃ φ : E3 → E3, IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
      IsBandFamily 𝓘(ℝ, E3) b ∧ IsBandFamily 𝓘(ℝ, E3) b' ∧
      (∃ (i : Fin n) (t₀ c e : ℝ), P c ∧ |e| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          b i (t₀ + c * t, e * s) = φ (overStrip (t, s)) ∧
            b' i (t₀ + c * t, e * s) = φ (oppositeUnderStrip (t, s))) ∧
      (∃ (j : Fin n) (t₀ c e : ℝ), Q c ∧ |e| = 1 ∧
        ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
          b j (t₀ + c * t, e * s) = φ (underStrip (t, s)) ∧
            b' j (t₀ + c * t, e * s) = φ (oppositeOverStrip (t, s))) ∧
      bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall → b' i (s, t) = b i (s, t) :=
  ⟨φ, h.crossing.ball, h.crossing.bands, h.bands',
    ⟨i₁, t₁, c₁, e₁, hP, h.crossing.abs_e₁, fun t ht s hs =>
      ⟨h.crossing.upper t ht s hs, h.upper' t ht s hs⟩⟩,
    ⟨i₂, t₂, c₂, e₂, hQ, h.crossing.abs_e₂, fun t ht s hs =>
      ⟨h.crossing.lower t ht s hs, h.lower' t ht s hs⟩⟩, h.crossing.inter, h.outside⟩

end IsCrossingPair

end CrossingJump

namespace HopfTriple

open Skein.TorusChart CrossingJump

open KauffmanSphere (E3)

/-- The two Hopf links form a crossing pair in the chart of the thickened torus: the meridian
band is the upper band and the equator band the lower band of the crossing of `L₊`, both run
with the speed `1/10`. -/
theorem isCrossingPair_hopf :
    IsCrossingPair torusChart plusBands ![minusBands 1, minusBands 0] 0 1 0 (1 / 10) 1 0
      (1 / 10) 1 := by
  have hI : ∀ t ∈ Icc (-3 : ℝ) 3, |t| ≤ 5 := fun t ht =>
    abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨⟨⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    isBandFamily_plusBands, by norm_num, by norm_num, abs_one, abs_one, fun t ht s _ => ?_,
    fun t ht s _ => ?_, bandSet_plusBands_inter⟩, isBandFamily_minusBands_swap,
    fun t ht s _ => ?_, fun t ht s _ => ?_,
    fun i s t ht h => minusBands_swap_eq_plusBands i s t ht h⟩
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_zero_apply (hI t ht)]
    rfl
  · rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, plusBands_one_apply (hI t ht)]
    rfl
  · change minusBands 1 (0 + 1 / 10 * t, 1 * s) = _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_one_apply (hI t ht)]
    rfl
  · change minusBands 0 (0 + 1 / 10 * t, 1 * s) = _
    rw [zero_add, one_mul, show 1 / 10 * t = t / 10 by ring, minusBands_zero_apply (hI t ht)]
    rfl

/-- The two Hopf links with the first component of both run backwards form a crossing pair with
the speeds `-1/10` and `1/10`. -/
theorem isCrossingPair_hopf_reverse_fst :
    IsCrossingPair torusChart (fun i p => plusBands i (![-1, 1] i * p.1, p.2))
      (fun i p => ![minusBands 1, minusBands 0] i (![-1, 1] i * p.1, p.2)) 0 1 0 (-(1 / 10)) 1
      0 (1 / 10) 1 := by
  have h := isCrossingPair_hopf.reverse (ε := ![-1, 1])
    (fun i => by fin_cases i <;> simp)
  simpa using h

/-- The two Hopf links with the second component of both run backwards form a crossing pair with
the speeds `1/10` and `-1/10`. -/
theorem isCrossingPair_hopf_reverse_snd :
    IsCrossingPair torusChart (fun i p => plusBands i (![1, -1] i * p.1, p.2))
      (fun i p => ![minusBands 1, minusBands 0] i (![1, -1] i * p.1, p.2)) 0 1 0 (1 / 10) 1
      0 (-(1 / 10)) 1 := by
  have h := isCrossingPair_hopf.reverse (ε := ![1, -1])
    (fun i => by fin_cases i <;> simp)
  simpa using h

/-- **The Hopf link with one component reversed.**  With one of the two components of both Hopf
links run backwards, the total linking integral of the first link is `8π` less than that of the
second: its crossing in the chart is now negative. -/
theorem totalLinkingIntegral_hopf_reverse :
    totalLinkingIntegral (fun i p => plusBands i (![-1, 1] i * p.1, p.2)) =
        totalLinkingIntegral
          (fun i p => ![minusBands 1, minusBands 0] i (![-1, 1] i * p.1, p.2)) - 8 * Real.pi ∧
      totalLinkingIntegral (fun i p => plusBands i (![1, -1] i * p.1, p.2)) =
        totalLinkingIntegral
          (fun i p => ![minusBands 1, minusBands 0] i (![1, -1] i * p.1, p.2)) - 8 * Real.pi := by
  have h1 := isCrossingPair_hopf_reverse_fst.totalLinkingIntegral_eq
  have h2 := isCrossingPair_hopf_reverse_snd.totalLinkingIntegral_eq
  rw [Real.sign_of_neg (by norm_num)] at h1 h2
  exact ⟨by linarith, by linarith⟩

end HopfTriple

end Skein
