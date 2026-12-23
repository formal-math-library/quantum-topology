/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonStrip.Standing
import Canon.Lemmas.Skein.Wall.TripleParam
import Canon.Lemmas.Skein.ChebyshevFrobenius.CrossingSwap
import Canon.Lemmas.Skein.OrientedBall
import Canon.Skein.Bigon

/-!
# Parametrisations of a skein triple of the strip which stand upward in a ball

The three members of a skein triple of stated tangles of the strip have parametrisations whose
transversals through the ball of the triple are standing segments of the chart, all with one
sign (`Skein.StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple`).  Here the sign is
made positive: the half turn `Skein.KCF.crossingSwap`, `(x, y, z) ↦ (y, x, -z)`, is an oriented
coordinate ball of `ℝ³` which maps the standard cube and each of the three standard ribbons onto
itself and turns the standing segments upside down, so a ball with the sign `-1`, turned by it,
is a ball of the same triple with the sign `1`.

## Main statements

* `Skein.Bigon.crossingSwap_overRibbon`, `Skein.Bigon.crossingSwap_underRibbon`: the half turn
  exchanges the two ribbons of the standard crossing, upside down.
* `Skein.Bigon.image_crossingSwap_stdRibbon_inter`: the half turn maps each standard ribbon in
  the standard cube onto itself.
* `Skein.Bigon.exists_isStandingTriple`: the members of a skein triple of the strip have
  parametrisations which are standing upward in a ball of the triple
  (`Skein.Bigon.IsStandingTriple`).
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

/-- A band of a standard picture which is a lengthwise piece of a rectangle of a family stays
one when it is seen through another chart in which it is run through with the opposite
transverse direction. -/
theorem IsArcCrossStrip.of_flip_eq {W : Type*} {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    {φ ψ : EuclideanSpace ℝ (Fin 3) → W} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsArcCrossStrip a φ σ) (hσ : ∀ t s, ψ (σ' (t, s)) = φ (σ (t, -s))) :
    IsArcCrossStrip a ψ σ' := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  refine ⟨j, t₀, c, -e, hc, by rwa [abs_neg], fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h t ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨h0, h1, by rw [hσ, ← h2, neg_mul, mul_neg]⟩

namespace Bigon

/-- The half turn carries the upper ribbon of the standard crossing onto the lower ribbon, with
the opposite transverse direction. -/
theorem crossingSwap_overRibbon (t s : ℝ) :
    KCF.crossingSwap (overRibbon (t, s)) = underRibbon (t, -s) := by
  ext i
  fin_cases i
  · simp [KCF.crossingSwap, overRibbon, underRibbon]
  · simp [KCF.crossingSwap, overRibbon, underRibbon]
  · simp [KCF.crossingSwap, overRibbon, underRibbon]
    ring

/-- The half turn carries the lower ribbon of the standard crossing onto the upper ribbon, with
the opposite transverse direction. -/
theorem crossingSwap_underRibbon (t s : ℝ) :
    KCF.crossingSwap (underRibbon (t, s)) = overRibbon (t, -s) := by
  rw [← KCF.crossingSwap_crossingSwap (overRibbon (t, -s)), crossingSwap_overRibbon, neg_neg]

/-- The half turn maps each of the three standard ribbons of a skein triple into itself. -/
theorem crossingSwap_mem_stdRibbon (k : Fin 3) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ stdRibbon k) : KCF.crossingSwap p ∈ stdRibbon k := by
  fin_cases k
  · rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨h1, ?_⟩
      rw [KCF.crossingSwap_apply_two, KCF.crossingSwap_apply_one, ← abs_neg]
      rwa [show -(-p 2 + Real.smoothTransition (1 - p 0 * p 0)) =
        p 2 - Real.smoothTransition (1 - p 0 * p 0) by ring]
    · refine Or.inl ⟨h1, ?_⟩
      rw [KCF.crossingSwap_apply_two, KCF.crossingSwap_apply_zero, ← abs_neg]
      rwa [show -(-p 2 - Real.smoothTransition (1 - p 1 * p 1)) =
        p 2 + Real.smoothTransition (1 - p 1 * p 1) by ring]
  · obtain ⟨h1, h2⟩ := hp
    refine ⟨by rwa [KCF.crossingSwap_apply_two, abs_neg], ?_⟩
    rw [KCF.crossingSwap_apply_zero, KCF.crossingSwap_apply_one, abs_sub_comm, add_comm]
    exact h2
  · obtain ⟨h1, h2⟩ := hp
    refine ⟨by rwa [KCF.crossingSwap_apply_two, abs_neg], ?_⟩
    rw [KCF.crossingSwap_apply_zero, KCF.crossingSwap_apply_one, add_comm, ← smoothAbs_neg,
      neg_sub]
    exact h2

/-- The half turn maps the part in the standard cube of each of the three standard ribbons of a
skein triple onto itself. -/
theorem image_crossingSwap_stdRibbon_inter (k : Fin 3) :
    KCF.crossingSwap '' (stdRibbon k ∩ standardBall) = stdRibbon k ∩ standardBall := by
  ext p
  constructor
  · rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
    exact ⟨crossingSwap_mem_stdRibbon k hq, KCF.crossingSwap_mem_standardBall hqb⟩
  · rintro ⟨hp, hpb⟩
    exact ⟨KCF.crossingSwap p,
      ⟨crossingSwap_mem_stdRibbon k hp, KCF.crossingSwap_mem_standardBall hpb⟩,
      KCF.crossingSwap_crossingSwap p⟩

/-- The members of a skein triple of stated tangles of the strip have
parametrisations which are standing upward in a ball of the triple: the ball of the triple if
the sign of its standing transversals is `1`, and this ball turned by the half turn
`Skein.KCF.crossingSwap` if the sign is `-1`. -/
theorem exists_isStandingTriple
    {Tp TA TB : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : StatedTangle.IsSkeinTriple orientation Tp TA TB) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (n m : Fin 3 → ℕ)
      (c : ∀ k, Fin (n k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a : ∀ k, Fin (m k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (σ : ∀ k, Fin (m k) → Bool → ℤˣ)
      (hc : ∀ k, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c k) (a k)),
      IsOrientedBall (thickenedOrientation orientation) φ ∧
      Tp = StatedTangle.ofParam (hc 0) (σ 0) ∧ TA = StatedTangle.ofParam (hc 1) (σ 1) ∧
      TB = StatedTangle.ofParam (hc 2) (σ 2) ∧ IsStandingTriple φ c a σ := by
  obtain ⟨φ, hφ, hpar, hp, hA, hB, houtA, houtB, heA, heB⟩ := h
  obtain ⟨n, m, c, a, σ, hc, hTp, hTA, hTB, hover, hunder, htr, hrun, e, he, hst⟩ :=
    StatedTangle.exists_param_runsAlong_standing_of_isSkeinTriple hφ hpar hp hA hB houtA houtB
      heA heB
  -- the sets of the three members, in the parametrisations
  have hset : ∀ k, bandSystemSet (c k) (a k) ∩ φ '' standardBall =
      φ '' (stdRibbon k ∩ standardBall) := by
    intro k
    fin_cases k
    · rw [hTp] at hp
      exact hp
    · rw [hTA] at hA
      exact hA
    · rw [hTB] at hB
      exact hB
  have hout : ∀ k, bandSystemSet (c 0) (a 0) \ φ '' standardBall =
      bandSystemSet (c k) (a k) \ φ '' standardBall := by
    intro k
    fin_cases k
    · rfl
    · rw [hTp, hTA] at houtA
      exact houtA
    · rw [hTp, hTB] at houtB
      exact houtB
  have hends : ∀ k, bandEnds (a 0) (σ 0) = bandEnds (a k) (σ k) := by
    intro k
    fin_cases k
    · rfl
    · rw [hTp, hTA] at heA
      exact heA
    · rw [hTp, hTB] at heB
      exact heB
  rcases (abs_eq zero_le_one).1 he with rfl | rfl
  · refine ⟨φ, n, m, c, a, σ, hc, hφ, hTp, hTA, hTB, hset, hover, hunder, htr, hrun, ?_, hout,
      hends⟩
    intro k x s hs hcore
    obtain ⟨q, hq, hq2, hqt⟩ := hst k x s hs hcore
    exact ⟨q, hq, hq2, fun t ht => by rw [hqt t ht, one_mul]⟩
  · -- the ball turned by the half turn
    have hball : (φ ∘ KCF.crossingSwap) '' standardBall = φ '' standardBall := by
      rw [image_comp, KCF.image_crossingSwap_standardBall]
    have hφ' : IsOrientedBall (thickenedOrientation orientation) (φ ∘ KCF.crossingSwap) :=
      hφ.comp_euclidean KCF.isOrientedBall_crossingSwap
        KCF.image_crossingSwap_standardBall.subset
    have hfo : ∀ t s : ℝ, (φ ∘ KCF.crossingSwap) (overRibbon (t, s)) =
        φ (underRibbon (t, -s)) := fun t s => by
      rw [Function.comp_apply, crossingSwap_overRibbon]
    have hfu : ∀ t s : ℝ, (φ ∘ KCF.crossingSwap) (underRibbon (t, s)) =
        φ (overRibbon (t, -s)) := fun t s => by
      rw [Function.comp_apply, crossingSwap_underRibbon]
    refine ⟨φ ∘ KCF.crossingSwap, n, m, c, a, σ, hc, hφ', hTp, hTA, hTB, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hends⟩
    · intro k
      rw [hball, image_comp, image_crossingSwap_stdRibbon_inter]
      exact hset k
    · exact hunder.imp (fun h => h.of_eq_flip hfo) fun h => h.of_flip_eq hfo
    · exact hover.imp (fun h => h.of_eq_flip hfu) fun h => h.of_flip_eq hfu
    · rw [hball]
      exact htr
    · rw [hball]
      exact hrun
    · intro k x s hs hcore
      rw [hball] at hcore
      obtain ⟨q, hq, hq2, hqt⟩ := hst k x s hs hcore
      refine ⟨KCF.crossingSwap q, KCF.crossingSwap_mem_standardBall hq, fun hk => ?_,
        fun t ht => ?_⟩
      · rw [KCF.crossingSwap_apply_two, hq2 hk, neg_zero]
      · rw [hqt t ht, Function.comp_apply]
        congr 1
        ext i
        fin_cases i
        · simp [KCF.crossingSwap]
        · simp [KCF.crossingSwap]
        · simp [KCF.crossingSwap]
          ring
    · rw [hball]
      exact hout

end Bigon

end Skein
