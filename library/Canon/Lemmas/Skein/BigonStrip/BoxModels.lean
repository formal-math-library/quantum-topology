/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonLeftWord
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.BigonRules.BoxChart
import Canon.Lemmas.Skein.BigonRules.CollarAgree
import Canon.Lemmas.Skein.BigonRules.EndNormalForm
import Canon.Lemmas.Skein.BigonRules.PictureIn
import Canon.Lemmas.Skein.BigonRules.Standing
import Canon.Lemmas.Skein.BigonRules.Value
import Canon.Lemmas.Skein.BigonStrip.Standing
import Canon.Lemmas.Skein.BigonStrip.StdCores

/-!
# Box models of a skein triple of the strip which is standing upward in a ball

Three parametrisations of stated tangles of the strip which are standing upward in a ball
(`Skein.Bigon.IsStandingTriple`) are the members of a skein triple in normal position.  This
file carries them to the box: the collars of their germs, taken at one width for the three
members, have box models, and the framed sets of these are known everywhere.

## Main statements

* `Skein.Bigon.exists_boxModels_of_isStandingTriple`: the box models of the three members have
  the values of a bracket for one pair of words; inside the image of the cube of the pictures
  their framed sets are exactly the standard cores with the vectors
  `(1 / 4) • fderiv ℝ (boxChart φ) x (0, 0, 1)`; outside it the three framed sets agree; and
  every framed point of the middle zone is the image of a point of a core.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {R : Type*} [CommRing R]

/-- The end germs stay the same up to a smaller distance. -/
theorem SameEndGerms.mono {m m' : ℕ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε ε' : ℝ} (h : SameEndGerms a a' ε)
    (hε : ε' ≤ ε) : SameEndGerms a a' ε' := by
  intro j' e'
  obtain ⟨j, e, hje⟩ := h j' e'
  exact ⟨j, e, fun τ hτ s => hje τ ⟨hτ.1, hτ.2.trans hε⟩ s⟩

/-- Having the same end germs is transitive. -/
theorem SameEndGerms.trans {m m' m'' : ℕ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a'' : Fin m'' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε : ℝ} (h : SameEndGerms a a' ε)
    (h' : SameEndGerms a' a'' ε) : SameEndGerms a a'' ε := by
  intro j'' e''
  obtain ⟨j', e', h1⟩ := h' j'' e''
  obtain ⟨j, e, h2⟩ := h j' e'
  exact ⟨j, e, fun τ hτ s => (h1 τ hτ s).trans (h2 τ hτ s)⟩

/-- The standing segment of length `1/2` over a point of the cube. -/
private theorem pt3_add_smul (x : ℝ × ℝ × ℝ) (t : ℝ) :
    pt3 (x + (1 / 4 * 1 * t) • ((0, 0, 1) : ℝ × ℝ × ℝ)) = !₂[x.1, x.2.1, x.2.2 + t / 4] := by
  simp only [pt3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, mul_one]
  congr 2
  ring_nf

/-- **Box models of a standing triple.**  Parametrisations which are standing upward in a ball
have box models, of the collars of their germs at one width, with the values of a bracket for
one pair of words, whose framed sets are, inside the image of the cube, exactly the standard
cores with the vectors `(1/4) • fderiv (boxChart φ) x e₃`, and the same outside the image of the
cube; every framed point in the middle zone comes from a point of a core. -/
theorem exists_boxModels_of_isStandingTriple {w : Rˣ} {b : Bool}
    {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}
    (hkb : IsBracket w b kb) {φ : EuclideanSpace ℝ (Fin 3) → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation orientation) φ) {n m : Fin 3 → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a : ∀ k, Fin (m k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {σ : ∀ k, Fin (m k) → Bool → ℤˣ}
    (hc : ∀ k, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c k) (a k))
    (h : IsStandingTriple φ c a σ) :
    ∃ (s t : List ℤˣ) (ξ : ℝ) (B : ∀ k : Fin 3, FramedTangleB (m k) (n k)), 0 < ξ ∧
      (∀ p ∈ φ '' standardBall, ξ ≤ (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) ≤ 1 - ξ) ∧
      (∀ k, (B k).width = 1 ∧ (B k).height = 1) ∧
      (∀ k, kb (StatedTangle.ofParam (hc k) (σ k)) = boxValue w b (B k) s t) ∧
      (∀ k (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), q.1 ∈ boxChart φ '' FramedTangleB.pictureCube →
        (q ∈ (B k).framing ↔ ∃ x ∈ stdCore k ∩ FramedTangleB.pictureCube,
          q = (boxChart φ x, (1 / 4 : ℝ) • fderiv ℝ (boxChart φ) x (0, 0, 1)))) ∧
      (∀ k (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), q.1 ∉ boxChart φ '' FramedTangleB.pictureCube →
        (q ∈ (B 0).framing ↔ q ∈ (B k).framing)) ∧
      ∀ k, ∀ q ∈ (B k).framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
        ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
          q.1 = boxMap (collarPt (core (c k) (a k) x s)) := by
  obtain ⟨hset, hover, hunder, hin, hrun, hst, -, hends⟩ := h
  have hK : IsClosed (φ '' standardBall) := isClosed_image_standardBall hφ
  obtain ⟨ξ, hξ, -, hball⟩ := exists_ball_margin hφ
  have hKb : ∀ p ∈ φ '' standardBall,
      p.1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
    intro p hp' hb
    rw [mem_boundary_strip_iff] at hb
    have := hball p hp'
    rcases hb with hb | hb <;> linarith [this.1, this.2]
  -- normal forms of the three members: the ends of the arcs are those of the first member
  have hnf : ∀ k, ∃ (a'' : Fin (m k) → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h'' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (c k) a'') (ε : ℝ), 0 < ε ∧
      StatedTangle.ofParam h'' (σ k) = StatedTangle.ofParam (hc k) (σ k) ∧
      (∀ f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
        IsTransversal (c k) a'' f ↔ IsTransversal (c k) (a k) f) ∧
      SameEndGerms (clampArc (a 0)) (clampArc a'') ε ∧
      SameEndGerms (clampArc a'') (clampArc (a 0)) ε := fun k =>
    exists_reparam_sameEndGerms (hc 0) (hc k) hK hKb
      (fun x s hs hx hb => hrun k 0 x s hs hx hb) (hends k)
  choose a' h' ε hε eT htr hse hse' using hnf
  have hends' : ∀ k, bandEnds (a 0) (σ 0) = bandEnds (a' k) (σ k) := fun k =>
    (hends k).trans (congrArg
      (fun T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) => T.1.2)
      (eT k)).symm
  -- the germs, their collar widths and end margins, and one width for all
  have hg := fun k => (h' k).isTangleGerm_clampArc
  choose d hd using fun k => exists_isCollarWidth (hg k)
  choose η hη hend using fun k => exists_end_margin (hg k) hξ
  obtain ⟨δ, hδ, hδ1, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k, δ ≤ min (d k) (min (ε k) (η k)) := by
    obtain ⟨k₀, hk₀⟩ := Finite.exists_min fun k => min (d k) (min (ε k) (η k))
    exact ⟨min 1 (min (d k₀) (min (ε k₀) (η k₀))),
      lt_min one_pos (lt_min (hd k₀).1 (lt_min (hε k₀) (hη k₀))), min_le_left _ _,
      fun k => (min_le_right _ _).trans (hk₀ k)⟩
  have hδd : ∀ k, δ ≤ d k := fun k => (hle k).trans (min_le_left _ _)
  have hδε : ∀ k, δ ≤ ε k := fun k => (hle k).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδη : ∀ k, δ ≤ η k := fun k => (hle k).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hw := fun k => (hd k).mono hδ (hδd k)
  have hendδ : ∀ k (j : Fin (m k)) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) δ,
      |((clampArc (a' k) j (endAt e' τ, 0)).1.1 : ℝ) -
        ((clampArc (a' k) j (endAt e' 0, 0)).1.1 : ℝ)| < ξ := fun k j e' τ hτ =>
    hend k j e' τ ⟨hτ.1, hτ.2.trans (hδη k)⟩
  -- the box models
  choose B hB using fun k => (hw k).exists_isBoxModel (hg k)
  -- the transversals through the ball
  have stand : ∀ k, (∀ x ∈ stdCore k ∩ FramedTangleB.pictureCube,
      IsTransversal (c k) (a k) fun t => φ !₂[x.1, x.2.1, x.2.2 + t / 4]) ∧
      ∀ f, IsTransversal (c k) (a k) f → f 0 ∈ φ '' standardBall →
        ∃ x ∈ stdCore k ∩ FramedTangleB.pictureCube,
          ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), f t = φ !₂[x.1, x.2.1, x.2.2 + t / 4] := by
    have he : |(1 : ℝ)| = 1 := abs_one
    have hst' : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
        core (c k) (a k) x s ∈ φ '' standardBall →
        ∃ q ∈ standardBall, (k ≠ 0 → q 2 = 0) ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
          Sum.elim (c k) (a k) x (s, t) = φ !₂[q 0, q 1, q 2 + 1 * t / 4] := by
      intro k x s hs hx
      obtain ⟨q, hq, hq2, hqt⟩ := hst k x s hs hx
      exact ⟨q, hq, hq2, fun t ht => by rw [one_mul]; exact hqt t ht⟩
    have h0 := standing_crossing hφ (hset 0) hover hunder he fun x s hs hx => by
      obtain ⟨q, hq, -, hqt⟩ := hst' 0 x s hs hx
      exact ⟨q, hq, hqt⟩
    have h1 := standing_aSmoothing hφ (hset 1) (hin 1) he fun x s hs hx => by
      obtain ⟨q, hq, hq2, hqt⟩ := hst' 1 x s hs hx
      exact ⟨q, hq, hq2 (by decide), hqt⟩
    have h2 := standing_bSmoothing hφ (hset 2) (hin 2) he fun x s hs hx => by
      obtain ⟨q, hq, hq2, hqt⟩ := hst' 2 x s hs hx
      exact ⟨q, hq, hq2 (by decide), hqt⟩
    simp only [one_mul] at h0 h1 h2
    intro k
    fin_cases k
    exacts [h0, h1, h2]
  -- the transversals outside the ball
  have run : ∀ k l : Fin 3, ∀ f, IsTransversal (c k) (clampArc (a' k)) f →
      f 0 ∉ φ '' standardBall →
      (f 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      IsTransversal (c l) (clampArc (a' l)) f := by
    intro k l f hf hf0 hfb
    obtain ⟨x, s, hs, hx⟩ := (htr k f).1 (isTransversal_clampArc_iff.1 hf)
    have h0 : core (c k) (a k) x s = f 0 := by
      have := hx 0 ⟨by norm_num, by norm_num⟩
      rcases x with i | j <;> exact this
    have hr := hrun k l x s hs (by rw [h0]; exact hf0) (by rw [h0]; exact hfb)
    exact isTransversal_clampArc_iff.2 ((htr l f).2 (hr.isTransversal.congr hx))
  refine ⟨leftWord (a 0) (σ 0), rightWord (a 0) (σ 0), ξ, B, hξ, hball,
    fun k => ⟨(hB k).1, (hB k).2.1⟩, fun k => ?_, fun k q hq => ?_, fun k q hq => ?_,
    fun k q hq hz hz' => ?_⟩
  · -- the values
    rw [← eT k, leftWord_eq_of_bandEnds_eq (hc 0) (h' k) (hends' k),
      ← rightWord_eq_of_bandEnds_eq (hc 0) (h' k) (hends' k)]
    exact hkb.eq_boxValue (h' k) (σ k) (hw k) (hB k)
  · -- inside the image of the cube
    have key := mem_framing_iff_of_isBoxModel hφ (hg k) (P := stdCore k)
      (ν := fun _ => (0, 0, 1)) (e := 1) (l := 1 / 4) ⟨hδ, hδ1⟩ hball (hendδ k)
      (fun x hx => by
        simp only [pt3_add_smul]
        exact isTransversal_clampArc_iff.2 ((htr k _).2 ((stand k).1 x hx)))
      (fun f hf hf0 => by
        simp only [pt3_add_smul]
        exact (stand k).2 f ((htr k _).1 (isTransversal_clampArc_iff.1 hf)) hf0) (hB k) q hq
    simpa only [mul_one] using key
  · -- outside the image of the cube
    rw [(hB 0).framing_eq, (hB k).framing_eq]
    exact germFraming_collar_iff (hg 0) (hg k) ⟨hδ, le_rfl⟩ hδ1
      (((hse' 0).mono (hδε 0)).trans ((hse k).mono (hδε k)))
      (((hse' k).mono (hδε k)).trans ((hse 0).mono (hδε 0))) (run 0 k) (run k 0) q
      (by rwa [← image_boxChart_pictureCube])
  · -- the middle zone: a core point of the normal form is a core point of the member
    obtain ⟨x, s, hs, hx⟩ := exists_core_of_mem_framing (hg k) ⟨hδ, hδ1⟩ (hendδ k) (hB k) hq hz
      hz'
    obtain ⟨x', s', hs', hx'⟩ := (htr k _).1 (isTransversal_elim (c k) (a' k) x hs)
    refine ⟨x', s', hs', ?_⟩
    have h0 := hx' 0 ⟨by norm_num, by norm_num⟩
    have e : core (c k) (clampArc (a' k)) x s = core (c k) (a k) x' s' := by
      rcases x with i | j <;> rcases x' with i' | j'
      · exact h0.symm
      · exact h0.symm
      · exact (clampArc_zero (a' k) j s).trans h0.symm
      · exact (clampArc_zero (a' k) j s).trans h0.symm
    rw [← e]
    exact hx

end Bigon

end Skein
