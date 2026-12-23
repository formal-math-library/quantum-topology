/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonRules.Transversal
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.Wall.ArcLengthwise
import Canon.Lemmas.Skein.Wall.EndAffine
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# The normal form of the ends of two parametrisations of the strip

Two parametrisations of stated tangles of the strip which belong to one picture of a relation
run along each other near the walls.  Near an end, an arc of the second is then an arc of the
first, run through from the end at a constant speed
(`Skein.KRel.exists_end_affine_of_runsAlongAt`).  Here the arcs of the second are
reparametrised lengthwise so that these speeds are `1`: the germs of the two systems have
identically the same arcs near the ends.  (The collar of a germ ties its shift to the lengthwise
parameter; without this normal form the collars of the two germs differ near the ends.)

## Main statements

* `Skein.Bigon.exists_reparam_of_end_affine`: the normal form, from the affine form of the ends.
* `Skein.Bigon.exists_reparam_sameEndGerms`: the normal form of a parametrisation which runs
  along another one outside a closed set off the walls.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The normal form of the ends, from their affine form.**  If near every end each arc of
`a'` is an arc of `a` near one of its ends, run through from the end at a constant speed, and
the two parametrisations have the same ends, then the arcs of `a'` can be reparametrised
lengthwise so that the germs of the two systems have identically the same arcs near the ends,
in both directions; the stated tangle and the transversals do not change.  (The distance `τ`
from the end `e` of an arc is the parameter `cond e (1 - τ) τ`.) -/
theorem exists_reparam_of_end_affine
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    (hend : ∀ (j' : Fin m') (e' : Bool), ∃ (j : Fin m) (e : Bool) (v η : ℝ), 0 < v ∧ 0 < η ∧
      η ≤ 1 ∧ v * η ≤ 1 ∧ ∀ τ ∈ Icc (0 : ℝ) η, ∀ t ∈ Icc (-1 : ℝ) 1,
        a' j' (cond e' (1 - τ) τ, t) = a j (cond e (1 - v * τ) (v * τ), t))
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} (he : bandEnds a σ = bandEnds a' σ') :
    ∃ (a'' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h'' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a'') (ε : ℝ), 0 < ε ∧
      StatedTangle.ofParam h'' σ' = StatedTangle.ofParam h' σ' ∧
      (∀ f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ, IsTransversal c' a'' f ↔ IsTransversal c' a' f) ∧
      SameEndGerms (clampArc a) (clampArc a'') ε ∧ SameEndGerms (clampArc a'') (clampArc a) ε := by
  choose J B v η hv hη hη1 hvη hrel using hend
  -- for every arc an increasing diffeomorphism with the slopes `1 / v` at the two ends
  choose θ ρ hθ hθd hρ hθ0 hθ1 using fun j' : Fin m' =>
    MonotoneInterpolation.exists_contDiff_endSlopes (hv j' false) (hv j' true)
  have h0 : ∀ j', θ j' 0 = 0 := fun j' => by rw [hθ0 j' 0 (hρ j').le, zero_div]
  have h1 : ∀ j', θ j' 1 = 1 := fun j' => by
    rw [hθ1 j' 1 (by linarith [hρ j']), sub_self, zero_div, sub_zero]
  have hbij := fun j' =>
    MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hθ j') (hθd j') (h0 j') (h1 j')
  obtain ⟨h'', hset, hends⟩ := h'.comp_lengthwise hθ hθd h0 h1
  -- a common distance from the ends
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ x : Fin m' × Bool, ε ≤ ρ x.1 ∧ ε ≤ v x.1 x.2 * η x.1 x.2) ∧
      0 < ε := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : Fin m' × Bool,
        ε ≤ ρ x.1 ∧ ε ≤ v x.1 x.2 * η x.1 x.2 := by
      refine Filter.eventually_all.2 fun x => ?_
      have hpos : 0 < min (ρ x.1) (v x.1 x.2 * η x.1 x.2) :=
        lt_min (hρ x.1) (mul_pos (hv x.1 x.2) (hη x.1 x.2))
      filter_upwards [Ioc_mem_nhdsGT hpos] with ε hε
      exact ⟨hε.2.trans (min_le_left _ _), hε.2.trans (min_le_right _ _)⟩
    exact (hev.and self_mem_nhdsWithin).exists
  -- the reparametrised arcs near the ends
  have key : ∀ (j' : Fin m') (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j' (θ j' (cond e' (1 - τ) τ), t) = a (J j' e') (cond (B j' e') (1 - τ) τ, t) := by
    intro j' e' τ hτ t ht
    obtain ⟨hερ, hεv⟩ := hε (j', e')
    have hθe : θ j' (cond e' (1 - τ) τ) = cond e' (1 - τ / v j' e') (τ / v j' e') := by
      cases e'
      · exact hθ0 j' τ (hτ.2.trans hερ)
      · change θ j' (1 - τ) = 1 - τ / v j' true
        rw [hθ1 j' (1 - τ) (by linarith [hτ.2]), sub_sub_cancel]
    have hmem : τ / v j' e' ∈ Icc (0 : ℝ) (η j' e') :=
      ⟨div_nonneg hτ.1 (hv j' e').le, by
        rw [div_le_iff₀ (hv j' e')]
        linarith [hτ.2, mul_comm (v j' e') (η j' e')]⟩
    rw [hθe, hrel j' e' _ hmem t ht, mul_div_cancel₀ _ (hv j' e').ne']
  -- every end of `a` is the end of `a'` with the same segment
  have hcond : ∀ e : Bool, cond e (1 - 0 : ℝ) 0 = _root_.Skein.endParam e := fun e => by
    cases e <;> simp [_root_.Skein.endParam]
  obtain ⟨g, hg, -⟩ := h.exists_equiv_of_bandEnds_eq h' he
  have hJ : ∀ x : Fin m × Bool, (J (g x).1 (g x).2, B (g x).1 (g x).2) = x := by
    intro x
    have hp : a' (g x).1 (_root_.Skein.endParam (g x).2, 0) ∈ endSegment a x := by
      rw [← hg x]
      exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hp' : a' (g x).1 (_root_.Skein.endParam (g x).2, 0) ∈
        endSegment a (J (g x).1 (g x).2, B (g x).1 (g x).2) := by
      refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have h2 := hrel (g x).1 (g x).2 0 ⟨le_rfl, (hη _ _).le⟩ 0 ⟨by norm_num, by norm_num⟩
      rw [mul_zero, hcond, hcond] at h2
      exact h2.symm
    exact h.eq_of_mem_endSegment hp' hp
  refine ⟨fun j p => a' j (θ j p.1, p.2), h'', ε, hε0, Subtype.ext ?_, fun f => ?_, ?_, ?_⟩
  · rw [StatedTangle.ofParam_val, StatedTangle.ofParam_val, hset, hends σ']
  · constructor
    · rintro ⟨k, s, hs, hk⟩
      rcases k with i | j
      · exact ⟨Sum.inl i, s, hs, hk⟩
      · exact ⟨Sum.inr j, θ j s, (hbij j).mapsTo hs, hk⟩
    · rintro ⟨k, s, hs, hk⟩
      rcases k with i | j
      · exact ⟨Sum.inl i, s, hs, hk⟩
      · obtain ⟨s', hs', rfl⟩ := (hbij j).surjOn hs
        exact ⟨Sum.inr j, s', hs', hk⟩
  · intro j' e'
    exact ⟨J j' e', B j' e', fun τ hτ s => key j' e' τ hτ _ (bandClamp_mem_Icc s)⟩
  · intro j e
    refine ⟨(g (j, e)).1, (g (j, e)).2, fun τ hτ s => ?_⟩
    have h2 := key (g (j, e)).1 (g (j, e)).2 τ hτ _ (bandClamp_mem_Icc s)
    have h3 := hJ (j, e)
    rw [(Prod.mk.inj h3).1, (Prod.mk.inj h3).2] at h2
    exact h2.symm

/-- **The normal form of the ends.**  Let the parametrisation `(c', a')` run along `(c, a)` at
all parameters whose core point is outside a closed set `K` which does not meet the walls, and
let the two parametrisations have the same ends.  Then the arcs of `a'` can be reparametrised
lengthwise so that the germs of the two systems have identically the same arcs near the ends,
in both directions; the stated tangle and the transversals do not change. -/
theorem exists_reparam_sameEndGerms
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {K : Set ((Icc (0 : ℝ) 1 × ℝ) × ℝ)} (hK : IsClosed K)
    (hKb : ∀ p ∈ K, p.1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hrun : ∀ x, ∀ s ∈ coreDom (n := n') (m := m') x, core c' a' x s ∉ K →
      (core c' a' x s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      RunsAlongAt c' a' c a x s)
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ} (he : bandEnds a σ = bandEnds a' σ') :
    ∃ (a'' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h'' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a'') (ε : ℝ), 0 < ε ∧
      StatedTangle.ofParam h'' σ' = StatedTangle.ofParam h' σ' ∧
      (∀ f : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ, IsTransversal c' a'' f ↔ IsTransversal c' a' f) ∧
      SameEndGerms (clampArc a) (clampArc a'') ε ∧ SameEndGerms (clampArc a'') (clampArc a) ε :=
  exists_reparam_of_end_affine h h'
    (fun j' e' => exists_end_affine_of_runsAlongAt h.1 h'.1 hK hKb hrun j' e') he

end Bigon

end Skein
