/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Param
import Canon.Lemmas.Skein.BigonRules.EndNormalForm

/-!
# The ends of an exchange parametrisation in normal form

The ends of the second system of an exchange of states at a wall of the strip
(`Skein.Bigon.IsExchangeParam`) are ends of the first system, run through from the end at a
constant speed.  Here the arcs of the second system are reparametrised lengthwise so that these
speeds are `1`: the germ of the new system has identically the ends of the germ of the first
one, and the ends of the first system other than the two ends of the strands of the picture are
identically ends of the new system.  (The collar of a germ ties its shift to the lengthwise
parameter; the collars of the two germs agree near these ends only in this normal form.)

## Main statements

* `Skein.Bigon.IsExchangeParam.exists_reparam`: the normal form of the ends of an exchange
  parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f q : ℝ → ℝ}
  {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ} {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ v : ℝ}

/-- **The normal form of the ends of an exchange parametrisation.**  The arcs of the second
system of an exchange parametrisation can be reparametrised lengthwise, by increasing
diffeomorphisms `θ j` of `[0, 1]`, so that every end of the germ of the new system is
identically an end of the germ of the first system, and every end of the first, except the two
of the picture, is identically an end of the new one.  The new system is a parametrisation of
the same tangle. -/
theorem IsExchangeParam.exists_reparam
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v) :
    ∃ (θ : Fin m₃ → ℝ → ℝ) (ε : ℝ), 0 < ε ∧ (∀ j, ContDiff ℝ ∞ (θ j)) ∧
      (∀ j t, 0 < deriv (θ j) t) ∧ (∀ j, θ j 0 = 0) ∧ (∀ j, θ j 1 = 1) ∧
      IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃
        (fun j p => a₃ j (θ j p.1, p.2)) ∧
      bandSystemSet c₃ (fun j p => a₃ j (θ j p.1, p.2)) = bandSystemSet c₃ a₃ ∧
      SameEndGerms (clampArc a₁) (clampArc fun j p => a₃ j (θ j p.1, p.2)) ε ∧
      ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
        ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
          clampArc a₁ j (endAt e τ, s) =
            clampArc (fun j p => a₃ j (θ j p.1, p.2)) j' (endAt e' τ, s) := by
  choose J B w η hw hη hrel using hx.ends₃
  -- for every arc an increasing diffeomorphism with the slopes `1 / w` at the two ends
  choose θ ρ hθ hθd hρ hθ0 hθ1 using fun j : Fin m₃ =>
    MonotoneInterpolation.exists_contDiff_endSlopes (hw j false) (hw j true)
  have h0 : ∀ j, θ j 0 = 0 := fun j => by rw [hθ0 j 0 (hρ j).le, zero_div]
  have h1 : ∀ j, θ j 1 = 1 := fun j => by
    rw [hθ1 j 1 (by linarith [hρ j]), sub_self, zero_div, sub_zero]
  obtain ⟨h'', hset, -⟩ := IsTangleParam.comp_lengthwise.{_, _, _, 0} hx.param₃ hθ hθd h0 h1
  -- a common distance from the ends
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (∀ x : Fin m₃ × Bool, ε ≤ ρ x.1 ∧ ε ≤ w x.1 x.2 * η x.1 x.2) ∧
      0 < ε := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : Fin m₃ × Bool,
        ε ≤ ρ x.1 ∧ ε ≤ w x.1 x.2 * η x.1 x.2 := by
      refine Filter.eventually_all.2 fun x => ?_
      have hpos : 0 < min (ρ x.1) (w x.1 x.2 * η x.1 x.2) :=
        lt_min (hρ x.1) (mul_pos (hw x.1 x.2) (hη x.1 x.2))
      filter_upwards [Ioc_mem_nhdsGT hpos] with ε hε
      exact ⟨hε.2.trans (min_le_left _ _), hε.2.trans (min_le_right _ _)⟩
    exact (hev.and self_mem_nhdsWithin).exists
  -- the reparametrised arcs near the ends
  have key : ∀ (j : Fin m₃) (e : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
      a₃ j (θ j (endAt e τ), t) = a₁ (J j e) (endAt (B j e) τ, t) := by
    intro j e τ hτ t ht
    obtain ⟨hερ, hεw⟩ := hε (j, e)
    have hθe : θ j (endAt e τ) = fromEnd e (τ / w j e) := by
      cases e
      · exact hθ0 j τ (hτ.2.trans hερ)
      · change θ j (1 - τ) = 1 - τ / w j true
        rw [hθ1 j (1 - τ) (by linarith [hτ.2]), sub_sub_cancel]
    have hmem : τ / w j e ∈ Icc (0 : ℝ) (η j e) :=
      ⟨div_nonneg hτ.1 (hw j e).le, by
        rw [div_le_iff₀ (hw j e)]
        linarith [hτ.2, mul_comm (w j e) (η j e)]⟩
    rw [hθe, hrel j e _ hmem t ht, mul_div_cancel₀ _ (hw j e).ne']
    rfl
  refine ⟨θ, ε, hε0, hθ, hθd, h0, h1, h'', hset, fun j e => ?_, fun j e hu hl => ?_⟩
  · exact ⟨J j e, B j e, fun τ hτ s => key j e τ hτ _ (bandClamp_mem_Icc s)⟩
  · -- the end `(j, e)` of the first system is an end of the second, which is an end of the
    -- first: the same one, since the ends of a parametrisation are disjoint
    obtain ⟨j', e', u, δ, -, hδ, hrel'⟩ := hx.ends₁ j e hu hl
    have hJ : (J j' e', B j' e') = (j, e) := by
      have h2 := hrel' 0 ⟨le_rfl, hδ.le⟩ 0 ⟨by norm_num, by norm_num⟩
      have h3 := hrel j' e' 0 ⟨le_rfl, (hη j' e').le⟩ 0 ⟨by norm_num, by norm_num⟩
      rw [mul_zero, fromEnd_zero, fromEnd_zero] at h2 h3
      have hp : a₁ j (Skein.endParam e, 0) ∈ endSegment a₁ (j, e) :=
        ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hp' : a₁ j (Skein.endParam e, 0) ∈ endSegment a₁ (J j' e', B j' e') :=
        ⟨0, ⟨by norm_num, by norm_num⟩, by rw [h2, h3]⟩
      exact hx.strand.param.eq_of_mem_endSegment hp' hp
    refine ⟨j', e', fun τ hτ s => ?_⟩
    have h2 := key j' e' τ hτ _ (bandClamp_mem_Icc s)
    rw [(Prod.mk.inj hJ).1, (Prod.mk.inj hJ).2] at h2
    exact h2.symm

end Skein.Bigon
