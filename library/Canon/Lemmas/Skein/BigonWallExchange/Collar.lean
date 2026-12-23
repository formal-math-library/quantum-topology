/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CollarReparam
import Canon.Lemmas.Skein.BigonWallExchange.CollarTransversal
import Canon.Lemmas.Skein.BigonRules.Value
import Canon.Lemmas.Skein.BigonWallExchange.CollarValue
import Canon.Lemmas.Skein.BigonWallExchange.CollarWindow

/-!
# The collars of the two germs of an exchange parametrisation

An exchange parametrisation (`Skein.Bigon.IsExchangeParam`) gives two germs of tangles of the
thickened strip: the clamped germ of its first system, and the clamped germ of its second system
with the arcs reparametrised lengthwise so that its ends are identically ends of the first.  For
every small width the collars at the time `1` of these two germs have the values of the two
systems; the cap is a window of the second collar, in the squeeze of the part `x₀ ≤ 231/100` of
the half-ball of the picture, which contains no other point of its cores; and the two collars
have the same transversals through the points outside this squeeze and outside the end zones of
the two strands: `Skein.Bigon.IsExchangeParam.exists_collar`.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {R : Type*} [CommRing R]

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f q : ℝ → ℝ}
  {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ} {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ v : ℝ}

/-- The points of the upper strand of an exchange parametrisation up to the distance `231/2000`
from its end lie in the part `x₀ ≤ 231/100` of the half-ball of the picture. -/
theorem IsExchangeParam.upper_mem_zone
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (231 / 2000)) :
    a₁ ju (fromEnd eu τ, 0) ∈
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := by
  have hμ := hx.speed_upper
  have h1 := hx.strand.upper τ ⟨hτ.1, by rw [hμ]; linarith [hτ.2]⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [h1, hμ, upperStrand_apply]
  have hsT : Real.smoothTransition (1 - 20 * τ) + 0 / 4 ∈ Icc (-3 : ℝ) 3 :=
    ⟨by linarith [Real.smoothTransition.nonneg (1 - 20 * τ)],
      by linarith [Real.smoothTransition.le_one (1 - 20 * τ)]⟩
  refine ⟨(halfPlanePt (20 * τ) (-1), Real.smoothTransition (1 - 20 * τ) + 0 / 4),
    ⟨⟨halfPlanePt_mem_standardHalfDisc (by linarith [hτ.2]) (by norm_num), hsT⟩, ?_⟩, rfl⟩
  change (halfPlanePt (20 * τ) (-1)).val 0 ≤ 231 / 100
  rw [halfPlanePt_val_zero]
  exact max_le (by linarith [hτ.2]) (by norm_num)

/-- The points of the lower strand of an exchange parametrisation up to the distance `231/2000`
from its end lie in the part `x₀ ≤ 231/100` of the half-ball of the picture. -/
theorem IsExchangeParam.lower_mem_zone
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (231 / 2000)) :
    a₁ jl (fromEnd el τ, 0) ∈
      Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) := by
  have hμ := hx.speed_lower
  have h1 := hx.strand.lower τ ⟨hτ.1, by rw [hμ]; linarith [hτ.2]⟩ 0 ⟨by norm_num, by norm_num⟩
  rw [h1, hμ, lowerStrand_apply]
  refine ⟨(halfPlanePt (20 * τ) 1, 0 / 4),
    ⟨⟨halfPlanePt_mem_standardHalfDisc (by linarith [hτ.2]) (by norm_num),
      ⟨by norm_num, by norm_num⟩⟩, ?_⟩, rfl⟩
  change (halfPlanePt (20 * τ) 1).val 0 ≤ 231 / 100
  rw [halfPlanePt_val_zero]
  exact max_le (by linarith [hτ.2]) (by norm_num)

/-- A system of bands whose arcs are reparametrised lengthwise by increasing bijections of
`[0, 1]` has the same transversals. -/
theorem isTransversal_comp_lengthwise_iff {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {θ : Fin m → ℝ → ℝ} (hθ : ∀ j, BijOn (θ j) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    {g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} :
    IsTransversal c (fun j p => a j (θ j p.1, p.2)) g ↔ IsTransversal c a g := by
  constructor
  · rintro ⟨k, s, hs, hk⟩
    rcases k with i | j
    · exact ⟨Sum.inl i, s, hs, hk⟩
    · exact ⟨Sum.inr j, θ j s, (hθ j).mapsTo hs, hk⟩
  · rintro ⟨k, s, hs, hk⟩
    rcases k with i | j
    · exact ⟨Sum.inl i, s, hs, hk⟩
    · obtain ⟨s', hs', rfl⟩ := (hθ j).surjOn hs
      exact ⟨Sum.inr j, s', hs', hk⟩

/-- **The collars of the two germs of an exchange parametrisation.**  An exchange
parametrisation gives a germ `(c₃, a₃')` of its second system (the arcs reparametrised
lengthwise and clamped) with identically the ends of the germ of the first system, and for
every small width `δ` the collars at the time `1` of the two germs have: the values of the
clamped germs of the two systems; the cap as a window `[t₀, t₁]` of the component `k₃` of the
second collar, with no other point of a core in the squeeze of the part `x₀ ≤ 231/100` of the
half-ball; and the same transversals through the points outside this squeeze and outside the end
zones of the two strands. -/
theorem IsExchangeParam.exists_collar
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v) (w : Rˣ) (b : Bool) :
    ∃ (a₃' : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (δ₀ ε : ℝ), 0 < δ₀ ∧ δ₀ ≤ ε ∧ δ₀ ≤ 1 ∧
      IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃' ∧
      (∀ (j : Fin m₃) (e : Bool), a₃' j (Skein.endParam e, 0) = a₃ j (Skein.endParam e, 0)) ∧
      SameEndGerms (clampArc a₁) a₃' ε ∧
      (∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
        ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
          clampArc a₁ j (endAt e τ, s) = a₃' j' (endAt e' τ, s)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀,
        IsCollarWidth c₁ (clampArc a₁) δ ∧ IsCollarWidth c₃ a₃' δ ∧
        (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c₁ (clampArc a₁) s t x →
          IsGermValue w b (fun i => collarClosed 1 (c₁ i))
            (fun j => collarArc δ 1 (clampArc a₁ j)) s t x) ∧
        (∀ (s t : List ℤˣ) (x : R), IsGermValue w b c₃ (clampArc a₃) s t x →
          IsGermValue w b (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j))
            s t x) ∧
        (∃ (ρ : ℝ → ℝ) (t₀ t₁ : ℝ), ContDiff ℝ ∞ ρ ∧ t₀ < t₁ ∧ t₁ - t₀ < 1 ∧
          Icc t₀ t₁ ⊆ interior (coreDom (n := n₃) (m := m₃) k₃) ∧
          (∀ t ∈ Icc t₀ t₁, deriv ρ t ≠ 0) ∧
          ((Monotone ρ ∧ ρ t₀ = -(9 / 10) ∧ ρ t₁ = 9 / 10) ∨
            (Antitone ρ ∧ ρ t₀ = 9 / 10 ∧ ρ t₁ = -(9 / 10))) ∧
          (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
            Sum.elim (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k₃
              (t, s) = collarPt (capRibbon ψ f (ρ t, s))) ∧
          ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
            core (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) k s ∈
              collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) →
            ∃ t ∈ Icc t₀ t₁, SameParam k k₃ s t) ∧
        (∀ g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
          IsTransversal (fun i => collarClosed 1 (c₁ i))
            (fun j => collarArc δ 1 (clampArc a₁ j)) g →
          g 0 ∉ collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) →
          (∀ t ∈ Icc (0 : ℝ) (1 / 4),
            g 0 ≠ collarArc δ 1 (clampArc a₁ ju) (fromEnd eu t, 0) ∧
              g 0 ≠ collarArc δ 1 (clampArc a₁ jl) (fromEnd el t, 0)) →
          IsTransversal (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) g) ∧
        ∀ g : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ,
          IsTransversal (fun i => collarClosed 1 (c₃ i)) (fun j => collarArc δ 1 (a₃' j)) g →
          g 0 ∉ collarPt '' (Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) →
          IsTransversal (fun i => collarClosed 1 (c₁ i))
            (fun j => collarArc δ 1 (clampArc a₁ j)) g := by
  obtain ⟨θ, ε, hε, hθ, hθ', hθ0, hθ1, h₃', hset, hSE, hE₁⟩ := hx.exists_reparam
  obtain ⟨δw, hδw, hδw1, hwin⟩ := hx.exists_collar_window hθ hθ' hθ0 hθ1
  obtain ⟨δv, hδv, hδv1, hval⟩ := hx.exists_collar_value h₃' hset w b
  have hbij := fun j => MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hθ j) (hθ' j) (hθ0 j) (hθ1 j)
  -- the distance from the ends, the width
  set ε' : ℝ := min ε (231 / 2000) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'z : ε' ≤ 231 / 2000 := min_le_right _ _
  set δ₀ : ℝ := min (min δw δv) ε' with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min hδw hδv) hε'pos
  have hg₁ := hx.strand.param.isTangleGerm_clampArc
  have hg₃ := h₃'.isTangleGerm_clampArc
  -- the ends
  have hSE' : SameEndGerms (clampArc a₁) (clampArc fun j p => a₃ j (θ j p.1, p.2)) ε' := by
    intro j' e'
    obtain ⟨j, e, h⟩ := hSE j' e'
    exact ⟨j, e, fun τ hτ s => h τ ⟨hτ.1, hτ.2.trans hε'le⟩ s⟩
  have hfree : ∀ (j : Fin m₁) (e : Bool),
      (∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε', ∀ s : ℝ,
        clampArc a₁ j (endAt e τ, s) =
          clampArc (fun j p => a₃ j (θ j p.1, p.2)) j' (endAt e' τ, s)) ∨
      (((j, e) = (ju, eu) ∨ (j, e) = (jl, el)) ∧ ∀ τ ∈ Icc (0 : ℝ) ε',
        clampArc a₁ j (endAt e τ, 0) ∈
          Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100})) := by
    intro j e
    by_cases hu : (j, e) = (ju, eu)
    · refine Or.inr ⟨Or.inl hu, fun τ hτ => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      rw [clampArc_apply, bandClamp_zero]
      exact hx.upper_mem_zone ⟨hτ.1, hτ.2.trans hε'z⟩
    · by_cases hl : (j, e) = (jl, el)
      · refine Or.inr ⟨Or.inr hl, fun τ hτ => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
        rw [clampArc_apply, bandClamp_zero]
        exact hx.lower_mem_zone ⟨hτ.1, hτ.2.trans hε'z⟩
      · obtain ⟨j', e', h⟩ := hE₁ j e hu hl
        exact Or.inl ⟨j', e', fun τ hτ s => h τ ⟨hτ.1, hτ.2.trans hε'le⟩ s⟩
  -- the transversals of the two germs off the zone
  have hrun : ∀ g, IsTransversal c₁ (clampArc a₁) g →
      g 0 ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
      (g 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      IsTransversal c₃ (clampArc fun j p => a₃ j (θ j p.1, p.2)) g := by
    intro g hg hK hX
    rw [isTransversal_clampArc_iff] at hg ⊢
    rw [isTransversal_comp_lengthwise_iff hbij]
    obtain ⟨k, s, hs, hk⟩ := hg
    have h0 : core c₁ a₁ k s = g 0 := by
      rw [← hk 0 ⟨by norm_num, by norm_num⟩]
      cases k <;> rfl
    exact (hx.runs₁ k s hs (h0 ▸ hK) (h0 ▸ hX)).isTransversal.congr hk
  have hrun' : ∀ g, IsTransversal c₃ (clampArc fun j p => a₃ j (θ j p.1, p.2)) g →
      g 0 ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
      (g 0).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      IsTransversal c₁ (clampArc a₁) g := by
    intro g hg hK hX
    rw [isTransversal_clampArc_iff] at hg ⊢
    rw [isTransversal_comp_lengthwise_iff hbij] at hg
    obtain ⟨k, s, hs, hk⟩ := hg
    have h0 : core c₃ a₃ k s = g 0 := by
      rw [← hk 0 ⟨by norm_num, by norm_num⟩]
      cases k <;> rfl
    exact (hx.runs₃ k s hs (h0 ▸ hK) (h0 ▸ hX)).isTransversal.congr hk
  refine ⟨clampArc fun j p => a₃ j (θ j p.1, p.2), δ₀, ε', hδ₀pos, min_le_right _ _,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hδw1, hg₃, fun j e => ?_, hSE',
    fun j e hu hl => ?_, fun δ hδ => ?_⟩
  · rw [clampArc_apply, bandClamp_zero]
    cases e
    · change a₃ j (θ j 0, 0) = a₃ j (0, 0)
      rw [hθ0]
    · change a₃ j (θ j 1, 0) = a₃ j (1, 0)
      rw [hθ1]
  · rcases hfree j e with h | h
    · exact h
    · exact absurd h.1 (not_or.2 ⟨hu, hl⟩)
  · have hδw' : δ ∈ Ioc (0 : ℝ) δw :=
      ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hδv' : δ ∈ Ioc (0 : ℝ) δv :=
      ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hδε : δ ∈ Ioc (0 : ℝ) ε' := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
    have hδ1 : δ ≤ 1 := hδw'.2.trans hδw1
    obtain ⟨hw₁, hw₃, hv₁, hv₃⟩ := hval δ hδv'
    refine ⟨hw₁, hw₃, hv₁, hv₃, hwin δ hδw', fun g hg hgK hgE => ?_, fun g hg hgK => ?_⟩
    · refine isTransversal_collar_of_ends hg₁ hδε hδ1 hSE' hfree hrun hgK (fun j e hF t ht => ?_)
        hg
      rcases hF with hF | hF
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
        exact (hgE t ht).1
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
        exact (hgE t ht).2
    · exact isTransversal_collar_of_ends' hg₃ hδε hδ1 hSE' hfree hrun' hgK hg

end Skein.Bigon
