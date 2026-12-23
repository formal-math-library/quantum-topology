/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CapZone
import Canon.Lemmas.Skein.Wall.CapZone
import Canon.Lemmas.Skein.BigonWallExchange.ParamEnds
import Canon.Lemmas.Skein.BigonWallExchange.ParamOrder
import Canon.Lemmas.Skein.BigonWallExchange.ParamRunsCap
import Canon.Lemmas.Skein.BigonWallExchange.ParamWords
import Canon.Lemmas.Skein.BigonWallOrderExchange
import Canon.Lemmas.Skein.Wall.StandardStrands

/-!
# The members of an exchange of states as tangles of an exchange parametrisation

An exchange of states of the thickened strip `[0, 1] × ℝ × ℝ` is isotopic, member by member, to
the stated tangles of an exchange parametrisation (`Skein.Bigon.IsExchangeParam`): the first
two members are the tangles of one parametrisation with the two standard strands in the picture
of the exchange, with the two states of the picture exchanged, and the third is the tangle of
the parametrisation of the surgery at the cap.  The ends of the third tangle on the wall of the
picture are first put in order, with the half-ball of the picture in a gap
(`Skein.Bigon.exists_wallOrdered_of_isStateExchange`); then the first tangle gets a
parametrisation with standard strands (`Skein.KRel.exists_param_standard_strands_speed`) and
the third one the parametrisation of the surgery at the cap, with the pieces as windows
(`Skein.KRel.IsStrandParam.exists_capParam_windows`).

## Main result

* `Skein.Bigon.exists_isExchangeParam_of_isStateExchange`
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- **The members of an exchange of states are tangles of an exchange parametrisation.**  The
members of an exchange of states of the strip are isotopic to the stated tangles of an exchange
parametrisation: `T₁`, `T₂` of the first system with the two states of the picture exchanged,
`T₃` of the second.  The words of the states on the wall of the picture are `p ++ ν :: μ :: q`,
`p ++ μ :: ν :: q`, `p ++ q`; the words on the other wall are equal.  The ends of the second
system on the wall of the picture are the points of `E₀ ++ E₁`, upwards, and with the two ends
of the strands between `E₀` and `E₁` the points are in order (at the left wall: after the
exchange of the second coordinates of the two). -/
theorem exists_isExchangeParam_of_isStateExchange {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    ∃ (r : Bool) (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f g : ℝ → ℝ)
      (n₁ m₁ n₃ m₃ : ℕ) (c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (ju jl : Fin m₁)
      (eu el : Bool) (μu μl : ℝ) (k₃ : Fin n₃ ⊕ Fin m₃) (s₀ v : ℝ)
      (hx : IsExchangeParam r ψ f g c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v)
      (σ₁ σ₂ : Fin m₁ → Bool → ℤˣ) (σ₃ : Fin m₃ → Bool → ℤˣ) (u p q : List ℤˣ)
      (E₀ E₁ : List (ℝ × ℝ)),
      T₁.IsotopicB (StatedTangle.ofParam hx.strand.param σ₁) ∧
      T₂.IsotopicB (StatedTangle.ofParam hx.strand.param σ₂) ∧
      T₃.IsotopicB (StatedTangle.ofParam hx.param₃ σ₃) ∧
      E₀.length = p.length ∧ E₁.length = q.length ∧
      cond r
        (leftWord a₁ σ₁ = u ∧ leftWord a₁ σ₂ = u ∧ leftWord a₃ σ₃ = u ∧
          rightWord a₁ σ₁ = p ++ ν :: μ :: q ∧ rightWord a₁ σ₂ = p ++ μ :: ν :: q ∧
          rightWord a₃ σ₃ = p ++ q ∧ (rightEnds a₃).map (endPt a₃) = E₀ ++ E₁ ∧
          IsOrdered (E₀ ++ ((ψ (halfPlanePt 0 1)).2, f 0) ::
            ((ψ (halfPlanePt 0 (-1))).2, f 1) :: E₁))
        (rightWord a₁ σ₁ = u ∧ rightWord a₁ σ₂ = u ∧ rightWord a₃ σ₃ = u ∧
          leftWord a₁ σ₁ = p ++ ν :: μ :: q ∧ leftWord a₁ σ₂ = p ++ μ :: ν :: q ∧
          leftWord a₃ σ₃ = p ++ q ∧ (leftEnds a₃).map (endPt a₃) = E₀ ++ E₁ ∧
          IsOrdered (E₀ ++ ((ψ (halfPlanePt 0 (-1))).2, f 0) ::
            ((ψ (halfPlanePt 0 1)).2, f 1) :: E₁) ∧
          (ψ (halfPlanePt 0 (-1))).2 < (ψ (halfPlanePt 0 1)).2) := by
  obtain ⟨T₁', T₂', T₃', ψ, f, n, m, c, a, σ, hc, iso₁, iso₂, iso₃, hT₃', hψ, hf, h₁, h₃, hout,
    h21, hs1, hs2, hord, hgap⟩ := exists_wallOrdered_of_isStateExchange hT
  -- the strand parametrisation of the first tangle
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ju, jl, eu, el, hs, hT₁'⟩ :=
    KRel.exists_param_standard_strands_speed hψ hf h₁
  have hB₁ : T₁'.1.1 = bandSystemSet c₁ a₁ := by rw [hT₁']; rfl
  have hE₁ : T₁'.1.2 = bandEnds a₁ σ₁ := by rw [hT₁']; rfl
  -- the surgery at the cap
  obtain ⟨q₀, n₃, m₃, c₃, a₃, σ₃, hp₃, hq, hq', hq0, hq1, hT₃'', hwin, hcov, hends, hends', -,
    -, hrun₃⟩ := hs.exists_capParam_windows h₃ (by rw [← hB₁]; exact hout)
  have hE₃ : T₃'.1.2 = bandEnds a₃ σ₃ := by rw [hT₃'']; rfl
  -- the second tangle
  obtain ⟨σ₂, hE₂⟩ := T₂'.exists_labels_of_bands_eq hs.param (h21.trans hB₁)
  have hT₂' : T₂' = StatedTangle.ofParam hs.param σ₂ :=
    Subtype.ext (Prod.ext (h21.trans hB₁) hE₂)
  -- the wall of the picture
  have hψ0 : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := (hψ.2.2.2 0).2 rfl
  obtain ⟨r, hr⟩ : ∃ r : Bool, ((ψ 0).1 : ℝ) = wallX r := by
    rcases (mem_boundary_strip_iff (ψ 0)).1 hψ0 with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  -- order and gap for the parametrisation of the surgery
  have he₁ : bandEnds a₁ σ₁ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν := by rw [← hE₁, ← hE₃]; exact hs1
  have he₂ : bandEnds a₁ σ₂ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) ν μ := by rw [← hE₂, ← hE₃]; exact hs2
  obtain ⟨hord₃, hgap₃⟩ := IsWallGap.of_ofParam_eq hc hp₃ hs (hT₃'.symm.trans hT₃'') hends
    hord hgap
  rw [hr] at hord₃ hgap₃
  -- the window, the zone, the runs and the ends
  obtain ⟨q, k₃, s₀, w, hqs, hqd, hql, hqr, hw, hwm, hww, hzone, hmargin⟩ :=
    exists_capWindow hs hp₃ hq hq' hq0 hq1 hwin hcov
  obtain ⟨hends₃, hends₁⟩ := exists_ends_of_windows hs hp₃ hwin hcov
  have hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el 20 20 k₃ s₀ w :=
    { strand := hs
      speed_upper := rfl
      speed_lower := rfl
      wall := hr
      param₃ := hp₃
      smooth := hqs
      deriv_pos := hqd
      left := hql
      right := hqr
      speed := hw
      window_mem := hwm
      window := hww
      margin := hmargin
      zone₃ := hzone
      runs₁ := fun k s hk hZ hb => hs.runsAlongAt_of_windows hq0 hq1 hwin k hk hZ hb
      runs₃ := runsAlongAt_cap_of_windows hs hp₃ hq' hq0 hq1 hwin hcov hrun₃
      ends₃ := hends₃
      ends₁ := hends₁
      ordered := hord₃
      gap := hgap₃ }
  -- the words
  have hpar : ∀ b : Bool, (if b then (1 : ℝ) else 0) = endParam b := by
    intro b
    cases b <;> simp [endParam]
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨u, p, q', E₀, E₁, hl₀, hl₁, hwords⟩ :=
    exists_words_of_addEnds hs hp₃
      (fun j b => by
        obtain ⟨j', b', -, -, h1⟩ := hends j b
        exact ⟨j', b', by rw [← hpar b, ← hpar b']; exact h1 0 h0⟩)
      (fun j' b' h1 h2 => by
        obtain ⟨j, b, h3⟩ := hends' j' b' h1 h2
        exact ⟨j, b, by rw [← hpar b, ← hpar b']; exact h3 0 h0⟩)
      he₁ he₂ hr hord₃ hgap₃
  refine ⟨r, ψ, f, q, n₁, m₁, n₃, m₃, c₁, a₁, c₃, a₃, ju, jl, eu, el, 20, 20, k₃, s₀, w, hx,
    σ₁, σ₂, σ₃, u, p, q', E₀, E₁, ?_, ?_, ?_, hl₀, hl₁, hwords⟩
  · rw [← hT₁']; exact iso₁
  · rw [← hT₂']; exact iso₂
  · rw [← hT₃'']; exact iso₃

end Skein.Bigon
