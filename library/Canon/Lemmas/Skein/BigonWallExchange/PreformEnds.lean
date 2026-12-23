/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Param
import Canon.Lemmas.Skein.BigonWallExchange.StrandEnds
import Canon.Lemmas.Skein.BigonRules.CollarAgree
import Canon.Lemmas.Skein.BigonLeftWord
import Canon.Lemmas.Skein.Wall.TwistWindow

/-!
# The ends of the germs of an exchange after the collars and the interior moves

The germs which an exchange parametrisation (`Skein.Bigon.IsExchangeParam`) gives after the
collars and the moves inside the strip differ from the collars only at interior parameters: the
first on the parts of the two strands between the distances `1/8` and `3/4` from their ends, the
second on a window of one component.  This file reads off the clauses on the ends of the normal
form of an exchange (`Skein.Bigon.IsWallExchangePreform`) for such a pair of germs.

## Main statements

* `Skein.Bigon.IsExchangeParam.exists_preform_ends`: the two ends of the picture, their order,
  the common ends of the two germs, and the order and the gap of the ends on the wall.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {r : Bool} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f q : ℝ → ℝ}
  {n₁ m₁ n₃ m₃ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ju jl : Fin m₁} {eu el : Bool}
  {μu μl : ℝ} {k₃ : Fin n₃ ⊕ Fin m₃} {s₀ v : ℝ}

/-- **The ends of the germs of an exchange after the collars and the interior moves.**  Let
`(c₁, a₁)`, `(c₃, a₃)` be an exchange parametrisation at the wall `r`, and `a₃'` arcs with the
end points of `a₃` whose ends are, up to the distance `ε`, identically the ends of the clamped
arcs of `a₁` other than the two of the picture.  Let `A₁` be arcs which are the collar of a
width `δ ≤ ε` of the clamped arcs of `a₁` off the parts of the two strands between the
distances `1/8` and `3/4` from their ends, and `(C₃, A₃)` a system which is the collar of
`(c₃, a₃')` off a window of interior parameters of the component `k₃`.  Then the two ends of
the picture of `A₁` are the points of the wall over `e₀ = (ψ (0, 1)_y, f 0)` and
`e₁ = (ψ (0, -1)_y, f 1)`, in the positive order, `e₀` the lower one; up to some distance the
ends of `A₃` are identically ends of `A₁`, and the ends of `A₁` other than the two of the
picture are ends of `A₃`; the ends of `A₃` on the wall are in order, each of them below and
before `e₀`, `e₁` or above and after them. -/
theorem IsExchangeParam.exists_preform_ends
    (hx : IsExchangeParam r ψ f q c₁ a₁ c₃ a₃ ju jl eu el μu μl k₃ s₀ v)
    {a₃' : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {ε δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hδε : δ ≤ ε)
    (hend : ∀ (j : Fin m₃) (e : Bool), a₃' j (Skein.endParam e, 0) = a₃ j (Skein.endParam e, 0))
    (he₃ : SameEndGerms (clampArc a₁) a₃' ε)
    (he₁ : ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
      ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε, ∀ s : ℝ,
        clampArc a₁ j (endAt e τ, s) = a₃' j' (endAt e' τ, s))
    {A₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hA₁ : ∀ (j : Fin m₁), ∀ t ∈ Icc (0 : ℝ) 1,
      ¬(j = ju ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) (3 / 4), t = fromEnd eu τ) →
      ¬(j = jl ∧ ∃ τ ∈ Icc (1 / 8 : ℝ) (3 / 4), t = fromEnd el τ) →
      ∀ s, A₁ j (t, s) = collarArc δ 1 (clampArc a₁ j) (t, s))
    {C₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hwin : Icc t₀ t₁ ⊆ interior (coreDom (n := n₃) (m := m₃) k₃))
    (hA₃ : EqOffArc C₃ (fun i => collarClosed 1 (c₃ i)) A₃ (fun j => collarArc δ 1 (a₃' j))
      k₃ t₀ t₁) :
    A₁ jl (Skein.endParam el, 0) = segPt ((ψ (halfPlanePt 0 1)).2, f 0) (wallX r) ∧
      A₁ ju (Skein.endParam eu, 0) = segPt ((ψ (halfPlanePt 0 (-1))).2, f 1) (wallX r) ∧
      f 0 < f 1 ∧
      cond r ((ψ (halfPlanePt 0 1)).2 < (ψ (halfPlanePt 0 (-1))).2)
        ((ψ (halfPlanePt 0 (-1))).2 < (ψ (halfPlanePt 0 1)).2) ∧
      (∃ ε' : ℝ, 0 < ε' ∧ SameEndGerms A₁ A₃ ε' ∧
        ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
          ∃ (j' : Fin m₃) (e' : Bool), ∀ τ ∈ Icc (0 : ℝ) ε', ∀ s : ℝ,
            A₁ j (endAt e τ, s) = A₃ j' (endAt e' τ, s)) ∧
      IsWallOrdered A₃ (wallX r) ∧
      ∀ (j : Fin m₃) (b : Bool), ((A₃ j (Skein.endParam b, 0)).1.1 : ℝ) = wallX r →
        ((A₃ j (Skein.endParam b, 0)).2 < f 0 ∧ (A₃ j (Skein.endParam b, 0)).1.2 <
            min (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2) ∨
          (f 1 < (A₃ j (Skein.endParam b, 0)).2 ∧
            max (ψ (halfPlanePt 0 1)).2 (ψ (halfPlanePt 0 (-1))).2 <
              (A₃ j (Skein.endParam b, 0)).1.2) := by
  have hδI : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2⟩
  -- the window of an arc is away from its ends
  have hwin' : ∀ j : Fin m₃, k₃ = Sum.inr j → 0 < t₀ ∧ t₁ < 1 := by
    rintro j rfl
    have h0 := hwin ⟨le_rfl, ht⟩
    have h1 := hwin ⟨ht, le_rfl⟩
    simp only [coreDom, Sum.elim_inr, interior_Icc] at h0 h1
    exact ⟨h0.1, h1.2⟩
  -- the distance up to which nothing has been moved
  obtain ⟨d, hd, hd16, hdwin⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 16 ∧
      ∀ j : Fin m₃, k₃ = Sum.inr j → d < t₀ ∧ t₁ < 1 - d := by
    rcases k₃ with i | j
    · exact ⟨1 / 16, by norm_num, le_rfl, fun j hj => by simp at hj⟩
    · obtain ⟨h0, h1⟩ := hwin' j rfl
      refine ⟨min (1 / 16) (min t₀ (1 - t₁) / 2), ?_, min_le_left _ _, ?_⟩
      · exact lt_min (by norm_num) (by have := lt_min h0 (by linarith : 0 < 1 - t₁); linarith)
      · intro j' _
        have h2 : min (1 / 16) (min t₀ (1 - t₁) / 2) ≤ min t₀ (1 - t₁) / 2 := min_le_right _ _
        have h3 : min t₀ (1 - t₁) ≤ t₀ := min_le_left _ _
        have h4 : min t₀ (1 - t₁) ≤ 1 - t₁ := min_le_right _ _
        have h5 : 0 < min t₀ (1 - t₁) := lt_min h0 (by linarith)
        constructor <;> linarith
  -- near its ends the second system is the collar
  have key₃ : ∀ (j : Fin m₃) (e : Bool), ∀ τ ∈ Icc (0 : ℝ) d, ∀ s : ℝ,
      A₃ j (endAt e τ, s) = collarArc δ 1 (a₃' j) (endAt e τ, s) := by
    intro j e τ hτ s
    have hmem : endAt e τ ∈ coreDom (n := n₃) (m := m₃) (Sum.inr j) := by
      show endAt e τ ∈ Icc (0 : ℝ) 1
      cases e
      · exact ⟨hτ.1, by have := hτ.2; show τ ≤ 1; linarith⟩
      · exact ⟨by have := hτ.2; show 0 ≤ 1 - τ; linarith, by have := hτ.1; show 1 - τ ≤ 1; linarith⟩
    refine hA₃ (Sum.inr j) (endAt e τ) hmem ?_ s
    rintro ⟨s', hs', hk, hss⟩
    obtain ⟨h0, h1⟩ := hdwin j hk.symm
    rcases hss with rfl | ⟨hl, -⟩
    · cases e
      · have h2 : τ ∈ Icc t₀ t₁ := hs'
        linarith [h2.1, hτ.2]
      · have h2 : 1 - τ ∈ Icc t₀ t₁ := hs'
        linarith [h2.2, hτ.2]
    · simp at hl
  -- near its ends the first system is the collar
  have key₁ : ∀ (j : Fin m₁) (e : Bool), ∀ τ ∈ Icc (0 : ℝ) d, ∀ s : ℝ,
      A₁ j (endAt e τ, s) = collarArc δ 1 (clampArc a₁ j) (endAt e τ, s) := by
    intro j e τ hτ s
    have hmem : endAt e τ ∈ Icc (0 : ℝ) 1 := by
      cases e
      · exact ⟨hτ.1, by have := hτ.2; show τ ≤ 1; linarith⟩
      · exact ⟨by have := hτ.2; show 0 ≤ 1 - τ; linarith, by have := hτ.1; show 1 - τ ≤ 1; linarith⟩
    have hno : ∀ e' : Bool, ¬∃ τ' ∈ Icc (1 / 8 : ℝ) (3 / 4), endAt e τ = fromEnd e' τ' := by
      rintro e' ⟨τ', hτ', h⟩
      have h1 := hτ.1
      have h2 := hτ.2
      have h3 := hτ'.1
      have h4 := hτ'.2
      cases e <;> cases e' <;> simp only [endAt, fromEnd, cond_false, cond_true] at h <;> linarith
    exact hA₁ j (endAt e τ) hmem (fun h => hno eu h.2) (fun h => hno el h.2) s
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) d := ⟨le_rfl, hd.le⟩
  have hend₀ : ∀ e : Bool, endAt e 0 = Skein.endParam e := by
    intro e
    cases e <;> simp [endAt, Skein.endParam]
  -- the end points
  have hpt₃ : ∀ (j : Fin m₃) (b : Bool),
      A₃ j (Skein.endParam b, 0) = a₃ j (Skein.endParam b, 0) := by
    intro j b
    have h := key₃ j b 0 hz 0
    rw [hend₀] at h
    rw [h, collarArc_endParam, hend]
  have hpt₁ : ∀ (j : Fin m₁) (b : Bool),
      A₁ j (Skein.endParam b, 0) = a₁ j (Skein.endParam b, 0) := by
    intro j b
    have h := key₁ j b 0 hz 0
    rw [hend₀] at h
    rw [h, collarArc_endParam, clampArc_apply, bandClamp_zero]
  have hd4 : ∀ τ ∈ Icc (0 : ℝ) d, τ ∈ Icc (0 : ℝ) (1 / 4) := fun τ hτ =>
    ⟨hτ.1, by have := hτ.2; linarith⟩
  refine ⟨?_, ?_, (strand_ends_positive hx.strand hx.wall).1,
    (strand_ends_positive hx.strand hx.wall).2, ⟨d, hd, ?_, ?_⟩, ?_, ?_⟩
  · rw [hpt₁]
    exact lower_end_eq_segPt hx.strand hx.wall
  · rw [hpt₁]
    exact upper_end_eq_segPt hx.strand hx.wall
  · intro j' e'
    obtain ⟨j, e, hje⟩ := he₃ j' e'
    refine ⟨j, e, fun τ hτ s => ?_⟩
    rw [key₃ j' e' τ hτ s, key₁ j e τ hτ s]
    exact collarArc_one_cond_eq hδI hδε hje (hd4 τ hτ) s
  · intro j e hu hl
    obtain ⟨j', e', hje⟩ := he₁ j e hu hl
    refine ⟨j', e', fun τ hτ s => ?_⟩
    rw [key₃ j' e' τ hτ s, key₁ j e τ hτ s]
    exact collarArc_one_cond_eq hδI hδε hje (hd4 τ hτ) s
  · intro j j' b b'
    rw [hpt₃, hpt₃]
    exact hx.ordered j j' b b'
  · intro j b
    rw [hpt₃]
    exact hx.gap j b

end Skein.Bigon
