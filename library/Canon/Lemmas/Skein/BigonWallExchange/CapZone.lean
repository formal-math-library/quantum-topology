/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.CapPieceZone
import Canon.Lemmas.Skein.BigonWallExchange.Param
import Canon.Lemmas.Skein.Wall.CapZone

/-!
# The window of the cap, cut at `x₀ = 231/100`

In the picture `(ψ, f)` of an exchange of states let `(c₁, a₁)` be a parametrisation with
standard strands and `(c₃, a₃)` the parametrisation of the surgery at the cap, with the pieces of
the surgery as windows (`Skein.KRel.IsStrandParam.exists_capParam_windows`).  The part of the cap
piece between its parameters `q = -9/10` and `q = 9/10` is then one affine window of a band of
`(c₃, a₃)`, and it carries every core point of `(c₃, a₃)` in the part `x₀ ≤ 231/100` of the
half-ball.

## Main statements

* `Skein.Bigon.exists_capWindow`: the window of the cap, cut exactly at `q = ∓9/10`, lies in
  the interior of the parameters of its band and contains the core points of the zone.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

open RibbonSurgery

variable {n₁ m₁ n₃ m₃ : ℕ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}
  {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m₁} {eu el : Bool} {μu μl : ℝ} {q₀ : ℝ → ℝ}

/-- **The window of the cap and the zone.**  Let `(c₃, a₃)` be the parametrisation of the
surgery at the cap with the pieces as windows: `hwin` and `hcov` are the window and covering
clauses of `Skein.KRel.IsStrandParam.exists_capParam_windows`, and `q₀` is its lengthwise
parameter.  Then an affine window `s₀ + w x`, `0 ≤ x ≤ 1`, of one component `k₃` is the cap
`capPiece ψ f q` for an increasing `q` with `q 0 = -9/10` and `q 1 = 9/10`; the window lies in
the interior of the parameters of `k₃`; every core point of `(c₃, a₃)` in the part
`x₀ ≤ 231/100` of the half-ball is a point of this window; and the window is the cap a little
beyond its two ends as well, for `-ρ ≤ x ≤ 1 + ρ`. -/
theorem exists_capWindow (h : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl)
    (hp₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃)
    (hq : ContDiff ℝ ∞ q₀) (hq' : ∀ w, 0 < deriv q₀ w)
    (hq0 : ∀ w ≤ 0, q₀ w = -√(3 / 4 - μu / (μu + μl) * w))
    (hq1 : ∀ w, 1 / 2 ≤ w → q₀ w = √(3 / 4 + μl / (μu + μl) * (w - 1 / 2)))
    (hwin : ∀ p, ∃ (k : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), w ≠ 0 ∧
      ∀ x, (0 ≤ x ∨ (capPieceMate (n := n₁) ju jl eu el (p, false) ≠ none ∧
          -(1 / (8 * (μu + μl))) < x)) →
        (x ≤ capPieceLen ju jl eu el μu μl p ∨
          (capPieceMate (n := n₁) ju jl eu el (p, true) ≠ none ∧
            x < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) →
        s₀ + w * x ∈ coreDom (n := n₃) (m := m₃) k ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c₃ a₃ k (s₀ + w * x, t) =
          capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p (x, t))
    (hcov : ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
      ∃ p, ∃ y ∈ Icc 0 (capPieceLen ju jl eu el μu μl p), ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ x (s, t) = capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p (y, t)) :
    ∃ (q : ℝ → ℝ) (k₃ : Fin n₃ ⊕ Fin m₃) (s₀ w : ℝ), ContDiff ℝ ∞ q ∧ (∀ x, 0 < deriv q x) ∧
      q 0 = -(9 / 10) ∧ q 1 = 9 / 10 ∧ w ≠ 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, s₀ + w * x ∈ interior (coreDom (n := n₃) (m := m₃) k₃)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ k₃ (s₀ + w * x, t) = capPiece ψ f q (x, t)) ∧
      (∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
        core c₃ a₃ k s ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
        ∃ x ∈ Icc (0 : ℝ) 1, SameParam k k₃ s (s₀ + w * x)) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ Icc (-ρ) (1 + ρ), ∀ t ∈ Icc (-1 : ℝ) 1,
        Sum.elim c₃ a₃ k₃ (s₀ + w * x, t) = capPiece ψ f q (x, t) := by
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hμ : 0 < μu + μl := add_pos hμu hμl
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨k₃, s₁, w', hw', hwp⟩ := hwin none
  -- the two cuts
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = capPieceLen (n := n₁) ju jl eu el μu μl none := ⟨_, rfl⟩
  have hlen : ℓ = 1 / (2 * (μu + μl)) + 1 / (8 * μu) + 1 / (8 * μl) := hℓ
  obtain ⟨hc0, hc1⟩ := IsStrandParam.capParam_cut (n := n₁) (ju := ju) (jl := jl) (eu := eu)
    (el := el) hμu hμl hq0 hq1
  rw [← hℓ] at hc1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 13 / (200 * μu) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ℓ - 13 / (200 * μl) := ⟨_, rfl⟩
  rw [← hα] at hc0
  rw [← hβ] at hc1
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβℓ : β < ℓ := by
    have : 0 < 13 / (200 * μl) := by positivity
    rw [hβ]
    linarith
  have hL : 0 < β - α := by
    have e : β - α = 1 / (2 * (μu + μl)) + 3 / (50 * μu) + 3 / (50 * μl) := by
      rw [hβ, hα, hlen]
      field_simp
      ring
    rw [e]
    positivity
  -- a parameter of the window is a parameter of the cap piece, inside its length
  have hy : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α + (β - α) * x ∧ α + (β - α) * x < ℓ := by
    intro x hx
    have h1 : 0 ≤ (β - α) * x := mul_nonneg hL.le hx.1
    have h2 : (β - α) * x ≤ β - α := by nlinarith [hx.2]
    exact ⟨by linarith, by linarith⟩
  have he : ∀ x : ℝ, s₁ + w' * α + w' * (β - α) * x = s₁ + w' * (α + (β - α) * x) := by
    intro x
    ring
  refine ⟨fun x => q₀ ((μu + μl) * (α + (β - α) * x - 1 / (8 * μu))), k₃, s₁ + w' * α,
    w' * (β - α), hq.comp (by fun_prop), fun x => ?_, ?_, ?_, mul_ne_zero hw' hL.ne',
    fun x hx => ?_, fun x hx t ht => ?_, fun k s hs hZ => ?_,
    min α (ℓ - β) / (β - α), div_pos (lt_min hα0 (sub_pos.2 hβℓ)) hL, fun x hx t ht => ?_⟩
  · -- the derivative
    have hd : HasDerivAt (fun x : ℝ => (μu + μl) * (α + (β - α) * x - 1 / (8 * μu)))
        ((μu + μl) * ((β - α) * 1)) x :=
      ((((hasDerivAt_id x).const_mul (β - α)).const_add α).sub_const _).const_mul _
    have hd₀ : HasDerivAt q₀ (deriv q₀ ((μu + μl) * (α + (β - α) * x - 1 / (8 * μu))))
        ((μu + μl) * (α + (β - α) * x - 1 / (8 * μu))) :=
      (hq.differentiable (by simp) _).hasDerivAt
    have e : deriv (fun x => q₀ ((μu + μl) * (α + (β - α) * x - 1 / (8 * μu)))) x =
        deriv q₀ ((μu + μl) * (α + (β - α) * x - 1 / (8 * μu))) *
          ((μu + μl) * ((β - α) * 1)) := (hd₀.comp x hd).deriv
    rw [e]
    exact mul_pos (hq' _) (mul_pos hμ (mul_pos hL one_pos))
  · show q₀ ((μu + μl) * (α + (β - α) * 0 - 1 / (8 * μu))) = -(9 / 10)
    rw [mul_zero, add_zero]
    exact hc0
  · show q₀ ((μu + μl) * (α + (β - α) * 1 - 1 / (8 * μu))) = 9 / 10
    rw [mul_one, add_sub_cancel]
    exact hc1
  · rw [he]
    exact (isLengthwisePieceAt_capPieceMap_of_window hw' hwp (Or.inl (hy x hx).1)
      (Or.inl (hℓ ▸ (hy x hx).2))).1
  · rw [he, (hwp _ (Or.inl (hy x hx).1.le) (Or.inl (hℓ ▸ (hy x hx).2.le))).2 t ht]
    rfl
  · obtain ⟨p, y, hyp, hR⟩ := hcov k s hs
    rw [core_eq_elim, hR 0 h0] at hZ
    rcases p with _ | k'
    swap
    · exact absurd hZ (h.capPieceMap_some_notMem (by norm_num) k' hyp h0)
    have hy' := (h.capPieceMap_none_mem_iff hq' hq0 hq1 hyp h0).1 hZ
    rw [← hℓ, ← hα, ← hβ] at hy'
    refine ⟨(y - α) / (β - α), ⟨div_nonneg (by linarith [hy'.1]) hL.le,
      (div_le_one hL).2 (by linarith [hy'.2])⟩, ?_⟩
    have e : s₁ + w' * α + w' * (β - α) * ((y - α) / (β - α)) = s₁ + w' * y := by
      field_simp
      ring
    rw [e]
    have hwy := hwp y (Or.inl hyp.1) (Or.inl hyp.2)
    exact (sameParam_of_elim_eq hp₃.1 hs hwy.1 h0 h0 ((hR 0 h0).trans (hwy.2 0 h0).symm)).1
  · -- the margin: the window of the cap piece goes on beyond the two cuts
    have hρ : min α (ℓ - β) / (β - α) * (β - α) = min α (ℓ - β) := div_mul_cancel₀ _ hL.ne'
    have h1 : -min α (ℓ - β) ≤ (β - α) * x := by nlinarith [hx.1]
    have h2 : (β - α) * x ≤ β - α + min α (ℓ - β) := by nlinarith [hx.2]
    have h3 := min_le_left α (ℓ - β)
    have h4 := min_le_right α (ℓ - β)
    rw [he, (hwp _ (Or.inl (by linarith)) (Or.inl (by rw [← hℓ]; linarith))).2 t ht]
    rfl

end Skein.Bigon
