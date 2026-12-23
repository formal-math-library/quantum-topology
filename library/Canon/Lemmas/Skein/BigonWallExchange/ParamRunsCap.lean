/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BigonWallExchange.Param
import Canon.Lemmas.Skein.Wall.CapZone

/-!
# The surgery at the cap runs along the strands off the cap

In the picture `(ψ, f)` of an exchange of states let `(c₁, a₁)` be a parametrisation with
standard strands and `(c₃, a₃)` the parametrisation of the surgery at the cap, with the pieces of
the surgery as windows (`Skein.KRel.IsStrandParam.exists_capParam_windows`).  The surgery gives
that `(c₃, a₃)` runs along `(c₁, a₁)` off the part `x₀ ≤ 5/2` of the half-ball.  Here this is
sharpened to the part `x₀ ≤ 231/100`: beyond it the cap piece is one of the two strands, so it
runs along a rectangle of `(c₁, a₁)` there.

## Main statement

* `Skein.Bigon.runsAlongAt_cap_of_windows`: the parametrisation of the surgery at the cap runs
  along the strand parametrisation off the part `x₀ ≤ 231/100` of the half-ball.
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

/-- **The parametrisation of the surgery at the cap runs along the strand parametrisation** at
every parameter whose core point is off the part `x₀ ≤ 231/100` of the half-ball and off the
walls.  Here `hwin`, `hcov` and `hrun₃` are the window, covering and running clauses of
`Skein.KRel.IsStrandParam.exists_capParam_windows`. -/
theorem runsAlongAt_cap_of_windows
    (h : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl)
    (hp₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃) (hq' : ∀ w, 0 < deriv q₀ w)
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
        Sum.elim c₃ a₃ x (s, t) = capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p (y, t))
    (hrun₃ : ∀ x, ∀ s ∈ coreDom (n := n₃) (m := m₃) x,
      core c₃ a₃ x s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2}) →
      (core c₃ a₃ x s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      RunsAlongAt c₃ a₃ c₁ a₁ x s) :
    ∀ k, ∀ s ∈ coreDom (n := n₃) (m := m₃) k,
      core c₃ a₃ k s ∉ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 231 / 100}) →
      (core c₃ a₃ k s).1 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      RunsAlongAt c₃ a₃ c₁ a₁ k s := by
  intro k s hs hnB hnbd
  by_cases hB : core c₃ a₃ k s ∈ Prod.map ψ f '' (standardHalfBall ∩ {p | p.1.1 0 ≤ 5 / 2})
  swap
  · exact hrun₃ k s hs hB hnbd
  clear hB
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hμu := h.speed_upper_pos
  have hμl := h.speed_lower_pos
  have hρ : 0 < 1 / (8 * (μu + μl)) := by positivity
  -- the transversal of the parameter is a transversal of a piece
  obtain ⟨p, y, hy, hR⟩ := hcov k s hs
  have hcore : core c₃ a₃ k s = capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p (y, 0) := by
    rw [core_eq_elim, hR 0 h0]
  rw [hcore] at hnB hnbd
  -- near the parameter of the piece, the piece is a lengthwise piece of a band of `(c₁, a₁)`,
  -- and the parameter is inside the piece or within the margin of a mated end
  obtain ⟨k', s', hs', hpiece, hl, hr⟩ : ∃ (k' : Fin n₁ ⊕ Fin m₁) (s' : ℝ),
      s' ∈ interior (coreDom (n := n₁) (m := m₁) k') ∧
      IsLengthwisePieceAt (capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p) (Sum.elim c₁ a₁ k') y s' ∧
      (0 < y ∨ (capPieceMate (n := n₁) ju jl eu el (p, false) ≠ none ∧
        -(1 / (8 * (μu + μl))) < y)) ∧
      (y < capPieceLen ju jl eu el μu μl p ∨
        (capPieceMate (n := n₁) ju jl eu el (p, true) ≠ none ∧
          y < capPieceLen ju jl eu el μu μl p + 1 / (8 * (μu + μl)))) := by
    rcases p with _ | k'
    · -- the cap: off the part `x₀ ≤ 231/100` it is one of the two strands
      have hl : 0 < y ∨ (capPieceMate (n := n₁) ju jl eu el (none, false) ≠ none ∧
          -(1 / (8 * (μu + μl))) < y) :=
        Or.inr ⟨by simp [capPieceMate], by linarith [hy.1]⟩
      have hr : y < capPieceLen (n := n₁) ju jl eu el μu μl none ∨
          (capPieceMate (n := n₁) ju jl eu el (none, true) ≠ none ∧
            y < capPieceLen (n := n₁) ju jl eu el μu μl none + 1 / (8 * (μu + μl))) :=
        Or.inr ⟨by simp [capPieceMate], by linarith [hy.2]⟩
      have hcut := (h.capPieceMap_none_mem_iff hq' hq0 hq1 hy h0).not.1 hnB
      rw [mem_Icc, not_and_or, not_le, not_le] at hcut
      rcases hcut with hlt | hgt
      · have h13 : 13 / (200 * μu) < 1 / (8 * μu) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hx : |y| < 1 / (8 * μu) := by
          rw [abs_of_nonneg hy.1]
          linarith
        obtain ⟨h1, h2⟩ := h.isLengthwisePieceAt_capPieceMap_none_upper (q := q₀) hq0 hx
        exact ⟨Sum.inr ju, _, h1, h2, hl, hr⟩
      · have h13 : 13 / (200 * μl) < 1 / (8 * μl) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
        have hx : |capPieceLen (n := n₁) ju jl eu el μu μl none - y| < 1 / (8 * μl) := by
          rw [abs_of_nonneg (sub_nonneg.2 hy.2)]
          linarith
        obtain ⟨h1, h2⟩ := h.isLengthwisePieceAt_capPieceMap_none_lower (q := q₀) hq1 hx
        exact ⟨Sum.inr jl, _, h1, h2, hl, hr⟩
    · -- a piece of a band of `(c₁, a₁)`
      have hint : capPieceStart ju jl eu el μu μl k' + y ∈
          interior (coreDom (n := n₁) (m := m₁) k') :=
        mem_interior_coreDom h.param.1 (h.capPieceStart_add_mem k' hy)
          fun hb => hnbd (TangleStack.mem_boundary_prod_real_iff.1 hb)
      refine ⟨k', capPieceStart ju jl eu el μu μl k' + y, hint, ⟨1, one_ne_zero,
        Filter.Eventually.of_forall fun x t _ => ?_⟩, ?_, ?_⟩
      · rw [capPieceMap_some]
        exact congrArg (fun u : ℝ => Sum.elim c₁ a₁ k' (u, t)) (by ring)
      · rcases k' with i | j
        · exact Or.inr ⟨by simp [capPieceMate], by linarith [hy.1]⟩
        · rw [coreDom_inr, interior_Icc] at hint
          have h1 : 0 < capTrim ju jl eu el μu μl j false + y := hint.1
          rcases capTrim_cases (n := n₁) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
            (μl := μl) j false with ⟨-, -, hm⟩ | ⟨-, -, hm⟩ | ⟨-, -, ht, -⟩
          · exact Or.inr ⟨by rw [hm]; simp, by linarith [hy.1]⟩
          · exact Or.inr ⟨by rw [hm]; simp, by linarith [hy.1]⟩
          · rw [ht] at h1
            exact Or.inl (by linarith)
      · rcases k' with i | j
        · exact Or.inr ⟨by simp [capPieceMate], by linarith [hy.2]⟩
        · rw [coreDom_inr, interior_Icc] at hint
          have h1 : capTrim ju jl eu el μu μl j false + y < 1 := hint.2
          have h2 : capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j)) =
              1 - capTrim ju jl eu el μu μl j false - capTrim ju jl eu el μu μl j true := rfl
          rcases capTrim_cases (n := n₁) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
            (μl := μl) j true with ⟨-, -, hm⟩ | ⟨-, -, hm⟩ | ⟨-, -, ht, -⟩
          · exact Or.inr ⟨by rw [hm]; simp, by linarith [hy.2]⟩
          · exact Or.inr ⟨by rw [hm]; simp, by linarith [hy.2]⟩
          · rw [ht] at h2
            exact Or.inl (by linarith)
  -- near the parameter the band of `(c₃, a₃)` is the window of the piece
  obtain ⟨K, S₀, W, hW0, hWd⟩ := hwin p
  have hwd := hWd y (Or.inl hy.1) (Or.inl hy.2)
  obtain ⟨-, hwinp⟩ := isLengthwisePieceAt_capPieceMap_of_window hW0 hWd hl hr
  have hband : IsLengthwisePieceAt (capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p)
      (Sum.elim c₃ a₃ k) y s := by
    obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ :=
      (sameParam_of_elim_eq hp₃.1 hwd.1 hs h0 h0 ((hwd.2 0 h0).trans (hR 0 h0).symm)).1
    · exact hwinp
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      obtain ⟨w, hw, hev⟩ := hwinp
      refine ⟨w, hw, hev.mono fun x hx t ht => ?_⟩
      rw [← hx t ht]
      show c₃ i (S₀ + W * y + z + w * (x - y), t) = c₃ i (S₀ + W * y + w * (x - y), t)
      rw [← apply_add_int_of_periodic (hp₃.1.1.2.1 i) z (S₀ + W * y + w * (x - y)) t]
      exact congrArg (fun u : ℝ => c₃ i (u, t)) (by ring)
  exact ⟨k', s', hs', hband.symm.trans hpiece⟩

end Skein.Bigon
