/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PortLineCut
import Canon.Lemmas.Skein.RibbonSurgery.SurgeryTangle
import Canon.Lemmas.Skein.Wall.CapPieceSystem
import Canon.Skein.Bigon

/-!
# The ends of the surgery at the cap

Let `(c₁, a₁)` be a parametrisation of a boundary tangle of the strip with standard strands in
the picture `(ψ, f)` of an exchange of states (`Skein.KRel.IsStrandParam`), and let `(c₃, a₃)`
be a parametrisation of a boundary tangle of which every piece of the surgery at the cap
(`Skein.KRel.capPieceMap`) is an affine lengthwise window, and every transversal of which is a
transversal of a piece.  This file compares the ends of the two parametrisations: near each of
its ends a rectangle of `a₃` is, up to a constant speed, a rectangle of `a₁` near one of its
ends, and conversely for the ends of `a₁` other than the two ends of the picture, which the
surgery cuts off.

## Main statements

* `Skein.Bigon.exists_fromEnd_window`: the parameters of an affine window at an end.
* `Skein.Bigon.exists_ends_of_windows`: the ends of the two parametrisations.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.KRel

noncomputable section

namespace Skein.Bigon

/-- **The parameters of an affine window at an end.**  Let the affine map `x ↦ s₀ + w x` carry
the interval `[0, ℓ]` into the unit interval and its end `β` (`0` for `false`, `ℓ` for `true`)
to the end `e` of the unit interval, and let the translation `x ↦ u₀ + x` carry the end `β` of
`[0, ℓ]` to the end `β` of the unit interval.  Then the point at the distance `ρ ≤ ℓ` from the
end `β` is carried by the affine map to the point at the distance `|w| ρ` from the end `e`. -/
theorem exists_fromEnd_window {s₀ w u₀ ℓ : ℝ} {e β : Bool} (hℓ : 0 < ℓ)
    (hmem : ∀ x ∈ Icc 0 ℓ, s₀ + w * x ∈ Icc (0 : ℝ) 1)
    (hs : s₀ + w * (if β then ℓ else 0) = fromEnd e 0)
    (hu : u₀ + (if β then ℓ else 0) = fromEnd β 0) {ρ : ℝ} (hρ : ρ ∈ Icc 0 ℓ) :
    ∃ x ∈ Icc 0 ℓ, s₀ + w * x = fromEnd e (|w| * ρ) ∧ u₀ + x = fromEnd β ρ := by
  have hℓ' := hmem ℓ ⟨hℓ.le, le_rfl⟩
  have h0' := hmem 0 ⟨le_rfl, hℓ.le⟩
  rw [mul_zero, add_zero] at h0'
  cases β
  · have hs' : s₀ = fromEnd e 0 := by simpa using hs
    have hu' : u₀ = 0 := by simpa using hu
    refine ⟨ρ, hρ, ?_, by rw [hu', zero_add, fromEnd_false]⟩
    cases e
    · have hs₀ : s₀ = 0 := by simpa using hs'
      have hw : 0 ≤ w := by
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.1 hneg) hℓ
        linarith [hℓ'.1]
      rw [abs_of_nonneg hw, fromEnd_false, hs₀, zero_add]
    · have hs₀ : s₀ = 1 := by simpa using hs'
      have hw : w ≤ 0 := by
        by_contra hpos
        have := mul_pos (not_le.1 hpos) hℓ
        linarith [hℓ'.2]
      rw [abs_of_nonpos hw, fromEnd_true, hs₀]
      ring
  · have hs' : s₀ + w * ℓ = fromEnd e 0 := by simpa using hs
    have hu' : u₀ + ℓ = 1 := by simpa using hu
    refine ⟨ℓ - ρ, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩, ?_,
      by rw [fromEnd_true]; linarith⟩
    cases e
    · have hs₀ : s₀ + w * ℓ = 0 := by simpa using hs'
      have hw : w ≤ 0 := by
        by_contra hpos
        have := mul_pos (not_le.1 hpos) hℓ
        linarith [h0'.1]
      rw [abs_of_nonpos hw, fromEnd_false]
      linear_combination hs₀
    · have hs₀ : s₀ + w * ℓ = 1 := by simpa using hs'
      have hw : 0 ≤ w := by
        by_contra hneg
        have := mul_neg_of_neg_of_pos (not_le.1 hneg) hℓ
        linarith [h0'.2]
      rw [abs_of_nonneg hw, fromEnd_true]
      linear_combination hs₀

variable {n₁ m₁ n₃ m₃ : ℕ} {ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ} {f : ℝ → ℝ}
  {c₁ : Fin n₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c₃ : Fin n₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {a₃ : Fin m₃ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {ju jl : Fin m₁} {eu el : Bool} {μu μl : ℝ} {q₀ : ℝ → ℝ}

/-- The ends of the parametrisation of the surgery at the cap are, up to the speed, identically
ends of the strand parametrisation, and conversely for the ends other than the two of the
picture.  Here `(c₁, a₁)` has standard strands in the picture `(ψ, f)`, every piece of the
surgery at the cap is an affine window of a band of the parametrisation `(c₃, a₃)` of a boundary
tangle, on its length and a little beyond its mated ends (`hwin`), and every transversal of
`(c₃, a₃)` is a transversal of a piece (`hcov`). -/
theorem exists_ends_of_windows (h : IsStrandParam orientation ψ f c₁ a₁ ju jl eu el μu μl)
    (hp₃ : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c₃ a₃)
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
    (∀ (j : Fin m₃) (e : Bool), ∃ (j' : Fin m₁) (e' : Bool) (v ε : ℝ), 0 < v ∧ 0 < ε ∧
      ∀ τ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
        a₃ j (fromEnd e τ, t) = a₁ j' (fromEnd e' (v * τ), t)) ∧
    ∀ (j : Fin m₁) (e : Bool), (j, e) ≠ (ju, eu) → (j, e) ≠ (jl, el) →
      ∃ (j' : Fin m₃) (e' : Bool) (v ε : ℝ), 0 < v ∧ 0 < ε ∧
        ∀ τ ∈ Icc (0 : ℝ) ε, ∀ t ∈ Icc (-1 : ℝ) 1,
          a₁ j (fromEnd e τ, t) = a₃ j' (fromEnd e' (v * τ), t) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hend : ∀ e : Bool, fromEnd e 0 ∈ Icc (0 : ℝ) 1 := fun e =>
    fromEnd_mem_Icc e ⟨le_rfl, zero_le_one⟩
  have hend' : ∀ e : Bool, fromEnd e 0 = 0 ∨ fromEnd e 0 = 1 := fun e => by cases e <;> simp
  have hlen : ∀ p, 0 < capPieceLen (n := n₁) ju jl eu el μu μl p := fun p =>
    h.capMargin_pos_lt.1.trans (h.capMargin_lt_capPieceLen p)
  -- the end `β` of the piece of the rectangle `j₁`, when nothing is cut off there
  have hu : ∀ (j₁ : Fin m₁) (β : Bool), capTrim ju jl eu el μu μl j₁ β = 0 →
      capTrim ju jl eu el μu μl j₁ false +
        (if β then capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j₁)) else 0) =
        fromEnd β 0 := by
    intro j₁ β hβ
    cases β
    · simpa using hβ
    · change _ + (1 - capTrim ju jl eu el μu μl j₁ false - capTrim ju jl eu el μu μl j₁ true)
        = 1 - 0
      rw [hβ]
      ring
  refine ⟨fun j e => ?_, fun j e h1 h2 => ?_⟩
  · have hs : fromEnd e 0 ∈ coreDom (n := n₃) (m := m₃) (Sum.inr j) := hend e
    obtain ⟨p, y, hy, hpy⟩ := hcov (Sum.inr j) (fromEnd e 0) hs
    have hb : capPieceMap ju jl eu el μu μl ψ f q₀ c₁ a₁ p (y, 0) ∈
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
      rw [← hpy 0 h0]
      exact (hp₃.1.elim_mem_boundary_iff hs h0).2 ⟨j, rfl, hend' e⟩
    obtain ⟨β, hβ, hyβ⟩ := (h.capPieceMap_mem_boundary_iff p hy h0).1 hb
    rcases p with _ | i | j₁
    · cases β <;> exact absurd hβ (by simp [capPieceMate])
    · exact absurd hβ (by simp [capPieceMate])
    rcases capTrim_cases (n := n₁) (ju := ju) (jl := jl) (eu := eu) (el := el) (μu := μu)
      (μl := μl) j₁ β with ⟨-, -, hm⟩ | ⟨-, -, hm⟩ | ⟨-, -, htrim, -⟩
    · rw [hm] at hβ
      exact absurd hβ (by simp)
    · rw [hm] at hβ
      exact absurd hβ (by simp)
    obtain ⟨k, s₀, w, hw, hwin'⟩ := hwin (some (Sum.inr j₁))
    have hℓ := hlen (some (Sum.inr j₁))
    have hwy := hwin' y (Or.inl hy.1) (Or.inl hy.2)
    have hsame := (RibbonSurgery.sameParam_of_elim_eq hp₃.1 hs hwy.1 h0 h0
      ((hpy 0 h0).trans (hwy.2 0 h0).symm)).1
    obtain rfl : Sum.inr j = k := hsame.1
    have hsy : s₀ + w * (if β then capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j₁))
        else 0) = fromEnd e 0 := by
      rw [hsame.eq_of_inr, hyβ]
      rfl
    have hw' : 0 < |w| := abs_pos.2 hw
    refine ⟨j₁, β, 1 / |w|, |w| * capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j₁)),
      by positivity, by positivity, fun τ hτ t ht => ?_⟩
    obtain ⟨x, hx, hx1, hx2⟩ := exists_fromEnd_window hℓ
      (fun x hx => (hwin' x (Or.inl hx.1) (Or.inl hx.2)).1) hsy (hu j₁ β htrim)
      (ρ := τ / |w|) ⟨div_nonneg hτ.1 hw'.le, (div_le_iff₀' hw').2 hτ.2⟩
    rw [mul_div_cancel₀ τ hw'.ne'] at hx1
    have key := (hwin' x (Or.inl hx.1) (Or.inl hx.2)).2 t ht
    rw [hx1] at key
    rw [one_div_mul_eq_div, ← hx2]
    exact key
  · have htrim : capTrim ju jl eu el μu μl j e = 0 := capTrim_of_ne h1 h2
    obtain ⟨k, s₀, w, hw, hwin'⟩ := hwin (some (Sum.inr j))
    have hℓ := hlen (some (Sum.inr j))
    have hxe : (if e then capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j)) else 0) ∈
        Icc 0 (capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j))) := by
      cases e
      · exact ⟨le_rfl, hℓ.le⟩
      · exact ⟨hℓ.le, le_rfl⟩
    have hwe := hwin' _ (Or.inl hxe.1) (Or.inl hxe.2)
    have hb : Sum.elim c₃ a₃ k (s₀ + w * (if e then
        capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j)) else 0), 0) ∈
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) := by
      rw [hwe.2 0 h0]
      change Sum.elim c₁ a₁ (Sum.inr j) (capTrim ju jl eu el μu μl j false + _, 0) ∈ _
      rw [hu j e htrim]
      exact (h.param.1.elim_mem_boundary_iff (k := Sum.inr j) (hend e) h0).2 ⟨j, rfl, hend' e⟩
    obtain ⟨j', rfl, h01⟩ := (hp₃.1.elim_mem_boundary_iff hwe.1 h0).1 hb
    obtain ⟨e', he'⟩ : ∃ e' : Bool, s₀ + w * (if e then
        capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j)) else 0) = fromEnd e' 0 := by
      rcases h01 with h01 | h01
      · exact ⟨false, by rw [h01]; rfl⟩
      · exact ⟨true, by rw [h01]; simp⟩
    refine ⟨j', e', |w|, capPieceLen (n := n₁) ju jl eu el μu μl (some (Sum.inr j)),
      abs_pos.2 hw, hℓ, fun τ hτ t ht => ?_⟩
    obtain ⟨x, hx, hx1, hx2⟩ := exists_fromEnd_window hℓ
      (fun x hx => (hwin' x (Or.inl hx.1) (Or.inl hx.2)).1) he' (hu j e htrim) hτ
    have key := (hwin' x (Or.inl hx.1) (Or.inl hx.2)).2 t ht
    rw [hx1] at key
    rw [← hx2]
    exact key.symm

end Skein.Bigon
