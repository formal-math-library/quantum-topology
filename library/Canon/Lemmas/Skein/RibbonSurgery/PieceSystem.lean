/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystemJoin

/-!
# Gluing a system of pieces

A finite system of pieces (`Skein.RibbonSurgery.IsPieceSystem`) is swept out by a system of
bands.  The proof is an induction on the number of pieces: two different mated pieces are joined
to one piece (`Skein.RibbonSurgery.IsPieceSystem.exists_join`), and a system no two different
pieces of which are mated consists of annuli and rectangles
(`Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem_of_forall_mate_self`).

## Main statement

* `Skein.RibbonSurgery.exists_isBandSystem_of_isPieceSystem`: the system of bands of a system of
  pieces; every piece is a lengthwise piece of a band.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RibbonSurgery

open KRel

universe u

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold J ∞ M]

/-- **Gluing a system of pieces.**  A finite system of pieces is swept out by a system of bands:
closed chains of pieces give annuli, chains with two ends without mates give rectangles.  Every
piece is a lengthwise piece of one of the bands, run through at constant speed with the same
transversals, on its whole length and, at its mated ends, a little beyond; the ends of the
rectangles are the ends without mates of the pieces. -/
theorem exists_isBandSystem_of_isPieceSystem {P : Type u} [Finite P]
    {R : P → ℝ × ℝ → M} {ℓ : P → ℝ} {mate : P × Bool → Option (P × Bool)} {ρ : ℝ}
    (h : IsPieceSystem J R ℓ mate ρ) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M), IsBandSystem J c a ∧
      bandSystemSet c a = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      (∀ p, ∃ (k : Fin n ⊕ Fin m) (s₀ w : ℝ), w ≠ 0 ∧
        ∀ x, (0 ≤ x ∨ (mate (p, false) ≠ none ∧ -ρ < x)) →
          (x ≤ ℓ p ∨ (mate (p, true) ≠ none ∧ x < ℓ p + ρ)) →
          s₀ + w * x ∈ coreDom (n := n) (m := m) k ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim c a k (s₀ + w * x, t) = R p (x, t)) ∧
      (∀ (j : Fin m) (η : Bool), ∃ e, mate e = none ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t)) ∧
      ∀ e, mate e = none → ∃ (j : Fin m) (η : Bool), ∀ t ∈ Icc (-1 : ℝ) 1,
        a j (if η then 1 else 0, t) = R e.1 (endPos ℓ e, t) := by
  induction hN : Nat.card P using Nat.strong_induction_on generalizing P R ℓ mate with
  | _ N ih =>
    by_cases hself : ∀ e e', mate e = some e' → e'.1 = e.1
    · exact exists_isBandSystem_of_isPieceSystem_of_forall_mate_self h hself
    push Not at hself
    obtain ⟨e₀, e₁, he, hne⟩ := hself
    obtain ⟨P', hP', R', ℓ', mate', h', hcard, hU, hwin, hfree, hfree'⟩ := h.exists_join he hne
    obtain ⟨n, m, c, a, hsys, hset, hw, hends, hends'⟩ := ih _ (hN ▸ hcard) h' rfl
    refine ⟨n, m, c, a, hsys, hset.trans hU, fun p => ?_, fun j η => ?_, fun e hem => ?_⟩
    · obtain ⟨p', x₀, w₀, hw₀, hp'⟩ := hwin p
      obtain ⟨k, s₀, w, hw0, hk⟩ := hw p'
      have hw₀0 : w₀ ≠ 0 := by
        rintro rfl
        simp at hw₀
      refine ⟨k, s₀ + w * x₀, w * w₀, mul_ne_zero hw0 hw₀0, fun x hx hx' => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hp' x hx hx'
      obtain ⟨h4, h5⟩ := hk _ h1 h2
      have hrw : s₀ + w * x₀ + w * w₀ * x = s₀ + w * (x₀ + w₀ * x) := by ring
      rw [hrw]
      exact ⟨h4, fun t ht => (h5 t ht).trans (h3 t ht)⟩
    · obtain ⟨e', he', hj⟩ := hends j η
      obtain ⟨e, hem, hje⟩ := hfree e' he'
      exact ⟨e, hem, fun t ht => (hj t ht).trans (hje t ht)⟩
    · obtain ⟨e', he', hje⟩ := hfree' e hem
      obtain ⟨j, η, hj⟩ := hends' e' he'
      exact ⟨j, η, fun t ht => (hj t ht).trans (hje t ht)⟩

end RibbonSurgery

end Skein
