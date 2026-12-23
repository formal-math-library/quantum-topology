/-
No piece of winding zero beside a passage back to its side.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutStrip
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TurnSpots

/-!
# A passage back excludes the pieces of winding zero

In a part of multiplicity two with two levels a piece of winding zero has a passage from a spot
of each edge of a strip to the other edge. Beside a passage back to the side it left every
passage from a spot of that side is a turn, so there is no such piece.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.winding_ne_zero_of_passage_back`
-/

open Set Function
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

open Blowup

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {k : ℤ}

/-- **No winding zero beside a passage back.** -/
theorem IsTautCircle.winding_ne_zero_of_passage_back (hT : F.IsTautCircle γ) {i : Fin 3}
    {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ} (hM : F.IsPartMap i W G R)
    (hβ : β i = 2) (hcop : IsCoprime (α i) (β i)) (hk : stripPart k = i) {d : ℤ}
    (hd : HasLevel (F.crossingEnds γ k) d) (hd' : HasLevel (F.crossingEnds γ k) (d - 1))
    {u w : ℝ} {c : ℝ → ℂ} (hc : F.IsPassage γ k u w c) (hu : c u ∉ spots) (hw : c w ∉ spots)
    (hre : (c u).re = (c w).re) {a b : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b)
    (hlen : b ≤ a + 1) {z : ℤ} (hz : HasWinding W (fun t => (γ t : M)) a b z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨h₀, h₁, hs, t, hP⟩ := hT.exists_cutPair hk hM hβ hcop hd hd' hpiece hlen hz
  obtain ⟨σ, hσ⟩ := exists_edgeX_of_mem hc.left_mem
  have hgu : IsGap (c u).im := isGap_of_notMem_spots (hσ.trans (edgeX_eq k σ)) hu
  have hgw : IsGap (c w).im := isGap_of_notMem_spots ((hre ▸ hσ).trans (edgeX_eq k σ)) hw
  obtain ⟨p, q, hp, hq, hpq, hends⟩ : ∃ p q, IsGap p ∧ IsGap q ∧ p < q ∧
      (c u = ⟨edgeX k σ, p⟩ ∧ c w = ⟨edgeX k σ, q⟩ ∨
        c u = ⟨edgeX k σ, q⟩ ∧ c w = ⟨edgeX k σ, p⟩) := by
    rcases lt_trichotomy (c u).im (c w).im with g | g | g
    · exact ⟨_, _, hgu, hgw, g, .inl ⟨Complex.ext hσ rfl, Complex.ext (hre ▸ hσ) rfl⟩⟩
    · exact absurd (Complex.ext hre g) (hT.notNull k u w c hc)
    · exact ⟨_, _, hgw, hgu, g, .inr ⟨Complex.ext hσ rfl, Complex.ext (hre ▸ hσ) rfl⟩⟩
  -- the chord from the spot of that edge to the other edge
  obtain ⟨u', w', c', e, τ, τ', he, hττ', hτe, hτ'e⟩ : ∃ u' w' c' e τ τ',
      F.IsBandArc γ k u' w' c' e ∧ (τ = u' ∧ τ' = w' ∨ τ = w' ∧ τ' = u') ∧
        (∃ m : ℤ, e τ = (edgeX k σ, hs + m)) ∧ (e τ').1 = edgeX k (!σ) := by
    have key : ∀ {u₁ w₁ ψ ψ' : ℝ}, F.HasArcAcross γ k u₁ w₁ ψ ψ' →
        (∃ m : ℤ, (if σ then ψ' else ψ) = hs + m) →
        ∃ c' e τ τ', F.IsBandArc γ k u₁ w₁ c' e ∧ (τ = u₁ ∧ τ' = w₁ ∨ τ = w₁ ∧ τ' = u₁) ∧
          (∃ m : ℤ, e τ = (edgeX k σ, hs + m)) ∧ (e τ').1 = edgeX k (!σ) := by
      rintro u₁ w₁ ψ ψ' ⟨c', e, he, h⟩ ⟨m, hm⟩
      cases σ <;> simp only [Bool.false_eq_true, if_false, if_true] at hm <;> subst hm <;>
        rcases h with ⟨g, g'⟩ | ⟨g, g'⟩
      exacts [⟨c', e, u₁, w₁, he, .inl ⟨rfl, rfl⟩, ⟨m, g⟩, by rw [g']; rfl⟩,
        ⟨c', e, w₁, u₁, he, .inr ⟨rfl, rfl⟩, ⟨m, g'⟩, by rw [g]; rfl⟩,
        ⟨c', e, w₁, u₁, he, .inr ⟨rfl, rfl⟩, ⟨m, g'⟩, by rw [g]; rfl⟩,
        ⟨c', e, u₁, w₁, he, .inl ⟨rfl, rfl⟩, ⟨m, g⟩, by rw [g']; rfl⟩]
    rcases hP.arcs with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> cases σ
    exacts [⟨_, _, key hB ⟨0, by simp⟩⟩, ⟨_, _, key hA ⟨d, by simp⟩⟩,
      ⟨_, _, key hB ⟨0, by simp⟩⟩, ⟨_, _, key hA ⟨d, by simp⟩⟩]
  obtain ⟨m, hτe⟩ := hτe
  have hI : τ ∈ Icc u' w' ∧ τ' ∈ Icc u' w' := by
    rcases hττ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [left_mem_Icc.2 he.lt.le, right_mem_Icc.2 he.lt.le]
  have hsp : c' τ ∈ spots := by
    rw [show c' τ = ⟨(e τ).1, collapse (e τ).1 (e τ).2⟩ from Complex.ext (he.fst_eq τ hI.1).symm
      (by rw [he.fst_eq τ hI.1, he.collapse_eq τ hI.1]), collapse_mem_spots_iff, hτe]
    obtain ⟨g, g'⟩ := hP.slit_mem
    refine ⟨?_, (cos_nonpos_iff _).2 ?_⟩
    · rw [edgeX_eq, show ∀ x : ℝ, 2 * π * (x / 2) = x * π from fun x => by ring,
        Real.sin_int_mul_pi]
    · rw [Int.fract_add_intCast, Int.fract_eq_self.2 ⟨by linarith, by linarith⟩, abs_le]
      constructor <;> linarith
  obtain ⟨-, N, -, hN⟩ := id hsp
  have hcτ : c' τ = ⟨edgeX k σ, N⟩ :=
    Complex.ext (by rw [← he.fst_eq τ hI.1, hτe]) hN
  obtain ⟨hz', -, -⟩ := hT.exists_turn_of_spot hc hends hp hq hpq he.toIsPassage (N := N)
    (z := c' τ') (by
      rcases hττ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨hcτ, rfl⟩, .inr ⟨rfl, hcτ⟩])
  rw [← he.fst_eq τ' hI.2, hτ'e] at hz'
  exact Bool.not_ne_self σ (edgeX_ne k hz')

end Manifold3.SeifertIsotopy.LevelFrame

end
