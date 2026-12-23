import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossed.Circles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.FingerChart

/-!
# Least crossed frames

A sheet that meets the cores of a frame in cross-sections crosses, after the frame is moved in the
fingers, a frame of the same measure. If no frame is lower, there is among its swaps and these
frames one with the fewest cross-sections and then fewest points of the rim; circles on the discs
cost nothing to remove, so a least frame exists.

## Main results

* `Canon.Sutured.Piece.IsSwapOf.trans`
* `Canon.Sutured.Frame.exists_isLeast_or_lower`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ φ₁ φ₂ : N → ℂ}

/-- A sheet is a swap of itself. -/
theorem Piece.IsSwapOf.refl (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) : P.IsSwapOf φ φ :=
  ⟨hφ, hm, fun _ _ => rfl, ⟨fun _ => 0, continuousOn_const, by simp⟩, .inl rfl, le_rfl⟩

/-- A swap of a swap is a swap. -/
theorem Piece.IsSwapOf.trans (h : P.IsSwapOf φ φ₁) (h' : P.IsSwapOf φ₁ φ₂) :
    P.IsSwapOf φ φ₂ := by
  refine ⟨h'.isSheet, h'.meetsEdge, h'.eqOn_edge.trans h.eqOn_edge, ?_, ?_,
    h.chi_le.trans h'.chi_le⟩
  · obtain ⟨θ, hθ, hθe⟩ := h.exists_lift
    obtain ⟨θ', hθ', hθe'⟩ := h'.exists_lift
    refine ⟨θ + θ', hθ.add hθ', fun x hx => ?_⟩
    rw [← hθe' x hx, ← hθe x hx, Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  · rcases h'.sphereFree with rfl | h2
    · exact h.sphereFree
    · exact .inr h2

namespace Frame

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- **A least frame.** Either some frame is lower in the leading entries, or some swap of a
sectioned sheet crosses a least frame of the same measure. -/
theorem exists_isLeast_or_lower [SimplyConnectedSpace N] {F : Frame O P}
    (hN : IsOrientableManifold 3 N)
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hsec : ∀ i, F.IsSectioned φ i) :
    (∃ F' : Frame O P, LeadingLT O F'.leading F.leading) ∨
      ∃ (φ₁ : N → ℂ) (F' : Frame O P), P.IsSwapOf φ φ₁ ∧ F'.measure = F.measure ∧
        F'.IsLeast φ₁ := by
  by_cases hlow : ∃ F' : Frame O P, LeadingLT O F'.leading F.leading
  · exact .inl hlow
  refine .inr ?_
  obtain ⟨F₀, hF₀, -, hcr₀, -⟩ := exists_isCrossed hφ hsec
  set S : Set (ℕ × ℕ) := {p | ∃ (φ₁ : N → ℂ) (F' : Frame O P), P.IsSwapOf φ φ₁ ∧
    F'.measure = F.measure ∧ F'.IsCrossed φ₁ ∧ p = (F'.sectionCount φ₁, F'.rimCount φ₁)}
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    wellFounded_lt.prod_lex wellFounded_lt
  obtain ⟨_, ⟨φ₁, F', hswap, hm', hcr, rfl⟩, hmin⟩ :=
    hwf.has_min S ⟨_, φ, F₀, .refl hφ hm, hF₀, hcr₀, rfl⟩
  obtain ⟨φ₂, hswap₂, hcr₂, hle, hrim, harcs⟩ :=
    exists_swap_arcs_sectioned hN hcr hswap.isSheet hswap.meetsEdge
  refine ⟨φ₂, F', hswap.trans hswap₂, hm', hcr₂, fun G hG => hlow ⟨G, ?_⟩,
    fun φ₃ G h₃ hG hGc hlt => hmin _ ⟨φ₃, G, (hswap.trans hswap₂).trans h₃, hG.trans hm', hGc, rfl⟩
      ?_, harcs⟩
  · simp only [measure, Prod.mk.injEq] at hm'
    have he : F'.leading = F.leading := by
      simp only [leading, Prod.mk.injEq]
      exact ⟨hm'.1, hm'.2.1, hm'.2.2.1, hm'.2.2.2.1, hm'.2.2.2.2.1⟩
    exact he ▸ hG
  · rw [Prod.lex_def] at hlt ⊢
    simp only at hlt ⊢
    omega

end Frame

end Canon.Sutured

end
