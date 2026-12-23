/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Teichmuller.Penner.FlipLift
import Canon.Lemmas.Teichmuller.Penner.ModelCoordinates
import Canon.Lemmas.Teichmuller.Penner.PointModel
import Canon.Lemmas.Teichmuller.Penner.SignedLengthExists
import Canon.Lemmas.Teichmuller.Penner.SignedLengthUnique

/-!
# The Ptolemy relation of lambda lengths

In a model by vectors of a decorated point the lambda length of an edge is the absolute value of
a determinant, so the relation of a flip is the Plücker relation of four vectors in cyclic order.

## Main statements

* `Teichmuller.abs_vecDet_mul_abs_vecDet`: Ptolemy's equality for four vectors in order.
* `Teichmuller.IsVectorModel.change`: a model belongs to the cover.
* `Teichmuller.DecoratedSpace.ptolemy_of_isDiagonalExchange`: the relation at a flip.
-/

open Topology Filter FareySet FareySet.IdealTriangulation

noncomputable section

namespace Teichmuller

/-- **Ptolemy's equality** for four vectors whose centres are in this cyclic order. -/
theorem abs_vecDet_mul_abs_vecDet {a b c d : ℝ × ℝ} (h₁ : 0 < vecDet3 a b c)
    (h₂ : 0 < vecDet3 a c d) :
    |vecDet a c| * |vecDet b d| =
      |vecDet a b| * |vecDet c d| + |vecDet b c| * |vecDet d a| := by
  have e : vecDet a c * vecDet b d = vecDet a b * vecDet c d - vecDet b c * vecDet d a := by
    simp only [vecDet]; ring
  have hac : vecDet a c ≠ 0 := fun h => by simp [vecDet3, h] at h₂
  have hpos : vecDet a b * vecDet c d * (vecDet b c * vecDet d a) < 0 := by
    have := mul_pos h₁ h₂
    simp only [vecDet3, vecDet_swap a c] at this
    have h2 := mul_self_pos.2 hac
    nlinarith
  simp only [← abs_mul, e]
  rcases mul_neg_iff.1 hpos with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · rw [abs_of_pos hp, abs_of_neg hn, abs_of_pos (by linarith)]
    ring
  · rw [abs_of_neg hn, abs_of_pos hp, abs_of_neg (by linarith)]
    ring

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ}
  {F ι : Type*}

section Model

variable {E : Type*} [TopologicalSpace E] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  {T : IdealTriangulation G p cusp ι} {u : C → ℝ × ℝ} {Φ : E ≃ₜ UpperHalfPlane}
  {x : DecoratedSpace j}

/-- A model by vectors belongs to the cover and not to the triangulation chosen on it. -/
theorem IsVectorModel.change (hx : IsVectorModel T j u Φ x) {ι' : Type*}
    (T' : IdealTriangulation G p cusp ι') : IsVectorModel T' j u Φ x :=
  ⟨hx.map_cusp, hx.map_smul, hx.exists_matrix, hx.forget_eq, hx.exists_coordinate⟩

end Model

namespace DecoratedSpace

/-- **The Ptolemy relation at a flip between two different faces.** -/
theorem ptolemy_of_isDiagonalExchange [DecidableEq F] (hS : Surface.IsPuncturedSurface j g k)
    (T T' : Surface.IdealTriangulation S F ι) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hne : f₁ ≠ f₂)
    (hflip : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (x : DecoratedSpace j) :
    let lam : Set S → ℝ := fun A => Real.sqrt 2 * Real.exp (signedLength x A / 2)
    lam (T.edgeSet (T.side f₁ k₁)) * lam (T'.edgeSet (T.side f₁ k₁)) =
        lam (T.edgeSet (T.side f₁ (k₁ + 1))) * lam (T.edgeSet (T.side f₂ (k₂ + 1))) +
          lam (T.edgeSet (T.side f₁ (k₁ + 2))) * lam (T.edgeSet (T.side f₂ (k₂ + 2))) ∧
      ∀ e, e ≠ T.side f₁ k₁ → lam (T'.edgeSet e) = lam (T.edgeSet e) := by
  intro lam
  refine ⟨?_, fun e he => by rw [hflip.2.2.2.1 e he]⟩
  have := hS.isOfType.connectedSpace
  have := T.finite_faces
  have := Finite.of_surjective (fun q : F × Fin 3 => T.side q.1 q.2) fun i => by
    obtain ⟨f, l, h⟩ := T.side_surjective i
    exact ⟨(f, l), h⟩
  obtain ⟨G, C, E, _, _, _, _, _, _, p, cusp, U, n, T₀, π, hside, hπ, hL, hedge⟩ :=
    exists_isLiftOfSide_hasFaceLifts T
  have hU : U.IsGeometricLift T := ⟨n, T₀, π, hπ, hL, hedge⟩
  have := U.isFareyAction
  obtain ⟨Φ, u, hx, hord, hnz⟩ := exists_isVectorModel_of_point hS U x
  obtain ⟨v₁, v₂, v₃, v₄, hq, hd, ha, hb, hc, hd'⟩ :=
    hside.exists_isLiftedSquare hne hflip.2.1
  obtain ⟨U', hF, n', T₀', π', hπ', hL', hedge'⟩ := hU.exists_isFlip hside hne hflip
  have hne' : ∀ {a b : C}, U.IsEdge s(a, b) ∨ U'.IsEdge s(a, b) → 0 < |vecDet (u a) (u b)| :=
    fun h => abs_pos.2 (hnz _ _ (by rcases h with h | h <;> exact h.ne))
  have hlam : ∀ {a b : C} {e : ι}, U.label s(a, b) = some e →
      lam (T.edgeSet e) = Real.sqrt 2 * |vecDet (u a) (u b)| := fun {a b e} h => by
    simp only [lam, ← hedge e, (hx.signedLength_edgeSet hS hnz hπ hL h).2]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log]
    exact hne' (Or.inl (U.isEdge_iff_exists.2 ⟨e, h⟩))
  have hf : lam (T'.edgeSet (T.side f₁ k₁)) = Real.sqrt 2 * |vecDet (u v₁) (u v₃)| := by
    have h := hF.label_diagonal hq hd
    simp only [lam, ← hedge', ((hx.change U').signedLength_edgeSet hS hnz hπ' hL' h).2]
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log]
    exact hne' (Or.inr (U'.isEdge_iff_exists.2 ⟨_, h⟩))
  rw [hlam hd, hf, hlam ha, hlam hb, hlam hc, hlam hd']
  have h := abs_vecDet_mul_abs_vecDet (hord v₁ v₃ v₂ hq.1)
    (hord v₁ v₄ v₃ hq.2.1.cyclic_right)
  linear_combination (Real.sqrt 2 * Real.sqrt 2) * h

end DecoratedSpace

end Teichmuller
