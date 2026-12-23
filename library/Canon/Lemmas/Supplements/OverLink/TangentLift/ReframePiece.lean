/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.Supplements.OverLink.TangentLift.Reframe

/-!
# The framings of a piece

Every framing of a piece comes from a framed manifold by a diffeomorphism.

## Main definitions

* `FactorizationHomology.HasDerivative P Q j A`: the map `j` of pieces is smooth, and its derivative
  is `A` in the coordinates of the framings.

## Main results

* `FactorizationHomology.exists_reframe`: a piece with another framing is a framed manifold.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The map `j` of pieces is smooth, and in the coordinates of the framings its derivative at `p` is
`A p`. -/
def HasDerivative (P Q : Piece n) (j : P.pts → Q.pts) (A : P.pts → GLn n) : Prop :=
  ∀ (r : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (g : U → P.pts),
    IsOpen U → ContDiffOn ℝ ∞ f U → (∀ y, P.incl (g y) = toInf r n (f y)) →
      ∃ (s : ℕ) (f' : (Fin n → ℝ) → (Fin s → ℝ) × (Fin n → ℝ)), ContDiffOn ℝ ∞ f' U ∧
        ∀ y : U, Q.incl (j (g y)) = toInf s n (f' y) ∧
          ∀ v w : Fin n → ℝ, (P.incl (g y), toInf r n (fderiv ℝ f y v), w) ∈ P.graph →
            (Q.incl (j (g y)), toInf s n (fderiv ℝ f' y v),
              (A (g y) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w) ∈ Q.graph

/-- For every continuous family `A` of invertible matrices on a piece there is a framed manifold
with a diffeomorphism from the piece that has the derivative `A`. -/
theorem exists_reframe (P : Piece n) (A : C(P.pts, GLn n)) :
    ∃ (M : FramedManifold n) (e : P.pts ≃ₜ M.support), HasDerivative P (Sum.inr M) e A ∧
      HasDerivative (Sum.inr M) P e.symm fun q => (A (e.symm q))⁻¹ := by
  obtain ⟨M, c, hc⟩ := exists_isUnion_inr P
  have hb : Function.Bijective c.map :=
    ⟨c.injective_map, fun q => let ⟨_, p, h⟩ := hc.exists_map_eq q; ⟨p, h⟩⟩
  let e₀ : P.pts ≃ₜ M.support :=
    (Equiv.ofBijective _ hb).toHomeomorphOfContinuousOpen c.map.continuous
      c.isOpenEmbedding_map.isOpenMap
  let B : C(M.support, GLn n) :=
    ⟨fun q => A (e₀.symm q) * (c.path (e₀.symm q, 1))⁻¹, by fun_prop⟩
  have hB (p : P.pts) : B (c.map p) * c.path (p, 1) = A p := by
    change A (e₀.symm (e₀ p)) * (c.path (e₀.symm (e₀ p), 1))⁻¹ * c.path (p, 1) = A p
    rw [e₀.symm_apply_apply, inv_mul_cancel_right]
  let e : P.pts ≃ₜ (M.reframe B).support :=
    e₀.trans (Homeomorph.setCongr (M.support_reframe B).symm)
  refine ⟨M.reframe B, e, fun r U f g hU hf hg => ?_, fun r U f g hU hf hg => ?_⟩
  · obtain ⟨s, f', hf', h⟩ := c.2.2.2 r U f g hU hf hg
    exact ⟨s, f', hf', fun y => ⟨(h y).1, fun v w hw => (M.mem_reframe_iff B).2
      ⟨_, (h y).2 v w hw, congrArg (fun L : GLn n => L.1 w) (hB (g y))⟩⟩⟩
  · let g₀ (y : U) : M.support := ⟨(g y).1, M.support_reframe B ▸ (g y).2⟩
    obtain ⟨h, s, f', hf', H⟩ := hc.hasSmoothInverse () r U f g₀ hU hf hg fun y => hb.2 (g₀ y)
    have hh (y : U) : e.symm (g y) = h y :=
      e.symm_apply_eq.2 (Subtype.ext (congrArg Subtype.val (H y).1).symm)
    refine ⟨s, f', hf', fun y => ⟨hh y ▸ (H y).2.1, fun v w hw => ?_⟩⟩
    obtain ⟨w₀, hw₀, rfl⟩ := (M.mem_reframe_iff B).1 hw
    have hA : (A (h y))⁻¹ * B (g₀ y) = (c.path (h y, 1))⁻¹ := by
      rw [← (H y).1, ← hB, mul_inv_rev, inv_mul_cancel_right]
    have h' := (H y).2.2 v w₀ hw₀
    rw [← hA, ← hh] at h'
    exact h'

end FactorizationHomology

end
