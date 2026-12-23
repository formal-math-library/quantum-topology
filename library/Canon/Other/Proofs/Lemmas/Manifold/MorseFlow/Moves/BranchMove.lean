import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.BandExtension
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.BranchTwist

/-!
# A disc at a branch moved along the surface

A diffeomorphism of the middle surface which fixes the feet of a disc at a branch near its centre
gives another disc at the branch: off the centre the points of the disc are carried along, at the
same heights over the surface.

## Main definitions

* `HeegaardFlow.MiddleSurface.BranchDisc.move`: the moved disc.

## Main results

* `HeegaardFlow.MiddleSurface.BranchDisc.foot_move`: its feet.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface.BranchDisc

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} {m : H.MiddleSurface} {q : M.carrier}
  (D : m.BranchDisc q)

/-- Off the centre the disc lies in the collar, over its feet. -/
theorem param_eq_collar {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) (s : ℝ) :
    D.param (w, s) = m.collar (D.foot w, s + D.height w) := by
  have h := congrArg (H.flow (s + D.height w)) (D.collar_foot_zero hw)
  rw [m.flow_collar, D.flow_param, add_zero, add_neg_cancel_right] at h
  exact h.symm

/-- The map of a disc moved along the surface. -/
def moveParam (A : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : M.carrier :=
  if z.1 = 0 then D.param z else m.collar (A (D.foot z.1), z.2 + D.height z.1)

/-- A disc moved by a diffeomorphism of the surface which fixes its feet near the centre. -/
def move (A : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
    (hA : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), w ≠ 0 → A (D.foot w) = D.foot w) :
    m.BranchDisc q where
  param := D.moveParam A
  isLocalDiffeomorph := fun z => by
    by_cases hz : z.1 = 0
    · refine (D.isLocalDiffeomorph z).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (show {w | w ≠ 0 → A (D.foot w) = D.foot w} ∈ 𝓝 z.1 by rw [hz]; exact hA)] with y hy
      by_cases hy0 : y.1 = 0
      · rw [moveParam, if_pos hy0]
      · rw [moveParam, if_neg hy0, hy hy0, ← D.param_eq_collar hy0 y.2]
    · let T := A.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)
      refine (((D.isLocalDiffeomorph z).comp (K := (𝓡 2).prod 𝓘(ℝ))
        (P := m.surface.carrier × ℝ)
        (m.isLocalDiffeomorphAt_coords (D.mem_range z.1 hz z.2))).comp (K := (𝓡 2).prod 𝓘(ℝ))
        (P := m.surface.carrier × ℝ) (T.isLocalDiffeomorph _)).comp (K := 𝓡 3) (P := M.carrier)
        (m.isLocalDiffeomorph _) |>.congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds hz)] with y (hy : y.1 ≠ 0)
      simp only [comp_apply]
      rw [moveParam, if_neg hy,
        show D.param y = m.collar (D.foot y.1, y.2 + D.height y.1) from D.param_eq_collar hy y.2,
        m.coords_collar]
      rfl
  injective := by
    have key : ∀ {y y' : EuclideanSpace ℝ (Fin 2) × ℝ}, y.1 = 0 → y'.1 ≠ 0 →
        D.moveParam A y ≠ D.moveParam A y' := fun {y y'} hy hy' h => by
      refine (m.mem_range_iff.1 (mem_range_self (A (D.foot y'.1), y'.2 + D.height y'.1))).2 ?_
      rw [moveParam, if_pos hy, moveParam, if_neg hy'] at h
      rw [← h, show y = (0, y.2) from Prod.ext hy rfl]
      exact D.centre_mem_highGraph y.2
    intro y y' h
    by_cases hy : y.1 = 0 <;> by_cases hy' : y'.1 = 0
    · rw [moveParam, if_pos hy, moveParam, if_pos hy'] at h
      exact D.injective h
    · exact absurd h (key hy hy')
    · exact absurd h.symm (key hy' hy)
    · rw [moveParam, if_neg hy, moveParam, if_neg hy'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (m.injective h)
      have e := D.injOn_foot hy hy' (A.injective h1)
      simp only [e, add_left_inj] at h2
      exact Prod.ext e h2
  flow_param w s t := by
    by_cases hw : w = 0
    · rw [moveParam, if_pos hw, moveParam, if_pos hw, D.flow_param]
    · rw [moveParam, if_neg hw, moveParam, if_neg hw, m.flow_collar, add_assoc]
  mem_zeros := D.mem_zeros
  tendsto_centre := by simpa [moveParam] using D.tendsto_centre
  mem_range w hw t := by simp [moveParam, hw]
  mem_upperHalf w u hu := by
    by_cases hw : w = 0
    · rw [moveParam, if_pos hw]
      exact D.mem_upperHalf w u hu
    · rw [moveParam, if_neg hw]
      exact Or.inr ⟨(A (D.foot w), u + D.height w),
        ⟨mem_univ _, show 0 < u + D.height w by linarith [hu.1, D.height_pos hw]⟩, rfl⟩

variable (A : m.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
  (hA : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), w ≠ 0 → A (D.foot w) = D.foot w)

/-- The feet of the moved disc. -/
theorem foot_move {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    (D.move A hA).foot w = A (D.foot w) := by
  show (m.coords (D.moveParam A (w, 0))).1 = _
  rw [moveParam, if_neg hw, m.coords_collar]

/-- The side of the moved disc. -/
theorem side_move : (D.move A hA).side = A '' D.side := by
  rw [side, side, image_image]
  exact image_congr fun w hw => D.foot_move A hA hw

end Canon.HeegaardFlow.MiddleSurface.BranchDisc

end
