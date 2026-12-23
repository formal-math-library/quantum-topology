import Canon.Other.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.Lemmas.Knot.FlatDisc
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Contractible

/-!
# The flat disc as a Seifert surface of the round unknot
-/

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Canon.FlatDisc

/-- The flat unit disc as a Seifert surface of the round unknot. -/
def unknotDisc : SeifertSurface (Link.unlink 1) where
  carrier := flatDisc 1
  normal _ := up
  numComponents_pos := Nat.one_pos
  isCompact := isCompact_flatDisc 1
  isConnected := (convex_flatDisc 1).isConnected ⟨0, by simp [flatDisc]⟩
  image_subset := by
    rw [image_unlink_one]; exact fun p hp => ⟨hp.1, by simp [hp.2]⟩
  continuousOn_normal := continuousOn_const
  norm_normal _ _ := by simp [up, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  exists_chart x hx hxi := by
    rw [image_unlink_one] at hxi
    have hlt : x 0 ^ 2 + x 1 ^ 2 < 1 :=
      lt_of_le_of_ne (by simpa using hx.2) fun h => hxi ⟨hx.1, h⟩
    refine ⟨{p | p 0 ^ 2 + p 1 ^ 2 < 1}, isOpen_lt (by fun_prop) continuous_const, hlt,
      fun p => p 2, ((contDiff_coord 2).of_le le_top).contDiffOn, ?_, ?_, ?_⟩
    · ext p
      simp only [flatDisc, Set.mem_inter_iff, Set.mem_ofPred_eq, one_pow]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.le⟩, h.1⟩⟩
    · simp [(hasFDerivAt_coord 2 x).fderiv, up]
    · intro v hv
      simpa [(hasFDerivAt_coord 2 x).fderiv, up, PiLp.inner_apply, Fin.sum_univ_three] using hv
  exists_boundary_chart i t := by
    refine ⟨Set.univ, isOpen_univ, trivial, fun p => p 2, fun p => 1 - p 0 ^ 2 - p 1 ^ 2,
      ((contDiff_coord 2).of_le le_top).contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((contDiff_const.sub ((contDiff_coord 0).pow 2)).sub
        ((contDiff_coord 1).pow 2)).of_le le_top |>.contDiffOn
    · ext p
      simp [flatDisc, le_sub_iff_add_le']
    · simp [Fin.fin_one_eq_zero i, Link.unlink, Link.unitCircleAt]
      linarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
    · simp [(hasFDerivAt_coord 2 _).fderiv, up]
    · intro v hv
      simpa [(hasFDerivAt_coord 2 _).fderiv, up, PiLp.inner_apply, Fin.sum_univ_three] using hv
    · have hd := fun x : EuclideanSpace ℝ (Fin 3) =>
        ((hasFDerivAt_const (1 : ℝ) x).sub ((hasFDerivAt_coord 0 x).pow 2)).sub
          ((hasFDerivAt_coord 1 x).pow 2)
      rw [show (fun p : EuclideanSpace ℝ (Fin 3) => 1 - p 0 ^ 2 - p 1 ^ 2) =
        ((fun _ => 1) - fun p => p 0 ^ 2) - fun p => p 1 ^ 2 from rfl, (hd _).fderiv]
      simp [Fin.fin_one_eq_zero i, Link.unlink, deriv_unitCircleAt, up, cross_apply]
      simp [Link.unitCircleAt]
      nlinarith [Real.pi_pos, Real.sin_sq_add_cos_sq (2 * Real.pi * t)]

end Canon.FlatDisc

end
