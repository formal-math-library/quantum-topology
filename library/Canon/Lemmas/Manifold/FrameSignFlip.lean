/-
Two positive frames do not differ by the sign of one vector.
-/
import Canon.Manifold.FrameBundle
import Mathlib.LinearAlgebra.Orientation

/-!
# The sign of one vector of a positive frame

Changing the sign of one vector of a positive frame gives a negative frame.

## Main results

* `Manifold.OrientedFrameBundle.ne_of_vec_eq_neg`
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- No two positive frames at one point differ exactly by the sign of one of their vectors. -/
theorem ne_of_vec_eq_neg (a b : OrientedFrameBundle o) (i₀ : Fin (finrank ℝ E))
    (h₀ : ((b.1.2 i₀).2 : E) = -((a.1.2 i₀).2 : E))
    (hne : ∀ k, k ≠ i₀ → ((b.1.2 k).2 : E) = ((a.1.2 k).2 : E)) : b.1.1 ≠ a.1.1 := by
  obtain ⟨⟨x, v⟩, B, hB, hv⟩ := a
  obtain ⟨⟨y, w⟩, C, hC, hw⟩ := b
  intro hxy
  have hxy' : y = x := hxy
  subst hxy'
  let val : TangentBundle I M → E := fun u => u.2
  have hBv : ∀ k, (B k : E) = val (v k) := fun k => (congrArg val (hv k)).symm
  have hCv : ∀ k, (C k : E) = val (w k) := fun k => (congrArg val (hw k)).symm
  have hC' : C = B.unitsSMul (Function.update 1 i₀ (-1)) := by
    refine Basis.eq_of_apply_eq fun k => ?_
    rw [Basis.unitsSMul_apply]
    by_cases hk : k = i₀
    · subst hk
      rw [Function.update_self, Units.smul_def, Units.val_neg, Units.val_one]
      exact ((hCv k).trans (h₀.trans (congrArg Neg.neg (hBv k).symm))).trans
        (neg_one_smul ℝ (B k : E)).symm
    · rw [Function.update_of_ne hk, Pi.one_apply, one_smul]
      exact (hCv k).trans ((hne k hk).trans (hBv k).symm)
  rw [hC', Basis.orientation_neg_single, hB] at hC
  exact Module.Ray.ne_neg_self _ hC.symm

end Manifold.OrientedFrameBundle

end
