/-
Crossings of curves that are drawn in a chart of the plane.
-/
import Canon.Trisection.Diagram
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Crossings in the plane

Two curves on an oriented surface that are images of curves of the plane under a map preserving
orientation cross with the sign of the determinant of the two velocities in the plane.

## Main results

* `StatementNotions.PlainTriplet.velocity_eq_mfderiv`: the velocity of the image.
* `StatementNotions.PlainTriplet.isCrossing_of_preservesAt`: the sign of the crossing.
-/

open Module Trisection
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.PlainTriplet

/-- The plane with its basis `1`, `i`. -/
def planeBasis : Basis (Fin (finrank ℝ ℂ)) ℝ ℂ :=
  Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- The orientation of the plane. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) planeBasis.orientation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The velocity of the image of a curve of the plane. -/
theorem velocity_eq_mfderiv {P : ℂ → S} {α : Circle → S} {a : ℝ → ℂ}
    (hα : ∀ θ, α (Circle.exp θ) = P (a θ)) {s : ℝ} {v : ℂ} (ha : HasDerivAt a v s)
    (hP : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P (a s)) :
    velocity α s = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P (a s) v := by
  have h := mfderiv_comp (I := 𝓘(ℝ)) s hP ha.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, ha.hasFDerivAt.fderiv] at h
  rw [velocity, show (fun θ : ℝ => α (Circle.exp θ)) = P ∘ a from funext hα, h]
  exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P (a s)) (one_smul ℝ v)

variable [IsManifold (𝓡 2) ∞ S]

/-- **The sign of a crossing is read off in the plane.** -/
theorem isCrossing_of_preservesAt {o : Manifold.Orientation (𝓡 2) S} {P : ℂ → S}
    {α β : Circle → S} {a b : ℝ → ℂ} (hα : ∀ θ, α (Circle.exp θ) = P (a θ))
    (hβ : ∀ θ, β (Circle.exp θ) = P (b θ)) {s t : ℝ} {v w : ℂ} (ha : HasDerivAt a v s)
    (hb : HasDerivAt b w t) (hst : a s = b t) (hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P (a s))
    (hP : planeOrientation.PreservesAt o P (a s)) {ε : ℤˣ}
    (hε : 0 < ((ε : ℤ) : ℝ) * (v.re * w.im - v.im * w.re)) : IsCrossing o α β s t ε := by
  refine ⟨by rw [hα, hβ, hst], fun e he => ?_⟩
  obtain ⟨A, hA, hor⟩ := hP
  let B : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  let f : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (planeBasis.map B).reindex (finCongr B.finrank_eq)
  have hf : f.orientation = e.orientation := by
    rw [he, hα, Basis.orientation_reindex, Basis.orientation_map]
    exact hor
  have hpos := (Basis.orientation_eq_iff_det_pos e f).1 hf.symm
  have hv : velocity α s = B v := (velocity_eq_mfderiv hα ha hd).trans (hA v).symm
  have hw : velocity β t = B w := by
    rw [velocity_eq_mfderiv hβ hb (hst ▸ hd), ← hst]
    exact (hA w).symm
  have hdet : f.det (fun i => ![velocity α s, velocity β t]
      (finCongr finrank_euclideanSpace_fin i)) = v.re * w.im - v.im * w.re := by
    rw [Basis.det_reindex, Basis.det_map, planeBasis, Basis.det_reindex, hv, hw]
    refine (congrArg Complex.basisOneI.det (a₂ := ![v, w]) (funext fun i => ?_)).trans ?_
    · fin_cases i <;> simp
    · simp [Basis.det_apply, Basis.toMatrix_apply, Matrix.det_fin_two, mul_comm]
  rw [AlternatingMap.eq_smul_basis_det f e.det, AlternatingMap.smul_apply, hdet, smul_eq_mul,
    mul_left_comm]
  exact mul_pos hpos hε

/-- Curves that cross are transverse. -/
theorem linearIndependent_of_isCrossing
    {o : Manifold.Orientation (𝓡 2) S} {α β : Circle → S} {s t : ℝ} {ε : ℤˣ}
    (h : IsCrossing o α β s t ε) : LinearIndependent ℝ ![velocity α s, velocity β t] := by
  let x : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := o.toFun (α (Circle.exp s))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨⟨0, by simp⟩⟩
  have he := h.2 (x.someBasis (Fintype.card_fin _)) (x.someBasis_orientation _)
  have hi := ((Module.Basis.is_basis_iff_det _).2 (right_ne_zero_of_mul he.ne').isUnit).1
  exact (linearIndependent_equiv (finCongr finrank_euclideanSpace_fin)).1 hi

end StatementNotions.PlainTriplet

end
