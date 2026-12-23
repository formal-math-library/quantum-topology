/-
One positive frame is enough.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Manifold.Orientation.Euclidean

/-!
# One positive frame is enough

* `Manifold.Orientation.preservesAt_of_basis`: the criterion.
-/

open scoped Manifold ContDiff
open Module Metric

noncomputable section

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A map preserves orientation where it carries one positive frame to a positive frame. -/
theorem preservesAt_of_basis {o : Orientation I M} {o' : Orientation J N} {f : M → N} {x : M}
    (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x)
    (c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x))) (hc : c.orientation = o'.toFun (f x))
    (hbc : ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i)) : o.PreservesAt o' f x := by
  let A : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x) := b.equiv c (finCongr h)
  have hA : ∀ v, A v = mfderiv I J f x v := by
    refine fun v => LinearMap.congr_fun (b.ext fun i => ?_ :
      (A : TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) = (mfderiv I J f x).toLinearMap) v
    simpa [A] using (hbc i).symm
  refine ⟨A, hA, ?_⟩
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let c₀ : Basis (Fin (finrank ℝ E')) ℝ E' := c
  let A₀ : E ≃ₗ[ℝ] E' := A
  have hc₀ : (b₀.map A₀).reindex (finCongr A₀.finrank_eq) = c₀ :=
    Basis.eq_of_apply_eq fun i => by
      rw [Basis.reindex_apply, Basis.map_apply]
      exact ((hA _).trans (hbc _)).trans (congrArg c₀ (Fin.ext rfl))
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) = c₀.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex, hc₀]
  rw [← hb, ← hc]
  exact key

end General

end Manifold.Orientation
