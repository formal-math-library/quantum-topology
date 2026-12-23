/-
First lemmas: orientation signs on a frame.
-/
import Canon.Manifold.Orientation

/-!
# Orientation signs on a frame: first lemmas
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
/-- A map that preserves orientation carries every positive frame to a positive frame. -/
theorem PreservesAt.exists_basis {o : Orientation I M} {o' : Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ E')
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b
  let A₀ : E ≃ₗ[ℝ] E' := A
  have key : _root_.Orientation.reindex ℝ E' (finCongr A₀.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ E)) A₀ b₀.orientation) =
        ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)).orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  refine ⟨(b₀.map A₀).reindex (finCongr A₀.finrank_eq), ?_, fun i => ?_⟩
  · refine key.symm.trans ?_
    rw [← hb] at hAo
    exact hAo
  · have h1 : ((b₀.map A₀).reindex (finCongr A₀.finrank_eq)) (Fin.cast h i) = A₀ (b₀ i) := by
      rw [Basis.reindex_apply, Basis.map_apply]
      rfl
    exact ((hA _).symm.trans rfl).trans h1.symm

end General

end Manifold.Orientation
