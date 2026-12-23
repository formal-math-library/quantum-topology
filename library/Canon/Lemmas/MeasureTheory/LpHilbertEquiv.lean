/-
Closed subspaces of the space `L²` of functions with values in a finite-dimensional real normed
space are Hilbert spaces up to an equivalent norm.
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `L²` of a finite-dimensional space is a Hilbert space up to an equivalent norm

For a real normed space `W` the norm of `Lp W 2 μ` is the `L²` norm of the norm of `W`, which
is a Hilbert norm only when the norm of `W` comes from an inner product.  When `W` is
finite-dimensional all its norms are equivalent, and so `Lp W 2 μ` is linearly homeomorphic to
the Hilbert space of square integrable functions with values in a Euclidean space.

## Main results

* `ContinuousLinearEquiv.compLpL`: composition with a continuous linear equivalence `W ≃L[ℝ] W'`
  is a continuous linear equivalence `Lp W p μ ≃L[ℝ] Lp W' p μ`.
* `MeasureTheory.Lp.exists_hilbert_continuousLinearEquiv_of_isClosed`: a closed linear subspace
  of `Lp W 2 μ`, `W` finite-dimensional, is linearly homeomorphic to a real Hilbert space.
-/

open MeasureTheory Module

noncomputable section

universe u

variable {α : Type u} [MeasurableSpace α] (μ : Measure α)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- Composition with a continuous linear equivalence `L : W ≃L[ℝ] W'`, as a continuous linear
equivalence between the spaces `L^p` of functions with values in `W` and in `W'`. -/
def ContinuousLinearEquiv.compLpL (p : ENNReal) [Fact (1 ≤ p)] (L : W ≃L[ℝ] W') :
    Lp W p μ ≃L[ℝ] Lp W' p μ :=
  ContinuousLinearEquiv.equivOfInverse ((L : W →L[ℝ] W').compLpL p μ)
    ((L.symm : W' →L[ℝ] W).compLpL p μ)
    (fun f => by
      refine Lp.ext ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) (L.symm : W' →L[ℝ] W)
        ((L : W →L[ℝ] W').compLpL p μ f),
        ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) (L : W →L[ℝ] W') f] with x h1 h2
      rw [h1, h2]
      simp)
    (fun f => by
      refine Lp.ext ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) (L : W →L[ℝ] W')
        ((L.symm : W' →L[ℝ] W).compLpL p μ f),
        ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) (L.symm : W' →L[ℝ] W) f] with x h1 h2
      rw [h1, h2]
      simp)

/-- The image of an `Lp` function `f` under the map of `Lp` spaces induced by a continuous linear
equivalence `L` is almost everywhere equal to `a ↦ L (f a)`. -/
theorem ContinuousLinearEquiv.coeFn_compLpL (p : ENNReal) [Fact (1 ≤ p)] (L : W ≃L[ℝ] W')
    (f : Lp W p μ) : L.compLpL μ p f =ᵐ[μ] fun a => L (f a) :=
  ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) (L : W →L[ℝ] W') f

namespace MeasureTheory.Lp

/-- A closed linear subspace of the space `L²` of functions with values in a finite-dimensional
real normed space is a real Hilbert space up to an equivalent norm: it is linearly homeomorphic
to a complete real inner product space, a closed subspace of the space `L²` of functions with
values in a Euclidean space. -/
theorem exists_hilbert_continuousLinearEquiv_of_isClosed [FiniteDimensional ℝ W]
    (S : Submodule ℝ (Lp W 2 μ)) (hS : IsClosed (S : Set (Lp W 2 μ))) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
      Nonempty (S ≃L[ℝ] H) := by
  let e : Lp W 2 μ ≃L[ℝ] Lp (EuclideanSpace ℝ (Fin (finrank ℝ W))) 2 μ :=
    (toEuclidean (E := W)).compLpL μ 2
  let S' : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin (finrank ℝ W))) 2 μ) :=
    S.map (e : Lp W 2 μ →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin (finrank ℝ W))) 2 μ)
  have hS' : IsClosed (S' : Set (Lp (EuclideanSpace ℝ (Fin (finrank ℝ W))) 2 μ)) := by
    have h : (S' : Set (Lp (EuclideanSpace ℝ (Fin (finrank ℝ W))) 2 μ)) = e '' (S : Set _) := rfl
    rw [h]
    exact e.toHomeomorph.isClosedMap _ hS
  have : CompleteSpace S' := hS'.completeSpace_coe
  exact ⟨S', inferInstance, inferInstance, inferInstance, ⟨e.submoduleMap S⟩⟩

end MeasureTheory.Lp
