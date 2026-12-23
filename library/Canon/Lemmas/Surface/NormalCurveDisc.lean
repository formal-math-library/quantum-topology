/-
Curve systems of a surface: discs, and free homotopy without null-homotopic curves.
-/
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.Surface.CurveSystemDisc
import Canon.Lemmas.Surface.NormalCurveCores

/-!
# Curve systems and free homotopy

By the multicurve basis of the skein algebra at `A = -1` over the integers two curve systems
without null-homotopic curves which are freely homotopic curve by curve sweep out isotopic
multicurves.

## Main results

* `Surface.IsCurveSystem.smoothIsotopic_of_forall_not_loopHomotopic`: two curve systems which are
  freely homotopic curve by curve, the curves of the first not null-homotopic, sweep out smoothly
  isotopic smooth multicurves.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- Two curve systems with the same number of curves which are freely homotopic curve by curve,
no curve of the first being freely homotopic to a constant curve: both sweep out smooth
multicurves, and the two multicurves are smoothly isotopic.  The classes of the two unions in
the skein algebra at `A = -1` over the integers agree, and the classes of the smooth multicurves
are a basis there. -/
theorem IsCurveSystem.smoothIsotopic_of_forall_not_loopHomotopic
    (o : Manifold.Orientation (𝓡∂ 2) S) {n : ℕ} {γ γ' : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (hγ' : IsCurveSystem γ') (hnull : ∀ i x, ¬ LoopHomotopic (γ i) fun _ => x)
    (hH : ∀ i, LoopHomotopic (γ i) (γ' i)) :
    IsSmoothMulticurve (⋃ i, range (γ' i)) ∧
      SmoothIsotopic (⋃ i, range (γ i)) (⋃ i, range (γ' i)) := by
  have hC : IsSmoothMulticurve (⋃ i, range (γ i)) :=
    hγ.isSmoothMulticurve_of_forall_not_loopHomotopic hnull
  have hC' : IsSmoothMulticurve (⋃ i, range (γ' i)) :=
    hγ'.isSmoothMulticurve_of_forall_not_loopHomotopic fun i x hx =>
      hnull i x ((hH i).trans hx)
  refine ⟨hC', ?_⟩
  obtain ⟨b, hb⟩ := Skein.exists_basis_curveClass_smoothMulticurveClass o ℤ (-1)
  have hbb : b (SmoothMulticurveClass.mk _ hC) = b (SmoothMulticurveClass.mk _ hC') := by
    rw [hb _ _ ⟨hC, rfl⟩, hb _ _ ⟨hC', rfl⟩]
    exact hγ.curveClass_eq_of_loopHomotopic o ℤ hγ' hH
  exact (SmoothMulticurveClass.mk_eq_mk_iff hC hC').1 (b.injective hbb)

end Surface
