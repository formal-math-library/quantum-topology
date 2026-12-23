/-
The skein algebra of a surface over any model is a free module.
-/
import Canon.Lemmas.Skein.InteriorModule
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# The skein algebra of a surface is free

Przytycki's basis of multicurves is stated for surfaces over the half-plane.  The skein algebra of
a surface over any model, with boundary or corners, is the one of its interior, which is
diffeomorphic to a surface over the half-plane, so it is free.

## Main results

* `Skein.SkeinAlgebra.free`: the skein algebra of an oriented surface is a free module.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- **The skein algebra of a surface is free.**  Over every commutative ring and at every unit
the skein module of `F × ℝ` is a free module, for an oriented surface `F` over any model. -/
theorem SkeinAlgebra.free {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R]
    (A : Rˣ) : Module.Free R (SkeinAlgebra o R A) := by
  have := boundarylessManifold_interiorSubset (I := I) (S := F)
  obtain ⟨F₀, _, _, _, o₀, Φ, hΦ⟩ :=
    Manifold.exists_overHalfSpace hE (o.restrictOpens (interiorSubset I F))
  have : T2Space F₀ := Φ.toHomeomorph.t2Space
  obtain ⟨b, -⟩ := exists_basis_curveClass_smoothMulticurveClass o₀ R A
  have : Module.Free R (SkeinAlgebra o₀ R A) := Module.Free.of_basis b
  have : Module.Free R (SkeinAlgebra (o.restrictOpens (interiorSubset I F)) R A) :=
    Module.Free.of_equiv (mapAlgEquiv Φ hΦ).toLinearEquiv.symm
  exact Module.Free.of_equiv (LinearEquiv.ofBijective _
    (bijective_mapAlgHom_interiorSubset o R A : _))

end Skein
