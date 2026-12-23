/-
The Kauffman bracket skein algebra of a surface of finite type is not the zero ring.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# The skein algebra of a surface of finite type is nontrivial

Let `F` be an oriented surface of type `(g, 0, p)`, charted over any model, `R` a nontrivial
commutative ring and `A` a unit of `R`.  The Kauffman bracket skein algebra of `F` over `R` at
`A` is nontrivial.

The surface is diffeomorphic to one charted over the half-plane (`Skein.exists_halfSpace_model`),
whose skein algebra has a basis indexed by the isotopy classes of multicurves
(`Skein.exists_basis_curveClass_smoothMulticurveClass`).  There is such a class, that of the
empty multicurve, and a vector of a basis over a nontrivial ring is not zero.

## Main results

* `Skein.SkeinAlgebra.nontrivial_of_isOfType`: the statement.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] {g p : ℕ}
  [T2Space F]

/-- **The skein algebra of a surface of finite type is nontrivial.**  Let `F` be an oriented
surface of type `(g, 0, p)`, `R` a nontrivial commutative ring and `A` a unit of `R`.  Then the
Kauffman bracket skein algebra of `F` over `R` at `A` is nontrivial: the classes of the
multicurves, the empty one among them, form a basis. -/
theorem SkeinAlgebra.nontrivial_of_isOfType (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F g 0 p) (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    Nontrivial (SkeinModule (thickenedOrientation o) R A) := by
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  obtain ⟨b, -⟩ := exists_basis_curveClass_smoothMulticurveClass o₀ R A
  have h₀ : Nontrivial (SkeinModule (thickenedOrientation o₀) R A) :=
    ⟨⟨b (Surface.SmoothMulticurveClass.mk ∅ Surface.isSmoothMulticurve_empty), 0, b.ne_zero _⟩⟩
  exact (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).symm.injective.nontrivial

end Skein
