/-
The skein algebras of the sphere, the plane and the open annulus have no zero divisors.
-/
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.Domain.Unit
import Canon.Lemmas.Skein.FillPunctures.Surjective
import Canon.Lemmas.Skein.OrderlyGeneration.Reduction
import Canon.Lemmas.Skein.ThreadedDiagramFiniteType
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# The skein algebras of the sphere with at most two punctures

The Kauffman bracket skein algebras of the plane and of the sphere consist of the multiples of
the unit, so they are the ring of coefficients; the skein algebra of the open annulus is the
algebra of polynomials in the class of its core.  Over a domain none of the three has zero
divisors.  The smooth classification of surfaces carries the statements from the models `ℂ` and
`Circle × ℝ` to every oriented surface of type `(0, 0, 1)`, `(0, 0, 0)` and `(0, 0, 2)`.

## Main results

* `Skein.SkeinAlgebra.bijective_algebraMap_of_isOfType_plane`,
  `Skein.SkeinAlgebra.bijective_algebraMap_of_isOfType_sphere`: the skein algebra is the ring of
  coefficients.
* `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_plane`,
  `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_sphere`,
  `Skein.SkeinAlgebra.noZeroDivisors_of_isOfType_annulus`: no zero divisors over a domain.
-/

open scoped Manifold ContDiff
open TopologicalSpace

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- **The skein algebra of the plane.**  Let `F` be an oriented smooth surface of type
`(0, 0, 1)`, a plane.  Over every commutative ring `R` and at every unit `A` the skein algebra of
`F` is `R`: its elements are the multiples `r • 1` of the unit, each for exactly one `r`. -/
theorem bijective_algebraMap_of_isOfType_plane [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 1) (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Bijective (algebraMap R (SkeinModule (thickenedOrientation o) R A)) := by
  refine ⟨injective_algebraMap_of_isOfType o hF R A, fun x => ?_⟩
  obtain ⟨oℂ, ho⟩ := ComplexPlane.exists_orientation_preserves
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o oℂ hF
    Surface.isOfType_complex
  refine ⟨ComplexPlane.bracketHom A ho (mapAlgEquiv (R := R) (A := A) Φ hΦ x), ?_⟩
  apply (mapAlgEquiv (R := R) (A := A) Φ hΦ).injective
  rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  exact (ComplexPlane.eq_bracketHom_smul_one A ho _).symm

/-- **The skein algebra of the sphere.**  Let `F` be an oriented smooth surface of type
`(0, 0, 0)`, a sphere.  Over every commutative ring `R` and at every unit `A` the skein algebra
of `F` is `R`: its elements are the multiples `r • 1` of the unit, each for exactly one `r`.
Every framed link of the thickened sphere can be moved off the line over one point, and the
sphere without a point is a plane. -/
theorem bijective_algebraMap_of_isOfType_sphere [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 0) (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Bijective (algebraMap R (SkeinModule (thickenedOrientation o) R A)) := by
  classical
  refine ⟨injective_algebraMap_of_isOfType o hF R A, fun x => ?_⟩
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hF
  have := hF₀.t2Space
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have hE₀ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  -- one point is removed
  have := hF₀.infinite
  obtain ⟨x₀⟩ : Nonempty F₀ := inferInstance
  let U : Opens F₀ := ⟨((({x₀} : Finset F₀) : Set F₀))ᶜ,
    (Finset.finite_toSet {x₀}).isClosed.isOpen_compl⟩
  have hU : Surface.IsOfType ↥U 0 0 1 := by
    have h := hF₀.compl_finset_opens {x₀}
    rwa [Finset.card_singleton, zero_add] at h
  obtain ⟨y, hy⟩ := inclOpens_surjective_of_finite_compl hE₀ o₀ R A (U := U) (by simp [U])
    (mapAlgEquiv (R := R) (A := A) Φ hΦ x)
  obtain ⟨r, rfl⟩ := (bijective_algebraMap_of_isOfType_plane (o₀.restrictOpens U) hU R A).2 y
  refine ⟨r, ?_⟩
  apply (mapAlgEquiv (R := R) (A := A) Φ hΦ).injective
  rw [AlgEquiv.commutes, ← hy, AlgHom.commutes]

/-- If the ring of coefficients, a domain, fills an algebra, the algebra has no zero divisors. -/
private theorem noZeroDivisors_of_bijective_algebraMap {R K : Type*} [CommRing R] [IsDomain R]
    [Ring K] [Algebra R K] (h : Function.Bijective (algebraMap R K)) : NoZeroDivisors K :=
  (RingEquiv.ofBijective (algebraMap R K) h).symm.injective.noZeroDivisors _ (map_zero _)
    (map_mul _)

/-- **The skein algebra of the plane has no zero divisors.**  Let `F` be an oriented smooth
surface of type `(0, 0, 1)`.  Over a domain `R` and at every unit `A` of `R` its Kauffman
bracket skein algebra has no zero divisors. -/
theorem noZeroDivisors_of_isOfType_plane [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 1) (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) R A) :=
  noZeroDivisors_of_bijective_algebraMap (bijective_algebraMap_of_isOfType_plane o hF R A)

/-- **The skein algebra of the sphere has no zero divisors.**  Let `F` be an oriented smooth
surface of type `(0, 0, 0)`.  Over a domain `R` and at every unit `A` of `R` its Kauffman
bracket skein algebra has no zero divisors. -/
theorem noZeroDivisors_of_isOfType_sphere [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 0) (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) R A) :=
  noZeroDivisors_of_bijective_algebraMap (bijective_algebraMap_of_isOfType_sphere o hF R A)

/-- **The skein algebra of the open annulus has no zero divisors.**  Let `F` be an oriented
smooth surface of type `(0, 0, 2)`, an open annulus.  Over a domain `R` and at every unit `A` of
`R` its Kauffman bracket skein algebra has no zero divisors: it is the algebra of polynomials in
the class of the core. -/
theorem noZeroDivisors_of_isOfType_annulus [T2Space F] (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 2) (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    NoZeroDivisors (SkeinModule (thickenedOrientation o) R A) := by
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o annulusOrientation hF
    Surface.isOfType_circle_prod_real
  have h : NoZeroDivisors (SkeinModule (thickenedOrientation annulusOrientation) R A) :=
    (AlgEquiv.ofBijective _ (bijective_aeval_annulus_core R A)).symm.injective.noZeroDivisors _
      (map_zero _) (map_mul _)
  exact (mapAlgEquiv (R := R) (A := A) Φ hΦ).injective.noZeroDivisors _ (map_zero _) (map_mul _)

end SkeinAlgebra

end Skein
