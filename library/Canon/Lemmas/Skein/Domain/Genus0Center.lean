/-
Homomorphisms between the skein algebras of the sphere, and the centre.
-/
import Canon.Lemmas.Skein.Domain.Genus0

/-!
# Homomorphisms between the skein algebras of the sphere

The Kauffman bracket skein algebra of the sphere at every parameter is the ring of coefficients.
So a homomorphism of algebras from the skein algebra of the sphere at one parameter to the skein
algebra at another is bijective, the skein algebra is commutative, and the image of the
homomorphism is the centre.  This is the case of genus zero of the statement that the
Chebyshev-Frobenius homomorphism of a closed surface is injective with image the centre.

## Main results

* `Skein.SkeinAlgebra.bijective_algHom_of_isOfType_sphere`: a homomorphism of algebras between
  the skein algebras of the sphere at two parameters is bijective.
* `Skein.SkeinAlgebra.injective_and_range_eq_center_of_isOfType_sphere`: it is injective and its
  image is the centre.
-/

open scoped Manifold ContDiff

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **Homomorphisms between the skein algebras of the sphere.**  Let `F` be an oriented smooth
surface of type `(0, 0, 0)`, a sphere.  Every homomorphism of algebras from the skein algebra of
`F` at a unit `ε` to its skein algebra at a unit `ζ` is bijective: both algebras are the ring of
coefficients. -/
theorem bijective_algHom_of_isOfType_sphere (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 0) {R : Type*} [CommRing R] {ε ζ : Rˣ}
    (Ch : SkeinModule (thickenedOrientation o) R ε →ₐ[R]
      SkeinModule (thickenedOrientation o) R ζ) : Function.Bijective Ch := by
  have hε := bijective_algebraMap_of_isOfType_sphere o hF R ε
  have hζ := bijective_algebraMap_of_isOfType_sphere o hF R ζ
  constructor
  · intro x y hxy
    obtain ⟨r, rfl⟩ := hε.2 x
    obtain ⟨s, rfl⟩ := hε.2 y
    rw [AlgHom.commutes, AlgHom.commutes] at hxy
    rw [hζ.1 hxy]
  · intro y
    obtain ⟨r, rfl⟩ := hζ.2 y
    exact ⟨algebraMap R _ r, AlgHom.commutes Ch r⟩

/-- **The centre of the skein algebra of the sphere.**  Let `F` be an oriented smooth surface of
type `(0, 0, 0)`, a sphere.  Every homomorphism of algebras from the skein algebra of `F` at a
unit `ε` to its skein algebra at a unit `ζ`, in particular a Chebyshev-Frobenius homomorphism, is
injective, and its image is the centre of the skein algebra at `ζ`, which is the whole
algebra. -/
theorem injective_and_range_eq_center_of_isOfType_sphere (o : Manifold.Orientation I F)
    (hF : Surface.IsOfType F 0 0 0) {R : Type*} [CommRing R] {ε ζ : Rˣ}
    (Ch : SkeinModule (thickenedOrientation o) R ε →ₐ[R]
      SkeinModule (thickenedOrientation o) R ζ) :
    Function.Injective Ch ∧
      Ch.range = Subalgebra.center R (SkeinModule (thickenedOrientation o) R ζ) := by
  have hCh := bijective_algHom_of_isOfType_sphere o hF Ch
  have hζ := bijective_algebraMap_of_isOfType_sphere o hF R ζ
  refine ⟨hCh.1, ?_⟩
  rw [(AlgHom.range_eq_top Ch).2 hCh.2, eq_comm, eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := hζ.2 y
  exact Subalgebra.algebraMap_mem _ r

end SkeinAlgebra

end Skein
