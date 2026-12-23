/-
Uniqueness of Chebyshev-Frobenius maps, and their transport along diffeomorphisms of surfaces.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.OrderlyGeneration.ChebyshevNatural

/-!
# Uniqueness of Chebyshev-Frobenius maps

A Chebyshev-Frobenius map of degree `N` is prescribed on the class of every framed link, and
these classes span the skein module.  So there is at most one such map between two skein modules
of an oriented manifold, and every statement about one Chebyshev-Frobenius homomorphism of a
surface holds for all of them.

For an orientation-preserving diffeomorphism `Φ` of oriented surfaces the induced isomorphisms of
skein algebras at the two parameters intertwine the Chebyshev-Frobenius homomorphisms of the two
surfaces.  Hence the image of one is carried onto the image of the other, one is injective
exactly when the other is, and the centre of the skein algebra is carried onto the centre.  These
are the forms in which a statement about the centre is moved along a diffeomorphism, such as a
product of Dehn twists, or from a model surface to any surface diffeomorphic to it.

On a surface without boundary, when `ξ ^ 4` is a primitive `N`-th root of unity and
`ξ ^ (2 N) = 1`, the image of every Chebyshev-Frobenius homomorphism of degree `N` into the skein
algebra at `ξ` is central.

## Main results

* `Skein.IsChebyshevFrobenius.eq`: two Chebyshev-Frobenius maps of the same degree are equal.
* `Skein.SkeinAlgebra.algHom_eq_of_isChebyshevFrobenius`: the same for homomorphisms of skein
  algebras.
* `Skein.SkeinAlgebra.mapAlgEquiv_chebyshevFrobenius`: the isomorphisms induced by a
  diffeomorphism intertwine the Chebyshev-Frobenius homomorphisms.
* `Skein.SkeinAlgebra.mapAlgEquiv_mem_range_chebyshevFrobenius_iff`,
  `Skein.SkeinAlgebra.injective_chebyshevFrobenius_iff_of_diffeomorph`,
  `Skein.SkeinAlgebra.mapAlgEquiv_mem_center_iff`: images, injectivity and the centre along a
  diffeomorphism.
* `Skein.KCF.mem_center_of_isChebyshevFrobenius`: the image of every Chebyshev-Frobenius
  homomorphism is central when `ξ ^ (2 N) = 1`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

/-- **Uniqueness of the Chebyshev-Frobenius map.**  Two Chebyshev-Frobenius maps of the same
degree between the same two skein modules of an oriented manifold are equal: both are prescribed
on the classes of framed links, which span the skein module. -/
theorem IsChebyshevFrobenius.eq {f g : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    (hf : IsChebyshevFrobenius N f) (hg : IsChebyshevFrobenius N g) : f = g := by
  refine SkeinModule.hom_ext o R ε fun L => ?_
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  rw [hf n b L hb hL, hg n b L hb hL]

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  [T2Space F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

namespace SkeinAlgebra

/-- Two homomorphisms of skein algebras of an oriented surface that are Chebyshev-Frobenius maps
of the same degree are equal. -/
theorem algHom_eq_of_isChebyshevFrobenius {Ch Ch' : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (hCh' : IsChebyshevFrobenius N Ch'.toLinearMap) : Ch = Ch' :=
  AlgHom.toLinearMap_injective (hCh.eq hCh')

/-- **Chebyshev-Frobenius homomorphisms commute with diffeomorphisms.**  Let `Φ` be an
orientation-preserving diffeomorphism of oriented surfaces and `Ch`, `Ch'` Chebyshev-Frobenius
homomorphisms of degree `N` of the two surfaces, between the skein algebras at the same two
parameters.  Then the isomorphisms of skein algebras induced by `Φ` at the two parameters
intertwine `Ch` and `Ch'`. -/
theorem mapAlgEquiv_chebyshevFrobenius (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ)
    {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    {Ch' : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) (hCh' : IsChebyshevFrobenius N Ch'.toLinearMap)
    (x : SkeinAlgebra o R ε) :
    mapAlgEquiv (R := R) (A := ζ) Φ ho (Ch x) = Ch' (mapAlgEquiv (R := R) (A := ε) Φ ho x) :=
  mapAlgHom_chebyshevFrobenius Φ.contMDiff Φ.injective ho hCh hCh' x

/-- Along an orientation-preserving diffeomorphism `Φ` of oriented surfaces, an element of the
skein algebra of the first surface lies in the image of its Chebyshev-Frobenius homomorphism
exactly when the induced isomorphism sends it into the image of the Chebyshev-Frobenius
homomorphism of the second surface. -/
theorem mapAlgEquiv_mem_range_chebyshevFrobenius_iff (Φ : F ≃ₘ^∞⟮I, I'⟯ F')
    (ho : o.Preserves o' Φ) {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    {Ch' : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) (hCh' : IsChebyshevFrobenius N Ch'.toLinearMap)
    (z : SkeinAlgebra o R ζ) :
    mapAlgEquiv (R := R) (A := ζ) Φ ho z ∈ Ch'.range ↔ z ∈ Ch.range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(mapAlgEquiv (R := R) (A := ε) Φ ho).symm y, ?_⟩
    apply (mapAlgEquiv (R := R) (A := ζ) Φ ho).injective
    rw [← hy]
    change mapAlgEquiv (R := R) (A := ζ) Φ ho (Ch ((mapAlgEquiv (R := R) (A := ε) Φ ho).symm y)) =
      Ch' y
    rw [mapAlgEquiv_chebyshevFrobenius Φ ho hCh hCh', AlgEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    exact ⟨mapAlgEquiv (R := R) (A := ε) Φ ho y,
      (mapAlgEquiv_chebyshevFrobenius Φ ho hCh hCh' y).symm⟩

/-- The Chebyshev-Frobenius homomorphisms of two oriented surfaces joined by an
orientation-preserving diffeomorphism are injective together. -/
theorem injective_chebyshevFrobenius_iff_of_diffeomorph (Φ : F ≃ₘ^∞⟮I, I'⟯ F')
    (ho : o.Preserves o' Φ) {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    {Ch' : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (hCh' : IsChebyshevFrobenius N Ch'.toLinearMap) :
    Injective Ch' ↔ Injective Ch := by
  have h : ∀ x, mapAlgEquiv (R := R) (A := ζ) Φ ho (Ch x) =
      Ch' (mapAlgEquiv (R := R) (A := ε) Φ ho x) :=
    mapAlgEquiv_chebyshevFrobenius Φ ho hCh hCh'
  constructor
  · intro hinj x y hxy
    apply (mapAlgEquiv (R := R) (A := ε) Φ ho).injective
    apply hinj
    rw [← h, ← h, hxy]
  · intro hinj x y hxy
    apply (mapAlgEquiv (R := R) (A := ε) Φ ho).symm.injective
    apply hinj
    apply (mapAlgEquiv (R := R) (A := ζ) Φ ho).injective
    rw [h, h, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hxy]

/-- The isomorphism of skein algebras induced by an orientation-preserving diffeomorphism of
oriented surfaces carries the centre onto the centre. -/
theorem mapAlgEquiv_mem_center_iff (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ)
    (A : Rˣ) (z : SkeinAlgebra o R A) :
    mapAlgEquiv (R := R) (A := A) Φ ho z ∈ Subalgebra.center R (SkeinAlgebra o' R A) ↔
      z ∈ Subalgebra.center R (SkeinAlgebra o R A) := by
  rw [Subalgebra.mem_center_iff, Subalgebra.mem_center_iff]
  constructor
  · intro h b
    apply (mapAlgEquiv (R := R) (A := A) Φ ho).injective
    rw [map_mul, map_mul]
    exact h _
  · intro h b
    obtain ⟨a, rfl⟩ := (mapAlgEquiv (R := R) (A := A) Φ ho).surjective b
    rw [← map_mul, ← map_mul, h a]

end SkeinAlgebra

end Surface

namespace KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Every Chebyshev-Frobenius homomorphism is central.**  On a surface without boundary, when
`ξ ^ 4` is a primitive `N`-th root of unity and `ξ ^ (2 N) = 1`, every homomorphism of algebras
from the skein algebra at `ξ ^ N²` to the skein algebra at `ξ` that is a Chebyshev-Frobenius map
of degree `N` has its image in the centre: it is the one whose image is known to be central. -/
theorem mem_center_of_isChebyshevFrobenius [BoundarylessManifold I S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) (ξ : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) (h2N : (ξ : ℂ) ^ (2 * N) = 1)
    {Ch : SkeinModule (thickenedOrientation o) ℂ (ξ ^ N ^ 2) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ ξ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (x : SkeinModule (thickenedOrientation o) ℂ (ξ ^ N ^ 2)) :
    Ch x ∈ Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ξ) := by
  obtain ⟨Ch₀, hCh₀, hc⟩ := exists_algHom_isChebyshevFrobenius_center hE o ξ hN hξ h2N
  rw [SkeinAlgebra.algHom_eq_of_isChebyshevFrobenius hCh hCh₀]
  exact hc x

end KCF

end Skein
