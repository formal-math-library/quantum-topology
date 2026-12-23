/-
Naturality of Chebyshev-Frobenius maps under embeddings, and finiteness over their images.
-/
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.ThreadIsotopy
import Canon.Skein.ChebyshevFrobeniusB
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Chebyshev-Frobenius maps commute with embeddings

A Chebyshev-Frobenius map threads the polynomial `T_N` along every framed link, and threading
commutes with the homomorphisms of skein modules induced by smooth injective
orientation-preserving maps.  So the Chebyshev-Frobenius maps of two oriented manifolds commute
with the homomorphisms induced by such a map between them.

For the skein algebras of two oriented surfaces and a map of surfaces which induces a surjection
of skein algebras, this carries finite generation over the image of the Chebyshev-Frobenius
homomorphism from the first surface to the second one: the images of the generators generate.
This is how a statement proved for a surface with an ideal triangulation is carried to a surface
in which it is an open part meeting every framed link up to isotopy, for instance from a
punctured surface to the closed one.

## Main results

* `Skein.IsChebyshevFrobenius.map_comp`: Chebyshev-Frobenius maps commute with the maps induced
  by smooth injective orientation-preserving maps.
* `Subalgebra.finite_of_surjective_of_map_le`: a surjective homomorphism of algebras carries
  finite generation over a subalgebra to finite generation over any subalgebra containing its
  image.
* `Skein.SkeinAlgebra.finite_range_of_surjective_mapAlgHom`: finite generation of the skein
  algebra over the image of the Chebyshev-Frobenius homomorphism passes along a map of surfaces
  which induces a surjection of skein algebras.
-/

open scoped Manifold ContDiff
open Set Function Polynomial

noncomputable section

/-- A surjective homomorphism of algebras `φ : A → B` which maps a subalgebra `Z` of `A` into a
subalgebra `Z'` of `B` carries finite generation: if `A` is a finitely generated module over `Z`,
then `B` is a finitely generated module over `Z'`. -/
theorem Subalgebra.finite_of_surjective_of_map_le {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (hφ : Surjective φ)
    (Z : Subalgebra R A) (Z' : Subalgebra R B) (hZ : ∀ z ∈ Z, φ z ∈ Z') [Module.Finite Z A] :
    Module.Finite Z' B := by
  classical
  obtain ⟨s, hs⟩ := (Module.finite_def (R := Z) (M := A)).1 inferInstance
  refine ⟨⟨s.image φ, ?_⟩⟩
  rw [eq_top_iff]
  rintro b -
  obtain ⟨a, rfl⟩ := hφ b
  have ha : a ∈ Submodule.span Z (s : Set A) := hs ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem x hx =>
    exact Submodule.subset_span (by
      rw [Finset.coe_image]
      exact mem_image_of_mem φ hx)
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h : φ (c • x) = (⟨φ c, hZ c c.2⟩ : Z') • φ x := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
    rw [h]
    exact Submodule.smul_mem _ _ hx

namespace Skein

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

/-- **Chebyshev-Frobenius maps commute with embeddings.**  Let `j : M → M'` be a smooth injective
orientation-preserving map of oriented manifolds, and let `f` and `f'` be Chebyshev-Frobenius
maps of degree `N` of `M` and of `M'`, between the skein modules at the same two parameters.
Then the homomorphisms of skein modules induced by `j` intertwine `f` and `f'`. -/
theorem IsChebyshevFrobenius.map_comp [T2Space M] [T2Space M'] {j : M → M'}
    (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j)
    {f : SkeinModule o R ε →ₗ[R] SkeinModule o R ζ}
    {f' : SkeinModule o' R ε →ₗ[R] SkeinModule o' R ζ}
    (hf : IsChebyshevFrobenius N f) (hf' : IsChebyshevFrobenius N f') :
    (SkeinModule.map o o' R ζ j) ∘ₗ f = f' ∘ₗ (SkeinModule.map o o' R ε j) := by
  refine SkeinModule.hom_ext o R ε fun L => ?_
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set M) = bandSet b := hLb
  have hb' : IsBandFamily I' (fun i p => j (b i p)) := hb.comp_of_preserves hj hinj ho
  have hL' : ((L.map j : FramedLink I' M') : Set M') = bandSet (fun i p => j (b i p)) := by
    rw [FramedLink.coe_map hj hinj ho, hLb', bandSet_comp]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hf n b L hb hLb', thread,
    SkeinModule.map_thread_comp hj hinj ho _ hb, SkeinModule.map_mk hj hinj ho,
    hf' n _ (L.map j) hb' hL', thread]

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'}
  {R : Type*} [CommRing R] {ε ζ : Rˣ} {N : ℕ}

namespace SkeinAlgebra

/-- The Chebyshev-Frobenius homomorphisms of two oriented surfaces commute with the homomorphisms
of skein algebras induced by a smooth injective orientation-preserving map of the surfaces. -/
theorem mapAlgHom_chebyshevFrobenius [T2Space F] [T2Space F'] {g : F → F'} (hg : ContMDiff I I' ∞ g)
    (hinj : Injective g)
    (ho : o.Preserves o' g)
    {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    {Ch' : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) (hCh' : IsChebyshevFrobenius N Ch'.toLinearMap)
    (x : SkeinAlgebra o R ε) :
    mapAlgHom (R := R) (A := ζ) hg hinj ho (Ch x) =
      Ch' (mapAlgHom (R := R) (A := ε) hg hinj ho x) :=
  LinearMap.congr_fun (hCh.map_comp (contMDiff_prodMap_id hg) (hinj.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hg ho) hCh') x

/-- **Finiteness over the image of the Chebyshev-Frobenius homomorphism passes along a
surjection.**  Let `g : F → F'` be a smooth injective orientation-preserving map of oriented
surfaces which induces a surjection of the skein algebras at the parameter `ζ`, and let `Ch` and
`Ch'` be Chebyshev-Frobenius homomorphisms of `F` and of `F'`.  If the skein algebra of `F` is a
finitely generated module over the image of `Ch`, then the skein algebra of `F'` is a finitely
generated module over the image of `Ch'`. -/
theorem finite_range_of_surjective_mapAlgHom [T2Space F] [T2Space F'] {g : F → F'}
    (hg : ContMDiff I I' ∞ g)
    (hinj : Injective g) (ho : o.Preserves o' g)
    (hsurj : Surjective (mapAlgHom (R := R) (A := ζ) hg hinj ho))
    {Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ}
    {Ch' : SkeinAlgebra o' R ε →ₐ[R] SkeinAlgebra o' R ζ}
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) (hCh' : IsChebyshevFrobenius N Ch'.toLinearMap)
    [Module.Finite Ch.range (SkeinAlgebra o R ζ)] :
    Module.Finite Ch'.range (SkeinAlgebra o' R ζ) := by
  refine Subalgebra.finite_of_surjective_of_map_le (mapAlgHom (R := R) (A := ζ) hg hinj ho) hsurj
    Ch.range Ch'.range ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, (mapAlgHom_chebyshevFrobenius hg hinj ho hCh hCh' x).symm⟩

end SkeinAlgebra

end Surface

end Skein
