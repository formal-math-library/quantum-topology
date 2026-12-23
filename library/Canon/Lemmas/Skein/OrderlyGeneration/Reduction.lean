/-
Finite generation of a skein algebra over the image of the Chebyshev-Frobenius homomorphism:
reduction to punctured surfaces of negative Euler characteristic.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.FillPunctures.Surjective
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Lemmas.Skein.OrderlyGeneration.ChebyshevNatural
import Canon.Lemmas.Surface.ComplFinset

/-!
# Finiteness over the Chebyshev-Frobenius image: removing points

Let `A ^ 4` be a primitive `N`-th root of unity.  The skein algebra at `A` of an oriented surface
of finite type is a finitely generated module over the image of the Chebyshev-Frobenius
homomorphism, the homomorphism from the skein algebra at `A ^ N²` which threads `T_N` along every
framed link.  This file reduces that statement, for every oriented surface of type `(g, 0, p)`
charted over any model, to the same statement for the surfaces of type `(g, 0, n)` with `0 < n`
and `2 < 2 g + n` charted over the half-plane on a type of the lowest universe: the punctured
surfaces of negative Euler characteristic, which have ideal triangulations.

Three points are removed from the surface: what is left has type `(g, 0, p + 3)`, so the
statement for punctured surfaces applies to it whatever `g` and `p` are, also for the sphere, the
plane, the annulus and the torus.  The Chebyshev-Frobenius homomorphisms of the surface and of
its open part commute with the homomorphism induced by the inclusion
(`Skein.SkeinAlgebra.mapAlgHom_chebyshevFrobenius`), which is onto
(`Skein.SkeinAlgebra.inclOpens_surjective_of_finite_compl`), and finiteness over the image passes
along it (`Skein.SkeinAlgebra.finite_range_of_surjective_mapAlgHom`).

## Main results

* `Skein.KCF.finite_range_chebyshevFrobenius_of_forall_punctured`: the reduction.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {g p : ℕ}

/-- **Reduction of finiteness over the Chebyshev-Frobenius image to punctured surfaces.**  Let
`A ^ 4` be a primitive `N`-th root of unity.  Suppose that for every oriented surface of type
`(g, 0, n)` with `0 < n` and `2 < 2 g + n`, charted over the half-plane on a type of the lowest
universe, the skein algebra at `A` is a finitely generated module over the image of every
Chebyshev-Frobenius homomorphism of degree `N`.  Then for every oriented surface `S` of type
`(g, 0, p)`, charted over any model, the skein algebra at `A` is a finitely generated module over
the image of every Chebyshev-Frobenius homomorphism of degree `N`. -/
theorem finite_range_chebyshevFrobenius_of_forall_punctured [T2Space S] (A : ℂˣ) {N : ℕ}
    (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N)
    (hpunct : ∀ (F₁ : Type) [TopologicalSpace F₁] [T2Space F₁] [SecondCountableTopology F₁]
      [ConnectedSpace F₁] [LocallyCompactSpace F₁] [ChartedSpace (EuclideanHalfSpace 2) F₁]
      [IsManifold (𝓡∂ 2) ∞ F₁] [BoundarylessManifold (𝓡∂ 2) F₁]
      (o₁ : Manifold.Orientation (𝓡∂ 2) F₁) (n : ℕ), Surface.IsOfType F₁ g 0 n → 0 < n →
      2 < 2 * g + n →
      ∀ Ch₁ : SkeinAlgebra o₁ ℂ (A ^ N ^ 2) →ₐ[ℂ] SkeinAlgebra o₁ ℂ A,
        IsChebyshevFrobenius N Ch₁.toLinearMap → Module.Finite Ch₁.range (SkeinAlgebra o₁ ℂ A))
    (o : Manifold.Orientation I S) (hS : Surface.IsOfType S g 0 p)
    (Ch : SkeinAlgebra o ℂ (A ^ N ^ 2) →ₐ[ℂ] SkeinAlgebra o ℂ A)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Module.Finite Ch.range (SkeinAlgebra o ℂ A) := by
  -- the surface over the half-plane on a type of the lowest universe
  obtain ⟨F₀, _, _, _, o₀, Φ, hF₀, hΦ⟩ := exists_halfSpace_model o hS
  have := hF₀.t2Space
  have := hF₀.secondCountableTopology
  have := hF₀.connectedSpace
  have := hF₀.boundarylessManifold (𝓡∂ 2)
  have : LocallyCompactSpace F₀ := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have hE₀ : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨Ch₀, hCh₀⟩ := exists_algHom_isChebyshevFrobenius hE₀ o₀ A hN hξ
  -- three points are removed
  have := hF₀.infinite
  obtain ⟨V, hV⟩ := Infinite.exists_subset_card_eq F₀ 3
  let U : Opens F₀ := ⟨(V : Set F₀)ᶜ, V.finite_toSet.isClosed.isOpen_compl⟩
  have hU : Surface.IsOfType ↥U g 0 (p + 3) := hV ▸ hF₀.compl_finset_opens V
  have := hU.connectedSpace
  have := hU.boundarylessManifold (𝓡∂ 2)
  have : LocallyCompactSpace ↥U := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨ChU, hChU⟩ := exists_algHom_isChebyshevFrobenius hE₀ (o₀.restrictOpens U) A hN hξ
  have hfinU : Module.Finite ChU.range (SkeinAlgebra (o₀.restrictOpens U) ℂ A) :=
    hpunct ↥U (o₀.restrictOpens U) (p + 3) hU (by omega) (by omega) ChU hChU
  -- from the open part to the surface
  have hfin₀ : Module.Finite Ch₀.range (SkeinAlgebra o₀ ℂ A) :=
    SkeinAlgebra.finite_range_of_surjective_mapAlgHom contMDiff_subtype_val Subtype.val_injective
      (o₀.restrictOpens_preserves U)
      (SkeinAlgebra.inclOpens_surjective_of_finite_compl hE₀ o₀ ℂ A
        (by simp [U])) hChU hCh₀
  -- back to the given surface
  exact SkeinAlgebra.finite_range_of_surjective_mapAlgHom Φ.symm.contMDiff Φ.symm.injective
    hΦ.diffeomorph_symm (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := A) Φ.symm
      hΦ.diffeomorph_symm).surjective hCh₀ hCh

end Skein.KCF
