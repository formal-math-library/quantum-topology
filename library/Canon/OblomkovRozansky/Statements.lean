import Canon.Braid.ExponentSum
import Canon.Export.FiniteType.StrandInclusion
import Canon.OblomkovRozansky.BraidComplex
import Canon.OblomkovRozansky.ClosureFunctor
import Canon.OblomkovRozansky.CommutingSupport
import Canon.OblomkovRozansky.NormalisedHomology
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# The theorems of Oblomkov and Rozansky on braids and sheaves

The convolution category of factorizations on `𝒳_2` realises the braid group, its closure gives a
complex on the free flag Hilbert scheme for every braid, and the hypercohomology of these complexes
is invariant under conjugation.  The invariance under stabilisation is stated in
`Canon/OblomkovRozansky/Statements/Statements.lean`.

## Main statements

* `OblomkovRozansky.braid_to_sheaf`: the braid group in the convolution category, and its closure.
* `OblomkovRozansky.braidHomology_conj`: invariance under conjugation.
-/

noncomputable section

open CategoryTheory MonoidalCategory MatrixFactorization Braid FurtherTheory

namespace OblomkovRozansky

/-- Convolution makes the homotopy category `MF_n` of factorizations of the potential of `𝒳_2`, with
finite-dimensional representations, a monoidal category.  The crossings `C_i^±` belong to it up to
isomorphism, are inverse to each other and satisfy the relations of the braid group.  So there is a
homomorphism `β ↦ C_β` from the braid group to the monoid of isomorphism classes in `MF_n` that
takes the braid of a word in the `σ_i^±` to the product of the `C_i^±`, and the image `S_β` of `C_β`
under `Ψ`, a complex on the free flag Hilbert scheme, depends up to isomorphism only on the braid
`β`.

Catalogue: qt-thm-w-oblomkovrozansky-braid-to-sheaf-construction-on
First proved or stated (we believe): Oblomkov, Rozansky (2016), Knot Homology and sheaves on the Hilbert scheme of points on the plane.
See more: oblomkov-rozansky-knot-homology-sheaves p.9
Convention: `MF_n` is taken on `𝒳_2`; the reduced category, identified with it by Knörrer periodicity, is not restated; with `split := false` the corrections may mix the two copies of `𝔫`, as on p.39: those of the unit must if n = 3 (proved); `ι` includes `MF_n` in the category of all factorizations, on which convolution and `Ψ`, `OblomkovRozansky.closureFunctor`, are defined; `Skeleton` is the monoid of isomorphism classes. -/
theorem braid_to_sheaf (n : ℕ) (hn : 1 ≤ n) :
    let MF := EquivariantHomotopyCategory (configurationSpace n 2) (potential n) (split := false)
    let ι : MF ⥤ LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) :=
      ObjectProperty.ι _
    ∃ (_ : MonoidalCategory MF) (C : Fin (n - 1) → Bool → MF),
      Nonempty (tensor MF ⋙ ι ≅ ι.prod ι ⋙ convolution n) ∧
      (∀ i s, Nonempty (ι.obj (C i s) ≅ (Quotient.functor _).obj (strandCrossing i s))) ∧
      (∀ i, Nonempty (C i true ⊗ C i false ≅ 𝟙_ MF) ∧ Nonempty (C i false ⊗ C i true ≅ 𝟙_ MF)) ∧
      (∀ i j : Fin (n - 1), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
        Nonempty (C i true ⊗ C j true ≅ C j true ⊗ C i true)) ∧
      (∀ i j : Fin (n - 1), i.val + 1 = j.val →
        Nonempty (C i true ⊗ C j true ⊗ C i true ≅ C j true ⊗ C i true ⊗ C j true)) ∧
      ∃ B : BraidGroup n →* Skeleton MF,
        (∀ w : List (Fin (n - 1) × Bool), B (BraidGroup.mk n (FreeGroup.mk w)) =
          (w.map fun a => toSkeleton (C a.1 a.2)).prod) ∧
        ∃ S : BraidGroup n → DerivedCategory n, ∀ β X, toSkeleton X = B β →
          Nonempty ((closureFunctor n).obj (ι.obj X) ≅ S β) := by
  sorry

/-- The homology of the complex of a braid is supported on the commuting locus, and conjugate braids
have the same homology `ℍ^k` for `0 ≤ k ≤ n`, with all the gradings, and the same writhe, hence
also the same normalised spaces `𝓗^k`.

Catalogue: qt-thm-w-conjugation-invariance-of-oblomkovrozansky-link
Convention: an isomorphism of graded spaces is given weight by weight, for each parity; a degree `a` of `Hypercohomology` is the weight `λ^(-a)`; the shift `q^j` raises weights by `j` (p.6).
First proved or stated (we believe): Oblomkov, Rozansky (2016), Knot Homology and sheaves on the Hilbert scheme of points on the plane. -/
theorem braidHomology_conj (n : ℕ) (β γ : BraidGroup n) :
    (FurtherTheory.braidSheafComplex β).IsSupportedOnCommutingLocus ∧
    (∀ k ≤ n, ∀ (i : ℤ × ℤ) (ε : ZMod 2),
      Nonempty (FurtherTheory.unshiftedHypercohomology β k ε i ≃ₗ[ℂ]
        FurtherTheory.unshiftedHypercohomology (γ * β * γ⁻¹) k ε i)) ∧
    BraidGroup.exponentSum n (γ * β * γ⁻¹) = BraidGroup.exponentSum n β ∧
    ∀ (k q t : ℤ) (ε : ZMod 2),
      Nonempty (FurtherTheory.normalisedBraidHomology β k q t ε ≃ₗ[ℂ]
        FurtherTheory.normalisedBraidHomology (γ * β * γ⁻¹) k q t ε) := by
  sorry

end OblomkovRozansky
