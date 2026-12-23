import Canon.FurtherTheorems.RelativeProduct
import Canon.ModularExtension.MinimalClasses
import Canon.ModularExtension.MinimalModular
import Canon.ModularExtension.RelativeProduct
import Canon.Published3.ModularExtension.GluingAlgebra
import Canon.StandardForms.GaloisSignature
import Canon.StandardForms.SixteenFold
import Canon.TensorCat.Condensable
import Canon.TensorCat.Deligne
import Canon.TensorCat.DrinfeldCenter.Embedding
import Canon.TensorCat.Functor
import Canon.TensorCat.GlobalDim
import Canon.TensorCat.ProdBraided
import Canon.TensorCat.SlightlyDegenerate
import Canon.TensorCat.Subcategory
import Canon.TensorCat.SVec
import Canon.TensorCat.Witt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Minimal non-degenerate extensions of slightly degenerate categories: statements

Every slightly degenerate braided fusion category over `ℂ` has a minimal non-degenerate
extension; those of `sVec` form, under the relative product, a cyclic group of order sixteen;
and those of a slightly degenerate category form a torsor for this group.  No unitary or
spherical structure is assumed.
-/

universe v u w

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherTheorems Published3
  StandardForms.GaloisSignature StandardForms.SixteenFold

/-- **Existence of minimal non-degenerate extensions** (Johnson-Freyd–Reutter, main theorem).
Let `C` be a slightly degenerate braided fusion category over `ℂ`.  There are a braided fusion
category `M` over `ℂ` with trivial Müger centre and a fully faithful braided tensor functor
`ι : C ⥤ M` that is a minimal non-degenerate extension: the image of `C` is a fusion
subcategory of `M`, its centralizer in `M` is the image of the Müger centre of `C`, which is
braided equivalent to super vector spaces, and `dim M = 2 · dim C`, the global dimensions
being computed with any choice of duals.

Catalogue: qt-thm-w-existence-of-minimal-non-degenerate-extensions-o

First proved or stated (we believe): Johnson-Freyd, Reutter (2021), Minimal nondegenerate extensions.
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.2 -/
theorem exists_minimal_nondegenerate_extension_of_isSlightlyDegenerate {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [IsFusion ℂ C] (hC : IsSlightlyDegenerate ℂ C) :
    ∃ (M : Type u) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : RightRigidCategory M)
      (_ : IsFusion ℂ M) (ι : C ⥤ M) (_ : ι.Braided),
      HasTrivialMugerCenter M ∧ IsTensorFunctor ℂ ι ∧ ι.Full ∧
        IsMinimalExtension ι ∧ IsFusionSubcategory ℂ ι.essImage ∧
        centralizer ι.essImage = (mugerCenter C).map ι ∧
        IsBraidedEquivalent ℂ (centralizer ι.essImage).FullSubcategory (SuperVec ℂ).1 ∧
        globalDim ℂ M = 2 * globalDim ℂ C := sorry

/-- **The minimal non-degenerate extensions of `sVec` form the cyclic group of order sixteen**
(Lan–Kong–Wen, Theorems 4.25 and 4.26, in the case without unitarity).  For a linear braided
full embedding of `sVec` in a braided fusion category `M` with trivial Müger centre, being a
minimal non-degenerate extension is the same as the image being its own centralizer and the
same as `dim M = 4`.  For two extensions `(M, ι)` and `(N, κ)` the object
`𝟙 ⊕ T (ι f, κ f)` of a Deligne product carries exactly one structure of connected étale
algebra up to isomorphism of algebras; relative products over `sVec`, the local modules over
it, exist, and every one is again a minimal non-degenerate extension of `sVec`.

The set of equivalence classes has sixteen elements.  They are the eight classes of the Ising
categories `I_ζ`, one for each `ζ` with `ζ⁸ = -1`, and the eight classes of the pointed
categories `C(G_κ, q_κ)`, one for each `κ` with `κ⁸ = 1`, with the fermion of `sVec` at the
element `u` of `G_κ`.  Extensions of different classes are not equivalent as braided fusion
categories either, not even Witt equivalent.  The unitary modular extensions of `sVec` have the
same classes: each class contains one, and two of them are equivalent by a unitary equivalence
as soon as they are equivalent.

The relative product is a well-defined operation on the set of classes, which makes it an
abelian group with unit the class of the Drinfeld centre of `sVec` with its canonical
embedding, isomorphic to `ℤ/16ℤ`.

Catalogue: qt-thm-w-the-minimal-non-degenerate-extensions-of-svec-fo

First proved or stated (we believe): Kitaev (2006), Anyons in an exactly solved model and beyond [list of sixteen]; Davydov, Müger, Nikshych, Ostrik (2013), The Witt group of non-degenerate braided fusion categories [cyclic Witt subgroup of order 16]; Lan, Kong, Wen (2016), Modular extensions of unitary braided fusion categories and 2+1D topological/SPT orders with symmetries [group structure on extensions].
See more: lan-kong-wen-modular-extensions p.22 -/
theorem minimalMext_sVec_addCyclic_sixteen :
    (∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M] (ι : SVec.1 ⥤ M) [ι.Braided],
      HasTrivialMugerCenter M → ι.Additive → ι.Linear ℂ → ι.Full → ι.Faithful →
        (IsMinimalExtension ι ↔ centralizer ι.essImage = ι.essImage) ∧
        (IsMinimalExtension ι ↔ globalDim ℂ M = 4)) ∧
    (∀ (E₁ E₂ : MinimalExtension SVec.1) (P : Type 1) [Category.{0} P] [Preadditive P]
        [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P] [MonoidalPreadditive P]
        [MonoidalLinear ℂ P] (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal],
      IsDeligneProduct ℂ T → IsProdBraided T →
      ∀ b : BinaryBicone (𝟙_ P) (T.obj (E₁.ι.obj SVec.fermion, E₂.ι.obj SVec.fermion)),
        b.IsBilimit →
          (∃ _ : MonObj b.pt, IsCondensable ℂ b.pt) ∧
          ∀ m₁ m₂ : MonObj b.pt,
            (letI := m₁; IsCondensable ℂ b.pt) → (letI := m₂; IsCondensable ℂ b.pt) →
              Nonempty ((letI := m₁; Mon.mk b.pt) ≅ (letI := m₂; Mon.mk b.pt))) ∧
    (∀ E₁ E₂ : MinimalExtension SVec.1, ∃ E₃ : MinimalExtension SVec.1,
      IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι) ∧
    (∀ (E₁ E₂ : MinimalExtension SVec.1) (Z : Type 1) [Category.{0} Z] [Preadditive Z]
        [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] (j : SVec.1 ⥤ Z) [j.Braided],
      IsRelativeProductOverSVec E₁.ι E₂.ι j → IsMinimalExtension j) ∧
    Nat.card (MinimalMext SVec.1) = 16 ∧
    (∃ e : {ζ : ℂ // ζ ^ 8 = -1} ⊕ {κ : ℂ // κ ^ 8 = 1} ≃ MinimalMext SVec.1,
      (∀ (ζ : {ζ : ℂ // ζ ^ 8 = -1}) (E : MinimalExtension SVec.1),
        Quot.mk _ E = e (.inl ζ) ↔ IsIsingCategory E.carrier ζ) ∧
      ∀ (κ : {κ : ℂ // κ ^ 8 = 1}) (E : MinimalExtension SVec.1) [RightRigidCategory E.carrier],
        Quot.mk _ E = e (.inr κ) ↔
          ∃ θ : 𝟭 E.carrier ≅ 𝟭 E.carrier, IsPointedCategory κ θ (E.ι.obj SVec.fermion)) ∧
    (∀ E₁ E₂ : MinimalExtension SVec.1, (Quot.mk _ E₁ : MinimalMext SVec.1) ≠ Quot.mk _ E₂ →
      ¬ IsBraidedEquivalent ℂ E₁.carrier E₂.carrier ∧
        ¬ IsWittEquivalent ℂ E₁.carrier E₂.carrier) ∧
    (∃ u : Mext SVec.1 ≃ MinimalMext SVec.1,
      ∀ (U : ModularExtension SVec.1) (E : MinimalExtension SVec.1),
        u (Quot.mk _ U) = Quot.mk _ E ↔ IsEquivalentExtension U.ι E.ι) ∧
    ∃ _ : CommGroup (MinimalMext SVec.1),
      (∀ (x y : MinimalMext SVec.1) (E₁ E₂ E₃ : MinimalExtension SVec.1), Quot.mk _ E₁ = x →
        Quot.mk _ E₂ = y → IsRelativeProductOverSVec E₁.ι E₂.ι E₃.ι →
          x * y = Quot.mk _ E₃) ∧
      (∃ (_ : Preadditive (DrinfeldCenter SVec.1)) (_ : Linear ℂ (DrinfeldCenter SVec.1)),
        DrinfeldCenter.IsInherited ℂ SVec.1 ∧
          IsMinimalExtension (DrinfeldCenter.ofBraided SVec.1) ∧
          ∀ E : MinimalExtension SVec.1,
            IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) E.ι →
              Quot.mk _ E = (1 : MinimalMext SVec.1)) ∧
      Nonempty (MinimalMext SVec.1 ≃* Multiplicative (ZMod 16)) := sorry

/-- **The minimal non-degenerate extensions of a slightly degenerate category form a torsor**
(Lan–Kong–Wen, Theorem 1.1, in the case without unitarity).  Let `E` be a symmetric fusion
category over `ℂ`.  Any two minimal non-degenerate extensions of `E` have a relative product over
`E`, again one, and this makes the set of their classes a finite abelian group.  Let `C` be a
braided fusion category with an embedding of `E` onto its Müger centre.  If `C` has a minimal
non-degenerate extension, then the relative products over `E` of extensions of `C` and extensions
of `E` exist and are extensions of `C`, they define on classes an action of the group, and exactly
one group element carries each class to any other.

The case `E = sVec` is that of a slightly degenerate category `C`, which has an embedding of `sVec`
onto its Müger centre.  For a fully faithful braided linear functor from `C` to a non-degenerate
braided fusion category `M`, being a minimal extension is then the same as `dim M = 2 · dim C`, and
the same as the centralizer of the image of `C` being the image of the Müger centre.  For extensions
`(M, ι)` of `C` and `(N, κ)` of `sVec` the object `𝟙 ⊕ T (ι f, κ f)` of a Deligne product carries a
structure of connected étale algebra with which it is the algebra that is condensed in the relative
product over `sVec`.

Catalogue: qt-thm-w-minimal-non-degenerate-extensions-of-a-slightly

Convention: the main statement is the case `E = sVec`; the group and torsor for every symmetric fusion `E` are the theorem of p. 1, without unitarity. For `sVec` morphism sets lie in `Type`, like its own; each fusion category over `ℂ` is equivalent to such a one, so this is no restriction.

First proved or stated (we believe): Lan, Kong, Wen (2016), Modular extensions of unitary braided fusion categories and 2+1D topological/SPT orders with symmetries.
See more: lan-kong-wen-modular-extensions p.1
See more: lan-kong-wen-modular-extensions p.23 -/
theorem minimalMext_isTorsor_of_isSlightlyDegenerate :
    (∀ (E : Type w) [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
        [SymmetricCategory E] [IsFusion ℂ E],
      ∃ _ : CommGroup (MinimalMext E), Finite (MinimalMext E) ∧
        (∀ E₁ E₂ : MinimalExtension E, ∃ E₃ : MinimalExtension E,
          IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι) ∧
        (∀ (x y : MinimalMext E) (E₁ E₂ E₃ : MinimalExtension E), Quot.mk _ E₁ = x →
          Quot.mk _ E₂ = y → IsRelativeProduct (𝟭 E) (𝟭 E) E₁.ι E₂.ι E₃.ι E₃.ι →
            x * y = Quot.mk _ E₃) ∧
        ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
          [BraidedCategory C] (η : E ⥤ C) [η.Braided], IsBraidedFusionOver ℂ η →
            Nonempty (MinimalExtension C) →
          (∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension E), ∃ E₃ : MinimalExtension C,
            IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι)) ∧
          (∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension E) (Z : Type u) [Category.{v} Z]
              [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z] [BraidedCategory Z] (j : C ⥤ Z)
              [j.Braided], IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι j (η ⋙ j) →
            IsMinimalExtension j) ∧
          ∃ _ : MulAction (MinimalMext E) (MinimalMext C),
            (∀ (g : MinimalMext E) (x : MinimalMext C) (E₁ E₃ : MinimalExtension C)
                (E₂ : MinimalExtension E), Quot.mk _ E₁ = x → Quot.mk _ E₂ = g →
              IsRelativeProduct η (𝟭 E) E₁.ι E₂.ι E₃.ι (η ⋙ E₃.ι) → g • x = Quot.mk _ E₃) ∧
            ∀ x y : MinimalMext C, ∃! g : MinimalMext E, g • x = y) ∧
    ∀ (C : Type u) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C], IsSlightlyDegenerate ℂ C →
      (∃ (η : SVec.1 ⥤ C) (_ : η.Braided), IsBraidedFusionOver ℂ η) ∧
      (∀ (M : Type u) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
          [BraidedCategory M] [RightRigidCategory M] [IsFusion ℂ M] (ι : C ⥤ M) [ι.Braided],
        HasTrivialMugerCenter M → ι.Additive → ι.Linear ℂ → ι.Full → ι.Faithful →
          (IsMinimalExtension ι ↔ IsMinimalModularExtension ι) ∧
          (IsMinimalExtension ι ↔ centralizer ι.essImage = (mugerCenter C).map ι)) ∧
      ∀ (η : SVec.1 ⥤ C) [η.Braided], IsBraidedFusionOver ℂ η →
        ∀ (E₁ : MinimalExtension C) (E₂ : MinimalExtension SVec.1) (P : Type (max 1 u))
          [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P] [BraidedCategory P]
          [MonoidalPreadditive P] [MonoidalLinear ℂ P] (T : E₁.carrier × E₂.carrier ⥤ P)
          [T.Monoidal], IsDeligneProduct ℂ T → IsProdBraided T →
          ∀ b : BinaryBicone (𝟙_ P)
              (T.obj (E₁.ι.obj (η.obj SVec.fermion), E₂.ι.obj SVec.fermion)),
            b.IsBilimit → ∃ _ : MonObj b.pt,
              IsCondensable ℂ b.pt ∧ IsGluingAlgebra ((η ⋙ E₁.ι).prod E₂.ι ⋙ T) b.pt := sorry

end TensorCat
