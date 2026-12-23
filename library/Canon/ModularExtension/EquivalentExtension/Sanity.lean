import Canon.ModularExtension.EquivalentExtension
import Canon.TensorCat.Unitary.Sanity
import Canon.TensorCat.Witnesses.FdHilb
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.CenterTransport
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.EquivalentExtensionLinear
import Canon.Lemmas.ModularExtension.EquivalentExtensionModels
import Canon.Lemmas.ModularExtension.Sixteen.Classification
import Canon.Lemmas.ModularExtension.Sixteen.EquivalenceClass
import Canon.Lemmas.ModularExtension.Sixteen.InvariantTransport
import Canon.Lemmas.ModularExtension.ToricBoson
import Canon.Lemmas.ModularExtension.ToricSquare
import Canon.Lemmas.ModularExtension.TwistedUnitFunctor
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.LocalModule.FreeBoson
import Canon.Lemmas.TensorCat.SVecCenter
import Canon.Lemmas.TensorCat.VecG.CenterEmbedding
import Canon.Lemmas.TensorCat.VecG.CenterUnitary
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for equivalence of extensions

Examples: the three fermion category is a minimal extension of super vector spaces along
the diagonal and along the first factor, two extensions that are equivalent by a rotation
although their embeddings are not isomorphic; an extension followed by a linear braided
equivalence is equivalent to it, and so is an extension whose embedding is replaced by a
monoidally isomorphic one; a modular extension of a category with trivial Müger centre is
equivalent to the category itself.
Non-examples: the toric code and the three fermion category are minimal extensions of super
vector spaces that are not equivalent, their underlying braided categories being different,
although a linear monoidal equivalence that is not braided carries one embedding to the
other; the pointed modular category of the cyclic group of order `25` is a minimal extension
of the cyclic group of order `5` along `j ↦ 5 j` and along `j ↦ 10 j`, two extensions that
are not equivalent although their underlying braided category is the same and the two
embeddings have the same image; the toric code is not equivalent to super vector spaces as
an extension of them, nor is any modular extension of a category whose Müger centre is not
trivial.
Properties: equivalence of extensions is reflexive, symmetric and transitive; equivalent
extensions have braided equivalent underlying categories, with the same number of classes
of simple objects and the same double braiding scalars against the image of a given object;
one is essentially surjective, or a minimal extension, exactly when the other is; the
relation is preserved by precomposing both embeddings with a braided functor; an extension
is equivalent to the identity functor exactly when it is a linear equivalence; equivalent
modular extensions, and modular extensions with the same class in `Mext`, are equivalent
extensions.
Super vector spaces: two modular extensions of `sVec` are equivalent extensions exactly when
they have the same class in `Mext(sVec)`, the set of modular extensions up to unitary
equivalence, so that on them the relation is that of Lan, Kong and Wen's Definition 4.9.
Between modular extensions the clauses on sums and scalars are no conditions: two of them are
equivalent extensions exactly when a braided monoidal equivalence carries one embedding to
the other up to a monoidal isomorphism.
The sixteen minimal extensions of super vector spaces (Jones, Morrison, Nikshych and Rowell,
Example 2.4): there are sixteen modular extensions of `sVec`, no two of them equivalent, and
every minimal extension of `sVec`, with or without unitary structure, is equivalent to exactly
one of them.
The Drinfeld centre (Lan, Kong and Wen, Example 4.7): the extension `(Z(B), ι₀)` of `B` by its
Drinfeld centre, with the canonical embedding.  Finite-dimensional Hilbert spaces, with the
identity functor, are equivalent to their centre extension, and so is every braided category
whose unit object detects morphisms out of tensor products; in the pointed models, the toric
code with the diagonal embedding of super vector spaces is equivalent to the centre extension
of super vector spaces, and the three fermion category is not; no extension of `sVec`
equivalent to its centre extension is the three fermion category, which has no boson; a
modular category with an object that is not transparent is not equivalent to its own centre
extension, nor is any modular extension of the toric code to the centre extension of the
toric code.  If a modular extension of `B` is equivalent to the centre extension, the
canonical embedding `ι₀` is a minimal extension, and when the equivalence has unitary unit and
tensor isomorphisms the modular extension has the class in `Mext B` of `(Z(B), ι₀)` with the
unitary structure carried back to the centre.
The isomorphism between the embeddings has to be monoidal: over the field `ℂ(X)` of rational
functions, the two braided functors from the group `{1, -1}` to `ℂ(X)`-modules that send both
elements to the unit object, one with the multiplication of `ℂ(X)` as tensor isomorphism, the
other with the multiplication followed at `(-1, -1)` by multiplication by `X`, are the same
functor and are not equivalent extensions of the group.
-/

namespace TensorCat.EquivalentExtensionSanity

open CategoryTheory MonoidalCategory groupCohomology TensorCat.VecG

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v₄} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P]

/-- Every extension is equivalent to itself. -/
theorem isEquivalentExtension_refl (ι : B ⥤ M) [ι.Braided] : IsEquivalentExtension ι ι :=
  IsEquivalentExtension.refl ι

/-- Equivalence of extensions is symmetric. -/
theorem isEquivalentExtension_symm {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : IsEquivalentExtension ι' ι :=
  h.symm

/-- Equivalence of extensions is transitive. -/
theorem isEquivalentExtension_trans {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    {ι'' : B ⥤ P} [ι''.Braided] (h₁ : IsEquivalentExtension ι ι')
    (h₂ : IsEquivalentExtension ι' ι'') : IsEquivalentExtension ι ι'' :=
  h₁.trans h₂

/-- Two braided functors into the same category that are isomorphic by a monoidal natural
isomorphism are equivalent extensions: the embeddings of equivalent extensions need only
agree up to isomorphism. -/
theorem isEquivalentExtension_of_iso {ι ι' : B ⥤ M} [ι.Braided] [ι'.Braided] (e : ι ≅ ι')
    [NatTrans.IsMonoidal e.hom] : IsEquivalentExtension ι ι' :=
  IsEquivalentExtension.of_iso e

/-- Transport: an extension `(M, ι)` followed by a linear braided equivalence `F : M ⥤ N` is
an extension `(N, ι ⋙ F)` equivalent to `(M, ι)`. -/
theorem isEquivalentExtension_comp_equivalence (ι : B ⥤ M) [ι.Braided] (F : M ⥤ N)
    [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    IsEquivalentExtension ι (ι ⋙ F) :=
  IsEquivalentExtension.comp_equivalence ι F

/-- Equivalent extensions have braided equivalent underlying categories, in both
directions. -/
theorem isBraidedEquivalent_of_isEquivalentExtension {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N}
    [ι'.Braided] (h : IsEquivalentExtension ι ι') :
    IsBraidedEquivalent ℂ M N ∧ IsBraidedEquivalent ℂ N M :=
  ⟨h.isBraidedEquivalent, h.symm.isBraidedEquivalent⟩

/-- Equivalent extensions have the same number of classes of simple objects. -/
theorem rank_eq_of_isEquivalentExtension {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : rank M = rank N :=
  h.rank_eq

/-- Braided functors into `B` act on the extensions of `B` by precomposition, compatibly
with equivalence. -/
theorem isEquivalentExtension_precomp {B' : Type u₄} [Category.{v₄} B'] [MonoidalCategory B']
    [BraidedCategory B'] (φ : B' ⥤ B) [φ.Braided] {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N}
    [ι'.Braided] (h : IsEquivalentExtension ι ι') :
    IsEquivalentExtension (φ ⋙ ι) (φ ⋙ ι') :=
  h.precomp φ

/-- Of two equivalent extensions, one is essentially surjective exactly when the other
is. -/
theorem essSurj_iff_of_isEquivalentExtension {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N}
    [ι'.Braided] (h : IsEquivalentExtension ι ι') : ι.EssSurj ↔ ι'.EssSurj :=
  ⟨h.essSurj, h.symm.essSurj⟩

/-- Equivalent extensions have the same double braiding scalars against the image of a given
object of `B`: one has a non-zero object with double braiding `c₁` with itself and `c₂` with
the image of `Y` exactly when the other has. -/
theorem exists_doubleBraiding_iff_of_isEquivalentExtension {ι : B ⥤ M} [ι.Braided]
    {ι' : B ⥤ N} [ι'.Braided] (h : IsEquivalentExtension ι ι') (Y : B) (c₁ c₂ : ℂ) :
    (∃ X : M, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (ι.obj Y)).hom ≫ (β_ (ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ ι.obj Y)) ↔
      ∃ X : N, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (ι'.obj Y)).hom ≫ (β_ (ι'.obj Y) X).hom = c₂ • 𝟙 (X ⊗ ι'.obj Y) :=
  h.exists_doubleBraiding_iff Y c₁ c₂

end General

section Linear

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]

/-- Of two equivalent extensions, one is a minimal extension exactly when the other is. -/
theorem isMinimalExtension_iff_of_isEquivalentExtension {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N}
    [ι'.Braided] (h : IsEquivalentExtension ι ι') :
    IsMinimalExtension ι ↔ IsMinimalExtension ι' :=
  ⟨h.isMinimalExtension, h.symm.isMinimalExtension⟩

/-- A braided functor from `B` is an extension equivalent to `B` itself, with the identity
functor, exactly when it is a linear equivalence of categories. -/
theorem isEquivalentExtension_id_iff (ι' : B ⥤ N) [ι'.Braided] :
    IsEquivalentExtension (𝟭 B) ι' ↔ ι'.IsEquivalence ∧ ι'.Additive ∧ ι'.Linear ℂ :=
  IsEquivalentExtension.id_left_iff ι'

end Linear

section Modular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Equivalent modular extensions are equivalent extensions: the unitary braided equivalence
of the first is a braided equivalence. -/
theorem isEquivalentExtension_of_equivalent {E₁ E₂ : ModularExtension B}
    (h : E₁.Equivalent E₂) : IsEquivalentExtension E₁.ι E₂.ι :=
  h.isEquivalentExtension

/-- Modular extensions with the same class in `Mext B` are equivalent extensions. -/
theorem isEquivalentExtension_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) : IsEquivalentExtension E₁.ι E₂.ι :=
  ModularExtension.isEquivalentExtension_of_mk_eq h

/-- Between modular extensions the clauses on sums and scalars are no conditions: two modular
extensions `(M, ι)` and `(N, ι')` of `B` are equivalent extensions exactly when there are a
braided monoidal functor `F : M ⥤ N` that is an equivalence of categories and a monoidal
natural isomorphism `ι ⋙ F ≅ ι'`. -/
theorem isEquivalentExtension_ι_iff_exists_braided_equivalence (E₁ E₂ : ModularExtension B) :
    IsEquivalentExtension E₁.ι E₂.ι ↔ ∃ (F : E₁.carrier ⥤ E₂.carrier) (_ : F.Braided),
      F.IsEquivalence ∧ ∃ e : E₁.ι ⋙ F ≅ E₂.ι, NatTrans.IsMonoidal e.hom :=
  ModularExtension.isEquivalentExtension_iff_exists_braided_equivalence E₁ E₂

/-- A modular extension of `B` is equivalent, as an extension, to `B` itself exactly when the
Müger centre of `B` is trivial: otherwise it is strictly larger. -/
theorem isEquivalentExtension_id_ι_iff (E : ModularExtension B) :
    IsEquivalentExtension (𝟭 B) E.ι ↔ HasTrivialMugerCenter B := by
  rw [IsEquivalentExtension.id_left_iff]
  constructor
  · rintro ⟨hE, -, -⟩
    by_contra hB
    exact E.not_essSurj_ι hB inferInstance
  · intro hB
    have := E.essSurj_ι_of_hasTrivialMugerCenter hB
    exact ⟨{ }, inferInstance, inferInstance⟩

end Modular

section SVecClasses

/-- For the modular extensions of super vector spaces the relation gives the classes of Lan,
Kong and Wen back: two modular extensions of `sVec` are equivalent extensions, by a braided
equivalence that is not asked to be unitary, exactly when they have the same class in
`Mext(sVec)`, the quotient by the relation that asks a unitary one.  On these extensions
unitarity of the equivalence is therefore no condition. -/
theorem isEquivalentExtension_iff_mk_eq_sVec (E₁ E₂ : ModularExtension SVec.1) :
    IsEquivalentExtension E₁.ι E₂.ι ↔ Mext.mk E₁ = Mext.mk E₂ :=
  ModularExtension.isEquivalentExtension_iff_mk_eq E₁ E₂

open Sixteen in
/-- **The sixteen minimal extensions of super vector spaces.**  There are sixteen modular
extensions of `sVec`, no two of them equivalent extensions, such that every minimal extension
of `sVec`, with or without unitary structure, is equivalent as an extension to exactly one of
them. -/
theorem exists_sixteen_isEquivalentExtension :
    ∃ E : Fin 16 → ModularExtension SVec.1,
      (∀ i j, IsEquivalentExtension (E i).ι (E j).ι → i = j) ∧
      ∀ (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
        [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided], IsMinimalExtension ι →
        ∃! i, IsEquivalentExtension (E i).ι ι := by
  have hcard : Nat.card {ξ : ℂ // ξ ^ 16 = 1} = 16 := by
    have e : rootsOfUnity 16 ℂ ≃ {ξ : ℂ // ξ ^ 16 = 1} :=
      (rootsOfUnityEquivNthRoots ℂ 16).trans
        (Equiv.subtypeEquivRight fun x => by rw [Polynomial.mem_nthRoots (by norm_num)])
    rw [← Nat.card_congr e, Complex.card_rootsOfUnity]
  have : Finite {ξ : ℂ // ξ ^ 16 = 1} :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  obtain ⟨e⟩ : Nonempty (Fin 16 ≃ {ξ : ℂ // ξ ^ 16 = 1}) :=
    ⟨(Finite.equivFinOfCardEq hcard).symm⟩
  have key : ∀ (i : Fin 16) (M : Type 1) [Category.{0} M] [Preadditive M] [Linear ℂ M]
      [MonoidalCategory M] [BraidedCategory M] (ι : SVec.1 ⥤ M) [ι.Braided],
      IsEquivalentExtension (std (e i)).ι ι → IsInvariant ι (e i).1 :=
    fun i M _ _ _ _ _ ι _ h => (hasType_std (e i)).isInvariant.of_isEquivalentExtension h
  refine ⟨fun i => std (e i), fun i j h => ?_, fun M _ _ _ _ _ ι _ hι => ?_⟩
  · exact e.injective (Subtype.ext ((std (e j)).isMinimalExtension.isInvariant_unique
      (key i _ _ h) (hasType_std (e j)).isInvariant))
  · obtain ⟨ξ, hξ⟩ := hι.exists_isInvariant
    obtain ⟨i, hi⟩ := e.surjective ⟨ξ, hι.pow_sixteen_of_isInvariant hξ⟩
    have hi' : IsInvariant ι (e i).1 := by rw [hi]; exact hξ
    exact ⟨i, hι.isEquivalentExtension_std (e i) hi', fun j hj =>
      e.injective (Subtype.ext (hι.isInvariant_unique (key j _ _ hj) hi'))⟩

end SVecClasses

section Models

/-- Two different minimal extensions that are equivalent: the three fermion category with
the embeddings of super vector spaces along the diagonal and along the first factor of
`ℤ/2 × ℤ/2`, the second being the first followed by the rotation `(a, b) ↦ (b, a + b)`.
The two embeddings send the odd line to the lines of degrees `(1, 1)` and `(1, 0)` and are
not isomorphic functors; the rotation, a braided equivalence, carries one to the other. -/
theorem isEquivalentExtension_sVecToThreeFermion_rotation :
    IsMinimalExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom) ∧
      IsEquivalentExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom)
        (pushforward (sVecToThreeFermion ℂ).toCocycleHom ⋙
          pushforward (threeFermionRotation ℂ).toCocycleHom) ∧
      ¬ Nonempty (pushforward (sVecToThreeFermion ℂ).toCocycleHom ≅
        pushforward (sVecToThreeFermion ℂ).toCocycleHom ⋙
          pushforward (threeFermionRotation ℂ).toCocycleHom) := by
  have := pushforward_isEquivalence (threeFermionRotation ℂ).toCocycleHom
    (threeFermionRotation_bijective ℂ)
  refine ⟨isMinimalExtension_sVecToThreeFermion,
    IsEquivalentExtension.comp_equivalence _ _, ?_⟩
  rintro ⟨e⟩
  have h10 : (pushforward (sVecToThreeFermion ℂ).toCocycleHom ⋙
      pushforward (threeFermionRotation ℂ).toCocycleHom).obj
        (single ℂ _ (Multiplicative.ofAdd 1)) = single ℂ _ (Multiplicative.ofAdd (1, 0)) :=
    congrArg (single ℂ _) (by decide :
      (threeFermionRotation ℂ).toMonoidHom ((sVecToThreeFermion ℂ).toMonoidHom
        (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd (1, 0))
  have h : single ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) ≅
      single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)) :=
    e.app (single ℂ _ (Multiplicative.ofAdd 1)) ≪≫ eqToIso h10
  exact absurd (single_iso_iff.1 ⟨h⟩) (by decide)

/-- The toric code and the three fermion category, with the diagonal embeddings of super
vector spaces, are not equivalent extensions: the first has a boson, the second has none, so
no equivalence between them is braided. -/
theorem not_isEquivalentExtension_sVecToToric_sVecToThreeFermion :
    ¬ IsEquivalentExtension (pushforward (sVecToToric ℂ).toCocycleHom)
      (pushforward (sVecToThreeFermion ℂ).toCocycleHom) := by
  rintro ⟨F, hF, hEq, -⟩
  exact @not_braided_equivalence_toric_threeFermion ℂ _ two_ne_zero F hF hEq

/-- Two of the sixteen: the toric code and the three fermion category, with the diagonal
embeddings, are minimal extensions of super vector spaces that are not equivalent. -/
theorem isMinimalExtension_sVecToToric_sVecToThreeFermion :
    IsMinimalExtension (pushforward (sVecToToric ℂ).toCocycleHom) ∧
      IsMinimalExtension (pushforward (sVecToThreeFermion ℂ).toCocycleHom) ∧
      ¬ IsEquivalentExtension (pushforward (sVecToToric ℂ).toCocycleHom)
        (pushforward (sVecToThreeFermion ℂ).toCocycleHom) :=
  ⟨isMinimalExtension_sVecToToric, isMinimalExtension_sVecToThreeFermion,
    not_isEquivalentExtension_sVecToToric_sVecToThreeFermion⟩

/-- The equivalence must be braided: the identity of `ℤ/2 × ℤ/2` gives a linear monoidal
equivalence from the toric code to the three fermion category that carries the diagonal
embedding of super vector spaces in the first to that in the second, by a monoidal natural
isomorphism, and still the two are not equivalent extensions. -/
theorem exists_monoidal_equivalence_sVecToToric_sVecToThreeFermion :
    (∃ (F : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)) ⥤
          VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))) (_ : F.Monoidal),
        F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
          ∃ e : pushforward (sVecToToric ℂ).toCocycleHom ⋙ F ≅
            pushforward (sVecToThreeFermion ℂ).toCocycleHom, NatTrans.IsMonoidal e.hom) ∧
      ¬ IsEquivalentExtension (pushforward (sVecToToric ℂ).toCocycleHom)
        (pushforward (sVecToThreeFermion ℂ).toCocycleHom) :=
  ⟨⟨pushforward toricToThreeFermion, pushforward_monoidal _,
      pushforward_toricToThreeFermion_isEquivalence, pushforward_additive _,
      pushforward_linear _, toricToThreeFermionIso, isMonoidal_toricToThreeFermionIso⟩,
    not_isEquivalentExtension_sVecToToric_sVecToThreeFermion⟩

/-- Two extensions with the same underlying braided category that are not equivalent: no
braided equivalence carries the embedding `j ↦ 5 j` of the cyclic group of order `5` in the
pointed modular category of the cyclic group of order `25` to the embedding `j ↦ 10 j`. -/
theorem not_isEquivalentExtension_rep5To25_one_two :
    ¬ IsEquivalentExtension (pushforward (rep5To25 1).toCocycleHom)
      (pushforward (rep5To25 2).toCocycleHom) := fun h =>
  not_exists_doubleBraiding_rep5To25_two
    ((h.exists_doubleBraiding_iff (single ℂ _ (Multiplicative.ofAdd 1))
      ((zeta25 ^ 2 : ℂˣ) : ℂ) ((zeta25 ^ 10 : ℂˣ) : ℂ)).1 exists_doubleBraiding_rep5To25_one)

/-- The equivalence must carry one embedding to the other, not only one image to the other:
the embeddings `j ↦ 5 j` and `j ↦ 10 j` are minimal extensions with the same image, which
the identity functor preserves, and still the two extensions are not equivalent. -/
theorem essImage_rep5To25_two_obj_one :
    IsMinimalExtension (pushforward (rep5To25 1).toCocycleHom) ∧
      IsMinimalExtension (pushforward (rep5To25 2).toCocycleHom) ∧
      (∀ X, (pushforward (rep5To25 2).toCocycleHom).essImage
        ((pushforward (rep5To25 1).toCocycleHom).obj X)) ∧
      ¬ IsEquivalentExtension (pushforward (rep5To25 1).toCocycleHom)
        (pushforward (rep5To25 2).toCocycleHom) :=
  ⟨isMinimalExtension_rep5To25 (Or.inl rfl), isMinimalExtension_rep5To25 (Or.inr rfl),
    essImage_rep5To25_two_obj_rep5To25_one, not_isEquivalentExtension_rep5To25_one_two⟩

/-- The toric code, with the diagonal embedding of super vector spaces, is not equivalent as
an extension to super vector spaces themselves, with the identity functor: it has four
classes of simple objects and they have two. -/
theorem not_isEquivalentExtension_id_sVecToToric :
    ¬ IsEquivalentExtension (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
      (pushforward (sVecToToric ℂ).toCocycleHom) := by
  intro h
  have h2 : rank (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) = 2 := by
    rw [VecG.rank_eq]
    simp [Nat.card_eq_fintype_card]
  have h4 : rank (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) = 4 := by
    rw [VecG.rank_eq]
    simp [Nat.card_eq_fintype_card]
  have := h.rank_eq
  omega

end Models

section Centre

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]

/-- Example 4.7 of Lan, Kong and Wen, from an equivalent modular extension: if a modular
extension `(M, ι)` of `B` is equivalent, as an extension, to the Drinfeld centre `Z(B)` with
its canonical embedding `ι₀`, then `ι₀` is a minimal extension.  The Drinfeld centre is then a
fusion category with trivial Müger centre, `ι₀` is a linear full embedding, and the objects of
the centre that centralize the image of the Müger centre of `B` are those of the image of
`ι₀`. -/
theorem isMinimalExtension_ofBraided_of_isEquivalentExtension {E : ModularExtension B}
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι) :
    IsMinimalExtension (DrinfeldCenter.ofBraided B) :=
  (IsEquivalentExtension.symm h).isMinimalExtension E.isMinimalExtension

/-- The unitary relation back, for the centre.  Let `(M, ι)` be a modular extension of `B`
with a `ℂ`-linear braided monoidal equivalence `F : Z(B) ⥤ M` that carries the canonical
embedding `ι₀` to `ι` by a monoidal natural isomorphism, so that `(Z(B), ι₀)` and `(M, ι)` are
equivalent extensions.  If the unit and tensor isomorphisms of `F` are unitary, the dagger of
`M` carried back along `F` makes the centre a unitary modular category and `ι₀` a minimal
extension, and `(M, ι)` has the class of the modular extension `(Z(B), ι₀)` in `Mext B`. -/
theorem isEquivalentExtension_ofBraided_and_mk_eq_mk_drinfeldCenter (E : ModularExtension B)
    (F : DrinfeldCenter B ⥤ E.carrier) [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ]
    (hε : DaggerCategory.dagger (Functor.LaxMonoidal.ε F) = Functor.OplaxMonoidal.η F)
    (hμ : ∀ X Y : DrinfeldCenter B,
      DaggerCategory.dagger (Functor.LaxMonoidal.μ F X Y) = Functor.OplaxMonoidal.δ F X Y)
    (e : DrinfeldCenter.ofBraided B ⋙ F ≅ E.ι) (he : NatTrans.IsMonoidal e.hom) :
    IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι ∧
      ∃ (_ : IsFusion ℂ (DrinfeldCenter B)) (_ : DaggerCategory (DrinfeldCenter B))
        (_ : IsUnitaryModular (DrinfeldCenter B))
        (h : IsMinimalExtension (DrinfeldCenter.ofBraided B)),
        Mext.mk E =
          Mext.mk (ModularExtension.mk (DrinfeldCenter B) (DrinfeldCenter.ofBraided B) h) :=
  ⟨⟨F, inferInstance, inferInstance, inferInstance, inferInstance, e, he⟩,
    ModularExtension.exists_mk_eq_mk_drinfeldCenter E F hε hμ e he⟩

/-- Every modular extension of `B` with the class in `Mext B` of the Drinfeld centre
`(Z(B), ι₀)`, for a unitary structure that makes the centre a modular extension of `B`, is
equivalent as an extension to `(Z(B), ι₀)`. -/
theorem isEquivalentExtension_ofBraided_of_mk_eq_mk_drinfeldCenter
    [IsFusion ℂ (DrinfeldCenter B)] [DaggerCategory (DrinfeldCenter B)]
    [IsUnitaryModular (DrinfeldCenter B)]
    (h : IsMinimalExtension (DrinfeldCenter.ofBraided B)) {E : ModularExtension B}
    (hE : Mext.mk E =
      Mext.mk (ModularExtension.mk (DrinfeldCenter B) (DrinfeldCenter.ofBraided B) h)) :
    IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι :=
  ModularExtension.isEquivalentExtension_of_mk_eq
    (E₁ := ModularExtension.mk (DrinfeldCenter B) (DrinfeldCenter.ofBraided B) h) hE.symm

/-- If a braided category with trivial Müger centre has a modular extension equivalent to its
centre extension, the canonical embedding into its Drinfeld centre is essentially surjective,
because the embedding of a modular extension of such a category is. -/
theorem essSurj_ofBraided_of_isEquivalentExtension {E : ModularExtension B}
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι)
    (hB : HasTrivialMugerCenter B) : (DrinfeldCenter.ofBraided B).EssSurj :=
  (isMinimalExtension_ofBraided_of_isEquivalentExtension h).essSurj hB

/-- If a category whose Müger centre is not trivial has a modular extension equivalent to its
centre extension, its Drinfeld centre is strictly larger than the category: the canonical
embedding `ι₀` is not essentially surjective. -/
theorem not_essSurj_ofBraided_of_isEquivalentExtension {E : ModularExtension B}
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι)
    (hB : ¬ HasTrivialMugerCenter B) : ¬ (DrinfeldCenter.ofBraided B).EssSurj :=
  (isMinimalExtension_ofBraided_of_isEquivalentExtension h).not_essSurj hB

/-- If a category all of whose objects are transparent, a symmetric category, has a modular
extension equivalent to its centre extension, the image of the category in its Drinfeld centre
is its own centralizer. -/
theorem centralizer_essImage_ofBraided_of_isEquivalentExtension {E : ModularExtension B}
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι) (hB : mugerCenter B = ⊤) :
    centralizer (DrinfeldCenter.ofBraided B).essImage =
      (DrinfeldCenter.ofBraided B).essImage := by
  have e : (⊤ : ObjectProperty B).map (DrinfeldCenter.ofBraided B) =
      (DrinfeldCenter.ofBraided B).essImage := by
    ext Y
    constructor
    · rintro ⟨X, -, ⟨e⟩⟩
      exact ⟨X, ⟨e⟩⟩
    · rintro ⟨X, ⟨e⟩⟩
      exact ⟨X, trivial, ⟨e⟩⟩
  have h1 :=
    (isMinimalExtension_ofBraided_of_isEquivalentExtension h).centralizer_map_mugerCenter
  rw [hB, e] at h1
  exact h1

omit [Preadditive B] [Linear ℂ B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] in
/-- An object `Y` of a braided category whose reversed half-braiding `c_{–,Y}⁻¹` is, in the
Drinfeld centre, isomorphic to an object with the half-braiding given by the braiding is
transparent: its double braiding with every object is the identity. -/
theorem mugerCenter_of_essImage_ofBraided_ofReverseBraided (Y : B)
    (h : (DrinfeldCenter.ofBraided B).essImage ((DrinfeldCenter.ofReverseBraided B).obj Y)) :
    mugerCenter B Y := by
  obtain ⟨X, ⟨e⟩⟩ := h
  rw [mugerCenter_iff]
  intro U
  have hiso : IsIso ((DrinfeldCenter.forget B).map e.hom) := inferInstance
  have h1 := DrinfeldCenter.halfBraiding_comm e.hom U
  have h2 : (DrinfeldCenter.forget B).map e.hom ▷ U ≫ (β_ Y U).hom =
      (β_ X U).hom ≫ U ◁ (DrinfeldCenter.forget B).map e.hom :=
    BraidedCategory.braiding_naturality_left ((DrinfeldCenter.forget B).map e.hom) U
  have h3 : (β_ U Y).inv = (β_ Y U).hom := by
    have : Epi ((DrinfeldCenter.forget B).map e.hom ▷ U) := inferInstance
    exact (cancel_epi ((DrinfeldCenter.forget B).map e.hom ▷ U)).1 (h1.trans h2.symm)
  change (β_ Y U).hom ≫ (β_ U Y).hom = 𝟙 _
  rw [← h3, Iso.inv_hom_id]

/-- The centre of a category is in general larger than the category.  If a braided category
with trivial Müger centre has a modular extension equivalent to its centre extension, all its
objects are transparent: every object with its reversed half-braiding is then an object with
the braiding. -/
theorem mugerCenter_eq_top_of_isEquivalentExtension_ofBraided {E : ModularExtension B}
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided B) E.ι)
    (hB : HasTrivialMugerCenter B) : mugerCenter B = ⊤ := by
  have := essSurj_ofBraided_of_isEquivalentExtension h hB
  ext Y
  exact ⟨fun _ => trivial, fun _ =>
    mugerCenter_of_essImage_ofBraided_ofReverseBraided Y (Functor.EssSurj.mem_essImage _ _)⟩

end Centre

section OwnCentre

variable (M : Type u) [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- A braided category whose unit object detects morphisms out of tensor products, as in
Hilbert spaces, is equivalent as an extension of itself to its centre extension: every
half-braiding is the braiding, so the forgetful functor from the Drinfeld centre is a braided
equivalence that carries the canonical embedding to the identity functor. -/
theorem isEquivalentExtension_ofBraided_id_of_unitDetects (hM : UnitDetects M) :
    IsEquivalentExtension (DrinfeldCenter.ofBraided M) (𝟭 M) := by
  have hβ : ∀ (X : DrinfeldCenter M) (U : M), (DrinfeldCenter.halfBraiding X U).hom =
      (β_ ((DrinfeldCenter.forget M).obj X) U).hom := fun X U =>
    halfBraiding_hom_eq_braiding hM _ U
  let hbr : (DrinfeldCenter.forget M).Braided :=
    { (inferInstance : (DrinfeldCenter.forget M).Monoidal) with
      braided := fun X Y => by
        have h : (DrinfeldCenter.forget M).map (β_ X Y).hom =
            (β_ ((DrinfeldCenter.forget M).obj X) ((DrinfeldCenter.forget M).obj Y)).hom := by
          rw [DrinfeldCenter.forget_map_braiding_hom, hβ]
        rw [h]
        exact Eq.trans
          (Category.id_comp (β_ ((DrinfeldCenter.forget M).obj X)
            ((DrinfeldCenter.forget M).obj Y)).hom)
          (Eq.symm (Category.comp_id (β_ ((DrinfeldCenter.forget M).obj X)
            ((DrinfeldCenter.forget M).obj Y)).hom)) }
  have hfull : (DrinfeldCenter.forget M).Full :=
    ⟨fun {X Y} f => ⟨DrinfeldCenter.homMk f fun U => by
      rw [hβ, hβ]
      exact BraidedCategory.braiding_naturality_left f U, rfl⟩⟩
  have hess : (DrinfeldCenter.forget M).EssSurj :=
    ⟨fun X => ⟨(DrinfeldCenter.ofBraided M).obj X, ⟨Iso.refl _⟩⟩⟩
  have heq : (DrinfeldCenter.forget M).IsEquivalence := { }
  let e : DrinfeldCenter.ofBraided M ⋙ DrinfeldCenter.forget M ≅ 𝟭 M :=
    NatIso.ofComponents (F := DrinfeldCenter.ofBraided M ⋙ DrinfeldCenter.forget M) (G := 𝟭 M)
      (fun X : M => Iso.refl X) (by
      intro X Y f
      change f ≫ 𝟙 Y = 𝟙 X ≫ f
      rw [Category.comp_id, Category.id_comp])
  have he : NatTrans.IsMonoidal e.hom :=
    { unit := by
        change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
        rw [Category.comp_id, Category.comp_id]
      tensor := fun X Y => by
        change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 _
        rw [Category.comp_id, Category.comp_id, Category.comp_id, tensorHom_id,
          id_whiskerRight] }
  exact ⟨DrinfeldCenter.forget M, hbr, heq,
    (inferInstance : (DrinfeldCenter.forget M).Additive),
    (inferInstance : (DrinfeldCenter.forget M).Linear ℂ), e, he⟩

/-- A unitary modular category with an object that is not transparent is not equivalent, as
an extension of itself, to its centre extension: its Drinfeld centre is larger. -/
theorem not_isEquivalentExtension_ofBraided_id [IsFusion ℂ M] [DaggerCategory M]
    [IsUnitaryModular M] (h : mugerCenter M ≠ ⊤) :
    ¬ IsEquivalentExtension (DrinfeldCenter.ofBraided M) (𝟭 M) := fun hc =>
  h (mugerCenter_eq_top_of_isEquivalentExtension_ofBraided (E := ModularExtension.self M) hc
    IsUnitaryModular.hasTrivialMugerCenter)

end OwnCentre

section FdHilb

open scoped TensorProduct

/-- The tensor product of finite-dimensional Hilbert spaces is additive in each variable. -/
local instance : MonoidalPreadditive FdHilb :=
  IsMultitensor.monoidalPreadditiveB (k := ℂ)

/-- The tensor product of finite-dimensional Hilbert spaces is linear in each variable. -/
local instance : MonoidalLinear ℂ FdHilb :=
  IsMultitensor.monoidalLinear (k := ℂ)

/-- In finite-dimensional Hilbert spaces the unit object detects morphisms out of tensor
products: pure tensors `x ⊗ u` span, and `x ⊗ u` is the image of `x ⊗ 1` under `X ◁ f` for the
map `f : ℂ → U` with `f 1 = u`. -/
theorem unitDetects_fdHilb : UnitDetects FdHilb := by
  intro X U Z g h hgh
  refine TensorProduct.ext' fun x u => ?_
  have key : ∀ m : X ⊗ U ⟶ Z,
      (X ◁ (show 𝟙_ FdHilb ⟶ U from LinearMap.toSpanSingleton ℂ U u) ≫ m)
        (x ⊗ₜ[ℂ] (1 : ℂ)) = m (x ⊗ₜ[ℂ] u) := fun m => by
    change m (x ⊗ₜ[ℂ] (LinearMap.toSpanSingleton ℂ U u (1 : ℂ))) = _
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  rw [← key g, ← key h, hgh]

/-- Finite-dimensional Hilbert spaces, with the identity functor, are equivalent as an
extension to their centre extension: the Drinfeld centre of Hilbert spaces is Hilbert spaces,
every half-braiding being the exchange of the factors. -/
theorem isEquivalentExtension_ofBraided_id_fdHilb :
    IsEquivalentExtension (DrinfeldCenter.ofBraided FdHilb) (𝟭 FdHilb) :=
  isEquivalentExtension_ofBraided_id_of_unitDetects FdHilb unitDetects_fdHilb

end FdHilb

section SVecCentre

/-- Every extension of `sVec` that is equivalent to its centre extension contains an
invertible boson other than the unit object: an object with tensor square the unit object,
not isomorphic to the unit object, whose braiding with itself is the identity.  It is the
image of the unit object of `sVec` with the half-braiding by the parity involutions. -/
theorem exists_invertible_boson_of_isEquivalentExtension_ofBraided {M : Type u}
    [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    {ι : SVec.1 ⥤ M} [ι.Braided]
    (h : IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1) ι) :
    ∃ Y : M, Nonempty (Y ⊗ Y ≅ 𝟙_ M) ∧ IsEmpty (Y ≅ 𝟙_ M) ∧
      (β_ Y Y).hom = 𝟙 (Y ⊗ Y) := by
  obtain ⟨F, _, _, -⟩ := IsEquivalentExtension.symm h
  obtain ⟨Y, h₁, h₂, h₃⟩ := DrinfeldCenter.exists_invertible_boson_sVec
  exact exists_boson_of_equivalence F Y h₁ h₂ h₃

/-- The three fermion category, with the diagonal embedding of `sVec`, is not equivalent to
the centre extension of `sVec`: it contains no invertible boson other than the unit object. -/
theorem not_isEquivalentExtension_ofBraided_ofSVec_sVecToThreeFermion :
    ¬ IsEquivalentExtension (DrinfeldCenter.ofBraided SVec.1)
      (ofSVec (sVecToThreeFermion ℂ)) := by
  intro h
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_invertible_boson_of_isEquivalentExtension_ofBraided h
  exact h₂.false (VecG.nonempty_iso_unit_of_braiding_self_eq_id_threeFermion Y h₁ h₃).some

end SVecCentre

section ToricCentre

/-- No modular extension of the toric code is equivalent to the centre extension of the toric
code: the toric code has trivial Müger centre, and its electric line is not transparent. -/
theorem not_isEquivalentExtension_ofBraided_toric
    (E : ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ)))) :
    ¬ IsEquivalentExtension (DrinfeldCenter.ofBraided
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ)))) E.ι := by
  intro h
  have h1 := mugerCenter_eq_top_of_isEquivalentExtension_ofBraided h
    VecG.isUnitaryModular_toric.hasTrivialMugerCenter
  have h2 : mugerCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ)))
      (VecG.single ℂ _ (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) := by
    rw [h1]; trivial
  have h3 := (VecG.mugerCenter_iff _).1 h2 PUnit.unit (Multiplicative.ofAdd (0, 1))
  rw [VecG.toricCocycle_pairing, VecG.zsign_eq_one_iff ℂ two_ne_zero] at h3
  have h4 : (1 : ZMod 2) * 1 + 0 * 0 = 0 := h3
  exact absurd h4 (by decide)

end ToricCentre

section PointedCentre

/-- The Drinfeld centre of super vector spaces is the toric code.  In the pointed models, the
toric code with the diagonal embedding of super vector spaces, which sends the line of degree
`a` to the line of degree `(a, a)`, is equivalent as an extension to the centre extension: the
equivalence from the toric code to the centre sends the line of degree `(a, b)` to the line of
degree `b` with the half-braiding `(-1) ^ (a u)` at the line of degree `u`, and the diagonal
line of degree `(a, a)` to the line of degree `a` with the braiding of super vector spaces. -/
theorem isEquivalentExtension_sVecToToric_ofBraided :
    IsEquivalentExtension (pushforward (sVecToToric ℂ).toCocycleHom)
      (DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))) :=
  ⟨toricLift, inferInstance, inferInstance, inferInstance, inferInstance, toricLiftDiagIso,
    inferInstance⟩

/-- The toric code is the centre of super vector spaces as a unitary category.  In the
pointed models, the unit and tensor isomorphisms of a braided equivalence from the Drinfeld
centre of super vector spaces to the toric code are unitary matrices, so the conjugate
transpose of the toric code, carried back to the centre, makes the centre a unitary modular
category and `(Z(sVec), ι₀)` a modular extension with the class of the toric code. -/
theorem mk_sVecToToric_eq_mk_drinfeldCenter :
    ∃ (_ : IsFusion ℂ
        (DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
      (_ : DaggerCategory
        (DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
      (_ : IsUnitaryModular
        (DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
      (h : IsMinimalExtension
        (DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))),
      Mext.mk (ModularExtension.mk (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
        (pushforward (sVecToToric ℂ).toCocycleHom) isMinimalExtension_sVecToToric) =
        Mext.mk (ModularExtension.mk
          (DrinfeldCenter (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
          (DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
          h) := by
  obtain ⟨F, _, _, _, _, hε, hμ, e, he⟩ := exists_unitary_equivalence_center_toric
  exact (isEquivalentExtension_ofBraided_and_mk_eq_mk_drinfeldCenter
    (ModularExtension.mk (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
      (pushforward (sVecToToric ℂ).toCocycleHom) isMinimalExtension_sVecToToric)
    F hε hμ e he).2

/-- The three fermion category with the diagonal embedding of the pointed model of super
vector spaces, the other modular extension with four lines, is not equivalent to the centre
extension: the three fermion category would be braided equivalent to the toric code. -/
theorem not_isEquivalentExtension_ofBraided_sVecToThreeFermion :
    ¬ IsEquivalentExtension
      (DrinfeldCenter.ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
      (pushforward (sVecToThreeFermion ℂ).toCocycleHom) := by
  intro h
  obtain ⟨F, _, _, -⟩ := isEquivalentExtension_sVecToToric_ofBraided.trans h
  exact not_braided_equivalence_toric_threeFermion ℂ two_ne_zero F

end PointedCentre

section MonoidalIsomorphism

/-- The isomorphism between the two embeddings has to be monoidal.  Over the field `ℂ(X)` of
rational functions, the braided functors `twistedUnitFunctor ℂ(X) u` from the group `{1, -1}`,
seen as a discrete braided category, to the category of `ℂ(X)`-modules send both objects to
the unit object `ℂ(X)`; the tensor isomorphism at the pair `(-1, -1)` is the multiplication of
`ℂ(X)` followed by multiplication by `u`.  For `u = 1` and `u = X` the two functors are
isomorphic, being the same functor, but they are not equivalent extensions of the group: a
braided equivalence with a monoidal isomorphism from one to the other would make `X` the
inverse of a square in `ℂ(X)`, and the degree of `X` is odd.  Among fusion categories over `ℂ`
there is no such pair with a pointed base: two braided tensor functors out of a pointed braided
fusion category that are isomorphic as functors differ in their tensor isomorphisms by a
symmetric `2`-cocycle with values in the divisible group `ℂˣ`, which is a coboundary, so the
isomorphism can be rescaled to a monoidal one. -/
theorem nonempty_iso_and_not_isEquivalentExtension_twistedUnitFunctor :
    (∀ (u : (RatFunc ℂ)ˣ) (a : Discrete ℤˣ),
      (twistedUnitFunctor (RatFunc ℂ) u).obj a = 𝟙_ (ModuleCat (RatFunc ℂ))) ∧
    (∀ u : (RatFunc ℂ)ˣ,
      Functor.LaxMonoidal.μ (twistedUnitFunctor (RatFunc ℂ) u) ⟨-1⟩ ⟨-1⟩ =
        (λ_ (𝟙_ (ModuleCat (RatFunc ℂ)))).hom ≫
          ((u : RatFunc ℂ) • 𝟙 (𝟙_ (ModuleCat (RatFunc ℂ))))) ∧
    Nonempty (twistedUnitFunctor (RatFunc ℂ) 1 ≅
      twistedUnitFunctor (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) ∧
    ¬ IsEquivalentExtension (twistedUnitFunctor (RatFunc ℂ) 1)
      (twistedUnitFunctor (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)) := by
  refine ⟨fun _ _ => rfl, fun u => ?_, ⟨twistedUnitFunctorIso _ _⟩, ?_⟩
  · rw [μ_twistedUnitFunctor, twistedUnitCocycle_neg_one_neg_one]
  · rintro ⟨F, _, -, -, -, e, he⟩
    exact not_isMonoidal_twistedUnitFunctor_X F e he

end MonoidalIsomorphism

end TensorCat.EquivalentExtensionSanity
