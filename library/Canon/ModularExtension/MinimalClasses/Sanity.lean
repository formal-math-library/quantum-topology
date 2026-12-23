import Canon.ModularExtension.MinimalClasses
import Canon.ModularExtension.Basic.Sanity
import Canon.ModularExtension.EquivalentExtension.Sanity
import Canon.ModularExtension.MextBraided.Sanity
import Canon.ModularExtension.Product.Sanity
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided

/-!
# Tests for classes of minimal non-degenerate extensions

* Two extensions have the same class exactly when they are equivalent extensions, which is an
  equivalence relation; the class determines the braided category up to equivalence and its
  number of classes of simple objects, and it determines more.
* For a fusion category the condition of the notion is the one of Johnson-Freyd and Reutter:
  the objects centralizing the image are those of the image of the Müger centre.
* Modular extensions are minimal non-degenerate extensions, compatibly with the classes for
  braided equivalences.
* A non-degenerate category has exactly one class, that of itself; super vector spaces are no
  extension of themselves.
* Super vector spaces: their Drinfeld centre, with no chosen unitary structure, is an
  extension, with the class of the toric code; the three fermion category has another class;
  there are exactly sixteen classes.
-/

namespace TensorCat.MinimalMextSanity

open CategoryTheory MonoidalCategory ModularExtensionSanity

universe v u

section General

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The relation between minimal non-degenerate extensions of `B` is an equivalence
relation. -/
theorem equivalence_isEquivalentExtension :
    Equivalence fun E₁ E₂ : MinimalExtension B => IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨fun E => IsEquivalentExtension.refl E.ι, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Two minimal non-degenerate extensions have the same class exactly when they are equivalent
extensions. -/
theorem mk_eq_mk_iff (E₁ E₂ : MinimalExtension B) :
    MinimalMext.mk E₁ = MinimalMext.mk E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨fun h => equivalence_isEquivalentExtension.eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Every element of `MinimalMext B` is the class of an extension. -/
theorem mk_surjective :
    Function.Surjective (MinimalMext.mk : MinimalExtension B → MinimalMext B) :=
  Quot.mk_surjective

/-- The underlying braided category up to braided equivalence and its number of classes of
simple objects depend only on the class. -/
theorem isBraidedEquivalent_and_rank_eq_of_mk_eq {E₁ E₂ : MinimalExtension B}
    (h : MinimalMext.mk E₁ = MinimalMext.mk E₂) :
    IsBraidedEquivalent ℂ E₁.carrier E₂.carrier ∧ rank E₁.carrier = rank E₂.carrier :=
  ⟨((mk_eq_mk_iff E₁ E₂).1 h).isBraidedEquivalent, ((mk_eq_mk_iff E₁ E₂).1 h).rank_eq⟩

/-- The braided category of an extension is a non-degenerate fusion category, `ι` is a linear
full embedding, and the objects centralizing the image of `B` are those of the image of its
Müger centre. -/
theorem spec (E : MinimalExtension B) :
    IsFusion ℂ E.carrier ∧ HasTrivialMugerCenter E.carrier ∧ E.ι.Additive ∧ E.ι.Linear ℂ ∧
      E.ι.Full ∧ E.ι.Faithful ∧ centralizer E.ι.essImage = (mugerCenter B).map E.ι :=
  ⟨inferInstance, E.isMinimalExtension.hasTrivialMugerCenter, inferInstance, inferInstance,
    inferInstance, inferInstance,
    centralizer_essImage_of_isMinimalExtension E.ι E.isMinimalExtension⟩

/-- The condition of Johnson-Freyd and Reutter: for a fusion category `B`, a linear braided
full embedding in a non-degenerate braided fusion category is the embedding of an extension
exactly when the objects centralizing the image are those of the image of the Müger centre of
`B`. -/
theorem isMinimalExtension_iff_centralizer_essImage [RightRigidCategory B] [IsFusion ℂ B] {M : Type u}
    [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [RightRigidCategory M] [IsFusion ℂ M] (hM : HasTrivialMugerCenter M) (ι : B ⥤ M)
    [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful] :
    IsMinimalExtension ι ↔ centralizer ι.essImage = (mugerCenter B).map ι := by
  refine ⟨centralizer_essImage_of_isMinimalExtension ι, fun h => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
  have : IsIdempotentComplete B := Idempotents.isIdempotentComplete_of_abelian B
  have : IsThickMonoidal ι.essImage := isThickMonoidal_essImage ι
  refine ⟨inferInstance, hM, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← h]
  exact centralizer_centralizer_of_hasTrivialMugerCenter ℂ hM ι.essImage fun X X' p hX =>
    ObjectProperty.prop_of_iso _ (rightDualIso (inferInstance : ExactPairing X (Xᘁ : M)) p)
      (essImage_rightDual ι hX)

/-- A non-degenerate braided fusion category has exactly one class, its own. -/
theorem mk_eq_mk_self [IsFusion ℂ B] (h : HasTrivialMugerCenter B) (E : MinimalExtension B) :
    MinimalMext.mk E = MinimalMext.mk ⟨B, 𝟭 B, TensorCat.isMinimalExtension_id B h⟩ := by
  refine ((mk_eq_mk_iff ⟨B, 𝟭 B, TensorCat.isMinimalExtension_id B h⟩ E).2 ?_).symm
  have := E.isMinimalExtension.essSurj h
  exact (IsEquivalentExtension.id_left_iff E.ι).2
    ⟨({ } : E.ι.IsEquivalence), inferInstance, inferInstance⟩

/-- A minimal non-degenerate extension of a category with non-trivial Müger centre is strictly
larger than it: `B` is not an extension of itself. -/
theorem not_essSurj (h : ¬ HasTrivialMugerCenter B) (E : MinimalExtension B) : ¬ E.ι.EssSurj :=
  E.isMinimalExtension.not_essSurj h

/-- A modular extension, forgetting the unitary structure, is a minimal non-degenerate
extension, and two of them have the same class exactly when they have the same class in
`MextBraided B`. -/
theorem mk_modularExtension_eq_iff (E₁ E₂ : ModularExtension B) :
    MinimalMext.mk (⟨E₁.carrier, E₁.ι, E₁.isMinimalExtension⟩ : MinimalExtension B) =
        MinimalMext.mk ⟨E₂.carrier, E₂.ι, E₂.isMinimalExtension⟩ ↔
      MextBraided.mk E₁ = MextBraided.mk E₂ :=
  (mk_eq_mk_iff _ _).trans (MextBraidedSanity.mk_eq_mk_iff E₁ E₂).symm

end General

section Models

open VecG groupCohomology

/-- The pointed models of the toric code and of the three fermion category are extensions of
super vector spaces with different classes. -/
theorem mk_toric_ne_mk_threeFermion :
    MinimalMext.mk (⟨toricExtension.carrier, toricExtension.ι,
        toricExtension.isMinimalExtension⟩ : MinimalExtension _) ≠
      MinimalMext.mk ⟨threeFermionExtension.carrier, threeFermionExtension.ι,
        threeFermionExtension.isMinimalExtension⟩ := fun h =>
  MextBraidedSanity.mk_toricExtension_ne_mk_threeFermionExtension
    ((mk_modularExtension_eq_iff _ _).1 h)

/-- Two different extensions with the same class: the three fermion category with its two
embeddings of super vector spaces, which are not isomorphic functors. -/
theorem mk_threeFermion_eq_mk_threeFermionRotated :
    MinimalMext.mk (⟨threeFermionExtension.carrier, threeFermionExtension.ι,
        threeFermionExtension.isMinimalExtension⟩ : MinimalExtension _) =
      MinimalMext.mk ⟨threeFermionRotated.carrier, threeFermionRotated.ι,
        threeFermionRotated.isMinimalExtension⟩ :=
  (mk_modularExtension_eq_iff _ _).2
    MextBraidedSanity.mk_threeFermionExtension_eq_mk_threeFermionRotated.1

/-- Two extensions with the same braided category and different classes: the class remembers
the embedding. -/
theorem mk_cyclicFive_ne_mk_cyclicTen :
    IsBraidedEquivalent ℂ cyclicExtensionFive.carrier cyclicExtensionTen.carrier ∧
      MinimalMext.mk (⟨cyclicExtensionFive.carrier, cyclicExtensionFive.ι,
          cyclicExtensionFive.isMinimalExtension⟩ : MinimalExtension _) ≠
        MinimalMext.mk ⟨cyclicExtensionTen.carrier, cyclicExtensionTen.ι,
          cyclicExtensionTen.isMinimalExtension⟩ :=
  ⟨MextBraidedSanity.mk_cyclicExtensionFive_ne_mk_cyclicExtensionTen.1, fun h =>
    MextBraidedSanity.mk_cyclicExtensionFive_ne_mk_cyclicExtensionTen.2
      ((mk_modularExtension_eq_iff _ _).1 h)⟩

/-- The Drinfeld centre of super vector spaces with its canonical embedding, no unitary
structure being chosen, is an extension of super vector spaces, and has the class of every
modular extension equivalent to it. -/
theorem exists_drinfeldCenter :
    ∃ (h : IsMinimalExtension (DrinfeldCenter.ofBraided SVec.1)) (E : ModularExtension SVec.1),
      MinimalMext.mk (⟨DrinfeldCenter SVec.1, DrinfeldCenter.ofBraided SVec.1, h⟩ :
          MinimalExtension SVec.1) =
        MinimalMext.mk ⟨E.carrier, E.ι, E.isMinimalExtension⟩ := by
  obtain ⟨E, hE⟩ :=
    isMinimalExtension_ofBraided_sVec.exists_modularExtension_isEquivalentExtension
  exact ⟨isMinimalExtension_ofBraided_sVec, E, (mk_eq_mk_iff _ _).2 hE.symm⟩

/-- Super vector spaces, whose Müger centre is not trivial, are not an extension of
themselves. -/
theorem not_exists_id_sVec :
    ¬ ∃ E : MinimalExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))),
      E.ι.EssSurj := fun ⟨E, hE⟩ =>
  not_essSurj (not_hasTrivialMugerCenter_sVec (k := ℂ)) E hE

/-- **The sixteenfold way without unitarity.** Super vector spaces have exactly sixteen
classes of minimal non-degenerate extensions. -/
theorem card_minimalMext_sVec : Nat.card (MinimalMext SVec.1) = 16 := by
  obtain ⟨E, hinj, hsurj⟩ := EquivalentExtensionSanity.exists_sixteen_isEquivalentExtension
  have hbij : Function.Bijective fun i : Fin 16 =>
      MinimalMext.mk (⟨(E i).carrier, (E i).ι, (E i).isMinimalExtension⟩ :
        MinimalExtension SVec.1) := by
    refine ⟨fun i j h => hinj i j ((mk_eq_mk_iff _ _).1 h), fun x => ?_⟩
    obtain ⟨E', rfl⟩ := mk_surjective x
    obtain ⟨i, hi, -⟩ := hsurj E'.carrier E'.ι E'.isMinimalExtension
    exact ⟨i, (mk_eq_mk_iff _ _).2 hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end Models

end TensorCat.MinimalMextSanity
