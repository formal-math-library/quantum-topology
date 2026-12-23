import Canon.ModularExtension.MextBraided
import Canon.ModularExtension.Basic.Sanity
import Canon.ModularExtension.EquivalentExtension.Sanity

/-!
# Tests for modular extensions up to braided equivalence

* Two modular extensions have the same class exactly when they are equivalent extensions,
  that is, in the form of the source, when a braided monoidal equivalence carries one
  embedding to the other up to a monoidal natural isomorphism; this relation is an equivalence
  relation, and every class is the class of a modular extension.
* The class determines the underlying braided category up to braided equivalence and the
  number of classes of simple objects. It holds more: the pointed modular category of the
  cyclic group of order `25` gives two classes of extensions of the cyclic group of order `5`.
* The set `TensorCat.Mext B` of classes for unitary equivalences maps onto `MextBraided B`,
  class to class; for super vector spaces this map is a bijection.
* Super vector spaces: the toric code and the three fermion category have different classes,
  the two embeddings of super vector spaces in the three fermion category have the same
  class, and there are exactly sixteen classes.
* A unitary modular category has the class of itself.
-/

namespace TensorCat.MextBraidedSanity

open CategoryTheory MonoidalCategory ModularExtensionSanity

universe v u

section General

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The relation between modular extensions of `B` is an equivalence relation. -/
theorem equivalence_isEquivalentExtension :
    Equivalence fun E₁ E₂ : ModularExtension B => IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨fun E => IsEquivalentExtension.refl E.ι, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Two modular extensions have the same class exactly when they are equivalent
extensions. -/
theorem mk_eq_mk_iff (E₁ E₂ : ModularExtension B) :
    MextBraided.mk E₁ = MextBraided.mk E₂ ↔ IsEquivalentExtension E₁.ι E₂.ι :=
  ⟨fun h => equivalence_isEquivalentExtension.eqvGen_iff.1
    (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

/-- The form of the source: two modular extensions `(M, ι)` and `(M', ι')` have the same class
exactly when there are a braided monoidal functor `F : M ⥤ M'` that is an equivalence of
categories and a monoidal natural isomorphism `ι ⋙ F ≅ ι'`. -/
theorem mk_eq_mk_iff_exists_braided_equivalence (E₁ E₂ : ModularExtension B) :
    MextBraided.mk E₁ = MextBraided.mk E₂ ↔
      ∃ (F : E₁.carrier ⥤ E₂.carrier) (_ : F.Braided),
        F.IsEquivalence ∧ ∃ e : E₁.ι ⋙ F ≅ E₂.ι, NatTrans.IsMonoidal e.hom :=
  (mk_eq_mk_iff E₁ E₂).trans
    (ModularExtension.isEquivalentExtension_iff_exists_braided_equivalence E₁ E₂)

/-- Every element of `MextBraided B` is the class of a modular extension. -/
theorem mk_surjective :
    Function.Surjective (MextBraided.mk : ModularExtension B → MextBraided B) :=
  Quot.mk_surjective

/-- The underlying braided category of an extension, up to braided equivalence, and its number
of classes of simple objects depend only on the class of the extension. -/
theorem isBraidedEquivalent_and_rank_eq_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : MextBraided.mk E₁ = MextBraided.mk E₂) :
    IsBraidedEquivalent ℂ E₁.carrier E₂.carrier ∧ rank E₁.carrier = rank E₂.carrier :=
  ⟨((mk_eq_mk_iff E₁ E₂).1 h).isBraidedEquivalent, ((mk_eq_mk_iff E₁ E₂).1 h).rank_eq⟩

/-- An extension with an isomorphic embedding, and an extension carried along a braided
equivalence, have the class of the extension. -/
theorem mk_eq_mk_of_iso_of_equivalence (E : ModularExtension B) :
    (∀ (ι' : B ⥤ E.carrier) [ι'.Braided] (h : IsMinimalExtension ι') (e : E.ι ≅ ι')
        [NatTrans.IsMonoidal e.hom],
        MextBraided.mk E = MextBraided.mk ⟨E.carrier, ι', h⟩) ∧
      ∀ E' : ModularExtension B, (∃ (F : E.carrier ⥤ E'.carrier) (_ : F.Braided),
        F.IsEquivalence ∧ ∃ e : E.ι ⋙ F ≅ E'.ι, NatTrans.IsMonoidal e.hom) →
        MextBraided.mk E = MextBraided.mk E' :=
  ⟨fun ι' _ h e _ => (mk_eq_mk_iff E ⟨E.carrier, ι', h⟩).2 (IsEquivalentExtension.of_iso e),
    fun E' h => (mk_eq_mk_iff_exists_braided_equivalence E E').2 h⟩

/-- The classes for unitary equivalences map onto the classes for braided equivalences: there
is a surjection from `Mext B` that sends the class of each modular extension to its class. -/
theorem exists_surjective_mext :
    ∃ f : Mext B → MextBraided B, Function.Surjective f ∧
      ∀ E : ModularExtension B, f (Mext.mk E) = MextBraided.mk E := by
  refine ⟨Quot.lift MextBraided.mk fun E₁ E₂ h => (mk_eq_mk_iff E₁ E₂).2 h.isEquivalentExtension,
    fun x => ?_, fun E => rfl⟩
  obtain ⟨E, rfl⟩ := mk_surjective x
  exact ⟨Mext.mk E, rfl⟩

/-- A unitary modular category has the class of itself, so that `MextBraided B` is not empty,
and every modular extension of it has this class. -/
theorem mk_eq_mk_self [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryModular B]
    (E : ModularExtension B) : MextBraided.mk E = MextBraided.mk (ModularExtension.self B) := by
  refine ((mk_eq_mk_iff _ _).2 ?_).symm
  exact (EquivalentExtensionSanity.isEquivalentExtension_id_ι_iff E).2
    IsUnitaryModular.hasTrivialMugerCenter

/-- Modular extensions with the same class have the same double braiding scalars against the
image of a given object of `B`: the class compares the embeddings, not only the underlying
braided categories. -/
theorem exists_doubleBraiding_iff_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : MextBraided.mk E₁ = MextBraided.mk E₂) (Y : B) (c₁ c₂ : ℂ) :
    (∃ X : E₁.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (E₁.ι.obj Y)).hom ≫ (β_ (E₁.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ E₁.ι.obj Y)) ↔
      ∃ X : E₂.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (E₂.ι.obj Y)).hom ≫ (β_ (E₂.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ E₂.ι.obj Y) :=
  ((mk_eq_mk_iff E₁ E₂).1 h).exists_doubleBraiding_iff Y c₁ c₂

end General

section Models

open VecG groupCohomology

/-- The toric code and the three fermion category, two modular extensions of the pointed
model of super vector spaces with four simple objects each, have different classes: their
underlying braided categories are not equivalent. -/
theorem mk_toricExtension_ne_mk_threeFermionExtension :
    MextBraided.mk toricExtension ≠ MextBraided.mk threeFermionExtension := fun h => by
  obtain ⟨F, hF, hEq, -⟩ := (mk_eq_mk_iff _ _).1 h
  exact @not_braided_equivalence_toric_threeFermion ℂ _ two_ne_zero F hF hEq

/-- Two different modular extensions with the same class: the three fermion category with its
two embeddings of super vector spaces, along the diagonal and along the first factor, which
are not isomorphic functors. -/
theorem mk_threeFermionExtension_eq_mk_threeFermionRotated :
    MextBraided.mk threeFermionExtension = MextBraided.mk threeFermionRotated ∧
      ¬ Nonempty (threeFermionExtension.ι ≅ threeFermionRotated.ι) :=
  ⟨(mk_eq_mk_iff _ _).2 equivalent_threeFermionExtension_threeFermionRotated.isEquivalentExtension,
    ι_threeFermionRotated.2.2⟩

/-- Two modular extensions with the same underlying braided category and different classes:
the pointed modular category of the cyclic group of order `25`, as an extension of the cyclic
group of order `5` along `j ↦ 5 j` and along `j ↦ 10 j`. -/
theorem mk_cyclicExtensionFive_ne_mk_cyclicExtensionTen :
    IsBraidedEquivalent ℂ cyclicExtensionFive.carrier cyclicExtensionTen.carrier ∧
      MextBraided.mk cyclicExtensionFive ≠ MextBraided.mk cyclicExtensionTen :=
  ⟨cyclicExtension_data.2.2.2.2.2, fun h => not_exists_doubleBraiding_rep5To25_two
    ((exists_doubleBraiding_iff_of_mk_eq h (single ℂ _ (Multiplicative.ofAdd 1))
      ((zeta25 ^ 2 : ℂˣ) : ℂ) ((zeta25 ^ 10 : ℂˣ) : ℂ)).1 exists_doubleBraiding_rep5To25_one)⟩

/-- For super vector spaces the classes for braided equivalences are the classes for unitary
equivalences: two modular extensions of `sVec` have the same class in `MextBraided` exactly
when they have the same class in `Mext`. -/
theorem mk_eq_mk_iff_mext_sVec (E₁ E₂ : ModularExtension SVec.1) :
    MextBraided.mk E₁ = MextBraided.mk E₂ ↔ Mext.mk E₁ = Mext.mk E₂ :=
  (mk_eq_mk_iff E₁ E₂).trans (ModularExtension.isEquivalentExtension_iff_mk_eq E₁ E₂)

/-- **The sixteenfold way.** Super vector spaces have exactly sixteen classes of modular
extensions. -/
theorem card_mextBraided_sVec : Nat.card (MextBraided SVec.1) = 16 := by
  obtain ⟨E, hinj, hsurj⟩ := EquivalentExtensionSanity.exists_sixteen_isEquivalentExtension
  have hbij : Function.Bijective fun i : Fin 16 => MextBraided.mk (E i) := by
    refine ⟨fun i j h => hinj i j ((mk_eq_mk_iff _ _).1 h), fun x => ?_⟩
    obtain ⟨E', rfl⟩ := mk_surjective x
    obtain ⟨i, hi, -⟩ := hsurj E'.carrier E'.ι E'.isMinimalExtension
    exact ⟨i, (mk_eq_mk_iff _ _).2 hi⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

end Models

end TensorCat.MextBraidedSanity
