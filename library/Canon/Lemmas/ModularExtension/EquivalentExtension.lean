import Canon.Lemmas.ModularExtension.Basic
import Canon.ModularExtension.EquivalentExtension

/-!
# Equivalence of extensions: first properties

* Equivalence of extensions is reflexive, symmetric and transitive
  (`TensorCat.IsEquivalentExtension.refl`, `TensorCat.IsEquivalentExtension.symm`,
  `TensorCat.IsEquivalentExtension.trans`); it holds between a braided functor and a
  monoidally isomorphic one, and between `ι` and `ι ⋙ F` for a linear braided equivalence
  `F`; it is preserved by precomposing both embeddings with a braided functor.
* Equivalent extensions have braided equivalent targets, the same number of classes of simple
  objects, the same double braiding scalars against the image of a given object, and one
  is essentially surjective, or a minimal extension, exactly when the other is.
* An extension is equivalent to the identity functor exactly when it is a linear equivalence.
* Equivalent modular extensions, and modular extensions with the same class in
  `TensorCat.Mext`, are equivalent extensions.
-/

universe v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace IsEquivalentExtension

section General

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v₄} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P]

/-- Every extension is equivalent to itself. -/
theorem refl (ι : B ⥤ M) [ι.Braided] : IsEquivalentExtension ι ι :=
  ⟨𝟭 M, inferInstance, inferInstance, inferInstance, inferInstance, ι.rightUnitor,
    inferInstance⟩

/-- Two braided functors into the same category that are isomorphic by a monoidal natural
isomorphism are equivalent extensions: the equivalence is the identity functor. -/
theorem of_iso {ι ι' : B ⥤ M} [ι.Braided] [ι'.Braided] (e : ι ≅ ι')
    [NatTrans.IsMonoidal e.hom] : IsEquivalentExtension ι ι' :=
  ⟨𝟭 M, inferInstance, inferInstance, inferInstance, inferInstance, ι.rightUnitor ≪≫ e, by
    change NatTrans.IsMonoidal (ι.rightUnitor.hom ≫ e.hom)
    infer_instance⟩

/-- An extension `(M, ι)` followed by a linear braided equivalence `F : M ⥤ N` is an
extension `(N, ι ⋙ F)` equivalent to it. -/
theorem comp_equivalence (ι : B ⥤ M) [ι.Braided] (F : M ⥤ N) [F.Braided] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ] : IsEquivalentExtension ι (ι ⋙ F) :=
  ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, Iso.refl _, by
    change NatTrans.IsMonoidal (𝟙 (ι ⋙ F))
    infer_instance⟩

/-- Equivalence of extensions is transitive. -/
theorem trans {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided] {ι'' : B ⥤ P} [ι''.Braided]
    (h₁ : IsEquivalentExtension ι ι') (h₂ : IsEquivalentExtension ι' ι'') :
    IsEquivalentExtension ι ι'' := by
  obtain ⟨F, _, _, _, _, e, he⟩ := h₁
  obtain ⟨G, _, _, _, _, e', he'⟩ := h₂
  refine ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance,
    (Functor.associator ι F G).symm ≪≫ Functor.isoWhiskerRight e G ≪≫ e', ?_⟩
  have : NatTrans.IsMonoidal (Functor.whiskerRight e.hom G) := inferInstance
  change NatTrans.IsMonoidal ((Functor.associator ι F G).inv ≫
    Functor.whiskerRight e.hom G ≫ e'.hom)
  infer_instance

/-- Equivalence of extensions is symmetric: the inverse of a linear braided equivalence is
one, and carries the second embedding back to the first. -/
theorem symm {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : IsEquivalentExtension ι' ι := by
  obtain ⟨F, hF, hEq, hAdd, hLin, e, he⟩ := h
  let a : M ≌ N := F.asEquivalence
  let _ : a.functor.Braided := hF
  let _ : a.inverse.Braided := inverseBraided a
  have : a.functor.Additive := hAdd
  have : a.functor.Linear ℂ := hLin
  have : a.IsMonoidal := isMonoidal_inverseMonoidal a
  have hu : NatTrans.IsMonoidal a.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal a.unit)
  have hu' : NatTrans.IsMonoidal a.unitIso.inv := inferInstance
  let e₀ : ι ⋙ a.functor ≅ ι' := e
  have he₀ : NatTrans.IsMonoidal e₀.hom := he
  have he₁ : NatTrans.IsMonoidal e₀.inv := inferInstance
  refine ⟨a.inverse, inferInstance, inferInstance, inferInstance, inferInstance,
    Functor.isoWhiskerRight e₀.symm a.inverse ≪≫ Functor.associator ι a.functor a.inverse ≪≫
      Functor.isoWhiskerLeft ι a.unitIso.symm ≪≫ ι.rightUnitor, ?_⟩
  have h1 : NatTrans.IsMonoidal (Functor.whiskerRight e₀.inv a.inverse) := inferInstance
  have h2 : NatTrans.IsMonoidal (Functor.whiskerLeft ι a.unitIso.inv) := inferInstance
  change NatTrans.IsMonoidal (Functor.whiskerRight e₀.inv a.inverse ≫
    (Functor.associator ι a.functor a.inverse).hom ≫ Functor.whiskerLeft ι a.unitIso.inv ≫
      ι.rightUnitor.hom)
  infer_instance

/-- Equivalent extensions have braided equivalent targets. -/
theorem isBraidedEquivalent {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : IsBraidedEquivalent ℂ M N := by
  obtain ⟨F, hF, hEq, hAdd, hLin, -⟩ := h
  exact ⟨F, hF, IsTensorFunctor.of_isEquivalence F, hEq⟩

/-- Equivalent extensions have the same number of classes of simple objects. -/
theorem rank_eq {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : rank M = rank N := by
  obtain ⟨F, _, _, _, _, -⟩ := h
  exact rank_eq_of_equivalence F.asEquivalence

/-- Precomposing the embeddings of two equivalent extensions of `B` with a braided functor
into `B` gives equivalent extensions. -/
theorem precomp {B' : Type u₄} [Category.{v₄} B'] [MonoidalCategory B'] [BraidedCategory B']
    (φ : B' ⥤ B) [φ.Braided] {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') : IsEquivalentExtension (φ ⋙ ι) (φ ⋙ ι') := by
  obtain ⟨F, hF, hEq, hAdd, hLin, e, he⟩ := h
  refine ⟨F, hF, hEq, hAdd, hLin, Functor.associator φ ι F ≪≫ Functor.isoWhiskerLeft φ e, ?_⟩
  change NatTrans.IsMonoidal ((Functor.associator φ ι F).hom ≫ Functor.whiskerLeft φ e.hom)
  infer_instance

/-- If one of two equivalent extensions is essentially surjective, so is the other. -/
theorem essSurj {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') (hι : ι.EssSurj) : ι'.EssSurj := by
  obtain ⟨F, _, _, _, _, e, -⟩ := h
  exact Functor.essSurj_of_iso e

/-- Equivalent extensions have the same double braiding scalars against the image of a given
object of `B`: one has a non-zero object with double braiding `c₁` with itself and `c₂` with
the image of `Y` exactly when the other has. -/
theorem exists_doubleBraiding_iff {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') (Y : B) (c₁ c₂ : ℂ) :
    (∃ X : M, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (ι.obj Y)).hom ≫ (β_ (ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ ι.obj Y)) ↔
      ∃ X : N, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (ι'.obj Y)).hom ≫ (β_ (ι'.obj Y) X).hom = c₂ • 𝟙 (X ⊗ ι'.obj Y) := by
  obtain ⟨F, _, _, _, _, e, -⟩ := h
  constructor
  · rintro ⟨X, hX, h1, h2⟩
    refine ⟨F.obj X, fun h0 => ?_, doubleBraiding_map_eq_smul F h1,
      doubleBraiding_eq_smul_of_iso (Iso.refl _) (e.app Y) (doubleBraiding_map_eq_smul F h2)⟩
    rw [← F.map_id] at h0
    exact hX (F.map_injective (h0.trans (F.map_zero _ _).symm))
  · rintro ⟨X', hX', h1, h2⟩
    have i : F.obj (F.objPreimage X') ≅ X' := F.objObjPreimageIso X'
    refine ⟨F.objPreimage X', fun h0 => hX' ?_,
      doubleBraiding_eq_smul_of_map F (doubleBraiding_eq_smul_of_iso i.symm i.symm h1),
      doubleBraiding_eq_smul_of_map F
        (doubleBraiding_eq_smul_of_iso i.symm (e.app Y).symm h2)⟩
    rw [← cancel_epi i.hom, Category.comp_id, Limits.comp_zero, ← Category.id_comp i.hom,
      ← F.map_id, h0, F.map_zero, Limits.zero_comp]

end General

section Linear

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]

/-- An extension equivalent to a minimal extension is a minimal extension. -/
theorem isMinimalExtension {ι : B ⥤ M} [ι.Braided] {ι' : B ⥤ N} [ι'.Braided]
    (h : IsEquivalentExtension ι ι') (hι : IsMinimalExtension ι) : IsMinimalExtension ι' := by
  obtain ⟨F, _, _, _, _, e, -⟩ := h
  exact (hι.comp_equivalence F).of_iso e

/-- A braided functor from `B` is an extension equivalent to the identity functor of `B`
exactly when it is a linear equivalence of categories. -/
theorem id_left_iff (ι' : B ⥤ N) [ι'.Braided] :
    IsEquivalentExtension (𝟭 B) ι' ↔ ι'.IsEquivalence ∧ ι'.Additive ∧ ι'.Linear ℂ := by
  constructor
  · rintro ⟨F, _, _, _, _, e, -⟩
    have e' : F ≅ ι' := F.leftUnitor.symm ≪≫ e
    exact ⟨Functor.isEquivalence_of_iso e', Functor.additive_of_iso e',
      Functor.linear_of_iso ℂ e'⟩
  · rintro ⟨_, _, _⟩
    exact ⟨ι', inferInstance, inferInstance, inferInstance, inferInstance, ι'.leftUnitor,
      inferInstance⟩

end Linear

end IsEquivalentExtension

section Modular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- Equivalent modular extensions are equivalent extensions: the unitary braided equivalence
is forgotten to a braided equivalence. -/
theorem ModularExtension.Equivalent.isEquivalentExtension {E₁ E₂ : ModularExtension B}
    (h : E₁.Equivalent E₂) : IsEquivalentExtension E₁.ι E₂.ι := by
  obtain ⟨F, hF, hEq, hAdd, hLin, -, -, -, e, he⟩ := h
  exact ⟨F, hF, hEq, hAdd, hLin, e, he⟩

/-- Modular extensions with the same class in `TensorCat.Mext` are equivalent extensions. -/
theorem ModularExtension.isEquivalentExtension_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) : IsEquivalentExtension E₁.ι E₂.ι := by
  have key : ∀ {a b : ModularExtension B}, Relation.EqvGen ModularExtension.Equivalent a b →
      IsEquivalentExtension a.ι b.ι := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact h.isEquivalentExtension
    | refl _ => exact IsEquivalentExtension.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key (Quot.eqvGen_exact h)

end Modular

end TensorCat
