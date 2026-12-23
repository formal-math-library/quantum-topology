import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.Unitary
import Canon.ModularExtension.Basic

/-!
# Modular extensions: first consequences

* The identity functor of a non-degenerate braided fusion category is a minimal extension, and
  a unitary modular category is a modular extension of itself
  (`TensorCat.ModularExtension.self`).
* For a minimal extension `ι : B ⥤ M`, the transparent objects of `M` lie in the image of `B`;
  a minimal extension of a category with non-trivial Müger centre is strictly larger than it,
  and one of a category with trivial Müger centre is not
  (`TensorCat.IsMinimalExtension.not_essSurj`, `TensorCat.IsMinimalExtension.essSurj`).
* Minimal extensions are stable under braided equivalences on either side
  (`TensorCat.IsMinimalExtension.equivalence_comp`,
  `TensorCat.IsMinimalExtension.comp_equivalence`).
* Replacing the embedding by an isomorphic one, or transporting an extension along a unitary
  braided equivalence, gives an equivalent extension
  (`TensorCat.ModularExtension.equivalent_of_iso`,
  `TensorCat.ModularExtension.equivalent_comp_equivalence`).
* Equivalence of modular extensions is reflexive and transitive; the number of classes of
  simple objects of the extension, the existence of a boson in it, the double braiding
  scalars of its objects against the image of a given object of `B`, and the extension itself
  up to braided equivalence are invariants of its class in `TensorCat.Mext`.
* A super-modular category has a transparent fermion: a transparent object `X` with
  self-braiding `-𝟙`, with `X ⊗ X ≅ 𝟙` and `X` not isomorphic to `𝟙`; so its Müger centre is
  not trivial (`TensorCat.IsSuperModular.not_hasTrivialMugerCenter`).
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

section Minimal

variable (B : Type u₁) [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- The identity functor of a non-degenerate braided fusion category is a minimal
extension. -/
theorem isMinimalExtension_id [IsFusion ℂ B] (h : HasTrivialMugerCenter B) :
    IsMinimalExtension (𝟭 B) where
  isFusion := inferInstance
  hasTrivialMugerCenter := h
  additive := inferInstance
  linear := inferInstance
  full := inferInstance
  faithful := inferInstance
  centralizer_map_mugerCenter := centralizer_map_mugerCenter_id B

variable {B} {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

/-- For a minimal extension `ι : B ⥤ M`, every transparent object of `M` lies in the essential
image of `ι`. -/
theorem IsMinimalExtension.mugerCenter_le_essImage {ι : B ⥤ M} [ι.Braided]
    (h : IsMinimalExtension ι) : mugerCenter M ≤ ι.essImage :=
  TensorCat.mugerCenter_le_essImage ι h.centralizer_map_mugerCenter

/-- For a minimal extension `ι : B ⥤ M`, the image of an object of `B` centralizes the image
of every transparent object of `B`. -/
theorem IsMinimalExtension.centralize_map {ι : B ⥤ M} [ι.Braided]
    (_h : IsMinimalExtension ι) (X : B) {Y : B} (hY : mugerCenter B Y) :
    Centralize (ι.obj X) (ι.obj Y) :=
  Centralize.map ι (((mugerCenter_iff B).1 hY X).symm)

/-- A minimal extension of a category whose Müger centre is not trivial is strictly larger:
the functor is not essentially surjective. -/
theorem IsMinimalExtension.not_essSurj {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι)
    (hB : ¬ HasTrivialMugerCenter B) : ¬ ι.EssSurj := fun _ =>
  have := h.additive
  have := h.full
  have := h.faithful
  hB (HasTrivialMugerCenter.of_essSurj ι h.hasTrivialMugerCenter)

/-- A minimal extension of a category with trivial Müger centre is not larger than the
category: every object of the extension centralizes the image of the Müger centre, whose
objects are direct sums of copies of the unit object, so the functor is essentially
surjective. -/
theorem IsMinimalExtension.essSurj {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι)
    (hB : HasTrivialMugerCenter B) : ι.EssSurj := by
  have := h.isFusion
  have := h.additive
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  refine ⟨fun Y => ?_⟩
  have hY : centralizer ((mugerCenter B).map ι) Y := by
    rintro Z ⟨X, hX, ⟨e⟩⟩
    obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := hB X hX
    have h1 : Centralize (ι.obj b.pt) Y :=
      Centralize.of_isBilimit (b := ι.mapBicone b) (Limits.isBilimitOfPreserves ι hb)
        fun _ => (centralize_unit_left Y).of_iso_left (Functor.Monoidal.εIso ι)
    exact ((h1.of_iso_left (ι.mapIso i.symm)).of_iso_left e).symm
  rw [h.centralizer_map_mugerCenter] at hY
  exact hY

end Minimal

section Transport

/-- A minimal extension precomposed with a braided tensor functor that is an equivalence is a
minimal extension. -/
theorem IsMinimalExtension.equivalence_comp
    {B' : Type u₁} [Category.{v₁} B'] [Preadditive B'] [Linear ℂ B'] [MonoidalCategory B']
    [BraidedCategory B']
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B]
    {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    (E : B' ⥤ B) [E.Braided] [E.IsEquivalence] (hE : IsTensorFunctor ℂ E)
    {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι) : IsMinimalExtension (E ⋙ ι) := by
  have := hE.additive
  have := hE.linear
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  have hmap : (mugerCenter B').map (E ⋙ ι) = (mugerCenter B).map ι := by
    ext Y
    constructor
    · rintro ⟨X', hX', ⟨e⟩⟩
      exact ⟨E.obj X', mugerCenter_map_of_essSurj E hX', ⟨e⟩⟩
    · rintro ⟨X, hX, ⟨e⟩⟩
      refine ⟨E.objPreimage X, mugerCenter_of_map E ?_, ⟨ι.mapIso (E.objObjPreimageIso X) ≪≫ e⟩⟩
      rw [mugerCenter_iff]
      intro Z
      exact ((mugerCenter_iff B).1 hX Z).of_iso_left (E.objObjPreimageIso X).symm
  exact
    { isFusion := h.isFusion
      hasTrivialMugerCenter := h.hasTrivialMugerCenter
      additive := inferInstance
      linear := inferInstance
      full := inferInstance
      faithful := inferInstance
      centralizer_map_mugerCenter := by
        rw [hmap, h.centralizer_map_mugerCenter, Functor.essImage_comp_of_essSurj] }

/-- A minimal extension followed by a braided, additive and linear equivalence is a minimal
extension. -/
theorem IsMinimalExtension.comp_equivalence
    {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M']
    [BraidedCategory M']
    {ι : B ⥤ M} [ι.Braided] (h : IsMinimalExtension ι)
    (F : M ⥤ M') [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    IsMinimalExtension (ι ⋙ F) := by
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  have hF : IsBraidedEquivalent ℂ M M' :=
    ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, inferInstance⟩
  have := h.isFusion
  refine
    { isFusion := hF.isTensorEquivalent.isFusion
      hasTrivialMugerCenter := hF.hasTrivialMugerCenter_iff.1 h.hasTrivialMugerCenter
      additive := inferInstance
      linear := inferInstance
      full := inferInstance
      faithful := inferInstance
      centralizer_map_mugerCenter := ?_ }
  ext Y
  constructor
  · intro hY
    have hX : centralizer ((mugerCenter B).map ι) (F.objPreimage Y) := by
      rintro W ⟨Z, hZ, ⟨i⟩⟩
      apply Centralize.of_map F
      exact (hY (F.obj W) ⟨Z, hZ, ⟨F.mapIso i⟩⟩).of_iso_left (F.objObjPreimageIso Y).symm
    rw [h.centralizer_map_mugerCenter] at hX
    obtain ⟨b, ⟨e⟩⟩ := hX
    exact ⟨b, ⟨F.mapIso e ≪≫ F.objObjPreimageIso Y⟩⟩
  · rintro ⟨b, ⟨e⟩⟩ W ⟨Z, hZ, ⟨i⟩⟩
    have hb : centralizer ((mugerCenter B).map ι) (ι.obj b) := by
      rw [h.centralizer_map_mugerCenter]
      exact ⟨b, ⟨Iso.refl _⟩⟩
    exact ((Centralize.map F (hb (ι.obj Z) ((mugerCenter B).prop_map_obj ι hZ))).of_iso_left
      e).of_iso_right i

/-- A braided functor isomorphic to a minimal extension is a minimal extension. -/
theorem IsMinimalExtension.of_iso
    {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {ι ι' : B ⥤ M} [ι.Braided] [ι'.Braided] (h : IsMinimalExtension ι) (e : ι ≅ ι') :
    IsMinimalExtension ι' := by
  have := h.additive
  have := h.linear
  have := h.full
  have := h.faithful
  have hmap : (mugerCenter B).map ι' = (mugerCenter B).map ι := by
    ext Y
    constructor
    · rintro ⟨X, hX, ⟨i⟩⟩
      exact ⟨X, hX, ⟨e.app X ≪≫ i⟩⟩
    · rintro ⟨X, hX, ⟨i⟩⟩
      exact ⟨X, hX, ⟨(e.app X).symm ≪≫ i⟩⟩
  exact
    { isFusion := h.isFusion
      hasTrivialMugerCenter := h.hasTrivialMugerCenter
      additive := Functor.additive_of_iso e
      linear := Functor.linear_of_iso ℂ e
      full := Functor.Full.of_iso e
      faithful := Functor.Faithful.of_iso e
      centralizer_map_mugerCenter := by
        rw [hmap, h.centralizer_map_mugerCenter, Functor.essImage_eq_of_natIso e] }

end Transport

namespace ModularExtension

section Self

variable (M : Type u) [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [IsFusion ℂ M] [DaggerCategory M] [IsUnitaryModular M]

/-- A unitary modular category is a modular extension of itself, by the identity functor. -/
def self : ModularExtension M where
  carrier := M
  ι := 𝟭 M
  isMinimalExtension := isMinimalExtension_id M IsUnitaryModular.hasTrivialMugerCenter

end Self

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A modular extension of a category whose Müger centre is not trivial is strictly larger:
its embedding is not essentially surjective. -/
theorem not_essSurj_ι (E : ModularExtension B) (h : ¬ HasTrivialMugerCenter B) :
    ¬ E.ι.EssSurj :=
  E.isMinimalExtension.not_essSurj h

/-- A modular extension of a category with trivial Müger centre is not larger than the
category: the embedding is essentially surjective. -/
theorem essSurj_ι_of_hasTrivialMugerCenter (E : ModularExtension B)
    (h : HasTrivialMugerCenter B) : E.ι.EssSurj :=
  E.isMinimalExtension.essSurj h

/-- Every modular extension is equivalent to itself. -/
theorem Equivalent.refl (E : ModularExtension B) : Equivalent E E :=
  ⟨𝟭 E.carrier, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => rfl,
    DaggerCategory.dagger_id _, fun _ _ => DaggerCategory.dagger_id _, E.ι.rightUnitor,
    inferInstance⟩

/-- Equivalence of modular extensions is transitive. -/
theorem Equivalent.trans {E₁ E₂ E₃ : ModularExtension B} (h₁ : Equivalent E₁ E₂)
    (h₂ : Equivalent E₂ E₃) : Equivalent E₁ E₃ := by
  obtain ⟨F, _, _, _, _, hF, hFε, hFμ, e, he⟩ := h₁
  obtain ⟨G, _, _, _, _, hG, hGε, hGμ, e', he'⟩ := h₂
  refine ⟨F ⋙ G, inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_,
    (Functor.associator E₁.ι F G).symm ≪≫ Functor.isoWhiskerRight e G ≪≫ e', ?_⟩
  · intro X Y f
    rw [Functor.comp_map, hF, hG, Functor.comp_map]
  · rw [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_η, DaggerCategory.dagger_comp,
      ← hG, hFε, hGε]
  · intro X Y
    rw [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_δ, DaggerCategory.dagger_comp,
      ← hG, hFμ, hGμ]
  · have : NatTrans.IsMonoidal (Functor.whiskerRight e.hom G) := inferInstance
    change NatTrans.IsMonoidal ((Functor.associator E₁.ι F G).inv ≫
      Functor.whiskerRight e.hom G ≫ e'.hom)
    infer_instance

/-- Replacing the embedding of a modular extension by a monoidally isomorphic braided functor
gives an equivalent modular extension: the equivalence is the identity functor. -/
theorem equivalent_of_iso (E : ModularExtension B) (ι' : B ⥤ E.carrier) [ι'.Braided]
    (e : E.ι ≅ ι') [NatTrans.IsMonoidal e.hom] :
    E.Equivalent ⟨E.carrier, ι', E.isMinimalExtension.of_iso e⟩ :=
  ⟨𝟭 E.carrier, inferInstance, inferInstance, inferInstance, inferInstance, fun _ => rfl,
    DaggerCategory.dagger_id _, fun _ _ => DaggerCategory.dagger_id _,
    E.ι.rightUnitor ≪≫ e, by
      change NatTrans.IsMonoidal (E.ι.rightUnitor.hom ≫ e.hom)
      infer_instance⟩

/-- Transport: a unitary braided equivalence `F` from a modular extension `(M, ι)` to a
unitary modular category `N` makes `(N, ι ⋙ F)` a modular extension equivalent to
`(M, ι)`. -/
theorem equivalent_comp_equivalence (E : ModularExtension B) {N : Type u} [Category.{v} N]
    [Preadditive N] [Linear ℂ N] [MonoidalCategory N] [BraidedCategory N] [IsFusion ℂ N]
    [DaggerCategory N] [IsUnitaryModular N] (F : E.carrier ⥤ N) [F.Braided] [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ]
    (hF : ∀ {X Y : E.carrier} (f : X ⟶ Y),
      F.map (DaggerCategory.dagger f) = DaggerCategory.dagger (F.map f))
    (hε : DaggerCategory.dagger (Functor.LaxMonoidal.ε F) = Functor.OplaxMonoidal.η F)
    (hμ : ∀ X Y : E.carrier,
      DaggerCategory.dagger (Functor.LaxMonoidal.μ F X Y) = Functor.OplaxMonoidal.δ F X Y) :
    E.Equivalent ⟨N, E.ι ⋙ F, E.isMinimalExtension.comp_equivalence F⟩ :=
  ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, hF, hε, hμ, Iso.refl _, by
    change NatTrans.IsMonoidal (𝟙 (E.ι ⋙ F))
    infer_instance⟩

/-- Equivalent modular extensions have the same number of classes of simple objects. -/
theorem Equivalent.rank_eq {E₁ E₂ : ModularExtension B} (h : Equivalent E₁ E₂) :
    rank E₁.carrier = rank E₂.carrier := by
  obtain ⟨F, _, _, _, _, _, _, _⟩ := h
  exact rank_eq_of_equivalence F.asEquivalence

/-- The number of classes of simple objects of an extension depends only on its class in
`TensorCat.Mext`. -/
theorem rank_eq_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) : rank E₁.carrier = rank E₂.carrier := by
  have key : ∀ {a b : ModularExtension B}, Relation.EqvGen Equivalent a b →
      rank a.carrier = rank b.carrier := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact h.rank_eq
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key (Quot.eqvGen_exact h)

/-- Equivalent modular extensions both have, or both lack, a boson: a non-zero object with
trivial self-braiding that is not isomorphic to the unit object. -/
theorem Equivalent.exists_boson_iff {E₁ E₂ : ModularExtension B} (h : Equivalent E₁ E₂) :
    (∃ X : E₁.carrier, (β_ X X).hom = 𝟙 (X ⊗ X) ∧ ¬ Nonempty (X ≅ 𝟙_ _) ∧ 𝟙 X ≠ 0) ↔
      ∃ Y : E₂.carrier, (β_ Y Y).hom = 𝟙 (Y ⊗ Y) ∧ ¬ Nonempty (Y ≅ 𝟙_ _) ∧ 𝟙 Y ≠ 0 := by
  obtain ⟨F, hB, hE, -⟩ := h
  refine ⟨exists_boson_of_braided_equivalence F, ?_⟩
  let _ : F.asEquivalence.functor.Braided := hB
  let _ := inverseBraided F.asEquivalence
  exact exists_boson_of_braided_equivalence F.asEquivalence.inverse

/-- Whether the extension has a boson depends only on its class in `TensorCat.Mext`. -/
theorem exists_boson_iff_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) :
    (∃ X : E₁.carrier, (β_ X X).hom = 𝟙 (X ⊗ X) ∧ ¬ Nonempty (X ≅ 𝟙_ _) ∧ 𝟙 X ≠ 0) ↔
      ∃ Y : E₂.carrier, (β_ Y Y).hom = 𝟙 (Y ⊗ Y) ∧ ¬ Nonempty (Y ≅ 𝟙_ _) ∧ 𝟙 Y ≠ 0 := by
  have key : ∀ {a b : ModularExtension B}, Relation.EqvGen Equivalent a b →
      ((∃ X : a.carrier, (β_ X X).hom = 𝟙 (X ⊗ X) ∧ ¬ Nonempty (X ≅ 𝟙_ _) ∧ 𝟙 X ≠ 0) ↔
        ∃ Y : b.carrier, (β_ Y Y).hom = 𝟙 (Y ⊗ Y) ∧ ¬ Nonempty (Y ≅ 𝟙_ _) ∧ 𝟙 Y ≠ 0) := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact h.exists_boson_iff
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key (Quot.eqvGen_exact h)

/-- Equivalent modular extensions have the same double braiding scalars against the image of
a given object of `B`: one has a non-zero object with double braiding `c₁` with itself and
`c₂` with the image of `Y` exactly when the other has. -/
theorem Equivalent.exists_doubleBraiding_iff {E₁ E₂ : ModularExtension B}
    (h : Equivalent E₁ E₂) (Y : B) (c₁ c₂ : ℂ) :
    (∃ X : E₁.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (E₁.ι.obj Y)).hom ≫ (β_ (E₁.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ E₁.ι.obj Y)) ↔
      ∃ X : E₂.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (E₂.ι.obj Y)).hom ≫ (β_ (E₂.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ E₂.ι.obj Y) := by
  obtain ⟨F, _, _, _, _, -, -, -, e, -⟩ := h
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

/-- The double braiding scalars of an extension against the image of a given object of `B`
depend only on its class in `TensorCat.Mext`. -/
theorem exists_doubleBraiding_iff_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) (Y : B) (c₁ c₂ : ℂ) :
    (∃ X : E₁.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (E₁.ι.obj Y)).hom ≫ (β_ (E₁.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ E₁.ι.obj Y)) ↔
      ∃ X : E₂.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
        (β_ X (E₂.ι.obj Y)).hom ≫ (β_ (E₂.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ E₂.ι.obj Y) := by
  have key : ∀ {a b : ModularExtension B}, Relation.EqvGen Equivalent a b →
      ((∃ X : a.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
          (β_ X (a.ι.obj Y)).hom ≫ (β_ (a.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ a.ι.obj Y)) ↔
        ∃ X : b.carrier, 𝟙 X ≠ 0 ∧ (β_ X X).hom ≫ (β_ X X).hom = c₁ • 𝟙 (X ⊗ X) ∧
          (β_ X (b.ι.obj Y)).hom ≫ (β_ (b.ι.obj Y) X).hom = c₂ • 𝟙 (X ⊗ b.ι.obj Y)) := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact h.exists_doubleBraiding_iff Y c₁ c₂
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key (Quot.eqvGen_exact h)

/-- The underlying braided category of an extension depends only on its class in
`TensorCat.Mext`, up to braided equivalence. -/
theorem isBraidedEquivalent_of_mk_eq {E₁ E₂ : ModularExtension B}
    (h : Mext.mk E₁ = Mext.mk E₂) : IsBraidedEquivalent ℂ E₁.carrier E₂.carrier := by
  have key : ∀ {a b : ModularExtension B}, Relation.EqvGen Equivalent a b →
      IsBraidedEquivalent ℂ a.carrier b.carrier := by
    intro a b hab
    induction hab with
    | rel _ _ h =>
      obtain ⟨F, hF, hEq, hAdd, hLin, -⟩ := h
      exact ⟨F, hF, IsTensorFunctor.of_isEquivalence F, hEq⟩
    | refl _ => exact IsBraidedEquivalent.refl ℂ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key (Quot.eqvGen_exact h)

end ModularExtension

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- An object of a braided linear category isomorphic to one with self-braiding `-𝟙` has
self-braiding `-𝟙`. -/
theorem braiding_self_eq_neg_id_of_iso {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C] {X Y : C} (e : X ≅ Y)
    (h : (β_ Y Y).hom = -𝟙 _) : (β_ X X).hom = -𝟙 _ := by
  have h1 : (β_ X X).hom = (e.hom ⊗ₘ e.hom) ≫ (β_ Y Y).hom ≫ (e.inv ⊗ₘ e.inv) := by
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom, e.hom_inv_id,
      tensorHom_id, id_whiskerRight, Category.comp_id]
  rw [h1, h, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
    tensorHom_comp_tensorHom, e.hom_inv_id, tensorHom_id, id_whiskerRight]

/-- A super-modular category has a transparent fermion: a transparent object `X` whose
self-braiding is `-𝟙`, with `X ⊗ X ≅ 𝟙` and `X` not isomorphic to the unit object. -/
theorem IsSuperModular.exists_fermion (h : IsSuperModular B θ) :
    ∃ X : B, mugerCenter B X ∧ (β_ X X).hom = -𝟙 (X ⊗ X) ∧ Nonempty (X ⊗ X ≅ 𝟙_ B) ∧
      ¬ Nonempty (X ≅ 𝟙_ B) := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h.2.2
  let X' : (mugerCenter B).FullSubcategory := F.objPreimage SVec.fermion
  let e : F.obj X' ≅ SVec.fermion := F.objObjPreimageIso SVec.fermion
  have h1 : (β_ (F.obj X') (F.obj X')).hom = -𝟙 _ :=
    braiding_self_eq_neg_id_of_iso e SVec.braiding_fermion_fermion
  have h2 : (β_ X' X').hom = -𝟙 _ := braiding_self_eq_neg_id_of_map (k := ℂ) F h1
  refine ⟨X'.obj, X'.property, ?_, ?_, ?_⟩
  · have h3 := congrArg (mugerCenter B).ι.map h2
    rw [Functor.map_neg, CategoryTheory.Functor.map_id] at h3
    exact h3
  · obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
    let i : F.obj (X' ⊗ X') ≅ F.obj (𝟙_ _) :=
      (Functor.Monoidal.μIso F X' X').symm ≪≫ (e ⊗ᵢ e) ≪≫ t ≪≫ Functor.Monoidal.εIso F
    exact ⟨(mugerCenter B).ι.mapIso (F.preimageIso i)⟩
  · rintro ⟨j⟩
    let j' : X' ≅ 𝟙_ _ := (mugerCenter B).ι.preimageIso j
    exact SVec.not_nonempty_fermion_iso_unit
      ⟨e.symm ≪≫ F.mapIso j' ≪≫ (Functor.Monoidal.εIso F).symm⟩

/-- A super-modular category does not have trivial Müger centre: its transparent fermion is
not a direct sum of copies of the unit object, on which the self-braiding of a summand is the
identity. -/
theorem IsSuperModular.not_hasTrivialMugerCenter (h : IsSuperModular B θ) :
    ¬ HasTrivialMugerCenter B := by
  intro ht
  obtain ⟨X, hX, hβ, ⟨t⟩, -⟩ := h.exists_fermion
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := ht X hX
  have : MonoidalPreadditive B := IsMultitensor.monoidalPreadditiveB ℂ
  have hunit : 𝟙 (𝟙_ B) ≠ 0 := by
    have : Simple (𝟙_ B) := IsFusion.simple_unit ℂ B
    exact id_nonzero _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 𝟙 b.pt = 0 := by rw [← Limits.IsBilimit.total hb]; simp
    have hX0 : 𝟙 X = 0 := by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, Limits.comp_zero, Limits.zero_comp]
    apply hunit
    rw [← t.inv_hom_id, ← Category.id_comp t.hom, ← id_tensorHom_id, hX0,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  · let i : Fin n := ⟨0, hn⟩
    let s : 𝟙_ B ⟶ X := b.ι i ≫ e.inv
    let r : X ⟶ 𝟙_ B := e.hom ≫ b.π i
    have hsr : s ≫ r = 𝟙 _ := by simp [s, r]
    have h1 : (s ⊗ₘ s) ≫ (β_ X X).hom = (β_ (𝟙_ B) (𝟙_ B)).hom ≫ (s ⊗ₘ s) :=
      BraidedCategory.braiding_naturality s s
    have h2 : (β_ (𝟙_ B) (𝟙_ B)).hom = 𝟙 _ := by
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    rw [hβ, h2, Category.id_comp, Preadditive.comp_neg, Category.comp_id] at h1
    have h3 : (s ⊗ₘ s) ≫ (r ⊗ₘ r) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom, hsr, id_tensorHom_id]
    have hs : s ⊗ₘ s = 0 := by
      have h5 : (2 : ℂ) • (s ⊗ₘ s) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h5).resolve_left two_ne_zero
    apply hunit
    rw [← (λ_ (𝟙_ B)).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ B)).hom, ← h3, hs,
      Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]

/-- A super-modular category with its ribbon structure is pre-modular. -/
theorem IsSuperModular.isPremodular (h : IsSuperModular B θ) : IsPremodular ℂ θ :=
  h.1

/-- The ribbon structure of a super-modular category is a ribbon structure. -/
theorem IsSuperModular.isRibbon (h : IsSuperModular B θ) : IsRibbon θ :=
  h.1.2

/-- The ribbon structure of a super-modular category is the identity on the unit object. -/
theorem IsSuperModular.twist_app_tensorUnit (h : IsSuperModular B θ) :
    θ.hom.app (𝟙_ B) = 𝟙 (𝟙_ B) :=
  h.isRibbon.1.app_unit

end SuperModular

end TensorCat
