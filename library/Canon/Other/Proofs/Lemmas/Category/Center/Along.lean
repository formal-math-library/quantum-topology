import Canon.Other.Proofs.Category.Center.Basic
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Descent
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Central objects along a monoidal functor which generates

Let `b : E ⥤ P` be a monoidal functor along which transformations between the members of a class
of endofunctors of `P`, containing the identity and closed under tensoring, are given, by
families respecting a family `W` of morphisms between values, such as balancings. A half-braiding
in `E` which crosses the morphisms in `W` extends along `b` to a half-braiding in `P`, so `b`
induces a braided functor to the Drinfeld centre of `P` from the central objects crossing `W`.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v₁ u u₁

variable {E : Type u} [Category.{v} E] [MonoidalCategory E]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {b : E ⥤ P} [b.Monoidal]
  {W : ∀ ⦃x y : E⦄, (b.obj x ⟶ b.obj y) → Prop}
  {S : ObjectProperty (P ⥤ P)} (hS : ExtendsAlong b W S) (hid : S (𝟭 P))

namespace ExtendsAlong

/-- The half-braiding of a central object, on values of a monoidal functor. -/
def crossingAlong (b : E ⥤ P) [b.Monoidal] (Z : DrinfeldCenter E) (y : E) :
    b.obj Z.1 ⊗ b.obj y ≅ b.obj y ⊗ b.obj Z.1 :=
  Functor.Monoidal.μIso b Z.1 y ≪≫ b.mapIso (Z.2.β y) ≪≫ (Functor.Monoidal.μIso b y Z.1).symm

/-- The crossing on values is natural in the object crossed. -/
theorem crossingAlong_naturality (Z : DrinfeldCenter E) {y y' : E} (g : y ⟶ y') :
    b.obj Z.1 ◁ b.map g ≫ (crossingAlong b Z y').hom =
      (crossingAlong b Z y).hom ≫ b.map g ▷ b.obj Z.1 := by
  simp only [crossingAlong, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc]
  rw [μ_natural_right_assoc, ← b.map_comp_assoc, Z.2.naturality, b.map_comp_assoc, δ_natural_left]

/-- The crossing on values past a tensor product of central objects is the composite crossing. -/
theorem crossingAlong_tensor (Z Z' : DrinfeldCenter E) (y : E) :
    μ b Z.1 Z'.1 ▷ b.obj y ≫ (crossingAlong b (Z ⊗ Z') y).hom =
      ((α_ _ _ _).hom ≫ b.obj Z.1 ◁ (crossingAlong b Z' y).hom ≫ (α_ _ _ _).inv ≫
        (crossingAlong b Z y).hom ▷ b.obj Z'.1 ≫ (α_ _ _ _).hom) ≫
          b.obj y ◁ μ b Z.1 Z'.1 := by
  simp only [crossingAlong, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.Monoidal.μIso_inv, DrinfeldCenter.tensor_β, DrinfeldCenter.tensor_fst,
    whiskerLeftIso_hom, whiskerRightIso_hom, Functor.map_comp, Category.assoc, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  simp

/-- The crossing on values of the unit is that of the unit. -/
theorem crossingAlong_unit (y : E) :
    ε b ▷ b.obj y ≫ (crossingAlong b (𝟙_ (DrinfeldCenter E)) y).hom =
      ((λ_ (b.obj y)).hom ≫ (ρ_ (b.obj y)).inv) ≫ b.obj y ◁ ε b := by
  simp [crossingAlong]

variable (W) in
/-- The central objects whose crossing on values respects the morphisms in `W`. -/
def Crosses : ObjectProperty (DrinfeldCenter E) := fun Z ↦ ∀ ⦃x y : E⦄ (w : b.obj x ⟶ b.obj y),
  W w → b.obj Z.1 ◁ w ≫ (crossingAlong b Z y).hom = (crossingAlong b Z x).hom ≫ w ▷ b.obj Z.1

/-- Every central object crosses the empty family. -/
theorem crosses_none (Z : DrinfeldCenter E) : Crosses (b := b) (fun _ _ _ ↦ False) Z :=
  fun _ _ _ h ↦ h.elim

omit [b.Monoidal] in
/-- A crossing conjugate to one that respects a morphism respects it. -/
theorem crosses_conj {X Y p q : P} (m : p ≅ q) (w : X ⟶ Y) {κX : q ⊗ X ⟶ X ⊗ q}
    {κY : q ⊗ Y ⟶ Y ⊗ q} {κX' : p ⊗ X ⟶ X ⊗ p} {κY' : p ⊗ Y ⟶ Y ⊗ p}
    (hX : m.hom ▷ X ≫ κX = κX' ≫ X ◁ m.hom) (hY : m.hom ▷ Y ≫ κY = κY' ≫ Y ◁ m.hom)
    (h : p ◁ w ≫ κY' = κX' ≫ w ▷ p) : q ◁ w ≫ κY = κX ≫ w ▷ q := by
  rw [← cancel_epi (m.hom ▷ X), ← whisker_exchange_assoc, hY, reassoc_of% h, ← whisker_exchange,
    reassoc_of% hX]

instance isMonoidal_crosses : (Crosses (b := b) W).IsMonoidal where
  prop_unit x y w _ := crosses_conj (Functor.Monoidal.εIso b) w (crossingAlong_unit x)
    (crossingAlong_unit y) (by simp)
  prop_tensor Z Z' hZ hZ' x y w hw := by
    have h := hZ w hw
    have h' := hZ' w hw
    refine crosses_conj (Functor.Monoidal.μIso b Z.1 Z'.1) w (crossingAlong_tensor Z Z' x)
      (crossingAlong_tensor Z Z' y) ?_
    simp only [Category.assoc]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h',
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, associator_naturality_left]

include hS hid

/-- A half-braiding extends from the values. -/
theorem exists_crossing (Z : (Crosses (b := b) W).FullSubcategory) :
    ∃ h : tensorLeft (b.obj Z.obj.1) ≅ tensorRight (b.obj Z.obj.1),
      ∀ y, h.hom.app (b.obj y) = (crossingAlong b Z.obj y).hom :=
  hS.exists_natIso (G := tensorLeft (b.obj Z.obj.1)) (G' := tensorRight (b.obj Z.obj.1))
    (hS.comp_tensorLeft _ hid) (hS.comp_tensorRight _ hid)
    (NatIso.ofComponents (fun y ↦ crossingAlong b Z.obj y)
      fun g ↦ crossingAlong_naturality Z.obj g)
    fun _ _ w hw ↦ Z.property w hw

/-- The extended half-braiding. -/
noncomputable def crossing (Z : (Crosses (b := b) W).FullSubcategory) :
    tensorLeft (b.obj Z.obj.1) ≅ tensorRight (b.obj Z.obj.1) :=
  (hS.exists_crossing hid Z).choose

/-- On values the extended half-braiding is the image of the given one. -/
theorem crossing_app (Z : (Crosses (b := b) W).FullSubcategory) (y : E) :
    (hS.crossing hid Z).hom.app (b.obj y) = (crossingAlong b Z.obj y).hom :=
  (hS.exists_crossing hid Z).choose_spec y

/-- The extended half-braiding is natural. -/
theorem crossing_naturality (Z : (Crosses (b := b) W).FullSubcategory) {U U' : P} (f : U ⟶ U') :
    b.obj Z.obj.1 ◁ f ≫ (hS.crossing hid Z).hom.app U' =
      (hS.crossing hid Z).hom.app U ≫ f ▷ b.obj Z.obj.1 :=
  (hS.crossing hid Z).hom.naturality f

/-- The extended half-braiding past a tensor product is the composite crossing. -/
theorem crossing_tensor (Z : (Crosses (b := b) W).FullSubcategory) (U U' : P) :
    (hS.crossing hid Z).hom.app (U ⊗ U') = (α_ (b.obj Z.obj.1) U U').inv ≫
      (hS.crossing hid Z).hom.app U ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ (hS.crossing hid Z).hom.app U' ≫ (α_ _ _ _).inv := by
  have h₀ : ∀ y y', (hS.crossing hid Z).hom.app (b.obj y ⊗ b.obj y') =
      (α_ _ _ _).inv ≫ (hS.crossing hid Z).hom.app (b.obj y) ▷ b.obj y' ≫ (α_ _ _ _).hom ≫
        b.obj y ◁ (hS.crossing hid Z).hom.app (b.obj y') ≫ (α_ _ _ _).inv := fun y y' ↦ by
    have h : (hS.crossing hid Z).hom.app (b.obj y ⊗ b.obj y') = b.obj Z.obj.1 ◁ μ b y y' ≫
        (hS.crossing hid Z).hom.app (b.obj (y ⊗ y')) ≫ δ b y y' ▷ b.obj Z.obj.1 := by
      rw [reassoc_of% hS.crossing_naturality hid Z (μ b y y'), ← comp_whiskerRight,
        Functor.Monoidal.μ_δ, id_whiskerRight]
      exact (Category.comp_id _).symm
    rw [h, hS.crossing_app, hS.crossing_app, hS.crossing_app]
    simp only [crossingAlong, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
      Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc, comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Z.obj.2.monoidal]
    simp only [Functor.map_comp, Functor.Monoidal.map_associator,
        Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight, Category.assoc,
      Functor.Monoidal.μ_δ_assoc]
    simp
  have h₁ : ∀ U y', (hS.crossing hid Z).hom.app (U ⊗ b.obj y') =
      (α_ _ _ _).inv ≫ (hS.crossing hid Z).hom.app U ▷ b.obj y' ≫ (α_ _ _ _).hom ≫
        U ◁ (hS.crossing hid Z).hom.app (b.obj y') ≫ (α_ _ _ _).inv := fun U y' ↦
    hS.app_eq (hS.comp_tensorLeft (b.obj Z.obj.1) (hS.comp_tensorRight (b.obj y') hid))
      (hS.comp_tensorRight (b.obj Z.obj.1) (hS.comp_tensorRight (b.obj y') hid))
      (fun U ↦ (hS.crossing hid Z).hom.app (U ⊗ b.obj y'))
      (fun U ↦ (α_ _ _ _).inv ≫ (hS.crossing hid Z).hom.app U ▷ b.obj y' ≫ (α_ _ _ _).hom ≫
        U ◁ (hS.crossing hid Z).hom.app (b.obj y') ≫ (α_ _ _ _).inv)
      (fun u ↦ hS.crossing_naturality hid Z _)
      (fun {U U'} u ↦ by
        dsimp
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
          hS.crossing_naturality, comp_whiskerRight_assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, associator_inv_naturality_left]
        simp only [Category.assoc])
      (fun y ↦ h₀ y y') U
  exact hS.app_eq (hS.comp_tensorLeft (b.obj Z.obj.1) (hS.comp_tensorLeft U hid))
    (hS.comp_tensorRight (b.obj Z.obj.1) (hS.comp_tensorLeft U hid))
    (fun U' ↦ (hS.crossing hid Z).hom.app (U ⊗ U'))
    (fun U' ↦ (α_ _ _ _).inv ≫ (hS.crossing hid Z).hom.app U ▷ U' ≫ (α_ _ _ _).hom ≫
      U ◁ (hS.crossing hid Z).hom.app U' ≫ (α_ _ _ _).inv)
    (fun u ↦ hS.crossing_naturality hid Z _)
    (fun {V V'} u ↦ by
      dsimp
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        hS.crossing_naturality, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_middle]
      simp only [Category.assoc])
    (fun y' ↦ h₁ U y') U'

omit [MonoidalCategory E] [b.Monoidal] in
/-- Morphisms which cross on values cross everywhere. -/
theorem crossing_comm {A A' : P} (hA : tensorLeft A ≅ tensorRight A)
    (hA' : tensorLeft A' ≅ tensorRight A') (f : A ⟶ A')
    (h : ∀ y, f ▷ b.obj y ≫ hA'.hom.app (b.obj y) = hA.hom.app (b.obj y) ≫ b.obj y ◁ f) (U : P) :
    f ▷ U ≫ hA'.hom.app U = hA.hom.app U ≫ U ◁ f :=
  hS.app_eq (G := tensorLeft A) (G' := tensorRight A') (hS.comp_tensorLeft _ hid)
    (hS.comp_tensorRight _ hid) (fun U ↦ f ▷ U ≫ hA'.hom.app U) (fun U ↦ hA.hom.app U ≫ U ◁ f)
    (fun {U U'} u ↦ by
      have := hA'.hom.naturality u
      dsimp at this ⊢
      rw [whisker_exchange_assoc, this, Category.assoc])
    (fun {U U'} u ↦ by
      have := hA.hom.naturality u
      dsimp at this ⊢
      rw [reassoc_of% this, ← whisker_exchange, Category.assoc])
    h U

/-- The functor induced on the central objects crossing `W`. -/
noncomputable def centerMap : (Crosses (b := b) W).FullSubcategory ⥤ DrinfeldCenter P where
  obj Z := ⟨b.obj Z.obj.1,
    { β := fun U ↦ (hS.crossing hid Z).app U
      monoidal := hS.crossing_tensor hid Z
      naturality := fun f ↦ hS.crossing_naturality hid Z f }⟩
  map {Z Z'} f :=
    ⟨b.map f.hom.f, hS.crossing_comm hid (hS.crossing hid Z) (hS.crossing hid Z') (b.map f.hom.f)
      fun y ↦ by
        rw [hS.crossing_app, hS.crossing_app]
        simp only [crossingAlong, Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom,
          Iso.symm_hom, Functor.Monoidal.μIso_inv, Category.assoc]
        rw [μ_natural_left_assoc, ← b.map_comp_assoc, f.hom.comm, b.map_comp_assoc,
          δ_natural_right]⟩
  map_id _ := DrinfeldCenter.hom_ext (b.map_id _)
  map_comp _ _ := DrinfeldCenter.hom_ext (b.map_comp _ _)

/-- The comparison of tensor products crosses. -/
theorem centerMap_μ_comm (Z Z' : (Crosses (b := b) W).FullSubcategory) (U : P) :
    μ b Z.obj.1 Z'.obj.1 ▷ U ≫ (hS.crossing hid (Z ⊗ Z')).hom.app U =
      (((hS.centerMap hid).obj Z ⊗ (hS.centerMap hid).obj Z').2.β U).hom ≫
        U ◁ μ b Z.obj.1 Z'.obj.1 := by
  let T := (hS.centerMap hid).obj Z ⊗ (hS.centerMap hid).obj Z'
  refine hS.crossing_comm hid (NatIso.ofComponents (fun U ↦ T.2.β U) fun f ↦ T.2.naturality f)
    (hS.crossing hid (Z ⊗ Z')) (μ b Z.obj.1 Z'.obj.1) (fun y ↦ ?_) U
  change μ b Z.obj.1 Z'.obj.1 ▷ b.obj y ≫ (hS.crossing hid (Z ⊗ Z')).hom.app (b.obj y) =
    ((α_ _ _ _).hom ≫ b.obj Z.obj.1 ◁ (hS.crossing hid Z').hom.app (b.obj y) ≫ (α_ _ _ _).inv ≫
      (hS.crossing hid Z).hom.app (b.obj y) ▷ b.obj Z'.obj.1 ≫ (α_ _ _ _).hom) ≫
        b.obj y ◁ μ b Z.obj.1 Z'.obj.1
  rw [hS.crossing_app, hS.crossing_app, hS.crossing_app]
  exact crossingAlong_tensor Z.obj Z'.obj y

/-- The comparison of units crosses. -/
theorem centerMap_ε_comm (U : P) :
    ε b ▷ U ≫ (hS.crossing hid (𝟙_ (Crosses (b := b) W).FullSubcategory)).hom.app U =
      ((𝟙_ (DrinfeldCenter P)).2.β U).hom ≫ U ◁ ε b := by
  refine hS.crossing_comm hid
    (NatIso.ofComponents (fun U ↦ (𝟙_ (DrinfeldCenter P)).2.β U)
      fun f ↦ (𝟙_ (DrinfeldCenter P)).2.naturality f)
    (hS.crossing hid (𝟙_ (Crosses (b := b) W).FullSubcategory)) (ε b) (fun y ↦ ?_) U
  rw [hS.crossing_app]
  exact crossingAlong_unit y

/-- The induced functor is monoidal. -/
@[implicit_reducible]
noncomputable def centerMapCore : (hS.centerMap hid).CoreMonoidal :=
  let εH : 𝟙_ (DrinfeldCenter P) ⟶ (hS.centerMap hid).obj (𝟙_ _) :=
    ⟨ε b, hS.centerMap_ε_comm hid⟩
  let μH (Z Z' : (Crosses (b := b) W).FullSubcategory) :
      (hS.centerMap hid).obj Z ⊗ (hS.centerMap hid).obj Z' ⟶ (hS.centerMap hid).obj (Z ⊗ Z') :=
    ⟨μ b Z.obj.1 Z'.obj.1, hS.centerMap_μ_comm hid Z Z'⟩
  haveI : IsIso εH :=
    haveI : IsIso ((DrinfeldCenter.forget P).map εH) := inferInstanceAs (IsIso (ε b))
    isIso_of_reflects_iso _ (DrinfeldCenter.forget P)
  haveI : ∀ Z Z', IsIso (μH Z Z') := fun Z Z' ↦
    haveI : IsIso ((DrinfeldCenter.forget P).map (μH Z Z')) :=
      inferInstanceAs (IsIso (μ b Z.obj.1 Z'.obj.1))
    isIso_of_reflects_iso _ (DrinfeldCenter.forget P)
  { εIso := asIso εH
    μIso := fun Z Z' ↦ asIso (μH Z Z')
    μIso_hom_natural_left := fun f Z ↦
      DrinfeldCenter.hom_ext (μ_natural_left b f.hom.f Z.obj.1)
    μIso_hom_natural_right := fun Z f ↦
      DrinfeldCenter.hom_ext (μ_natural_right b Z.obj.1 f.hom.f)
    associativity := fun X Y Z ↦ DrinfeldCenter.hom_ext
      (Functor.LaxMonoidal.associativity b X.obj.1 Y.obj.1 Z.obj.1)
    left_unitality := fun X ↦ DrinfeldCenter.hom_ext
      (Functor.LaxMonoidal.left_unitality b X.obj.1)
    right_unitality := fun X ↦ DrinfeldCenter.hom_ext
      (Functor.LaxMonoidal.right_unitality b X.obj.1) }

/-- The induced functor is braided. -/
@[implicit_reducible]
noncomputable def centerMapBraided : (hS.centerMap hid).Braided :=
  letI := (hS.centerMapCore hid).toMonoidal
  { braided := fun Z Z' ↦ DrinfeldCenter.hom_ext <| by
      change μ b Z.obj.1 Z'.obj.1 ≫ b.map (Z.obj.2.β Z'.obj.1).hom =
        (hS.crossing hid Z).hom.app (b.obj Z'.obj.1) ≫ μ b Z'.obj.1 Z.obj.1
      rw [hS.crossing_app]
      simp [crossingAlong] }

end ExtendsAlong

end Canon
