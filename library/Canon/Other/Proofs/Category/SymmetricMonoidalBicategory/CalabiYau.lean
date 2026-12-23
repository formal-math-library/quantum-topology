import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Serre

/-!
# Calabi–Yau objects in a symmetric monoidal bicategory

A Calabi–Yau object is a fully dualizable object with a trivialisation of its Serre automorphism.
These objects, the equivalences compatible with the trivialisations and the invertible 2-cells
between those form a bicategory in which every 2-morphism is invertible.
-/

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- A chosen dual with a chosen right adjoint of its evaluation, for a fully dualizable object. -/
noncomputable def IsFullyDualizableObject.serreData {X : B} (h : IsFullyDualizableObject X) : SerreData X :=
  haveI := h.exists_adjoint_ev.choose_spec.2
  { toDualData := h.exists_adjoint_ev.choose
    evRight := rightAdjoint h.exists_adjoint_ev.choose.ev
    adj := Adjunction.ofIsLeftAdjoint h.exists_adjoint_ev.choose.ev }

/-- A Calabi–Yau object: a fully dualizable object `X` with an invertible 2-cell from its Serre
automorphism to the identity.


-/
structure CalabiYauObject (B : Type u) [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] where
  /-- The underlying object. -/
  obj : B
  /-- It is fully dualizable. -/
  isFullyDualizable : IsFullyDualizableObject obj
  /-- The trivialisation of the Serre automorphism. -/
  trivialisation : serreAutomorphism isFullyDualizable.serreData ≅ 𝟙 obj

namespace CalabiYauObject

/-- A 1-morphism `f` of underlying objects respects the trivialisations if, for some lift of `f`
to the duals, the Serre square followed by the source trivialisation whiskered by `f` is the
target trivialisation whiskered by `f`, up to unitors.


-/
def IsCompatible (X Y : CalabiYauObject B) (f : X.obj ⟶ Y.obj) : Prop :=
  ∃ l : SerreData.EvalLift f X.isFullyDualizable.serreData Y.isFullyDualizable.serreData,
    BicatSquare.IsCompatible (serreSquare l).symm (BicatSquare.id f) X.trivialisation Y.trivialisation

/-- The identity respects the trivialisation. -/
theorem isCompatible_id (X : CalabiYauObject B) : IsCompatible X X (𝟙 X.obj) :=
  ⟨SerreData.EvalLift.id _, by
    rw [BicatSquare.serreSquare_id]
    dsimp [BicatSquare.IsCompatible]
    bicategory⟩

/-- Composites of 1-morphisms that respect the trivialisations respect them. -/
theorem IsCompatible.comp {X Y Z : CalabiYauObject B} {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj}
    (hf : IsCompatible X Y f) (hg : IsCompatible Y Z g) : IsCompatible X Z (f ≫ g) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  refine ⟨l.comp l', ?_⟩
  have h := BicatSquare.IsCompatible.comp hl hl'
  rwa [← BicatSquare.serreSquare_comp, BicatSquare.id_comp] at h

/-- A 1-morphism of Calabi–Yau objects: an equivalence of the underlying objects that respects
the trivialisations.


-/
@[ext]
structure Hom (X Y : CalabiYauObject B) where
  /-- The underlying 1-morphism. -/
  map : X.obj ⟶ Y.obj
  /-- It is an equivalence. -/
  isEquivalence : IsInternalEquivalence map
  /-- It respects the trivialisations. -/
  isCompatible : IsCompatible X Y map

/-- The identity of a Calabi–Yau object. -/
def Hom.id (X : CalabiYauObject B) : Hom X X where
  map := 𝟙 X.obj
  isEquivalence := ⟨𝟙 X.obj, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  isCompatible := isCompatible_id X

/-- The composite of two 1-morphisms of Calabi–Yau objects. -/
def Hom.comp {X Y Z : CalabiYauObject B} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  map := f.map ≫ g.map
  isEquivalence := by
    obtain ⟨f', ⟨u⟩, ⟨c⟩⟩ := f.isEquivalence
    obtain ⟨g', ⟨u'⟩, ⟨c'⟩⟩ := g.isEquivalence
    exact ⟨g' ≫ f', ⟨((WeakInverse.mk u c).comp (WeakInverse.mk u' c')).unit⟩,
      ⟨((WeakInverse.mk u c).comp (WeakInverse.mk u' c')).counit⟩⟩
  isCompatible := f.isCompatible.comp g.isCompatible

instance (X Y : CalabiYauObject B) : Category.{w} (Hom X Y) where
  Hom f g := f.map ≅ g.map
  id f := Iso.refl f.map
  comp α β := α ≪≫ β
  id_comp _ := Iso.refl_trans _
  comp_id _ := Iso.trans_refl _
  assoc _ _ _ := Iso.trans_assoc _ _ _

/-- An invertible 2-cell between underlying 1-morphisms as an isomorphism of 1-morphisms. -/
@[simps]
def Hom.mkIso {X Y : CalabiYauObject B} {f g : Hom X Y} (α : f.map ≅ g.map) : f ≅ g where
  hom := α
  inv := α.symm
  hom_inv_id := α.self_symm_id
  inv_hom_id := α.symm_self_id

/-- Calabi–Yau objects, compatible equivalences and invertible 2-cells form a bicategory.


-/
instance bicategory : Bicategory.{w} (CalabiYauObject B) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  homCategory _ _ := inferInstance
  whiskerLeft f _ _ α := whiskerLeftIso f.map α
  whiskerRight α g := whiskerRightIso α g.map
  associator f g h := Hom.mkIso (α_ f.map g.map h.map)
  leftUnitor f := Hom.mkIso (λ_ f.map)
  rightUnitor f := Hom.mkIso (ρ_ f.map)
  whiskerLeft_id _ _ := Iso.ext (whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ η θ := Iso.ext (whiskerLeft_comp _ η.hom θ.hom)
  id_whiskerLeft η := Iso.ext (id_whiskerLeft η.hom)
  comp_whiskerLeft f g _ _ η := Iso.ext (comp_whiskerLeft f.map g.map η.hom)
  id_whiskerRight _ _ := Iso.ext (id_whiskerRight _ _)
  comp_whiskerRight η θ _ := Iso.ext (comp_whiskerRight η.hom θ.hom _)
  whiskerRight_id η := Iso.ext (whiskerRight_id η.hom)
  whiskerRight_comp η g h := Iso.ext (whiskerRight_comp η.hom g.map h.map)
  whisker_assoc f _ _ η h := Iso.ext (whisker_assoc f.map η.hom h.map)
  whisker_exchange η θ := Iso.ext (whisker_exchange η.hom θ.hom)
  pentagon f g h i := Iso.ext (pentagon f.map g.map h.map i.map)
  triangle f g := Iso.ext (triangle f.map g.map)

end CalabiYauObject

end Canon
