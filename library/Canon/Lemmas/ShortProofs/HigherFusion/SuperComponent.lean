/-
The component of super vector spaces in the classifying space of compatible equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.PathObject
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# The component of super vector spaces is contractible

A category over super vector spaces whose identification is essentially surjective is super
vector spaces again.  These categories form a union of components of the category of compatible
equivalences.  For such `A` the objects of `A` framed by a super vector space form a category over
super vector spaces with equivalences to `A` and to any fixed one, both natural in `A`.  So the
identity is homotopic to a constant map and the classifying space of the component is
contractible: it has no homotopy groups in any degree.

## Main results

* `HigherFusion.SVectNondegenerate.essSurj_embedding_iff_of_hom`: these form a union of
  components.
* `HigherFusion.SVectNondegenerate.isWeakEquivalence_nerveMap_superComponent`: their classifying
  space is contractible.
-/

namespace HigherFusion.SVectNondegenerate

open CategoryTheory MonoidalCategory TensorCat

variable {k : Type 1} [Field k] (A B : SVectNondegenerate k)

/-- An object with a super vector space whose image it is. -/
structure Framing where
  /-- The super vector space. -/
  super : (SuperVec k).1
  /-- The object. -/
  obj : A.carrier
  /-- The isomorphism of the image with the object. -/
  iso : A.embedding.obj super ≅ obj

/-- The category of framed objects, with the morphisms of super vector spaces. -/
abbrev FramedCat : Type 1 :=
  InducedCategory (SuperVec k).1 (Framing.super : Framing A → (SuperVec k).1)

/-- The super vector space of a framed object. -/
abbrev superPart : FramedCat A ⥤ (SuperVec k).1 :=
  inducedFunctor (Framing.super : Framing A → (SuperVec k).1)

noncomputable instance framedStruct : MonoidalCategoryStruct (FramedCat A) where
  tensorObj X Y := ⟨X.super ⊗ Y.super, X.obj ⊗ Y.obj,
    (Functor.Monoidal.μIso A.embedding X.super Y.super).symm ≪≫ (X.iso ⊗ᵢ Y.iso)⟩
  whiskerLeft X _ _ h := InducedCategory.homMk (X.super ◁ h.hom)
  whiskerRight h Y := InducedCategory.homMk (h.hom ▷ Y.super)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨𝟙_ _, 𝟙_ _, (Functor.Monoidal.εIso A.embedding).symm⟩
  associator X Y Z := InducedCategory.isoMk (α_ X.super Y.super Z.super)
  leftUnitor X := InducedCategory.isoMk (λ_ X.super)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.super)

/-- The super vector space preserves the operations. -/
noncomputable def framedData : Monoidal.InducingFunctorData (superPart A) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  εIso := Iso.refl _
  associator_eq X Y Z := by
    exact (by simp : (α_ X.super Y.super Z.super).hom = (𝟙 ((X.super ⊗ Y.super) ⊗ Z.super) ≫
      (𝟙 (X.super ⊗ Y.super) ⊗ₘ 𝟙 Z.super)) ≫ (α_ X.super Y.super Z.super).hom ≫
      (𝟙 X.super ⊗ₘ 𝟙 (Y.super ⊗ Z.super)) ≫ 𝟙 (X.super ⊗ (Y.super ⊗ Z.super)))
  leftUnitor_eq X := by
    exact (by simp : (λ_ X.super).hom = (𝟙 (𝟙_ (SuperVec k).1 ⊗ X.super) ≫
      (𝟙 (𝟙_ (SuperVec k).1) ⊗ₘ 𝟙 X.super)) ≫ (λ_ X.super).hom)
  rightUnitor_eq X := by
    exact (by simp : (ρ_ X.super).hom = (𝟙 (X.super ⊗ 𝟙_ (SuperVec k).1) ≫
      (𝟙 X.super ⊗ₘ 𝟙 (𝟙_ (SuperVec k).1))) ≫ (ρ_ X.super).hom)

noncomputable instance framedMonoidal : MonoidalCategory (FramedCat A) :=
  Monoidal.induced (superPart A) (framedData A)

noncomputable instance : (superPart A).Monoidal :=
  (Monoidal.fromInducedCoreMonoidal (superPart A) (framedData A)).toMonoidal

noncomputable instance : BraidedCategory (FramedCat A) :=
  BraidedCategory.ofFaithful (superPart A)
    (fun X Y => InducedCategory.isoMk (β_ X.super Y.super))
    (fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)

noncomputable instance : (superPart A).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Super vector spaces as the objects framed by themselves. -/
def frame : (SuperVec k).1 ⥤ FramedCat A where
  obj e := ⟨e, A.embedding.obj e, Iso.refl _⟩
  map h := InducedCategory.homMk h

noncomputable instance : (frame A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Iso.refl _)
      μIso := fun e e' => InducedCategory.isoMk (Iso.refl (e ⊗ e'))
      μIso_hom_natural_left := fun h _ => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ h => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => InducedCategory.hom_ext (by
        exact (by simp : 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))))
      left_unitality := fun X => InducedCategory.hom_ext (by
        exact (by simp : (λ_ X).hom =
          𝟙 (𝟙_ (SuperVec k).1) ▷ X ≫ 𝟙 (𝟙_ (SuperVec k).1 ⊗ X) ≫ (λ_ X).hom))
      right_unitality := fun X => InducedCategory.hom_ext (by
        exact (by simp : (ρ_ X).hom =
          X ◁ 𝟙 (𝟙_ (SuperVec k).1) ≫ 𝟙 (X ⊗ 𝟙_ (SuperVec k).1) ≫ (ρ_ X).hom)) }

noncomputable instance : (frame A).Braided where
  braided _ _ := InducedCategory.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)

instance : (frame A).Additive := ⟨rfl⟩
instance : (frame A).Linear k := ⟨fun _ _ => rfl⟩

instance : (frame A).IsEquivalence where
  faithful := ⟨fun h => congrArg InducedCategory.Hom.hom h⟩
  full := ⟨fun h => ⟨h.hom, rfl⟩⟩
  essSurj := ⟨fun X => ⟨X.super, ⟨InducedCategory.isoMk (Iso.refl X.super)⟩⟩⟩

instance : (superPart A).IsEquivalence where
  essSurj := ⟨fun e => ⟨⟨e, A.embedding.obj e, Iso.refl _⟩, ⟨Iso.refl e⟩⟩⟩

instance : (superPart A).Additive := ⟨rfl⟩
instance : (superPart A).Linear k := ⟨fun _ _ => rfl⟩

/-- The framed objects, identified with super vector spaces by framing. -/
@[reducible]
noncomputable def framed : SVectNondegenerate k where
  carrier := FramedCat A
  isFusion :=
    let _ : (frame A).asEquivalence.functor.Monoidal := (inferInstance : (frame A).Monoidal)
    have : (frame A).asEquivalence.functor.Additive := inferInstanceAs (frame A).Additive
    have : (frame A).asEquivalence.functor.Linear k := inferInstanceAs ((frame A).Linear k)
    have : IsFusion k (SuperVec k).1 := VecG.isFusion
    IsFusion.of_equivalence k (frame A).asEquivalence
  embedding := frame A
  embedding_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_embedding := by
    ext X
    exact ⟨fun _ Y _ => InducedCategory.hom_ext (SymmetricCategory.symmetry X.super Y.super),
      fun _ => ⟨X.super, ⟨InducedCategory.isoMk (Iso.refl X.super)⟩⟩⟩

/-- The object of a framed object, read through the isomorphism. -/
def framedObj : FramedCat A ⥤ A.carrier where
  obj X := X.obj
  map {X Y} h := X.iso.inv ≫ A.embedding.map h.hom ≫ Y.iso.hom
  map_id X := by simp
  map_comp f g := by simp

@[reassoc]
theorem cancel_embedding {C : Type*} [Category C] [MonoidalCategory C] (F : (SuperVec k).1 ⥤ C)
    [F.Monoidal] {X Y X' Y' : (SuperVec k).1} (f : X ⟶ X') (g : Y ⟶ Y') :
    Functor.LaxMonoidal.μ F X Y ≫ F.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ F X' Y' =
      F.map f ⊗ₘ F.map g := by
  rw [← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

noncomputable instance : (framedObj A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} h Z => by
        exact (by
            simp only [Category.comp_id, Category.id_comp, Category.assoc, ← tensorHom_id,
              cancel_embedding_assoc, tensorHom_comp_tensorHom]
            erw [A.embedding.map_id, Category.id_comp, Iso.inv_hom_id] :
          ((X.iso.inv ≫ A.embedding.map h.hom ≫ Y.iso.hom) ▷ Z.obj) ≫ 𝟙 (Y.obj ⊗ Z.obj) =
            𝟙 (X.obj ⊗ Z.obj) ≫
              ((X.iso.inv ⊗ₘ Z.iso.inv) ≫ Functor.LaxMonoidal.μ A.embedding X.super Z.super) ≫
              A.embedding.map (h.hom ▷ Z.super) ≫
              Functor.OplaxMonoidal.δ A.embedding Y.super Z.super ≫ (Y.iso.hom ⊗ₘ Z.iso.hom))
      μIso_hom_natural_right := fun {X Y} Z h => by
        exact (by
            simp only [Category.comp_id, Category.id_comp, Category.assoc, ← id_tensorHom,
              cancel_embedding_assoc, tensorHom_comp_tensorHom]
            erw [A.embedding.map_id, Category.id_comp, Iso.inv_hom_id] :
          (Z.obj ◁ (X.iso.inv ≫ A.embedding.map h.hom ≫ Y.iso.hom)) ≫ 𝟙 (Z.obj ⊗ Y.obj) =
            𝟙 (Z.obj ⊗ X.obj) ≫
              ((Z.iso.inv ⊗ₘ X.iso.inv) ≫ Functor.LaxMonoidal.μ A.embedding Z.super X.super) ≫
              A.embedding.map (Z.super ◁ h.hom) ≫
              Functor.OplaxMonoidal.δ A.embedding Z.super Y.super ≫ (Z.iso.hom ⊗ₘ Y.iso.hom))
      associativity := fun X Y Z => by
        exact (by
            simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
              Category.assoc]
            rw [← tensorHom_comp_whiskerRight, Category.assoc,
              Functor.LaxMonoidal.associativity_assoc, Functor.Monoidal.μ_δ_assoc,
              whiskerLeft_comp_tensorHom, Functor.Monoidal.μ_δ_assoc,
              associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
            simp :
          𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 ((X.obj ⊗ Y.obj) ⊗ Z.obj) ≫
            ((((X.iso.inv ⊗ₘ Y.iso.inv) ≫ Functor.LaxMonoidal.μ A.embedding X.super Y.super) ⊗ₘ
              Z.iso.inv) ≫ Functor.LaxMonoidal.μ A.embedding (X.super ⊗ Y.super) Z.super) ≫
              A.embedding.map (α_ X.super Y.super Z.super).hom ≫
              Functor.OplaxMonoidal.δ A.embedding X.super (Y.super ⊗ Z.super) ≫
              (X.iso.hom ⊗ₘ (Functor.OplaxMonoidal.δ A.embedding Y.super Z.super ≫
                (Y.iso.hom ⊗ₘ Z.iso.hom))) =
            (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫
              𝟙 (X.obj ⊗ (Y.obj ⊗ Z.obj)))
      left_unitality := fun X => by
        exact (by
            simp only [id_whiskerRight, Category.id_comp, tensorHom_def, Category.assoc]
            rw [← whisker_exchange_assoc, ← Functor.LaxMonoidal.left_unitality_assoc]
            simp :
          (λ_ X.obj).hom = 𝟙 (𝟙_ A.carrier) ▷ X.obj ≫ 𝟙 (𝟙_ A.carrier ⊗ X.obj) ≫
            ((Functor.LaxMonoidal.ε A.embedding ⊗ₘ X.iso.inv) ≫
              Functor.LaxMonoidal.μ A.embedding (𝟙_ (SuperVec k).1) X.super) ≫
              A.embedding.map (λ_ X.super).hom ≫ X.iso.hom)
      right_unitality := fun X => by
        exact (by
            simp only [whiskerLeft_id, Category.id_comp, tensorHom_def', Category.assoc]
            rw [whisker_exchange_assoc, ← Functor.LaxMonoidal.right_unitality_assoc]
            simp :
          (ρ_ X.obj).hom = X.obj ◁ 𝟙 (𝟙_ A.carrier) ≫ 𝟙 (X.obj ⊗ 𝟙_ A.carrier) ≫
            ((X.iso.inv ⊗ₘ Functor.LaxMonoidal.ε A.embedding) ≫
              Functor.LaxMonoidal.μ A.embedding X.super (𝟙_ (SuperVec k).1)) ≫
              A.embedding.map (ρ_ X.super).hom ≫ X.iso.hom) }

noncomputable instance : (framedObj A).Braided where
  braided X Y := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change ((X.iso.inv ⊗ₘ Y.iso.inv) ≫ Functor.LaxMonoidal.μ A.embedding X.super Y.super) ≫
      A.embedding.map (β_ X.super Y.super).hom ≫
      Functor.OplaxMonoidal.δ A.embedding Y.super X.super ≫ (Y.iso.hom ⊗ₘ X.iso.hom) = _
    rw [Category.assoc, Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ_assoc,
      ← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc]
    simp
    rfl

instance : (framedObj A).Additive := ⟨fun {X Y a b} => by
  change X.iso.inv ≫ A.embedding.map (a.hom + b.hom) ≫ Y.iso.hom = _
  have := A.embedding_linear.1
  simp [framedObj]
  rfl⟩

instance : (framedObj A).Linear k := ⟨fun {X Y} a r => by
  change X.iso.inv ≫ A.embedding.map (r • a.hom) ≫ Y.iso.hom = _
  have := A.embedding_linear.2.1
  simp [framedObj]
  rfl⟩

/-- Forgetting the framing, an equivalence when the identification is essentially surjective. -/
noncomputable def toBase [A.embedding.EssSurj] : Hom (framed A) A where
  functor := framedObj A
  equivalence := by
    have := A.embedding_linear.2.2.1
    have := A.embedding_linear.2.2.2
    exact ⟨inferInstance, inferInstance,
      { faithful := ⟨fun {X Y f g} h => InducedCategory.hom_ext (A.embedding.map_injective
          ((cancel_mono Y.iso.hom).1 ((cancel_epi X.iso.inv).1 h)))⟩
        full := ⟨fun {X Y} h => ⟨InducedCategory.homMk
          (A.embedding.preimage (X.iso.hom ≫ h ≫ Y.iso.inv)), by
            change X.iso.inv ≫ A.embedding.map (A.embedding.preimage _) ≫ Y.iso.hom = h
            rw [A.embedding.map_preimage]
            exact (by simp : ∀ l : X.obj ⟶ Y.obj,
              X.iso.inv ≫ (X.iso.hom ≫ l ≫ Y.iso.inv) ≫ Y.iso.hom = l) h⟩⟩
        essSurj := ⟨fun X => ⟨⟨_, X, A.embedding.objObjPreimageIso X⟩, ⟨Iso.refl X⟩⟩⟩ }⟩
  iso := NatIso.ofComponents (fun e => Iso.refl (A.embedding.obj e))
    (fun _ => by simp [frame, framedObj])
  isMonoidal := ⟨by
    exact (by simp : (𝟙 (𝟙_ A.carrier) ≫ (Functor.LaxMonoidal.ε A.embedding ≫
        A.embedding.map (𝟙 (𝟙_ (SuperVec k).1)) ≫ 𝟙 _)) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε A.embedding), fun X Y => by
    exact (by simp : (𝟙 (A.embedding.obj X ⊗ A.embedding.obj Y) ≫
        ((𝟙 (A.embedding.obj X) ⊗ₘ 𝟙 (A.embedding.obj Y)) ≫
          Functor.LaxMonoidal.μ A.embedding X Y) ≫
        A.embedding.map (𝟙 (X ⊗ Y)) ≫ 𝟙 _) ≫ 𝟙 _ =
      (𝟙 (A.embedding.obj X) ⊗ₘ 𝟙 (A.embedding.obj Y)) ≫
        Functor.LaxMonoidal.μ A.embedding X Y)⟩

/-- Forgetting the object, into a fixed category whose identification is essentially
surjective. -/
noncomputable def toFixed (P : SVectNondegenerate k) [P.embedding.EssSurj] :
    Hom (framed A) P where
  functor := superPart A ⋙ P.embedding
  equivalence := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := P.embedding_linear
    have : P.embedding.IsEquivalence := { }
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  iso := NatIso.ofComponents (fun e => Iso.refl (P.embedding.obj e))
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  isMonoidal := ⟨by
    exact (by simp : ((Functor.LaxMonoidal.ε P.embedding ≫ P.embedding.map (𝟙 _)) ≫
        P.embedding.map (𝟙 (𝟙_ (SuperVec k).1))) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε P.embedding), fun X Y => by
    exact (by simp : ((Functor.LaxMonoidal.μ P.embedding X Y ≫ P.embedding.map (𝟙 _)) ≫
        P.embedding.map (𝟙 (X ⊗ Y))) ≫ 𝟙 _ =
      (𝟙 (P.embedding.obj X) ⊗ₘ 𝟙 (P.embedding.obj Y)) ≫
        Functor.LaxMonoidal.μ P.embedding X Y)⟩

variable {A B}

/-- Framed objects are equal when their objects and isomorphisms are. -/
theorem Framing.mk_eq_mk {e : (SuperVec k).1} {X : A.carrier} {i j : A.embedding.obj e ≅ X}
    (h : i.inv = j.inv) : (⟨e, X, i⟩ : Framing A) = ⟨e, X, j⟩ :=
  congrArg (Framing.mk e X) (congrArg Iso.symm (Iso.ext (α := i.symm) (β := j.symm) h))

theorem Framing.heq_hom {X X' Y Y' : FramedCat A} {h : X ⟶ Y} {h' : X' ⟶ Y'} (hX : X = X')
    (hY : Y = Y') (e : HEq h.hom h'.hom) : HEq h h' := by
  subst hX hY
  exact heq_of_eq (InducedCategory.hom_ext (eq_of_heq e))

/-- An equivalence on framed objects. -/
def framedMapFunctor (f : A ⟶ B) : FramedCat A ⥤ FramedCat B where
  obj X := ⟨X.super, (Hom.functor f).obj X.obj,
    ((Hom.iso f).app X.super).symm ≪≫ (Hom.functor f).mapIso X.iso⟩
  map h := InducedCategory.homMk h.hom

noncomputable instance (f : A ⟶ B) : (framedMapFunctor f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Iso.refl _)
      μIso := fun X Y => InducedCategory.isoMk (Iso.refl (X.super ⊗ Y.super))
      μIso_hom_natural_left := fun h _ => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun _ h => InducedCategory.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => InducedCategory.hom_ext (by
        exact (by simp :
          𝟙 (X.super ⊗ Y.super) ▷ Z.super ≫ 𝟙 ((X.super ⊗ Y.super) ⊗ Z.super) ≫
              (α_ X.super Y.super Z.super).hom =
            (α_ X.super Y.super Z.super).hom ≫ X.super ◁ 𝟙 (Y.super ⊗ Z.super) ≫
              𝟙 (X.super ⊗ (Y.super ⊗ Z.super))))
      left_unitality := fun X => InducedCategory.hom_ext (by
        exact (by simp : (λ_ X.super).hom = 𝟙 (𝟙_ (SuperVec k).1) ▷ X.super ≫
          𝟙 (𝟙_ (SuperVec k).1 ⊗ X.super) ≫ (λ_ X.super).hom))
      right_unitality := fun X => InducedCategory.hom_ext (by
        exact (by simp : (ρ_ X.super).hom = X.super ◁ 𝟙 (𝟙_ (SuperVec k).1) ≫
          𝟙 (X.super ⊗ 𝟙_ (SuperVec k).1) ≫ (ρ_ X.super).hom)) }

noncomputable instance (f : A ⟶ B) : (framedMapFunctor f).Braided where
  braided _ _ := InducedCategory.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- An equivalence on framed objects, as an equivalence over super vector spaces. -/
noncomputable def framedMap (f : A ⟶ B) : framed A ⟶ framed B where
  functor := framedMapFunctor f
  equivalence := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩,
    { faithful := ⟨fun h => InducedCategory.hom_ext (congrArg InducedCategory.Hom.hom h :)⟩
      full := ⟨fun h => ⟨InducedCategory.homMk h.hom, rfl⟩⟩
      essSurj := ⟨fun Y => ⟨(frame A).obj Y.super,
        ⟨InducedCategory.isoMk (Iso.refl Y.super)⟩⟩⟩ }⟩
  iso := NatIso.ofComponents (fun e => InducedCategory.isoMk (Iso.refl e))
    (fun _ => InducedCategory.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
  isMonoidal := ⟨InducedCategory.hom_ext (by
      exact (by simp : (𝟙 (𝟙_ (SuperVec k).1) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 (𝟙_ (SuperVec k).1))),
    fun X Y => InducedCategory.hom_ext (by
      exact (by simp : (𝟙 (X ⊗ Y) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y)))⟩

theorem framedMap_id (A : SVectNondegenerate k) : framedMap (𝟙 A) = 𝟙 (framed A) := by
  have hobj : ∀ X, (framedMapFunctor (𝟙 A)).obj X = X := fun X =>
    Framing.mk_eq_mk (A := A) (by
      exact (by simp : X.iso.inv ≫ 𝟙 (A.embedding.obj X.super) = X.iso.inv))
  refine Hom.ext' (Functor.hext hobj fun X Y h => Framing.heq_hom (hobj X) (hobj Y) HEq.rfl)
    (Framing.heq_hom rfl (hobj _) HEq.rfl)
    (fun X Y => Framing.heq_hom (congrArg₂ (· ⊗ ·) (hobj X) (hobj Y)) (hobj _) HEq.rfl)
    (fun e => Framing.heq_hom (hobj _) rfl HEq.rfl)

theorem framedMap_comp {C : SVectNondegenerate k} (f : A ⟶ B) (g : B ⟶ C) :
    framedMap (f ≫ g) = framedMap f ≫ framedMap g := by
  have hobj : ∀ X, (framedMapFunctor (f ≫ g)).obj X =
      (framedMapFunctor g).obj ((framedMapFunctor f).obj X) := fun X =>
    Framing.mk_eq_mk (A := C) (by
      change (Hom.functor g).map ((Hom.functor f).map X.iso.inv) ≫
        (Hom.iso (f ≫ g)).hom.app X.super = _
      erw [Hom.comp_iso]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) ((Hom.functor g).map_comp _ _).symm))
  refine Hom.ext' (Functor.hext hobj fun X Y h => Framing.heq_hom (hobj X) (hobj Y) HEq.rfl)
    (Framing.heq_hom rfl (hobj _) ?_)
    (fun X Y => Framing.heq_hom (congrArg₂ (· ⊗ ·) (hobj X) (hobj Y)) (hobj _) ?_)
    (fun e => Framing.heq_hom (hobj _) rfl ?_)
  · exact heq_of_eq (Category.id_comp (𝟙 (𝟙_ (SuperVec k).1))).symm
  · exact heq_of_eq (Category.id_comp _).symm
  · exact heq_of_eq ((Category.id_comp _).symm.trans (Category.id_comp _).symm)

theorem framedMap_toBase [A.embedding.EssSurj] [B.embedding.EssSurj] (f : A ⟶ B) :
    framedMap f ≫ toBase B = toBase A ≫ f := by
  have hF : framedMapFunctor f ⋙ framedObj B = framedObj A ⋙ Hom.functor f :=
    Functor.hext (fun _ => rfl) fun X Y h => heq_of_eq (by
      have n := (Hom.iso f).hom.naturality h.hom
      change ((Hom.functor f).map X.iso.inv ≫ (Hom.iso f).hom.app X.super) ≫
        B.embedding.map h.hom ≫ (Hom.iso f).inv.app Y.super ≫ (Hom.functor f).map Y.iso.hom = _
      rw [Category.assoc, ← reassoc_of% n, Iso.hom_inv_id_app_assoc]
      exact (congrArg (_ ≫ ·) ((Hom.functor f).map_comp _ _).symm).trans
        ((Hom.functor f).map_comp _ _).symm)
  refine Hom.ext' hF ?_ (fun X Y => ?_) (fun e => ?_)
  · refine heq_of_eq ?_
    erw [Hom.comp_ε, Hom.comp_ε]
    have hu : (Functor.LaxMonoidal.ε (Hom.functor f) ≫
        (Hom.functor f).map (Functor.LaxMonoidal.ε A.embedding)) ≫
        (Hom.iso f).hom.app (𝟙_ (SuperVec k).1) = Functor.LaxMonoidal.ε B.embedding :=
      (Hom.isMonoidal f).unit
    exact (by
        rw [← hu]
        simp :
      𝟙 (𝟙_ B.carrier) ≫ (Functor.LaxMonoidal.ε B.embedding ≫
          B.embedding.map (𝟙 (𝟙_ (SuperVec k).1)) ≫ (Hom.iso f).inv.app (𝟙_ (SuperVec k).1) ≫
          (Hom.functor f).map (Functor.OplaxMonoidal.η A.embedding)) =
        Functor.LaxMonoidal.ε (Hom.functor f) ≫ (Hom.functor f).map (𝟙 (𝟙_ A.carrier)))
  · refine heq_of_eq ?_
    erw [Hom.comp_μ, Hom.comp_μ]
    have hμ : (Functor.LaxMonoidal.μ (Hom.functor f) (A.embedding.obj X.super)
          (A.embedding.obj Y.super) ≫
        (Hom.functor f).map (Functor.LaxMonoidal.μ A.embedding X.super Y.super)) ≫
        (Hom.iso f).hom.app (X.super ⊗ Y.super) =
      ((Hom.iso f).hom.app X.super ⊗ₘ (Hom.iso f).hom.app Y.super) ≫
        Functor.LaxMonoidal.μ B.embedding X.super Y.super :=
      (Hom.isMonoidal f).tensor X.super Y.super
    exact (by
        simp only [Category.id_comp, Category.assoc, CategoryTheory.Functor.map_id,
          Category.comp_id]
        rw [← tensorHom_comp_tensorHom]
        simp only [Category.assoc]
        rw [← reassoc_of% hμ, Iso.hom_inv_id_app_assoc, ← Functor.map_comp,
          Functor.Monoidal.μ_δ_assoc, Functor.LaxMonoidal.μ_natural_assoc, ← Functor.map_comp,
          tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id,
          CategoryTheory.Functor.map_id, Category.comp_id] :
      𝟙 ((Hom.functor f).obj X.obj ⊗ (Hom.functor f).obj Y.obj) ≫
          (((((Hom.functor f).map X.iso.inv ≫ (Hom.iso f).hom.app X.super) ⊗ₘ
            ((Hom.functor f).map Y.iso.inv ≫ (Hom.iso f).hom.app Y.super)) ≫
            Functor.LaxMonoidal.μ B.embedding X.super Y.super) ≫
          B.embedding.map (𝟙 (X.super ⊗ Y.super)) ≫
          (Hom.iso f).inv.app (X.super ⊗ Y.super) ≫
          (Hom.functor f).map
            (Functor.OplaxMonoidal.δ A.embedding X.super Y.super ≫ (X.iso.hom ⊗ₘ Y.iso.hom))) =
        Functor.LaxMonoidal.μ (Hom.functor f) X.obj Y.obj ≫
          (Hom.functor f).map (𝟙 (X.obj ⊗ Y.obj)))
  · refine heq_of_eq ?_
    erw [Hom.comp_iso, Hom.comp_iso]
    exact (by simp :
      (((Hom.functor f).map (𝟙 (A.embedding.obj e)) ≫ (Hom.iso f).hom.app e) ≫
          B.embedding.map (𝟙 e) ≫ 𝟙 (B.embedding.obj e)) ≫ 𝟙 (B.embedding.obj e) =
        (Hom.functor f).map (𝟙 (A.embedding.obj e)) ≫ (Hom.iso f).hom.app e)

theorem framedMap_toFixed (P : SVectNondegenerate k) [P.embedding.EssSurj] (f : A ⟶ B) :
    framedMap f ≫ toFixed B P = toFixed A P := by
  refine Hom.ext' rfl ?_ (fun X Y => ?_) (fun e => ?_) <;> refine heq_of_eq ?_
  · erw [Hom.comp_ε]
    exact (congrArg (_ ≫ ·) (P.embedding.map_id _)).trans (Category.comp_id _)
  · erw [Hom.comp_μ]
    exact (congrArg (_ ≫ ·) (P.embedding.map_id _)).trans (Category.comp_id _)
  · erw [Hom.comp_iso]
    exact (congrArg (· ≫ _) (P.embedding.map_id _)).trans (Category.id_comp _)

/-- An essentially surjective identification is kept by equivalences in both directions. -/
theorem essSurj_embedding_iff_of_hom (f : A ⟶ B) :
    A.embedding.EssSurj ↔ B.embedding.EssSurj := by
  have := (Hom.equivalence f).2.2
  refine ⟨fun _ => Functor.essSurj_of_iso (Hom.iso f), fun _ => ⟨fun X => ?_⟩⟩
  exact ⟨B.embedding.objPreimage ((Hom.functor f).obj X), ⟨(Hom.functor f).preimageIso
    ((Hom.iso f).app _ ≪≫ B.embedding.objObjPreimageIso _)⟩⟩

/-- The categories whose identification is essentially surjective: the component of super vector
spaces. -/
abbrev SuperComponent (k : Type 1) [Field k] : Type 2 :=
  ObjectProperty.FullSubcategory fun A : SVectNondegenerate k => A.embedding.EssSurj

instance (X : SuperComponent k) : X.obj.embedding.EssSurj := X.property

/-- Framing, as an endofunctor of the component. -/
noncomputable def framing : SuperComponent k ⥤ SuperComponent k where
  obj X := ⟨framed X.obj, inferInstanceAs (frame X.obj).EssSurj⟩
  map f := ObjectProperty.homMk (framedMap f.hom)
  map_id X := ObjectProperty.hom_ext _ (framedMap_id X.obj)
  map_comp f g := ObjectProperty.hom_ext _ (framedMap_comp f.hom g.hom)

/-- Forgetting the framing is natural. -/
noncomputable def framingToId : framing (k := k) ⟶ 𝟭 (SuperComponent k) where
  app X := ObjectProperty.homMk (toBase X.obj)
  naturality _ _ f := ObjectProperty.hom_ext _ (framedMap_toBase f.hom)

/-- Forgetting the object is natural. -/
noncomputable def framingToFixed (P : SuperComponent k) :
    framing (k := k) ⟶ (Functor.const (SuperComponent k)).obj P where
  app X := ObjectProperty.homMk (toFixed X.obj P.obj)
  naturality X Y f := ObjectProperty.hom_ext _ (by
    change framedMap f.hom ≫ toFixed Y.obj P.obj = toFixed X.obj P.obj ≫ 𝟙 P.obj
    rw [Category.comp_id]
    exact framedMap_toFixed P.obj f.hom)

/-- A category with one object and one morphism, in the universes of the component. -/
abbrev PointCat : Type 2 :=
  InducedCategory (Discrete PUnit.{2}) fun _ : PUnit.{3} => Discrete.mk PUnit.unit

/-- The object of that category. -/
def point : PointCat := PUnit.unit

/-- **The component of super vector spaces is contractible**: at every point of it the inclusion
of the point in the classifying space of the component is a weak homotopy equivalence. -/
theorem isWeakEquivalence_nerveMap_superComponent (P : SuperComponent k) :
    HigherCat.IsWeakEquivalence
      (nerveMap ((Functor.const PointCat).obj P)) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (nerveMap ((Functor.const (SuperComponent k)).obj point)) ?_ ?_
  · have h : (Functor.const PointCat).obj P ⋙
        (Functor.const (SuperComponent k)).obj point = 𝟭 PointCat :=
      Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
        (InducedCategory.hom_ext (Subsingleton.elim _ _))
    rw [← HigherCat.nerveMap_id, ← h]
    rfl
  · exact (HigherCat.homotopyClass_nerveMap_eq (framingToFixed P)).symm.trans
      (HigherCat.homotopyClass_nerveMap_eq framingToId)

end HigherFusion.SVectNondegenerate
