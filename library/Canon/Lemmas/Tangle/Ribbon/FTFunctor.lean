import Canon.Tangle.FramedBraid
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.Ribbon.WordTops
import Canon.Lemmas.Tangle.Ribbon.Twist
import Canon.Lemmas.Tangle.Ribbon.Realisation

/-!
# The presented ribbon category and the category of framed tangles

The classes of framed tangles of the morphisms of the presented ribbon category
`TangleB.RibbonCat` are the values of a functor to the category `TangleB.FT` of framed tangles,
`TangleB.FT.classFunctor`.  It is the identity on objects and bijective on morphisms, and it
carries the tensor product, the associators and the unitors of the presented category to those of
the category of framed tangles; so it is a strict monoidal isomorphism of categories, with inverse
`TangleB.FT.wordFunctor`.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

open RibbonCat

/-- The functor from the presented ribbon category to the category of framed tangles: the
identity on the sign words, and on morphisms the class of framed tangles of a morphism. -/
noncomputable def classFunctor : RibbonCat ⥤ FT where
  obj v := v
  map f := FramedHom.stacking.real f
  map_id v := FramedHom.stacking.real_id v
  map_comp f g := FramedHom.stacking.real_comp f g

/-- The class functor is bijective on morphisms: every class of framed tangles is the class of
exactly one morphism of the presented ribbon category. -/
theorem classFunctor_map_bijective (v w : RibbonCat) :
    Function.Bijective (classFunctor.map : (v ⟶ w) → (classFunctor.obj v ⟶ classFunctor.obj w)) :=
  FramedHom.stacking.bijective_real FramedHom.stacking.exists_wordClass_eq
    FramedHom.stacking.ofWord_eq_of_wordClass_eq v w

/-- Two morphisms of the presented ribbon category with the same class of framed tangles are
equal. -/
theorem classFunctor_map_injective {v w : RibbonCat} {f g : v ⟶ w}
    (h : classFunctor.map f = classFunctor.map g) : f = g :=
  (classFunctor_map_bijective v w).1 h

/-- Every class of framed tangles is the class of a morphism of the presented ribbon category. -/
theorem exists_classFunctor_map_eq {v w : RibbonCat}
    (f : classFunctor.obj v ⟶ classFunctor.obj w) : ∃ g : v ⟶ w, classFunctor.map g = f :=
  (classFunctor_map_bijective v w).2 f

/-! ### The class functor is strict monoidal -/

/-- The class functor carries the whiskering on the left by a word to the whiskering on the left
by this word. -/
theorem classFunctor_map_whiskerLeft (u : RibbonCat) {v w : RibbonCat} (f : v ⟶ w) :
    classFunctor.map (u ◁ f) = classFunctor.obj u ◁ classFunctor.map f :=
  FramedHom.stacking.real_whiskerLeft u f

/-- The class functor carries the whiskering on the right by a word to the whiskering on the right
by this word. -/
theorem classFunctor_map_whiskerRight {v w : RibbonCat} (f : v ⟶ w) (u : RibbonCat) :
    classFunctor.map (f ▷ u) = classFunctor.map f ▷ classFunctor.obj u :=
  FramedHom.stacking.real_whiskerRight f u

/-- The class functor carries the tensor product of two morphisms to the tensor product of their
classes. -/
theorem classFunctor_map_tensorHom {u v w z : RibbonCat} (f : u ⟶ v) (g : w ⟶ z) :
    classFunctor.map (f ⊗ₘ g) = classFunctor.map f ⊗ₘ classFunctor.map g :=
  FramedHom.stacking.real_tensorHom f g

/-- The class functor carries the associators to the associators. -/
theorem classFunctor_map_associator_hom (u v w : RibbonCat) :
    classFunctor.map (α_ u v w).hom =
      (α_ (classFunctor.obj u) (classFunctor.obj v) (classFunctor.obj w)).hom := by
  rw [associator_hom_eq, eqToHom_map]
  rfl

/-- The class functor carries the associator isomorphisms to the associator isomorphisms. -/
theorem classFunctor_mapIso_associator (u v w : RibbonCat) :
    classFunctor.mapIso (α_ u v w) =
      α_ (classFunctor.obj u) (classFunctor.obj v) (classFunctor.obj w) :=
  Iso.ext (classFunctor_map_associator_hom u v w)

/-- The class functor carries the inverses of the associators to the inverses of the associators. -/
theorem classFunctor_map_associator_inv (u v w : RibbonCat) :
    classFunctor.map (α_ u v w).inv =
      (α_ (classFunctor.obj u) (classFunctor.obj v) (classFunctor.obj w)).inv :=
  congrArg Iso.inv (classFunctor_mapIso_associator u v w)

/-- The class functor carries the left unitors to the left unitors. -/
theorem classFunctor_map_leftUnitor_hom (v : RibbonCat) :
    classFunctor.map (λ_ v).hom = (λ_ (classFunctor.obj v)).hom :=
  (congrArg classFunctor.map (leftUnitor_hom_eq v)).trans (classFunctor.map_id v)

/-- The class functor carries the right unitors to the right unitors. -/
theorem classFunctor_map_rightUnitor_hom (v : RibbonCat) :
    classFunctor.map (ρ_ v).hom = (ρ_ (classFunctor.obj v)).hom := by
  rw [rightUnitor_hom_eq, eqToHom_map]
  rfl

/-- The class functor carries the right unitor isomorphisms to the right unitor isomorphisms. -/
theorem classFunctor_mapIso_rightUnitor (v : RibbonCat) :
    classFunctor.mapIso (ρ_ v) = ρ_ (classFunctor.obj v) :=
  Iso.ext (classFunctor_map_rightUnitor_hom v)

/-- The class functor carries the inverses of the right unitors to the inverses of the right
unitors. -/
theorem classFunctor_map_rightUnitor_inv (v : RibbonCat) :
    classFunctor.map (ρ_ v).inv = (ρ_ (classFunctor.obj v)).inv :=
  congrArg Iso.inv (classFunctor_mapIso_rightUnitor v)

/-- The class functor is monoidal, with identities as structure morphisms. -/
noncomputable instance classFunctor_monoidal : classFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f u =>
        (Category.comp_id _).trans
          ((classFunctor_map_whiskerRight f u).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun u f =>
        (Category.comp_id _).trans
          ((classFunctor_map_whiskerLeft u f).symm.trans (Category.id_comp _).symm)
      associativity := fun u v w => by
        refine Eq.trans ?_ (Eq.trans (classFunctor_map_associator_hom u v w) ?_)
        · erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        · erw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
      left_unitality := fun v => by
        refine Eq.trans (classFunctor_map_leftUnitor_hom v).symm ?_
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun v => by
        refine Eq.trans (classFunctor_map_rightUnitor_hom v).symm ?_
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] }

/-! ### The inverse of the class functor -/

/-- The morphism of the presented ribbon category whose class of framed tangles is `f`. -/
noncomputable def wordHom {v w : RibbonCat} (f : classFunctor.obj v ⟶ classFunctor.obj w) :
    v ⟶ w :=
  (Equiv.ofBijective _ (classFunctor_map_bijective v w)).symm f

/-- The class of the morphism with the class `f` is `f`. -/
theorem classFunctor_map_wordHom {v w : RibbonCat}
    (f : classFunctor.obj v ⟶ classFunctor.obj w) : classFunctor.map (wordHom f) = f :=
  (Equiv.ofBijective _ (classFunctor_map_bijective v w)).apply_symm_apply f

/-- The morphism with the class of `g` is `g`. -/
theorem wordHom_classFunctor_map {v w : RibbonCat} (g : v ⟶ w) :
    wordHom (classFunctor.map g) = g :=
  (Equiv.ofBijective _ (classFunctor_map_bijective v w)).symm_apply_apply g

/-- The functor from the category of framed tangles to the presented ribbon category: the
identity on the sign words, and on morphisms the morphism with a given class; it is the inverse
of the class functor. -/
noncomputable def wordFunctor : FT ⥤ RibbonCat where
  obj v := ofList v
  map f := wordHom (v := ofList _) (w := ofList _) f
  map_id v := classFunctor_map_injective
    ((classFunctor_map_wordHom _).trans (classFunctor.map_id (ofList v)).symm)
  map_comp f g := classFunctor_map_injective
    ((classFunctor_map_wordHom _).trans
      ((congrArg₂ (· ≫ ·) (classFunctor_map_wordHom f).symm
        (classFunctor_map_wordHom g).symm).trans (classFunctor.map_comp _ _).symm))

/-- The class functor after its inverse is the identity on the classes of framed tangles. -/
theorem classFunctor_map_wordFunctor_map {v w : FT} (f : v ⟶ w) :
    classFunctor.map (wordFunctor.map f) = f :=
  classFunctor_map_wordHom (v := ofList v) (w := ofList w) f

/-- The inverse of the class functor is faithful. -/
instance : wordFunctor.Faithful where
  map_injective {_ _} f g h :=
    (classFunctor_map_wordFunctor_map f).symm.trans
      ((congrArg classFunctor.map h).trans (classFunctor_map_wordFunctor_map g))

/-! ### The inverse functor is strict monoidal -/

/-- The inverse of the class functor carries the whiskering on the right by a word to the
whiskering on the right by this word. -/
theorem wordFunctor_map_whiskerRight {v w : FT} (f : v ⟶ w) (u : FT) :
    wordFunctor.map (f ▷ u) = wordFunctor.map f ▷ wordFunctor.obj u :=
  classFunctor_map_injective ((classFunctor_map_wordFunctor_map _).trans
    ((congrArg (· ▷ u) (classFunctor_map_wordFunctor_map f).symm).trans
      (classFunctor_map_whiskerRight (wordFunctor.map f) (wordFunctor.obj u)).symm))

/-- The inverse of the class functor carries the whiskering on the left by a word to the
whiskering on the left by this word. -/
theorem wordFunctor_map_whiskerLeft (u : FT) {v w : FT} (f : v ⟶ w) :
    wordFunctor.map (u ◁ f) = wordFunctor.obj u ◁ wordFunctor.map f :=
  classFunctor_map_injective ((classFunctor_map_wordFunctor_map _).trans
    ((congrArg (u ◁ ·) (classFunctor_map_wordFunctor_map f).symm).trans
      (classFunctor_map_whiskerLeft (wordFunctor.obj u) (wordFunctor.map f)).symm))

/-- The inverse of the class functor carries the associators to the associators. -/
theorem wordFunctor_map_associator_hom (u v w : FT) :
    wordFunctor.map (α_ u v w).hom =
      (α_ (wordFunctor.obj u) (wordFunctor.obj v) (wordFunctor.obj w)).hom :=
  classFunctor_map_injective ((classFunctor_map_wordFunctor_map _).trans
    (classFunctor_map_associator_hom (wordFunctor.obj u) (wordFunctor.obj v)
      (wordFunctor.obj w)).symm)

/-- The inverse of the class functor carries the left unitors to the left unitors. -/
theorem wordFunctor_map_leftUnitor_hom (v : FT) :
    wordFunctor.map (λ_ v).hom = (λ_ (wordFunctor.obj v)).hom :=
  classFunctor_map_injective ((classFunctor_map_wordFunctor_map _).trans
    (classFunctor_map_leftUnitor_hom (wordFunctor.obj v)).symm)

/-- The inverse of the class functor carries the right unitors to the right unitors. -/
theorem wordFunctor_map_rightUnitor_hom (v : FT) :
    wordFunctor.map (ρ_ v).hom = (ρ_ (wordFunctor.obj v)).hom :=
  classFunctor_map_injective ((classFunctor_map_wordFunctor_map _).trans
    (classFunctor_map_rightUnitor_hom (wordFunctor.obj v)).symm)

/-- The inverse of the class functor is monoidal, with identities as structure morphisms. -/
noncomputable instance wordFunctor_monoidal : wordFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f u =>
        (Category.comp_id _).trans
          ((wordFunctor_map_whiskerRight f u).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun u f =>
        (Category.comp_id _).trans
          ((wordFunctor_map_whiskerLeft u f).symm.trans (Category.id_comp _).symm)
      associativity := fun u v w => by
        have h : (α_ (wordFunctor.obj u) (wordFunctor.obj v) (wordFunctor.obj w)).hom =
            (α_ (wordFunctor.obj u) (wordFunctor.obj v) (wordFunctor.obj w)).hom ≫
              wordFunctor.obj u ◁ 𝟙 (wordFunctor.obj v ⊗ wordFunctor.obj w) ≫
                𝟙 (wordFunctor.obj u ⊗ wordFunctor.obj v ⊗ wordFunctor.obj w) := by
          rw [MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
        refine Eq.trans ?_ (Eq.trans (wordFunctor_map_associator_hom u v w) h)
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
      left_unitality := fun v => by
        refine Eq.trans (wordFunctor_map_leftUnitor_hom v).symm ?_
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun v => by
        refine Eq.trans (wordFunctor_map_rightUnitor_hom v).symm ?_
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] }

end FT

end TangleB
