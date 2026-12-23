/-
The homotopy 2-category of a tricategory.
-/
import Canon.CategoryTheory.Tricategory.Algebraic
import Canon.Lemmas.StatementNotions.HomotopyOneCategory

/-!
# The homotopy 2-category of a tricategory

The classes of 2-morphisms of a tricategory up to invertible 3-morphisms are the 2-morphisms of a
bicategory with the same objects and 1-morphisms.

## Main definitions

* `StatementNotions.HomotopyOneCategory.pairs T`: a pseudofunctor on pairs on classes.
* `StatementNotions.TricategoryClasses 𝒯`: the homotopy 2-category of a tricategory `𝒯`.
-/

universe w v u u₀

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace StatementNotions

namespace HomotopyOneCategory

variable {A B E : Type*} [Bicategory A] [Bicategory B] [Bicategory E]

/-- The image of a pair of classes under a pseudofunctor on pairs. -/
def pairMap (T : A × B ⥤ᵖ E) {a a' : A} {b b' : B} :
    ((⟨a⟩ : HomotopyOneCategory A) ⟶ ⟨a'⟩) → ((⟨b⟩ : HomotopyOneCategory B) ⟶ ⟨b'⟩) →
      ((⟨T.obj (a, b)⟩ : HomotopyOneCategory E) ⟶ ⟨T.obj (a', b')⟩) :=
  Quotient.map₂ (fun x y => T.map (x ×ₘ y)) fun _ _ h _ _ h' =>
    h.elim fun e => h'.elim fun e' => ⟨T.map₂Iso (Iso.prod e e')⟩

variable (T : A × B ⥤ᵖ E) {a a' a'' : A} {b b' b'' : B}

theorem pairMap_homMk (x : a ⟶ a') (y : b ⟶ b') :
    pairMap T (homMk x) (homMk y) = homMk (T.map (x ×ₘ y)) :=
  rfl

theorem pairMap_id : pairMap T (𝟙 (⟨a⟩ : HomotopyOneCategory A))
    (𝟙 (⟨b⟩ : HomotopyOneCategory B)) = 𝟙 _ :=
  Quotient.sound ⟨T.mapId (a, b)⟩

theorem pairMap_comp (f : (⟨a⟩ : HomotopyOneCategory A) ⟶ ⟨a'⟩)
    (f' : (⟨a'⟩ : HomotopyOneCategory A) ⟶ ⟨a''⟩) (g : (⟨b⟩ : HomotopyOneCategory B) ⟶ ⟨b'⟩)
    (g' : (⟨b'⟩ : HomotopyOneCategory B) ⟶ ⟨b''⟩) :
    pairMap T (f ≫ f') (g ≫ g') = pairMap T f g ≫ pairMap T f' g' := by
  induction f using Quotient.ind
  induction f' using Quotient.ind
  induction g using Quotient.ind
  induction g' using Quotient.ind
  exact Quotient.sound ⟨T.mapComp (_ ×ₘ _) (_ ×ₘ _)⟩

/-- The components of an invertible modification are invertible. -/
def appIso {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (e : η ≅ θ) (a : A) : η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m : η ⟶ η => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m : θ ⟶ θ => m.as.app a) e.inv_hom_id

/-- A component of an equivalence of pseudofunctors, as an isomorphism of classes. -/
def component {F G : A ⥤ᵖ B} (θ : F ≌ G) (a : A) :
    (⟨F.obj a⟩ : HomotopyOneCategory B) ≅ ⟨G.obj a⟩ where
  hom := homMk (θ.hom.app a)
  inv := homMk (θ.inv.app a)
  hom_inv_id := Quotient.sound ⟨(appIso θ.unit a).symm⟩
  inv_hom_id := Quotient.sound ⟨appIso θ.counit a⟩

end HomotopyOneCategory

open HomotopyOneCategory

/-- The homotopy 2-category of a tricategory `𝒯`. -/
structure TricategoryClasses (𝒯 : AlgebraicTricategory.{w, v, u, u₀}) where
  /-- The object of the tricategory. -/
  as : 𝒯.Obj

namespace TricategoryClasses

variable (𝒯 : AlgebraicTricategory.{w, v, u, u₀})

attribute [local instance] AlgebraicTricategory.homBicategory

variable {𝒯} {a b c d : 𝒯.Obj}

/-- Associators are natural on classes. -/
theorem pairMap_associator {f f' : 𝒯.Hom a b} {g g' : 𝒯.Hom b c} {h h' : 𝒯.Hom c d}
    (η : (⟨f⟩ : HomotopyOneCategory (𝒯.Hom a b)) ⟶ ⟨f'⟩)
    (θ : (⟨g⟩ : HomotopyOneCategory (𝒯.Hom b c)) ⟶ ⟨g'⟩)
    (ζ : (⟨h⟩ : HomotopyOneCategory (𝒯.Hom c d)) ⟶ ⟨h'⟩) :
    pairMap (𝒯.comp a c d) (pairMap (𝒯.comp a b c) η θ) ζ ≫
        (component (𝒯.associator a b c d) ((f', g'), h')).hom =
      (component (𝒯.associator a b c d) ((f, g), h)).hom ≫
        pairMap (𝒯.comp a b d) η (pairMap (𝒯.comp b c d) θ ζ) := by
  induction η using Quotient.ind
  induction θ using Quotient.ind
  induction ζ using Quotient.ind
  exact Quotient.sound ⟨(𝒯.associator a b c d).hom.naturality ((_ ×ₘ _) ×ₘ _)⟩

/-- Left unitors are natural on classes. -/
theorem pairMap_leftUnitor {f f' : 𝒯.Hom a b}
    (η : (⟨f⟩ : HomotopyOneCategory (𝒯.Hom a b)) ⟶ ⟨f'⟩) :
    pairMap (𝒯.comp a a b) (𝟙 (⟨idObj 𝒯.id a⟩ : HomotopyOneCategory (𝒯.Hom a a))) η ≫
        (component (𝒯.leftUnitor a b) f').hom =
      (component (𝒯.leftUnitor a b) f).hom ≫ η := by
  induction η using Quotient.ind
  exact Quotient.sound ⟨whiskerRightIso ((𝒯.comp a a b).map₂Iso
    (Iso.prod ((𝒯.id a).mapId pt).symm (Iso.refl _))) _ ≪≫ (𝒯.leftUnitor a b).hom.naturality _⟩

/-- Right unitors are natural on classes. -/
theorem pairMap_rightUnitor {f f' : 𝒯.Hom a b}
    (η : (⟨f⟩ : HomotopyOneCategory (𝒯.Hom a b)) ⟶ ⟨f'⟩) :
    pairMap (𝒯.comp a b b) η (𝟙 (⟨idObj 𝒯.id b⟩ : HomotopyOneCategory (𝒯.Hom b b))) ≫
        (component (𝒯.rightUnitor a b) f').hom =
      (component (𝒯.rightUnitor a b) f).hom ≫ η := by
  induction η using Quotient.ind
  exact Quotient.sound ⟨whiskerRightIso ((𝒯.comp a b b).map₂Iso
    (Iso.prod (Iso.refl _) ((𝒯.id b).mapId pt).symm)) _ ≪≫ (𝒯.rightUnitor a b).hom.naturality _⟩

variable (𝒯)

instance bicategory : Bicategory.{v, u} (TricategoryClasses 𝒯) where
  Hom a b := HomotopyOneCategory (𝒯.Hom a.as b.as)
  id a := ⟨idObj 𝒯.id a.as⟩
  comp f g := ⟨compObj 𝒯.comp f.as g.as⟩
  homCategory a b := HomotopyOneCategory.category
  whiskerLeft {a b c} f g h η := pairMap (𝒯.comp a.as b.as c.as) (𝟙 f) η
  whiskerRight {a b c} f g η h := pairMap (𝒯.comp a.as b.as c.as) η (𝟙 h)
  associator {a b c d} f g h :=
    component (𝒯.associator a.as b.as c.as d.as) ((f.as, g.as), h.as)
  leftUnitor {a b} f := component (𝒯.leftUnitor a.as b.as) f.as
  rightUnitor {a b} f := component (𝒯.rightUnitor a.as b.as) f.as
  whiskerLeft_id _ _ := pairMap_id _
  whiskerLeft_comp f _ _ _ η θ :=
    (congrArg (pairMap _ · (η ≫ θ)) (Category.comp_id (𝟙 f)).symm).trans (pairMap_comp ..)
  id_whiskerLeft η :=
    ((Iso.eq_comp_inv (component (𝒯.leftUnitor _ _) _)).2 (pairMap_leftUnitor η)).trans
      (Category.assoc ..)
  comp_whiskerLeft f g _ _ η := by
    have h := pairMap_associator (𝟙 f) (𝟙 g) η
    rw [pairMap_id] at h
    exact ((Iso.eq_comp_inv (component (𝒯.associator _ _ _ _) ((_, _), _))).2 h).trans
      (Category.assoc ..)
  id_whiskerRight _ _ := pairMap_id _
  comp_whiskerRight η θ h :=
    (congrArg (pairMap _ (η ≫ θ)) (Category.comp_id (𝟙 h)).symm).trans (pairMap_comp ..)
  whiskerRight_id η :=
    ((Iso.eq_comp_inv (component (𝒯.rightUnitor _ _) _)).2 (pairMap_rightUnitor η)).trans
      (Category.assoc ..)
  whiskerRight_comp η g h :=
    (Iso.eq_inv_comp (component (𝒯.associator _ _ _ _) ((_, _), _))).2
      ((pairMap_associator η (𝟙 g) (𝟙 h)).trans
        (congrArg (_ ≫ pairMap _ η ·) (pairMap_id _))).symm
  whisker_assoc f _ _ η h :=
    ((Iso.eq_comp_inv (component (𝒯.associator _ _ _ _) ((_, _), _))).2
      (pairMap_associator (𝟙 f) η (𝟙 h))).trans (Category.assoc ..)
  whisker_exchange η θ := by
    refine (pairMap_comp ..).symm.trans (Eq.trans ?_ (pairMap_comp ..))
    simp
  pentagon f g h i := Quotient.sound ⟨𝒯.pentagonator f.as g.as h.as i.as⟩
  triangle f g := Quotient.sound ⟨𝒯.middleUnit f.as g.as⟩

end TricategoryClasses

end StatementNotions
