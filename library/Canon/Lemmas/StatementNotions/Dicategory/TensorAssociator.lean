/-
The associator of tensor products of 1-morphisms of a dicategory object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.Lemmas.StatementNotions.Dicategory.Correspondence
import Canon.Lemmas.StatementNotions.Dicategory.TensorLaws
import Canon.Lemmas.StatementNotions.Dicategory.TensorTriple
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Tensor

/-!
# The associator of tensor products

The associator of the 1-cells of a dicategory object in symmetric monoidal categories compares the
two threefold tensor products of 1-morphisms. It is compatible with 2-morphisms, with composites and
with identities.

## Main definitions

* `StatementNotions.HomBicategory.assocOneIso`: the comparison of the two threefold tensor products.

## Main results

* `StatementNotions.HomotopyTwoCategory.corresponds_tensorAssoc_map₂`,
  `StatementNotions.HomotopyTwoCategory.corresponds_tensorAssoc_mapComp`,
  `StatementNotions.HomotopyTwoCategory.corresponds_tensorAssoc_mapId`: the two threefold tensor
  products correspond along it.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  FieldTheoryResults.Dicategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomBicategory

open CellClasses Smc

attribute [local instance] monoidal symmetric braided

variable {C : Dicategory smc.{u, v}} {a a' b b' c c' : C.C₀.carrier}

/-- The isomorphism between the two threefold tensor products of 1-morphisms. -/
def assocOneIso (D : HomBicategory C a a') (E : HomBicategory C b b') (F : HomBicategory C c c') :
    (tensorOne (tensorOne D E) F).1 ≅ (tensorOne D (tensorOne E F)).1 :=
  assocIso (tensorOneIso (tensorOne D E) F) (tensorOneIso D E) (tensorOneIso D (tensorOne E F))
    (tensorOneIso E F)

/-- It is over the associator of sources. -/
theorem assocOneIso_source (D : HomBicategory C a a') (E : HomBicategory C b b')
    (F : HomBicategory C c c') :
    IsEqUpTo (C.s₀.toFunctor.map (assocOneIso D E F).hom) (α_ a b c).hom := by
  refine (isEqUpTo_of_eq (map_assocIso C.s₀ ..)).trans ((isEqUpTo_assocIso D.2.1 E.2.1 F.2.1
    (e₁ := .refl _) (e₁' := .refl _) (f₁ := .refl _) (f₁' := .refl _) ?_ ?_ ?_ ?_).trans
      (isEqUpTo_of_eq (by rw [assocIso_refl])))
  · exact (isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne (tensorOne D E) F).2.1
  · exact (isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne D E).2.1
  · exact (isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne D (tensorOne E F)).2.1
  · exact (isEqToHom_tensorOneIso_source _ _).isEqUpTo (tensorOne E F).2.1

/-- It is over the associator of targets. -/
theorem assocOneIso_target (D : HomBicategory C a a') (E : HomBicategory C b b')
    (F : HomBicategory C c c') :
    IsEqUpTo (C.t₀.toFunctor.map (assocOneIso D E F).hom) (α_ a' b' c').hom := by
  refine (isEqUpTo_of_eq (map_assocIso C.t₀ ..)).trans ((isEqUpTo_assocIso D.2.2 E.2.2 F.2.2
    (e₁ := .refl _) (e₁' := .refl _) (f₁ := .refl _) (f₁' := .refl _) ?_ ?_ ?_ ?_).trans
      (isEqUpTo_of_eq (by rw [assocIso_refl])))
  · exact (isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne (tensorOne D E) F).2.2
  · exact (isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne D E).2.2
  · exact (isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne D (tensorOne E F)).2.2
  · exact (isEqToHom_tensorOneIso_target _ _).isEqUpTo (tensorOne E F).2.2

/-- The associator of tensor products of 2-cells lies over those of their sources and targets. -/
theorem joins_assocIso {h g l m m' n n' : C.C₂.carrier} {x y x' y' p q r s t s' t' p' q' r' :
    C.C₁.carrier} {e : x ≅ y ⊗ r} {e' : y ≅ p ⊗ q} {u : x' ≅ p ⊗ y'} {u' : y' ≅ q ⊗ r}
    {f : s ≅ t ⊗ r'} {f' : t ≅ p' ⊗ q'} {w : s' ≅ p' ⊗ t'} {w' : t' ≅ q' ⊗ r'}
    (hm' : IsTensorCell e f m l m') (hm : IsTensorCell e' f' h g m) (hn' : IsTensorCell u w h n n')
    (hn : IsTensorCell u' w' g l n) (hp : C.src₁ h = p) (hq : C.src₁ g = q) (hr : C.src₁ l = r)
    (hp' : C.tgt₁ h = p') (hq' : C.tgt₁ g = q') (hr' : C.tgt₁ l = r') :
    Joins C.toCells (assocIso e e' u u').hom (assocIso f f' w w').hom m' n' := by
  obtain ⟨i, is, it⟩ := hm'
  obtain ⟨i', is', it'⟩ := hm
  obtain ⟨j, js, jt⟩ := hn'
  obtain ⟨j', js', jt'⟩ := hn
  exact ⟨assocIso i i' j j',
    (isEqUpTo_of_eq (map_assocIso C.s₁ ..)).trans (isEqUpTo_assocIso hp hq hr is is' js js'),
    (isEqUpTo_of_eq (map_assocIso C.t₁ ..)).trans (isEqUpTo_assocIso hp' hq' hr' it it' jt jt')⟩

end StatementNotions.HomBicategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory Smc

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {a b a' b' : HomotopyTwoCategory C}

section Reassociation

variable {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M)

/-- The unit constraint of the tensor product with brackets on the right. -/
theorem tensorRightAssoc_mapId (X : (M × M) × M) : ((tensorRightAssoc T).mapId X).hom =
    ((((Pseudofunctor.id M).prod T).comp T).mapId (X.1.1, (X.1.2, X.2))).hom :=
  let F := ((Pseudofunctor.id M).prod T).comp T
  (congrArg (· ≫ (F.mapId (X.1.1, (X.1.2, X.2))).hom) (F.map₂_id _)).trans (Category.id_comp _)

/-- The composition constraint of the tensor product with brackets on the right. -/
theorem tensorRightAssoc_mapComp {X Y Z : (M × M) × M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorRightAssoc T).mapComp f g).hom = ((((Pseudofunctor.id M).prod T).comp T).mapComp
      (f.1.1 ×ₘ (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ (g.1.2 ×ₘ g.2))).hom :=
  let F := ((Pseudofunctor.id M).prod T).comp T
  (congrArg (· ≫ (F.mapComp (f.1.1 ×ₘ (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ (g.1.2 ×ₘ g.2))).hom)
    (F.map₂_id _)).trans (Category.id_comp _)

end Reassociation

/-- Tensor products of companions, followed by a comparison of tensor products. -/
theorem IsCompanionClass.tensorClass_comp {D D' : a ⟶ b} {E E' : a' ⟶ b'}
    {F : (tensor C).obj (a, a') ⟶ (tensor C).obj (b, b')} {φ : D.as.1 ≅ D'.as.1}
    {ψ : E.as.1 ≅ E'.as.1} {x : D ⟶ D'} {y : E ⟶ E'} {k : F.as.1 ≅ D'.as.1 ⊗ E'.as.1}
    {z : (⟨tensorOne D'.as E'.as⟩ : (tensor C).obj (a, a') ⟶ (tensor C).obj (b, b')) ⟶ F}
    (hx : IsCompanionClass φ.hom x) (hy : IsCompanionClass ψ.hom y)
    (hz : IsCompanionClass (tensorOneIso D'.as E'.as ≪≫ k.symm).hom z) :
    IsCompanionClass (D := ⟨tensorOne D.as E.as⟩) (E := F)
      (tensorOneIso D.as E.as ≪≫ (φ ⊗ᵢ ψ) ≪≫ k.symm).hom (tensorClass x y ≫ z) := by
  obtain ⟨h, rfl, hh⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  obtain ⟨l, rfl, hl⟩ := hz
  refine ⟨tensorTwo h g ≫ l, rfl, ?_⟩
  have := isCompanion_comp ((isTensorTwo_tensorTwo h g).isTensorCell.isCompanion hh hg) hl
  convert this using 1
  simp

/-- The tensor product of identities is the class of a companion. -/
theorem isCompanionClass_tensor_mapId (a b : HomotopyTwoCategory C) :
    IsCompanionClass (D := (tensor C).map (𝟙 (a, b))) (E := 𝟙 ((tensor C).obj (a, b)))
      (tensorOneIso (idOne C a.cell) (idOne C b.cell) ≪≫
        (mapTensorIso C.id₁ (.refl (a.cell ⊗ b.cell))).symm).hom ((tensor C).mapId (a, b)).hom := by
  rw [← tensorIdOneIso_eq]
  exact isCompanionClass_companionIso ..

/-- The tensor product of composites is the class of a companion. -/
theorem isCompanionClass_tensor_mapComp {X Y Z : HomotopyTwoCategory C × HomotopyTwoCategory C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsCompanionClass (D := (tensor C).map (f ≫ g)) (E := (tensor C).map f ≫ (tensor C).map g)
      (tensorOneIso (hcomp f.1.as g.1.as) (hcomp f.2.as g.2.as) ≪≫
        (hcompTensorOneIso f.1.as g.1.as f.2.as g.2.as).symm).hom ((tensor C).mapComp f g).hom :=
  interchangeOne_eq f.1.as g.1.as f.2.as g.2.as ▸ isCompanionClass_companionIso ..

/-- The unit constraints of the two threefold tensor products correspond. -/
theorem corresponds_tensorAssoc_mapId (a b c : HomotopyTwoCategory C) :
    Corresponds (D := (tensorLeftAssoc (tensor C)).map (𝟙 ((a, b), c)))
      (E := 𝟙 ((tensorLeftAssoc (tensor C)).obj ((a, b), c)))
      (D' := (tensorRightAssoc (tensor C)).map (𝟙 ((a, b), c)))
      (E' := 𝟙 ((tensorRightAssoc (tensor C)).obj ((a, b), c)))
      (assocOneIso (idOne C a.cell) (idOne C b.cell) (idOne C c.cell)).hom
      (C.id₁.toFunctor.map (α_ a.cell b.cell c.cell).hom)
      ((tensorLeftAssoc (tensor C)).mapId ((a, b), c)).hom
      ((tensorRightAssoc (tensor C)).mapId ((a, b), c)).hom := by
  have h₁ := (isCompanionClass_tensor_mapId a b).tensorClass_comp (ψ := .refl _)
    (isCompanionClass_id (𝟙 c)) (isCompanionClass_tensor_mapId ((tensor C).obj (a, b)) c)
  have h₂ := IsCompanionClass.tensorClass_comp (φ := .refl _) (isCompanionClass_id (𝟙 a))
    (isCompanionClass_tensor_mapId b c) (isCompanionClass_tensor_mapId a ((tensor C).obj (b, c)))
  have e : C.id₁.toFunctor.map (α_ a.cell b.cell c.cell).hom = _ :=
    (congrArg (fun i => C.id₁.toFunctor.map i.hom)
      (assocIso_refl a.cell b.cell c.cell).symm).trans (map_assocIso C.id₁ ..)
  rw [tensorRightAssoc_mapId]
  exact h₁.corresponds h₂ ((congrArg (CategoryStruct.comp _) e).trans (comp_assocIso ..))

/-- The composition constraints of the two threefold tensor products correspond. -/
theorem corresponds_tensorAssoc_mapComp
    {X Y Z : (HomotopyTwoCategory C × HomotopyTwoCategory C) × HomotopyTwoCategory C} (f : X ⟶ Y)
    (g : Y ⟶ Z) (w) : Corresponds (D := (tensorLeftAssoc (tensor C)).map (f ≫ g))
      (E := (tensorLeftAssoc (tensor C)).map f ≫ (tensorLeftAssoc (tensor C)).map g)
      (D' := (tensorRightAssoc (tensor C)).map (f ≫ g))
      (E' := (tensorRightAssoc (tensor C)).map f ≫ (tensorRightAssoc (tensor C)).map g)
      (assocOneIso (hcomp f.1.1.as g.1.1.as) (hcomp f.1.2.as g.1.2.as) (hcomp f.2.as g.2.as)).hom
      (CellClasses.mapH (assocOneIso f.1.1.as f.1.2.as f.2.as).hom
        (assocOneIso g.1.1.as g.1.2.as g.2.as).hom w)
      ((tensorLeftAssoc (tensor C)).mapComp f g).hom
      ((tensorRightAssoc (tensor C)).mapComp f g).hom := by
  have h₁ := (isCompanionClass_tensor_mapComp f.1 g.1).tensorClass_comp (ψ := .refl _)
    (isCompanionClass_id (f.2 ≫ g.2))
    (isCompanionClass_tensor_mapComp ((tensor C).map f.1 ×ₘ f.2) ((tensor C).map g.1 ×ₘ g.2))
  have h₂ := IsCompanionClass.tensorClass_comp (φ := .refl _)
    (isCompanionClass_id (f.1.1 ≫ g.1.1))
    (isCompanionClass_tensor_mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2))
    (isCompanionClass_tensor_mapComp (f.1.1 ×ₘ (tensor C).map (f.1.2 ×ₘ f.2))
      (g.1.1 ×ₘ (tensor C).map (g.1.2 ×ₘ g.2)))
  rw [tensorRightAssoc_mapComp]
  exact h₁.corresponds h₂ ((congrArg (CategoryStruct.comp _) (mapH_assocIso ..)).trans
    (comp_assocIso ..))

/-- The two threefold tensor products of 2-morphisms correspond. -/
theorem corresponds_tensorAssoc_map₂
    {X Y : (HomotopyTwoCategory C × HomotopyTwoCategory C) × HomotopyTwoCategory C} {f g : X ⟶ Y}
    (η : f ⟶ g) : Corresponds (D := (tensorLeftAssoc (tensor C)).map f)
      (E := (tensorLeftAssoc (tensor C)).map g) (D' := (tensorRightAssoc (tensor C)).map f)
      (E' := (tensorRightAssoc (tensor C)).map g) (assocOneIso f.1.1.as f.1.2.as f.2.as).hom
      (assocOneIso g.1.1.as g.1.2.as g.2.as).hom ((tensorLeftAssoc (tensor C)).map₂ η)
      ((tensorRightAssoc (tensor C)).map₂ η) := by
  obtain ⟨⟨h, k⟩, l⟩ := η
  induction h using Quotient.ind with | _ h => ?_
  induction k using Quotient.ind with | _ k => ?_
  induction l using Quotient.ind with | _ l => ?_
  have w {a b c d} {D E : HomBicategory C a b} {D' E' : HomBicategory C c d} (h : D ⟶ E)
      (k : D' ⟶ E') := (isTensorTwo_tensorTwo h k).isTensorCell
  exact ⟨tensorTwo (tensorTwo h k) l, tensorTwo h (tensorTwo k l), rfl, rfl,
    joins_assocIso (w (tensorTwo h k) l) (w h k) (w h (tensorTwo k l)) (w k l) h.2.1 k.2.1 l.2.1
      h.2.2 k.2.2 l.2.2⟩

end StatementNotions.HomotopyTwoCategory
