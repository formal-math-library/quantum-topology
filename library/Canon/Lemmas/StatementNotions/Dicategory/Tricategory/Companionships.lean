/-
The ways in which a 2-morphism of a dicategory object is a companion.
-/
import Canon.Lemmas.StatementNotions.Dicategory.Tricategory.CompositionCompanions

/-!
# Companions of an isomorphism of 1-cells

A 2-morphism of a dicategory object is a companion of an isomorphism of 1-cells when an identity is
isomorphic to it, over an identity and the isomorphism. Composites of companions are companions of
the composite, and so are companions side by side. Two companions of one isomorphism are isomorphic.

## Main definitions

* `StatementNotions.HomBicategory.Companionship.compare`: the comparison of two companions.
* `StatementNotions.HomBicategory.Companionship.threeAssociators`,
  `StatementNotions.HomBicategory.Companionship.twoAssociators`: the two ways to move the brackets of
  a fourfold composite.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions.HomBicategory

variable {K : ConcreteTwoCategory.{u, v}} {C : Dicategory K} {a b c : ZeroCell C}
  {D E G : HomBicategory C a b} {F H : HomBicategory C b c}

namespace Companionship

variable {φ φ' : Tight D E} {ψ : Tight E G} {θ : Tight F H} {f f' : D ⟶ E} {g : E ⟶ G} {h : F ⟶ H}

/-- The companion of an isomorphism. -/
abbrev companion (φ : Tight D E) : Companionship φ φ.companion := φ.chosen.2

/-- The isomorphism to a companion is over isomorphisms of 1-cells. -/
theorem isOver (p : Companionship φ f) : IsOver (Tight.refl D).1.hom φ.1.hom p.1.hom := p.2

/-- An identity is the companion of an identity. -/
def id (D : HomBicategory C a b) : Companionship (Tight.refl D) (𝟙 D) :=
  ⟨Iso.refl _, isOver_id _⟩

/-- A companion after an isomorphism of 1-cells is over it and the composite. -/
theorem isOver_after (φ : Tight D E) (q : Companionship ψ g) :
    IsOver (f := 𝟙 D) (f' := g) φ.1.hom (φ.trans ψ).1.hom
      (C.id₂.toFunctor.mapIso φ.1 ≪≫ q.1).hom :=
  ((isOver_idMap φ.1.hom).comp q.2).congr (Category.comp_id _) rfl

/-- Two companions, one above the other. -/
theorem composable_after (p : Companionship φ f) (q : Companionship ψ g) :
    IsEqUpTo (C.t₁.toFunctor.map p.1.hom)
      (C.s₁.toFunctor.map (C.id₂.toFunctor.mapIso φ.1 ≪≫ q.1).hom) :=
  p.2.composable (isOver_after φ q)

/-- They are over an identity and the composite. -/
theorem isOver_comp (p : Companionship φ f) (q : Companionship ψ g) :
    IsOver (f' := f ≫ g) (Tight.refl D).1.hom (φ.trans ψ).1.hom (toCellIso (λ_ (𝟙 D)).symm ≪≫
      C.mapV p.1 (C.id₂.toFunctor.mapIso φ.1 ≪≫ q.1) (composable_after p q)).hom :=
  ((isOver_val _).comp (p.2.stack (isOver_after φ q))).congr (Category.comp_id _)
    (Category.id_comp _)

/-- A composite of companions is the companion of the composite. -/
def comp (p : Companionship φ f) (q : Companionship ψ g) : Companionship (φ.trans ψ) (f ≫ g) :=
  ⟨toCellIso (λ_ (𝟙 D)).symm ≪≫ C.mapV p.1 (C.id₂.toFunctor.mapIso φ.1 ≪≫ q.1)
    (composable_after p q), isOver_comp p q⟩

/-- A companion is composable with an identity on its right. -/
theorem composable_right (p : Companionship φ f) (F : HomBicategory C b c) :
    IsEqUpTo (C.t₀.toFunctor.map (C.t₁.toFunctor.map p.1.hom))
      (C.s₀.toFunctor.map (Iso.refl F.1).hom) :=
  p.isOver.right (Tight.refl F)

/-- A companion is composable with an isomorphism of 1-cells on its left. -/
theorem composable_left (φ : Tight D E) (q : Companionship θ h) :
    IsEqUpTo (C.t₀.toFunctor.map φ.1.hom) (C.s₀.toFunctor.map (C.s₁.toFunctor.map q.1.hom)) :=
  q.isOver.left φ

/-- Two companions side by side. -/
theorem composable_beside (p : Companionship φ f) (q : Companionship θ h) :
    IsEqUpTo (C.t₁.toFunctor.map (C.mapR p.1 (Iso.refl F.1) (composable_right p F)).hom)
      (C.s₁.toFunctor.map (C.mapL φ.1 q.1 (composable_left φ q)).hom) :=
  (p.isOver.sideR (Tight.refl F)).composable (q.isOver.sideL φ)

/-- They are over an identity and the composite. -/
theorem isOver_beside (p : Companionship φ f) (q : Companionship θ h) :
    IsOver (f' := HomBicategory.beside f h) (Tight.refl (HomBicategory.hcomp D F)).1.hom
      (φ.hcomp θ).1.hom (toCellIso ((composition C a b c).mapId (D, F)).symm ≪≫
        C.mapV (C.mapR p.1 (Iso.refl F.1) (composable_right p F))
          (C.mapL φ.1 q.1 (composable_left φ q)) (composable_beside p q)).hom :=
  ((isOver_val _).comp ((isOver_besideOver p.isOver q.isOver).congr
    (congrArg (·.1.hom) (Tight.refl_hcomp D F)) rfl)).congr (Category.comp_id _)
      (Category.id_comp _)

/-- Companions side by side are the companion of the composite. -/
def beside (p : Companionship φ f) (q : Companionship θ h) :
    Companionship (φ.hcomp θ) (HomBicategory.beside f h) :=
  ⟨toCellIso ((composition C a b c).mapId (D, F)).symm ≪≫
    C.mapV (C.mapR p.1 (Iso.refl F.1) (composable_right p F))
      (C.mapL φ.1 q.1 (composable_left φ q)) (composable_beside p q), isOver_beside p q⟩

/-- The comparison of two companions is over identities. -/
theorem isOver_compare (p : Companionship φ f) (q : Companionship φ' f') (h : φ = φ') :
    IsOver (𝟙 D.1) (𝟙 E.1) (p.1.symm ≪≫ q.1).hom :=
  ((IsOver.inv (φ := (Tight.refl D).1) (ψ := φ.1) p.2).comp q.2).congr (Category.comp_id _)
    (h ▸ φ.1.inv_hom_id)

/-- Two companions of one isomorphism are isomorphic. -/
def compare (p : Companionship φ f) (q : Companionship φ' f') (h : φ = φ') : f ≅ f' :=
  ofCellIso (p.1.symm ≪≫ q.1) (isOver_compare p q h)

section Associators

variable {d e : ZeroCell C} (A : HomBicategory C a b) (B : HomBicategory C b c)
  (D : HomBicategory C c d) (E : HomBicategory C d e)

/-- The three associators that move the brackets of a fourfold composite to the right are the
companion of a composite. -/
def threeAssociators : Companionship (((assocTight A B D).hcomp (Tight.refl E)).trans
      ((assocTight A (HomBicategory.hcomp B D) E).trans ((Tight.refl A).hcomp (assocTight B D E))))
    (HomBicategory.beside (assocOne A B D) (𝟙 E) ≫ assocOne A (HomBicategory.hcomp B D) E ≫
      HomBicategory.beside (𝟙 A) (assocOne B D E)) :=
  .comp (.beside (.companion (assocTight A B D)) (.id E))
    (.comp (.companion (assocTight A (HomBicategory.hcomp B D) E))
      (.beside (.id A) (.companion (assocTight B D E))))

/-- The two associators that do so are the companion of a composite. -/
def twoAssociators : Companionship ((assocTight (HomBicategory.hcomp A B) D E).trans
      (assocTight A B (HomBicategory.hcomp D E)))
    (assocOne (HomBicategory.hcomp A B) D E ≫ assocOne A B (HomBicategory.hcomp D E)) :=
  .comp (.companion (assocTight (HomBicategory.hcomp A B) D E))
    (.companion (assocTight A B (HomBicategory.hcomp D E)))

end Associators

end Companionship

end StatementNotions.HomBicategory
