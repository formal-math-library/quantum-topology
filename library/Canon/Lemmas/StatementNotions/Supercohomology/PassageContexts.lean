import Canon.Lemmas.StatementNotions.Supercohomology.InnerPassage
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleWittCover
import Canon.Lemmas.StatementNotions.Supercohomology.SignClasses
import Canon.Lemmas.StatementNotions.Supercohomology.SignedMorphisms

/-!
# Contexts with a passage of signs

Contexts of super vector spaces with invertible morphisms, in which the only nontrivial invertible
endomorphisms of the objects pass all 1-morphisms up to a fermion.

## Main definitions

* `StatementNotions.PassageContext`: such contexts.
* `StatementNotions.passageContexts`: their simplicial category with an involution, the parity.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion Bicategory
open FurtherProofs FurtherProofs.MultifusionClassification

noncomputable section

namespace StatementNotions

/-- A context of super vector spaces with invertible morphisms and a passage of endomorphisms of
order two.  These are the only nontrivial invertible endomorphisms of its objects. -/
structure PassageContext (w : ℂ) (n : SimplexCategoryᵒᵖ) where
  /-- The context. -/
  base : (invertibleContexts.obj n).carrier
  /-- The passage. -/
  passage : KappaPassage (base.1 : BimoduleContext ℂ n.unop.len).toCentralCat superLines w

namespace PassageContext

variable {w : ℂ} {n : SimplexCategoryᵒᵖ}

/-- The linear Gray category. -/
abbrev central (X : PassageContext w n) :
    CentralCat.{0, 0} ℂ (Fin (n.unop.len + 1)) (TensorCat.SuperVec.{0} ℂ).1 :=
  (X.base.1 : BimoduleContext ℂ n.unop.len).toCentralCat

theorem areSigns (X : PassageContext w n) : InvertibleClasses.AreSigns X.passage.cls :=
  X.passage.areSigns (X.base.1 : BimoduleContext ℂ n.unop.len).isInvertible X.base.2.1

/-- The morphisms are the pairs of a morphism of contexts and a function on the vertices to `ℤ/2`,
which is the sign for the passages. -/
instance : Category (PassageContext w n) where
  Hom X Y := {f : (⟨X.base⟩ : Signed invertibleContexts n) ⟶ ⟨Y.base⟩ //
    X.passage.IsMap f.2 Y.passage f.1.1.1}
  id X := ⟨𝟙 _, .id X.passage⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩

variable {X Y : PassageContext w n}

/-- The morphism of linear Gray categories. -/
abbrev mapCentral (f : X ⟶ Y) : X.central ⟶ Y.central := f.1.1.1.1

/-- The signs of a morphism. -/
abbrev signs (f : X ⟶ Y) : Fin (n.unop.len + 1) → ZMod 2 := f.1.2

variable {m : SimplexCategoryᵒᵖ}

/-- The restriction to a face. -/
def restrict (φ : m ⟶ n) : PassageContext w m ⥤ PassageContext w n where
  obj X := ⟨(invertibleContexts.map φ).1.obj X.base, X.passage.reindex φ.unop.toOrderHom⟩
  map f := ⟨((HigherFusion.signed invertibleContexts).map φ).1.map f.1,
    f.2.reindex φ.unop.toOrderHom⟩

theorem restrict_id (n : SimplexCategoryᵒᵖ) : restrict (w := w) (𝟙 n) = 𝟭 _ :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

theorem restrict_comp {l : SimplexCategoryᵒᵖ} (φ : l ⟶ m) (ψ : m ⟶ n) :
    restrict (w := w) (φ ≫ ψ) = restrict φ ⋙ restrict ψ :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The parity. -/
def parityAction (w : ℂ) (n : SimplexCategoryᵒᵖ) : IdInvolution (PassageContext w n) where
  app X := ⟨(((invertibleContexts.obj n).involution.app X.base, 1) :
    (X.base ⟶ X.base) × (Fin (n.unop.len + 1) → ZMod 2)), X.passage.isMap_parity⟩
  naturality f := Subtype.ext
    (((HigherFusion.signed invertibleContexts).obj n).involution.naturality f.1)
  square X := Subtype.ext
    (((HigherFusion.signed invertibleContexts).obj n).involution.square ⟨X.base⟩)

end PassageContext

/-- The contexts with passages, as a simplicial category with an involution. -/
def passageContexts (w : ℂ) : SimplexCategoryᵒᵖ ⥤ InvolutiveCat.{1} where
  obj n :=
    { carrier := PassageContext w n
      involution := PassageContext.parityAction w n }
  map φ := ⟨PassageContext.restrict φ, fun _ => rfl⟩
  map_id n := Subtype.ext (PassageContext.restrict_id n)
  map_comp φ ψ := Subtype.ext (PassageContext.restrict_comp φ ψ)

end StatementNotions
