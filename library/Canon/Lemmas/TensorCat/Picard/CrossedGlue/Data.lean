/-
Gluing data for braided crossed extensions and their models in graded extensions.
-/
import Canon.Lemmas.TensorCat.GCentre.RelativeHalfBraiding
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.TensorCat.Picard.LiftRealisation

/-!
# Gluing data for braided crossed extensions

Invertible module categories over a braided category, indexed by a group, with products through
the reversed braiding and associativity isomorphisms that satisfy the pentagon exactly, are what a
braided crossed extension restricts to on its components.

* `TensorCat.ModuleGluingData C G`: such data.
* `TensorCat.LiftRealisation.gluingData`: a realisation of a lift with exact associativity
  isomorphisms gives such data.
* `TensorCat.ModuleGluingData.Model D`: a graded extension with comparisons of the data, whose
  associator is that of the data.
* `TensorCat.GradedExtension.CentralStructure E`: half-braidings of all objects of an extension
  with the trivial component, natural, multiplicative and extending the braiding of `C`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u t

variable {k : Type w} [Field k]

section Data

variable {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] [IsSemisimple C.carrier]

set_option linter.checkUnivs false in
/-- Invertible module categories indexed by `G`, their products through the reversed braiding and
associativity isomorphisms that satisfy the pentagon. -/
structure ModuleGluingData (C : FinTensorCat.{w, v, u} k) [BraidedCategory C.carrier]
    [IsSemisimple C.carrier] (G : Type t) [Group G] where
  /-- The module category of `g`. -/
  module : G → SemisimpleModuleCat k C
  /-- It is invertible. -/
  isInvertible (g : G) :
    @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ (module g)
  /-- The products. -/
  product {g h f : G} (e : g * h = f) :
    FinBimodCat.Composite (module g).revBimod (module h).revBimod (module f).revBimod
  /-- They are products of module categories. -/
  product_isModuleComposite {g h f : G} (e : g * h = f) :
    @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ (product e)
  /-- The associativity isomorphisms. -/
  assoc {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m) :
    BimodClass.AssocIso (product p) (product p') (product q) (product q')
  /-- They satisfy the pentagon. -/
  pentagon {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
    (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
    (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
    (a : (module g).revBimod.carrier) (b : (module h).revBimod.carrier)
    (c : (module l).revBimod.carrier) (d : (module n).revBimod.carrier) :
    ((assoc p₄ p₃ p₈ p₉).iso (((product p₁).functor.functor.obj a).obj b) c d).hom ≫
        ((assoc p₁ p₇ p₉ p₁₀).iso a b (((product p₃).functor.functor.obj c).obj d)).hom =
      ((product p₈).functor.functor.map ((assoc p₁ p₂ p₄ p₅).iso a b c).hom).app d ≫
        ((assoc p₅ p₆ p₈ p₁₀).iso a (((product p₂).functor.functor.obj b).obj c) d).hom ≫
          ((product p₁₀).functor.functor.obj a).map ((assoc p₂ p₃ p₆ p₇).iso b c d).hom

variable {G : Type t} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The gluing data of a realisation of a lift with exact associativity isomorphisms. -/
abbrev LiftRealisation.gluingData (R : LiftRealisation L)
    (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m),
      BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q'))
    (ha : ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
      (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
      (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
      (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
      (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
      ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
          ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
        ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
          ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
            ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom) :
    ModuleGluingData C G where
  module := R.module
  isInvertible := R.isInvertible
  product e := R.product e
  product_isModuleComposite e := R.product_isModuleComposite e
  assoc p q p' q' := a p q p' q'
  pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄ :=
    ha p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ b₁ b₂ b₃ b₄

end Data

variable {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier] {G : Type t} [Group G]

/-- A graded extension whose components are the module categories of `D`, with tensor product
and associator those of `D`. -/
structure ModuleGluingData.Model [IsSemisimple C.carrier] (D : ModuleGluingData C G) where
  /-- The extension. -/
  extension : GradedExtension C G
  /-- The inclusion of the module category of `g`. -/
  comp (g : G) : (D.module g).revBimod ⟶ extension.toBimod
  /-- It is full. -/
  comp_full (g : G) : (GradedExtension.intoTotal (comp g)).Full
  /-- It is faithful. -/
  comp_faithful (g : G) : (GradedExtension.intoTotal (comp g)).Faithful
  /-- Its essential image is the component. -/
  comp_essImage (g : G) (x : extension.total.carrier) :
    extension.grading.component g x ↔ (GradedExtension.intoTotal (comp g)).essImage x
  /-- The products are the tensor products. -/
  comparison {g h f : G} (e : g * h = f) :
    GradedExtension.Comparison (D.product e) (comp g) (comp h) (comp f)
  /-- The associativity isomorphisms are the associator. -/
  assocMap_eq {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) (a : (D.module g).revBimod.carrier) (b : (D.module h).revBimod.carrier)
      (c : (D.module l).revBimod.carrier) :
    haveI := comp_full m
    haveI := comp_faithful m
    (GradedExtension.Comparison.assocMap (comparison p) (comparison p') (comparison q)
      (comparison q') a b c).hom = ((D.assoc p q p' q').iso a b c).hom

namespace GradedExtension

/-- Half-braidings of all objects of an extension with the objects of the trivial component,
natural, multiplicative, and on the trivial component the inverse braiding of `C`. -/
structure CentralStructure (E : GradedExtension C G) where
  /-- The half-braiding of an object. -/
  σ (X : E.total.carrier) : RelativeHalfBraiding (E.grading.component 1) X
  /-- It is natural. -/
  naturality {X Y : E.total.carrier} (f : X ⟶ Y) (U : E.total.carrier)
      (hU : E.grading.component 1 U) :
    f ▷ U ≫ ((σ Y).β U hU).hom = ((σ X).β U hU).hom ≫ U ◁ f
  /-- On a tensor product it is made from those of the factors. -/
  tensor (X Y U : E.total.carrier) (hU : E.grading.component 1 U) :
    ((σ (X ⊗ Y)).β U hU).hom =
      (α_ X Y U).hom ≫ X ◁ ((σ Y).β U hU).hom ≫ (α_ X U Y).inv ≫
        ((σ X).β U hU).hom ▷ Y ≫ (α_ U X Y).hom
  /-- On the trivial component it is the inverse braiding of `C`. -/
  braiding (a b : C.carrier) :
    ((σ (E.incl.obj a)).β (E.incl.obj b) (E.ι.obj b).property).hom =
      μ E.incl a b ≫ E.incl.map (β_ b a).inv ≫ δ E.incl b a

end GradedExtension

end TensorCat

end
