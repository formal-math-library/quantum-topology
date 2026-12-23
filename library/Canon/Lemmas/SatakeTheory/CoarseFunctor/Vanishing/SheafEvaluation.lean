import Canon.Lemmas.SatakeTheory.Tori.Orbit.LabelOperations

/-!
# Sheaves of modules and actions of further colours

Let the objects of a category over the operators without scalars be colours with a module.  A module
without labels may have sheaves of colours, with all sets of labels, that are universal with an
arrow from their values to the pullbacks of the module.  An arrow from the value of a further colour
on one module to another module then gives arrows between the sheaves.

## Main definitions

* `SatakeTheory.KeepsLifts`: functors over a functor of the bases that keep cocartesian arrows.
* `SatakeTheory.IsColouring`: objects that are colours with a module.
* `SatakeTheory.SheafEvaluation`: the sheaves of modules.
* `SatakeTheory.ActionArrow`, `SatakeTheory.PulledAction`: arrows from the value of a further colour,
  with `SatakeTheory.ActionArrow.IsUniversal` and `SatakeTheory.ActionArrow.IsCouniversal`.
-/

universe w

open CategoryTheory LanglandsStatement LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

open NewLabels

/-- The functor `F` lies over `Φ` and keeps strongly cocartesian arrows. -/
structure KeepsLifts {𝒳 𝒴 𝒮 𝒯 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒮] [Category* 𝒯]
    (P : 𝒳 ⥤ 𝒮) (P' : 𝒴 ⥤ 𝒯) (Φ : 𝒮 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴) : Prop where
  isHomLift {X Y : 𝒮} {f : X ⟶ Y} {a b : 𝒳} {φ : a ⟶ b} (_ : P.IsHomLift f φ) :
    P'.IsHomLift (Φ.map f) (F.map φ)
  isStronglyCocartesian {X Y : 𝒮} {f : X ⟶ Y} {a b : 𝒳} {φ : a ⟶ b}
    (_ : P.IsStronglyCocartesian f φ) : P'.IsStronglyCocartesian (Φ.map f) (F.map φ)

variable {𝒟 𝒳 𝒴 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴]

/-- The objects of `𝒴` are pairs of colours, given by the functor `c`, and a module. -/
structure IsColouring (P : 𝒳 ⥤ FactorisationOperad.{w}) (P' : 𝒴 ⥤ PlainOperator.{w})
    (c : 𝒴 ⥤ 𝒳) : Prop extends KeepsLifts P' P PlainOperator.colours c where
  exists_lift {X Y : PlainOperator.{w}} (f : X ⟶ Y) {a : 𝒴} (_ : P'.obj a = X) :
    ∃ (b : 𝒴) (φ : a ⟶ b), P'.IsStronglyCocartesian f φ
  existsUnique {X : PlainOperator.{w}} {a v : 𝒴} {m : a ⟶ v}
    (_ : P'.IsStronglyCocartesian X.toModule m) {T : PlainOperator.{w}} (f : T ⟶ X) {z : 𝒴}
    {γ : c.obj z ⟶ c.obj a} (_ : P.IsHomLift (PlainOperator.colours.map f) γ) {b : z ⟶ v}
    (_ : P'.IsHomLift (f ≫ X.toModule) b) :
    ∃! g : z ⟶ a, P'.IsHomLift f g ∧ c.map g = γ ∧ g ≫ m = b
  exists_pair (X : PlainOperator.{w}) {v : 𝒴} (_ : P'.obj v = PlainOperator.moduleObject X.size)
    {K : 𝒳} (_ : P.obj K = X.points) : ∃ (a : 𝒴) (m : a ⟶ v) (γ : c.obj a ≅ K),
      P'.IsStronglyCocartesian X.toModule m ∧ P.IsHomLift (𝟙 X.points) γ.hom

/-- Sheaves of the modules in `𝒟` at all sets of labels, with an arrow from their value to the
pullback of the module to these labels. -/
structure SheafEvaluation (P : 𝒳 ⥤ FactorisationOperad.{w}) (P' : 𝒴 ⥤ PlainOperator.{w})
    (B : 𝒳 ⥤ 𝒴) (D : 𝒟 ⥤ 𝒴) where
  /-- The sheaves. -/
  sheaf : 𝒟 × NewLabels.{w} 0 ⥤ 𝒳
  /-- The modules with labels. -/
  pull : 𝒟 × NewLabels.{w} 0 ⥤ 𝒴
  /-- The pullback to the labels. -/
  toPull : CategoryTheory.Prod.fst _ _ ⋙ D ⟶ pull
  /-- The evaluation. -/
  eval : sheaf ⋙ B ⟶ pull
  isHomLift_sheaf {Z Z' : 𝒟 × NewLabels.{w} 0} (f : Z ⟶ Z') :
    P.IsHomLift (colour.map f.2) (sheaf.map f)
  isHomLift_pull {Z Z' : 𝒟 × NewLabels.{w} 0} (f : Z ⟶ Z') :
    P'.IsHomLift (labelledModule.map f.2) (pull.map f)
  isStronglyCocartesian_toPull (Z : 𝒟 × NewLabels.{w} 0) : P'.IsStronglyCocartesian
    (LabelledOperator.toRelabel.app ((over (PlainOperator.moduleObject 0)).obj Z.2)) (toPull.app Z)
  isHomLift_eval (Z : 𝒟 × NewLabels.{w} 0) : P'.IsHomLift (actOnModule Z.2) (eval.app Z)
  /-- The sheaf is universal with its evaluation. -/
  existsUnique (Z : 𝒟 × NewLabels.{w} 0) {K : 𝒳} {T : FactorisationOperad.{w}}
    (f : T ⟶ colour.obj Z.2) {ψ : B.obj K ⟶ pull.obj Z}
    (_ : P'.IsHomLift (PlainOperator.besideModule.map f ≫ actOnModule Z.2) ψ) :
    ∃! φ : K ⟶ sheaf.obj Z, P.IsHomLift f φ ∧ B.map φ ≫ eval.app Z = ψ

variable {P : 𝒳 ⥤ FactorisationOperad.{w}} {P' : 𝒴 ⥤ PlainOperator.{w}} {B : 𝒳 ⥤ 𝒴} {D : 𝒟 ⥤ 𝒴}

/-- The colour `C` with the labels `Q` acts on the module `G`, with an arrow from the value to the
pullback of `F` to these labels. -/
structure ActionArrow (S : SheafEvaluation P P' B D) (c : 𝒴 ⥤ 𝒳) (Q : NewLabels.{w} 0) (C : 𝒳)
    (G F : 𝒟) where
  /-- The colour beside the module. -/
  pair : 𝒴
  /-- The module. -/
  toModule : pair ⟶ D.obj G
  /-- The colour. -/
  colour : c.obj pair ≅ C
  /-- The action. -/
  act : pair ⟶ S.pull.obj (F, Q)
  isStronglyCocartesian : P'.IsStronglyCocartesian
    (PlainOperator.toModule (PlainOperator.besideModule.obj (NewLabels.colour.obj Q))) toModule
  isHomLift_colour : P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) colour.hom
  isHomLift_act : P'.IsHomLift (actOnModule Q) act

variable {S : SheafEvaluation P P' B D} {c : 𝒴 ⥤ 𝒳} {Q Q' : NewLabels.{w} 0} {C C' : 𝒳}
  {G G' F F' : 𝒟}

/-- Maps of the labels, the colours and the modules that are compatible with two actions. -/
def ActionArrow.IsMap (A' : ActionArrow S c Q' C' G' F') (A : ActionArrow S c Q C G F) (s : Q' ⟶ Q)
    (f : C' ⟶ C) (g : G' ⟶ G) (h : F' ⟶ F) : Prop :=
  ∃ e : A'.pair ⟶ A.pair,
    P'.IsHomLift (PlainOperator.besideModule.map (NewLabels.colour.map s)) e ∧
      e ≫ A.toModule = A'.toModule ≫ D.map g ∧ c.map e ≫ A.colour.hom = A'.colour.hom ≫ f ∧
        e ≫ A.act = A'.act ≫ S.pull.map ((h, s) : (F', Q') ⟶ (F, Q))

/-- The action is universal among those of the colour on modules, to a given one. -/
def ActionArrow.IsUniversal (A : ActionArrow S c Q C G F) : Prop :=
  ∀ ⦃M : 𝒟⦄ (A' : ActionArrow S c Q C M F), ∃! f : M ⟶ G, A'.IsMap A (𝟙 Q) (𝟙 C) f (𝟙 F)

/-- The action of a colour, on the pullback of the module to the labels `J`. -/
structure PulledAction (A : ActionArrow S c Q C G F) (J : NewLabels.{w} 0) where
  /-- The colour beside the module with labels. -/
  pair : 𝒴
  /-- The pullback. -/
  toPair : A.pair ⟶ pair
  /-- The action. -/
  act : pair ⟶ S.pull.obj (F, union.obj (J, Q))
  isStronglyCocartesian : P'.IsStronglyCocartesian
    (LabelledOperator.toRelabel.app (besideColour.obj (J, Q))) toPair
  isHomLift_act : P'.IsHomLift (actBeside.app (J, Q)) act
  exists_comp : ∃ a : S.pull.obj (F, Q) ⟶ S.pull.obj (F, union.obj (J, Q)),
    P'.IsHomLift (addLabels J Q) a ∧ S.toPull.app (F, Q) ≫ a = S.toPull.app (F, union.obj (J, Q)) ∧
      toPair ≫ act = A.act ≫ a

/-- The arrow is couniversal among those from values of the colour, with any further labels. -/
def ActionArrow.IsCouniversal (A : ActionArrow S c Q C G F) : Prop :=
  ∀ (J : NewLabels.{w} 0) (A' : PulledAction A J) {v : 𝒴} {γ : c.obj v ⟶ c.obj A'.pair} [IsIso γ]
    {ψ : v ⟶ S.pull.obj (F, union.obj (J, Q))}, P.IsHomLift (𝟙 (NewLabels.colour.obj Q)) γ →
      P'.IsHomLift (actBeside.app (J, Q)) ψ → ∃! g : v ⟶ A'.pair,
        P'.IsHomLift (𝟙 (LabelledOperator.relabel.obj (besideColour.obj (J, Q)))) g ∧
          c.map g = γ ∧ g ≫ A'.act = ψ

end SatakeTheory

end
