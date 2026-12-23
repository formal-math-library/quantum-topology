/-
The free linearisation of a monoidal bicategory.
-/
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange
import Canon.Lemmas.Supplements.FreeLinear.Bicategory

/-!
# The free linearisation of a monoidal bicategory

The free linearisation of a monoidal bicategory is a monoidal bicategory: the tensor product extends
bilinearly to 2-morphisms, and all other structure is that of the given monoidal bicategory, whose
laws hold in the linearisation as they stand.

## Main definitions

* `Supplements.FreeLinear.tensor`: the bilinear extension of the tensor product.
* `Supplements.FreeLinear.monoidal`: the linearisation of a monoidal bicategory.
-/

universe w₀ w v u

open CategoryTheory Bicategory MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements.FreeLinear

variable (k : Type w₀) [Field k] {B : Type u} [Bicategory.{w, v} B]

/-- The bilinear extension of a tensor product. -/
def tensor (T : B × B ⥤ᵖ B) : TwoHull k B × TwoHull k B ⥤ᵖ TwoHull k B where
  obj X := T.obj X
  map f := T.map f
  map₂ η := Combination.map₂ (fun a b => T.map₂ ⟨a, b⟩) η.1 η.2
  map₂_id f := congrArg (Combination.of k) (T.map₂_id f)
  map₂_comp η θ := Combination.ext fun φ => congrArg (Combination.eval η.1) (funext fun a =>
    (Combination.eval_comm θ.1 η.2 _).trans <| congrArg (Combination.eval η.2) (funext fun b =>
      congrArg (Combination.eval θ.1) (funext fun c => congrArg (Combination.eval θ.2)
        (funext fun d => congrArg φ (T.map₂_comp ⟨a, b⟩ ⟨c, d⟩)))))
  mapId X := isoOf k (T.mapId X)
  mapComp f g := isoOf k (T.mapComp f g)
  map₂_whisker_left f _ _ η := Combination.ext fun φ => congrArg (Combination.eval η.1)
    (funext fun a => congrArg (Combination.eval η.2)
      (funext fun b => congrArg φ (T.map₂_whisker_left f ⟨a, b⟩)))
  map₂_whisker_right η h := Combination.ext fun φ => congrArg (Combination.eval η.1)
    (funext fun a => congrArg (Combination.eval η.2)
      (funext fun b => congrArg φ (T.map₂_whisker_right ⟨a, b⟩ h)))
  map₂_associator f g h := congrArg (Combination.of k) (T.map₂_associator f g h)
  map₂_left_unitor f := congrArg (Combination.of k) (T.map₂_left_unitor f)
  map₂_right_unitor f := congrArg (Combination.of k) (T.map₂_right_unitor f)

/-- The trilinear extension of a tensor product with associators. -/
def tensorAssociator (S : TensorAssociator B) : TensorAssociator (TwoHull k B) where
  tensor := tensor k S.tensor
  associator :=
    { hom :=
        { app X := S.associator.hom.app X
          naturality f := isoOf k (S.associator.hom.naturality f)
          naturality_naturality η := Combination.ext fun φ =>
            congrArg (Combination.eval η.1.1) (funext fun a =>
              congrArg (Combination.eval η.1.2) (funext fun b =>
                congrArg (Combination.eval η.2) (funext fun c =>
                  congrArg φ (S.associator.hom.naturality_naturality ⟨⟨a, b⟩, c⟩))))
          naturality_id X := congrArg (Combination.of k) (S.associator.hom.naturality_id X)
          naturality_comp f g := congrArg (Combination.of k)
            (S.associator.hom.naturality_comp f g) }
      inv :=
        { app X := S.associator.inv.app X
          naturality f := isoOf k (S.associator.inv.naturality f)
          naturality_naturality η := Combination.ext fun φ =>
            congrArg (Combination.eval η.1.1) (funext fun a =>
              congrArg (Combination.eval η.1.2) (funext fun b =>
                congrArg (Combination.eval η.2) (funext fun c =>
                  congrArg φ (S.associator.inv.naturality_naturality ⟨⟨a, b⟩, c⟩))))
          naturality_id X := congrArg (Combination.of k) (S.associator.inv.naturality_id X)
          naturality_comp f g := congrArg (Combination.of k)
            (S.associator.inv.naturality_comp f g) }
      unit := Pseudofunctor.StrongTrans.isoMk (fun X => isoOf k (modIso S.associator.unit X))
        fun f => congrArg (Combination.of k) (S.associator.unit.hom.as.naturality f)
      counit := Pseudofunctor.StrongTrans.isoMk (fun X => isoOf k (modIso S.associator.counit X))
        fun f => congrArg (Combination.of k) (S.associator.counit.hom.as.naturality f)
      left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X =>
        congrArg (Combination.of k)
          (congrArg (fun m => m.as.app X) S.associator.left_triangle_hom)) }

/-- The pentagonator of the linearisation. -/
def pentagonator {S : TensorAssociator B} (π : Pentagonator S) :
    Pentagonator (tensorAssociator k S) where
  app a b c d := isoOf k (π.app a b c d)
  naturality f g h l := congrArg (Combination.of k) (π.naturality f g h l)

/-- The linear extension of a pseudofunctor. -/
def extend (F : B ⥤ᵖ B) : TwoHull k B ⥤ᵖ TwoHull k B where
  obj a := F.obj a
  map f := F.map f
  map₂ η := Combination.map (fun η => F.map₂ η) η
  map₂_id f := congrArg (Combination.of k) (F.map₂_id f)
  map₂_comp η θ := Combination.ext fun φ => congrArg (Combination.eval η) (funext fun η =>
    congrArg (Combination.eval θ) (funext fun θ => congrArg φ (F.map₂_comp η θ)))
  mapId a := isoOf k (F.mapId a)
  mapComp f g := isoOf k (F.mapComp f g)
  map₂_whisker_left f _ _ η := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun η => congrArg φ (F.map₂_whisker_left f η))
  map₂_whisker_right η h := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun η => congrArg φ (F.map₂_whisker_right η h))
  map₂_associator f g h := congrArg (Combination.of k) (F.map₂_associator f g h)
  map₂_left_unitor f := congrArg (Combination.of k) (F.map₂_left_unitor f)
  map₂_right_unitor f := congrArg (Combination.of k) (F.map₂_right_unitor f)

/-- The linear extension of a transformation. -/
def extendTrans {F G : B ⥤ᵖ B} (σ : F ⟶ G) : extend k F ⟶ extend k G where
  app a := σ.app a
  naturality f := isoOf k (σ.naturality f)
  naturality_naturality η := Combination.ext fun φ => congrArg (Combination.eval η)
    (funext fun η => congrArg φ (σ.naturality_naturality η))
  naturality_id a := congrArg (Combination.of k) (σ.naturality_id a)
  naturality_comp f g := congrArg (Combination.of k) (σ.naturality_comp f g)

/-- The linear extension of an equivalence of pseudofunctors. -/
def extendEquivalence {F G : B ⥤ᵖ B} (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence (extend k F) (extend k G) where
  hom := extendTrans k e.hom
  inv := extendTrans k e.inv
  unit := Pseudofunctor.StrongTrans.isoMk (fun a => isoOf k (modIso e.unit a))
    fun f => congrArg (Combination.of k) (e.unit.hom.as.naturality f)
  counit := Pseudofunctor.StrongTrans.isoMk (fun a => isoOf k (modIso e.counit a))
    fun f => congrArg (Combination.of k) (e.counit.hom.as.naturality f)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun a =>
    congrArg (Combination.of k) (congrArg (fun m => m.as.app a) e.left_triangle_hom))

/-- The unit object of the linearisation. -/
def tensorUnit {S : TensorAssociator B} (U : TensorUnit S) :
    TensorUnit (tensorAssociator k S) where
  unit := U.unit
  leftUnitor := extendEquivalence k U.leftUnitor
  rightUnitor := extendEquivalence k U.rightUnitor

set_option maxRecDepth 1000 in
/-- The linearisation of a monoidal bicategory. -/
def monoidal (M : MonoidalBicategory B) : MonoidalBicategory (TwoHull k B) where
  toTensorAssociator := tensorAssociator k M.toTensorAssociator
  pentagonator := pentagonator k M.pentagonator
  associahedron a b c d e := congrArg (Combination.of k) (M.associahedron a b c d e)
  tensorUnit := tensorUnit k M.tensorUnit
  twoUnitors :=
    { lambda a b := isoOf k (M.twoUnitors.lambda a b)
      lambda_naturality f g := congrArg (Combination.of k) (M.twoUnitors.lambda_naturality f g)
      mu a b := isoOf k (M.twoUnitors.mu a b)
      mu_naturality f g := congrArg (Combination.of k) (M.twoUnitors.mu_naturality f g)
      rho a b := isoOf k (M.twoUnitors.rho a b)
      rho_naturality f g := congrArg (Combination.of k) (M.twoUnitors.rho_naturality f g) }
  unitPrism₂ a b c := congrArg (Combination.of k) (M.unitPrism₂ a b c)
  unitPrism₃ a b c := congrArg (Combination.of k) (M.unitPrism₃ a b c)

end Supplements.FreeLinear
