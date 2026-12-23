import Canon.HigherFusion.FusionTwo.SyllepticCentre.Unit
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVectCentre

/-!
# The unit of the sylleptic centre of graded 2-vector spaces

In the symmetric `2Vect_G` the unit object of the sylleptic centre is `Vect` in degree one, with the
trivialisation of its double braiding that relabels bases.

## Main results

* `Supplements.isUnitObject_gradedTwoVect`: the unit object of the centre of `2Vect_G`.
-/

universe u v

open CategoryTheory Bicategory HigherFusion HigherFusion.GradedTwoVect Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

namespace UnitCentre

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {X Y Z T : GradedTwoVect k G}

local instance {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ T} {q : Y ⟶ T} {r : Z ⟶ T} (φ : f ≫ q ≅ p)
    (ψ : g ≫ r ≅ q) [IsPlain φ.hom] [IsPlain ψ.hom] : IsPlain (triComp φ ψ).hom := by
  unfold triComp
  infer_instance

local instance {f : X ⟶ Y} {p : X ⟶ T} {q : Y ⟶ T} (φ : f ≫ q ≅ p) [IsPlain φ.hom] (h : T ⟶ Z) :
    IsPlain (triPost φ h).hom := by
  unfold triPost
  infer_instance

local instance (E : X ≌ Y) {p : X ⟶ T} {q : Y ⟶ T} (φ : E.hom ≫ q ≅ p) [IsPlain φ.hom]
    [IsPlain E.counit.hom] : IsPlain (invTri E φ).hom := by
  unfold invTri
  infer_instance

local instance {X' Y' T' : GradedTwoVect k G} {f : X ⟶ Y} {p : X ⟶ T} {q : Y ⟶ T} {f' : X' ⟶ Y'}
    {p' : X' ⟶ T'} {q' : Y' ⟶ T'} (φ : f ≫ q ≅ p) (ψ : f' ≫ q' ≅ p') [IsPlain φ.hom]
    [IsPlain ψ.hom] : IsPlain (tensorTri (tensorAssociator k G) φ ψ).hom := by
  unfold tensorTri
  infer_instance

/-- The canonical cell `β_{I,y} ≫ r_y ≅ l_y` relabels bases. -/
def leftCell (y : GradedTwoVect k G) :
    (swapBraiding k G).bApp (tensorUnit k G).unit y ≫ (tensorUnit k G).rApp y ≅
      (tensorUnit k G).lApp y :=
  relabel
    { toFun p := p.fst
      invFun x := Meet.mk x (x.2, x.1) rfl
      left_inv p := Meet.ext rfl p.meet
      right_inv _ := rfl } (fun _ => rfl) fun p => congrArg Prod.fst p.meet

/-- The canonical cell `β_{y,I} ≫ l_y ≅ r_y` relabels bases. -/
def rightCell (y : GradedTwoVect k G) :
    (swapBraiding k G).bApp y (tensorUnit k G).unit ≫ (tensorUnit k G).lApp y ≅
      (tensorUnit k G).rApp y :=
  relabel
    { toFun p := p.fst
      invFun x := Meet.mk x (x.2, x.1) rfl
      left_inv p := Meet.ext rfl p.meet
      right_inv _ := rfl } (fun _ => rfl) fun p => congrArg Prod.snd p.meet

local instance (y : GradedTwoVect k G) : IsPlain (leftCell y).hom := isPlain_monoIso _ _ _

local instance (y : GradedTwoVect k G) : IsPlain (rightCell y).hom := isPlain_monoIso _ _ _

local instance {x y : GradedTwoVect k G} (f : x ⟶ y) : IsPlain ((tensorUnit k G).rNat f).hom :=
  isPlain_reindex_naturality (isReindexing_rightUnit k G) _

local instance (x y : GradedTwoVect k G) : IsPlain ((twoUnitors k G).middleApp x y).hom := by
  have : IsPlain ((twoUnitors k G).mu x y).hom := isPlain_monoIso _ _ _
  exact isPlain_inv ((twoUnitors k G).mu x y)

local instance (x y : GradedTwoVect k G) : IsPlain ((twoUnitors k G).rightApp x y).hom := by
  have : IsPlain ((twoUnitors k G).rho x y).hom := isPlain_monoIso _ _ _
  exact isPlain_inv ((twoUnitors k G).rho x y)

/-- The relabelling is the canonical cell of the unit on the left. -/
theorem isLeft_leftCell (y : GradedTwoVect k G) :
    IsLeft (hexagonators k G) (twoUnitors k G) (leftCell y) :=
  eq_of_isPlain (injective_src_comp Function.injective_id Function.injective_id) _ _

/-- The relabelling is the canonical cell of the unit on the right. -/
theorem isRight_rightCell (y : GradedTwoVect k G) :
    IsRight (hexagonators k G) (twoUnitors k G) (rightCell y) :=
  eq_of_isPlain (injective_src_comp Function.injective_id Function.injective_id) _ _

/-- The relabelling of the double braiding with the unit is unital. -/
theorem isUnital_plainTriv (y : GradedTwoVect k G) :
    IsUnital (hexagonators k G) (twoUnitors k G) (plainTriv (tensorUnit k G).unit y) :=
  ⟨leftCell y, rightCell y, isLeft_leftCell y, isRight_rightCell y,
    eq_of_isPlain Function.injective_id _ _⟩

end UnitCentre

/-- The unit object of the sylleptic centre of `2Vect_G` is `Vect` in degree one with the
relabelling of its double braiding. -/
theorem isUnitObject_gradedTwoVect (k : Type u) [Field k] (G : Type v) [CommGroup G] :
    SyllepticCentre.IsUnitObject (Br := braided k G) (centreOf (unitObj k G)) :=
  ⟨rfl, _, HEq.rfl, UnitCentre.isUnital_plainTriv⟩

end Supplements
