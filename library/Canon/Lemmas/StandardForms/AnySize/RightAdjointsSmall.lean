import Canon.Lemmas.StandardForms.AnySize.OnObjectsSmall
import Canon.StandardForms.AnySize.RightAdjointArrow

/-!
# Right adjoints in small 2-fold Segal spaces

For small 2-fold Segal spaces the right adjoint arrows and their classes in the homotopy category
are those of `CobordismProgram.IsRightAdjointArrow` and `CobordismProgram.IsRightAdjointHom`.
-/

open CategoryTheory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace StandardForms.AnySize

/-- For small 2-uple simplicial spaces the right adjoints are the small ones. -/
theorem isRightAdjointArrow_iff_small (X : NUpleSimplicialSpace.{0} 2)
    {a b : ((truncation 1 1).obj X).Obj} (f : (((truncation 1 1).obj X).homSpace a b).Obj)
    (g : (((truncation 1 1).obj X).homSpace b a).Obj) :
    IsRightAdjointArrow X f g ↔ CobordismProgram.IsRightAdjointArrow X f g :=
  isAdjointPair_labelledArrow_iff_small X (pairFamily a b) f g

/-- For small 2-uple simplicial spaces the classes of right adjoint arrows are the small ones. -/
theorem isRightAdjointHom_iff_small (X : NUpleSimplicialSpace.{0} 2)
    {a b : hoCat ((truncation 1 1).obj X)} (f : a ⟶ b) (g : b ⟶ a) :
    IsRightAdjointHom X f g ↔ CobordismProgram.IsRightAdjointHom X f g :=
  exists_congr fun l => exists_congr fun r => and_congr_right fun _ => and_congr_right fun _ =>
    isRightAdjointArrow_iff_small X l r

end StandardForms.AnySize
