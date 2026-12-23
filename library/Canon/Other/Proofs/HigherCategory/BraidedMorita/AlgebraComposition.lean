import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.MiddleBalance
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory

/-!
# Composition of central algebras

The composite of an `A`-`B`-central algebra `C` and a `B`-`E`-central algebra `D` is the balanced
Deligne–Kelly product of `C` and `D` over `B`, with the tensor structure for which the projection
from pairs is monoidal and with the central structures of `A` and `E` coming from `C` and `D`.
It is recorded as a structure on an `A`-`E`-central algebra, characterised by the universal
property of the balanced product, rather than as a chosen algebra.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]

/-- The image under a monoidal functor on a product of the crossing of a pair of central objects
past a pair of objects. -/
def pairCrossing (P : C × D ⥤ T) [P.Monoidal] (Z : DrinfeldCenter C) (W : DrinfeldCenter D)
    (p : C × D) : P.obj (Z.1, W.1) ⊗ P.obj p ⟶ P.obj p ⊗ P.obj (Z.1, W.1) :=
  μ P (Z.1, W.1) p ≫ P.map (Prod.mkHom (Z.2.β p.1).hom (W.2.β p.2).hom) ≫ δ P p (Z.1, W.1)

end

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace CentralAlgebra

/-- The monoidal functor from `A` to the underlying tensor category of an `A`-`B`-central
algebra. -/
noncomputable abbrev leftFunctor (C : CentralAlgebra A B) : A.carrier ⥤ C.carrier :=
  C.central.left ⋙ DrinfeldCenter.forget C.carrier

/-- The monoidal functor from `B` to the underlying tensor category of an `A`-`B`-central
algebra. -/
noncomputable abbrev rightFunctor (C : CentralAlgebra A B) : B.carrier ⥤ C.carrier :=
  C.central.right ⋙ DrinfeldCenter.forget C.carrier

end CentralAlgebra

/-- The data exhibiting the `A`-`E`-central algebra `T` as the composite of an `A`-`B`-central
algebra `C` and a `B`-`E`-central algebra `D`: a monoidal functor `proj : C × D ⥤ T`, bilinear
and cocontinuous, with a monoidal isomorphism between the two images of `B` that respects the
half-braidings, for which it is the balanced Deligne–Kelly product over `B`, and monoidal
isomorphisms identifying the central structures of `T` with those through `C` and through `D`.


-/
structure CentralAlgebraComposition (C : CentralAlgebra A B) (D : CentralAlgebra B E)
    (T : CentralAlgebra A E) where
  /-- The projection from pairs. -/
  proj : C.carrier × D.carrier ⥤ T.carrier
  [monoidal : proj.Monoidal]
  /-- The projection is linear and cocontinuous in each variable. -/
  cocontinuousBilinear : IsCocontinuousBilinear k (Functor.curry.obj proj)
  /-- The two images of `B` agree. -/
  middle : C.rightFunctor ⋙ inclLeft C.carrier D.carrier ⋙ proj ≅
    D.leftFunctor ⋙ inclRight C.carrier D.carrier ⋙ proj
  middle_isMonoidal : NatTrans.IsMonoidal middle.hom
  middle_crossing (b : B.carrier) (p : C.carrier × D.carrier) :
    pairCrossing proj (C.central.right.obj b) (𝟙_ _) p ≫ proj.obj p ◁ middle.hom.app b =
      middle.hom.app b ▷ proj.obj p ≫ pairCrossing proj (𝟙_ _) (D.central.left.obj b) p
  /-- The central structure for `A` is the one through `C`. -/
  leftIso : T.leftFunctor ≅ C.leftFunctor ⋙ inclLeft C.carrier D.carrier ⋙ proj
  leftIso_isMonoidal : NatTrans.IsMonoidal leftIso.hom
  leftIso_crossing (a : A.carrier) (p : C.carrier × D.carrier) :
    ((T.central.left.obj a).2.β (proj.obj p)).hom ≫ proj.obj p ◁ leftIso.hom.app a =
      leftIso.hom.app a ▷ proj.obj p ≫ pairCrossing proj (C.central.left.obj a) (𝟙_ _) p
  /-- The central structure for the reverse of `E` is the one through `D`. -/
  rightIso : T.rightFunctor ≅ D.rightFunctor ⋙ inclRight C.carrier D.carrier ⋙ proj
  rightIso_isMonoidal : NatTrans.IsMonoidal rightIso.hom
  rightIso_crossing (e : E.carrier) (p : C.carrier × D.carrier) :
    ((T.central.right.obj e).2.β (proj.obj p)).hom ≫ proj.obj p ◁ rightIso.hom.app e =
      rightIso.hom.app e ▷ proj.obj p ≫ pairCrossing proj (𝟙_ _) (D.central.right.obj e) p
  /-- The projection is the balanced Deligne–Kelly product over `B`. -/
  universal :
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction D.leftFunctor D.carrier
    letI := middle_isMonoidal
    (middleBalancedFunctor middle
      (fun c ↦ (cocontinuousBilinear.cocontinuousLinear_left c).isRightExactLinear)
      (fun d ↦ (cocontinuousBilinear.cocontinuousLinear_right d).isRightExactLinear)
      ).IsBalancedDeligneKellyProduct

instance {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}
    (γ : CentralAlgebraComposition C D T) : γ.proj.Monoidal :=
  γ.monoidal

end Canon
