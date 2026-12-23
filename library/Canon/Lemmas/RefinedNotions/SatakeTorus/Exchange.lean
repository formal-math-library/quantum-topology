import Canon.Lemmas.LanglandsSatake.Torus.ConvolutionSymmetry
import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionIdentity
import Canon.Lemmas.StatementNotions.SatakeTorus.StalksConvolution
import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-!
# The exchange of the factors of a convolution of D-modules

The plain symmetry of the convolution of stalks is carried to the Satake category on the affine
Grassmannian of a torus.  There it takes the convolution `a ⋆ b` of two elements to `b ⋆ a`.

## Main definitions

* `RefinedNotions.SatakeTorus.exchangeBack`: the exchange of the factors, brought back from the stalks.
* `RefinedNotions.SatakeTorus.symmetricOfStalks`: the symmetric monoidal category that it gives.

## Main results

* `RefinedNotions.SatakeTorus.summandBilinear_braiding`: the exchange on the bilinear maps of stalks.
* `RefinedNotions.SatakeTorus.valueMap_pairAt_exchange`: the exchange on the elements of crystals.
* `RefinedNotions.SatakeTorus.valueMap_exchangeBack_mul`: the exchange takes `a ⋆ b` to `b ⋆ a`.
* `RefinedNotions.SatakeTorus.nonempty_braided_of_stalks`: the equivalence with the stalks is symmetric
  monoidal.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open LanglandsSatake.Torus GradedObject.Monoidal StatementNotions.SatakeTorus
open scoped Classical

namespace RefinedNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- **The exchange of two families of stalks exchanges the arguments of the bilinear maps.** -/
theorem summandBilinear_braiding {X Y W W' rX rY : Stalks k M} {eX : X ≅ rX} {eY : Y ≅ rY}
    {θ : X ⊗ Y ⟶ W} {θ' : Y ⊗ X ⟶ W'} (V : W ⟶ W')
    (hV : θ ≫ V = (GradedObject.Monoidal.braiding X Y).hom ≫ θ')
    (a b j : TorusGrassmannianPoints k M) (h : a + b = j) (h' : b + a = j) (v : rX a) (w : rY b) :
    (V j).hom (summandBilinear eX eY θ a b j h v w) = summandBilinear eY eX θ' b a j h' w v := by
  have h1 : (ιTensorObj X Y a b j h ≫ θ j) ≫ V j =
      (β_ (X a) (Y b)).hom ≫ ιTensorObj Y X b a j h' ≫ θ' j := by
    rw [Category.assoc, show θ j ≫ V j =
      (GradedObject.Monoidal.braiding X Y).hom j ≫ θ' j from congrFun hV j]
    refine (ι_tensorObjDesc_assoc (f := fun i j hij => (β_ (X i) (Y j)).hom ≫
      ιTensorObj Y X j i _ (by rw [add_comm j i, hij])) a b h _).trans ?_
    rw [Category.assoc]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1)
    ((eX.inv a).hom v ⊗ₜ[k] (eY.inv b).hom w)).trans ?_
  rw [summandBilinear_apply]
  rfl

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The bilinear maps of two crystals are exchanged when their rational values are. -/
theorem valueMap_pairAt_exchange {A B P P' : Crystal (loopQuotient k (AddMonoidAlgebra k M))}
    {R : CommAlgCat.{u} k} (q : RationalBilinear A B P) (q' : RationalBilinear B A P') (Φ : P ⟶ P')
    (x y z : DRPoint k M R)
    (hq : ∀ a b v w, part P' z (a + b)
        ((Crystal.valueMap Φ (CommAlgCat.of k k) _).hom (q a b v w)) =
      part P' z (b + a) (q' b a w v))
    (a : A.value R x) (b : B.value R y) :
    Crystal.valueMap Φ R z (pairAt q x y z a b) = pairAt q' y x z b a := by
  have key : (pairAt q x y z).compr₂ (Crystal.valueMap Φ R z).hom = (pairAt q' y x z).flip :=
    part_ext₂ fun a v b w => by
      rw [LinearMap.compr₂_apply, LinearMap.flip_apply, pairAt_part, map_smul, valueMap_part, hq,
        pairAt_part, mul_comm]
  exact LinearMap.congr_fun₂ key a b

variable [IsAlgClosed k] [CharZero k]

variable (e : TorusDModule k M ≌ TorusSatakeCat k M)
  (s : ∀ A : TorusDModule k M,
    (stalks k M).obj (e.functor.obj A) ≅ fun y => rationalValue A.crystal y)
  (hs : ∀ {A B : TorusDModule k M} (φ : A ⟶ B),
    (stalks k M).map (e.functor.map φ) ≫ (s B).hom = (s A).hom ≫ valueFamilyMap φ)

/-- The plain exchange of the convolution of two images, brought back. -/
def exchangeBack (A B : TorusDModule k M) : convolveBack e A B ≅ convolveBack e B A :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  e.inverse.mapIso (β_ (e.functor.obj A) (e.functor.obj B))

include hs in
/-- The exchange on the values at the rational points. -/
theorem tensorValueIso_exchangeBack (A B : TorusDModule k M) :
    (tensorValueIso e s A B).hom ≫ valueFamilyMap (exchangeBack e A B).hom =
      (GradedObject.Monoidal.braiding ((stalks k M).obj (e.functor.obj A))
        ((stalks k M).obj (e.functor.obj B))).hom ≫ (tensorValueIso e s B A).hom := by
  let := convolutionMonoidal k M
  let := plainConvolutionSymmetric k M
  rw [← stalksTensorConvolveIso_map_braiding k M (e.functor.obj A) (e.functor.obj B)]
  refine (tensorValueIso_map e s hs (β_ (e.functor.obj A) (e.functor.obj B)).hom).trans ?_
  simp only [tensorValueIso, tensorStalksIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

include hs in
/-- **The exchange of a convolution takes `a ⋆ b` to `b ⋆ a`.** -/
theorem valueMap_exchangeBack_mul {A B : TorusDModule k M} {R : CommAlgCat.{u} k}
    {g g' : LoopGroup k (AddMonoidAlgebra k M) (Red R)} {x y z : DRPoint k M R}
    {p p' : TwistedDRPoint k M R} (h : IsTwistedClass g x y z p) (h' : IsTwistedClass g' y x z p')
    (a : A.crystal.value R x) (b : B.crystal.value R y) :
    Crystal.valueMap (exchangeBack e A B).hom.1 R z ((stalksProduct e s A B).mul h a b) =
      (stalksProduct e s B A).mul h' b a := by
  rw [productOfRational_mul, productOfRational_mul]
  refine valueMap_pairAt_exchange _ _ _ x y z (fun a b v w => ?_) a b
  have hcongr : ∀ (j : TorusGrassmannianPoints k M) (hj : b + a = j),
      part (convolveBack e B A).crystal z (b + a) (tensorValueBilinear e s B A b a w v) =
        part (convolveBack e B A).crystal z j
          (summandBilinear (s B) (s A) (tensorValueIso e s B A).hom b a j hj w v) := by
    rintro j rfl
    rfl
  refine Eq.trans (congrArg (part _ z (a + b)) ?_) (hcongr (a + b) (add_comm b a)).symm
  exact summandBilinear_braiding _ (tensorValueIso_exchangeBack e s hs A B) a b (a + b) rfl
    (add_comm b a) v w

/-- **The symmetry of convolution**: the Satake category on the affine Grassmannian with convolution
is symmetric monoidal with the plain exchange. -/
@[instance_reducible]
def symmetricOfStalks :
    letI := (convolutionOfStalks e s hs).toMonoidalCategory
    SymmetricCategory (TorusDModule k M) :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  (inferInstance : SymmetricCategory (Monoidal.Transported e.symm))

/-- The symmetry is the exchange of the factors. -/
theorem braiding_symmetricOfStalks (A B : TorusDModule k M) :
    letI := (convolutionOfStalks e s hs).toMonoidalCategory
    letI := symmetricOfStalks e s hs
    β_ A B = exchangeBack e A B :=
  rfl

/-- **An equivalence with values as stalks is symmetric monoidal.** -/
theorem nonempty_braided_of_stalks :
    letI := (convolutionOfStalks e s hs).toMonoidalCategory
    letI := symmetricOfStalks e s hs
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    Nonempty e.functor.Braided :=
  letI := convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  ⟨(inferInstance : (Monoidal.equivalenceTransported e.symm).inverse.Braided)⟩

end RefinedNotions.SatakeTorus

end
