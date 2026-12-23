import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Canon.Other.Proofs.HigherCategory.TensorMorita.Composition

/-!
# Identities and composites of bimodules and centred bimodules

A tensor category is a bimodule over itself, and the composite of two bimodules is their balanced
Deligne–Kelly product over the middle tensor category.

A central algebra is a centred bimodule over itself through its half-braidings. The vertical
composite of two centred bimodules is their balanced Deligne–Kelly product over the middle
algebra, with the centred structures combined through the balancing.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u v₁ v₂ v₃ v₄ v₅ v₆ v₇ u₁ u₂ u₃ u₄ u₅ u₆ u₇

section

variable (k : Type w) [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

/-- The centred structure of `C` as a bimodule category over itself, for a central functor `F`:
the half-braiding of `F a`, from `F a ⊗ m` to `m ⊗ F a`. -/
def CenteredStructure.regular (F : A ⥤ DrinfeldCenter C) [F.Monoidal] :
    CenteredStructure k F F C where
  iso a m := (F.obj a).2.β m
  naturality_left f m := (F.map f).comm m
  naturality_right a _ _ g := (F.obj a).2.naturality g
  iso_left_action a c m := by
    change ((F.obj a).2.β (c ⊗ m)).hom = (α_ _ c m).inv ≫ ((F.obj a).2.β c).hom ▷ m ≫
      (α_ c _ m).hom ≫ c ◁ ((F.obj a).2.β m).hom ≫ (α_ c m _).inv
    exact (F.obj a).2.monoidal c m
  iso_right_action a m d := by
    change ((F.obj a).2.β (m ⊗ d)).hom = (α_ _ m d).inv ≫ ((F.obj a).2.β m).hom ▷ d ≫
      (α_ m _ d).hom ≫ m ◁ ((F.obj a).2.β d).hom ≫ (α_ m d _).inv
    exact (F.obj a).2.monoidal m d
  iso_tensor a b m := by
    change ((F.obj (a ⊗ b)).2.β m).hom = (Functor.OplaxMonoidal.δ F a b).f ▷ m ≫ (α_ _ _ m).hom ≫
      _ ◁ ((F.obj b).2.β m).hom ≫ (α_ _ m _).inv ≫ ((F.obj a).2.β m).hom ▷ _ ≫
        (α_ m _ _).hom ≫ m ◁ (Functor.LaxMonoidal.μ F a b).f
    have h : (Functor.LaxMonoidal.μ F a b).f ▷ m ≫ ((F.obj (a ⊗ b)).2.β m).hom =
        ((α_ _ _ m).hom ≫ (F.obj a).1 ◁ ((F.obj b).2.β m).hom ≫ (α_ _ m _).inv ≫
          ((F.obj a).2.β m).hom ▷ (F.obj b).1 ≫ (α_ m _ _).hom) ≫
            m ◁ (Functor.LaxMonoidal.μ F a b).f :=
      (Functor.LaxMonoidal.μ F a b).comm m
    have hδμ : (Functor.OplaxMonoidal.δ F a b).f ≫ (Functor.LaxMonoidal.μ F a b).f = 𝟙 _ :=
      congrArg Center.Hom.f (Functor.Monoidal.δ_μ F a b)
    refine Eq.trans ?_ ((congrArg ((Functor.OplaxMonoidal.δ F a b).f ▷ m ≫ ·) h).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (Category.assoc _ _ _)))))))))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine ((Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_))
    exact ((MonoidalCategory.comp_whiskerRight _ _ m).symm.trans
      ((congrArg (· ▷ m) hδμ).trans (MonoidalCategory.id_whiskerRight _ m))).symm

end

section

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type u₄} [Category.{v₄} E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {G : A ⥤ DrinfeldCenter D} [G.Monoidal]
  {H : A ⥤ DrinfeldCenter E} [H.Monoidal]
  {M : Type u₅} [Category.{v₅} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₆} [Category.{v₆} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory k D E N]
  {P : Type u₇} [Category.{v₇} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory k C E P]

/-- Along a balanced functor `T` compatible with the outer actions, the centred structure `θ` of
the target is the composite of `η` and `η'`: on the value at `(m, n)` it is `η` at `m`, the
balancing, and `η'` at `n`.

-/
def BimoduleBalancedFunctor.CarriesCentering (T : BimoduleBalancedFunctor k C D E M N P)
    (η : CenteredStructure k F G M) (η' : CenteredStructure k G H N)
    (θ : CenteredStructure k F H P) : Prop :=
  ∀ (a : A) (m : M) (n : N),
    (θ.iso a ((T.toFunctor.obj m).obj n)).hom ≫ (T.rightIso m n (H.obj a).1).hom =
      (T.leftIso (F.obj a).1 m n).hom ≫ (T.toFunctor.map (η.iso a m).hom).app n ≫
        (T.balance m (G.obj a).1 n).hom ≫ (T.toFunctor.obj m).map (η'.iso a n).hom

end

variable {k : Type w} [CommRing k]

instance TensorCat.preservesFiniteColimits_tensorLeft (C : TensorCat.{w, v, u} k) (X : C.carrier) :
    PreservesFiniteColimits (tensorLeft X) := by
  have := C.preservesColimits_tensorLeft X
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    preservesSmallestColimits_of_preservesColimits _
  infer_instance

instance TensorCat.preservesFiniteColimits_tensorRight (C : TensorCat.{w, v, u} k) (X : C.carrier) :
    PreservesFiniteColimits (tensorRight X) := by
  have := C.preservesColimits_tensorRight X
  have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    preservesSmallestColimits_of_preservesColimits _
  infer_instance

variable {A B : BraidedTensorCat.{w, v, u} k}

/-- The identity 1-morphism of a tensor category: the category as a bimodule over itself. -/
def TensorCat.regularBimodule (C : TensorCat.{w, v, u} k) : TensorCatBimodule C C where
  toPresentableLinearCategory := C.toPresentableLinearCategory
  leftAction := MonoidalCategory.selfLeftAction C.carrier
  rightAction := MonoidalCategory.selRightfAction C.carrier
  bimodule := BimoduleCategory.regular k C.carrier
  preservesColimits_left c := C.preservesColimits_tensorLeft c
  preservesColimits_left' m := C.preservesColimits_tensorRight m
  preservesColimits_right d := C.preservesColimits_tensorRight d
  preservesColimits_right' m := C.preservesColimits_tensorLeft m

/-- The bimodule `P` is a composite of `M` and `N`: some balanced functor compatible with the
outer actions exhibits it as the balanced Deligne–Kelly product of `M` and `N` over the middle
tensor category.


-/
def TensorCatBimodule.IsComposite {C D E : TensorCat.{w, v, u} k} (M : TensorCatBimodule C D)
    (N : TensorCatBimodule D E) (P : TensorCatBimodule C E) : Prop :=
  ∃ T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier,
    T.toBalancedFunctor.IsBalancedDeligneKellyProduct

/-- The identity 2-morphism of a central algebra: the algebra as a bimodule over itself, centred
by its half-braidings. -/
def CentralAlgebra.identityBimodule (C : CentralAlgebra A B) : CenteredBimodule C C where
  toTensorCatBimodule := C.toTensorCat.regularBimodule
  centeredLeft := CenteredStructure.regular k C.central.left
  centeredRight := CenteredStructure.regular k C.central.right

/-- The centred bimodule `P` is a vertical composite of `M` and `N`: some balanced functor
compatible with the outer actions exhibits it as the balanced Deligne–Kelly product of `M` and `N`
over the middle algebra, and carries the centred structures of `M` and `N` to those of `P`.


-/
def CenteredBimodule.IsComposite {C D E : CentralAlgebra A B} (M : CenteredBimodule C D)
    (N : CenteredBimodule D E) (P : CenteredBimodule C E) : Prop :=
  ∃ T : BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier,
    T.toBalancedFunctor.IsBalancedDeligneKellyProduct ∧
      T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft ∧
      T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight

/-- The data exhibiting `P` as the vertical composite of centred bimodules `M` and `N`: a balanced
Deligne–Kelly product of `M` and `N` over the middle algebra, compatible with the outer actions,
which carries the centred structures of `M` and `N` to those of `P`.


-/
structure VerticalComposition {C D E : CentralAlgebra A B} (M : CenteredBimodule C D)
    (N : CenteredBimodule D E) (P : CenteredBimodule C E) extends
    BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier P.carrier where
  /-- It is the balanced Deligne–Kelly product. -/
  universal : toBimoduleBalancedFunctor.toBalancedFunctor.IsBalancedDeligneKellyProduct
  /-- The centred structure for the first braided category is carried over. -/
  centeredLeft :
    toBimoduleBalancedFunctor.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft
  /-- The centred structure for the reverse of the second braided category is carried over. -/
  centeredRight :
    toBimoduleBalancedFunctor.CarriesCentering M.centeredRight N.centeredRight P.centeredRight

end Canon
