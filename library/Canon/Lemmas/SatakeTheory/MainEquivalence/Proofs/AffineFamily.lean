import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Families of points with values in an algebra

An affine family in a prestack is a map from the spectrum of an algebra `R`.  The maps to the values
of a functor at the direct image of the structure sheaf form modules over `R`.

## Main definitions

* `SatakeTheory.MainEquivalence.AffineFamily`
* `SatakeTheory.MainEquivalence.AffineFamily.Value`: maps between values of a functor.
* `SatakeTheory.MainEquivalence.AffineFamily.one`: the function 1.
* `SatakeTheory.MainEquivalence.AffineFamily.IsBaseChange`
-/

noncomputable section

universe u

open CategoryTheory Simplicial Limits Opposite DerivedGeometry InfinityCat SSet
  SatakeTheory.CoarseFunctor DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- An *affine family* in a prestack `Y` over an algebra `R`: a map from the spectrum of `R`, with
its direct images and the action of `R` on the structure sheaf. -/
structure AffineFamily (Y : Prestack k) (R : Type u) [CommRing R] [Algebra k R] where
  /-- The spectrum of `R`. -/
  base : Prestack k
  /-- The point over `R`. -/
  point : base.points _⦋0⦌
  isStronglyInitial_point : IsStronglyInitial point
  proj_point : base.proj.app _ point =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ (CommAlgCat.of k R))
  /-- The map to `Y`. -/
  map : base ⟶ Y
  /-- The direct images. -/
  push : StableHomotopy (isStableCategory_qcoh base) ⥤ StableHomotopy (isStableCategory_qcoh Y)
  /-- They are adjoint to pullback. -/
  adj : hoPull map ⊣ push
  /-- The elements of `R` as functions. -/
  functions : R ≃ₐ[k] End (unitObject base)

namespace AffineFamily

variable {Y : Prestack k} {R : Type u} [CommRing R] [Algebra k R] (F : AffineFamily Y R)
  {D : Type*} [Category* D] [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  (e : StableHomotopy (isStableCategory_qcoh Y) ⥤ D) [e.Additive]

/-- The direct image of the structure sheaf. -/
def image : StableHomotopy (isStableCategory_qcoh Y) :=
  F.push.obj (unitObject F.base)

/-- Maps of degree `i` from the value at the structure sheaf to that at the direct image. -/
def Value (i : ℤ) : Type _ :=
  e.obj (unitObject Y) ⟶ (e.obj F.image)⟦i⟧

instance (i : ℤ) : AddCommGroup (F.Value e i) :=
  inferInstanceAs (AddCommGroup (_ ⟶ _))

/-- Functions act on the shifts of the value at the direct image. -/
def scalars (i : ℤ) : R →+* End ((e.obj F.image)⟦i⟧) :=
  have := F.adj.right_adjoint_additive
  RingHom.comp
    { (F.push ⋙ e ⋙ shiftFunctor D i).mapEnd (unitObject F.base) with
      map_zero' := (F.push ⋙ e ⋙ shiftFunctor D i).map_zero _ _
      map_add' := fun _ _ => (F.push ⋙ e ⋙ shiftFunctor D i).map_add }
    F.functions.toRingEquiv.toRingHom

instance (i : ℤ) : Module R (F.Value e i) where
  smul r a := a ≫ F.scalars e i r
  one_smul a := (congrArg (a ≫ ·) (map_one (F.scalars e i))).trans (Category.comp_id a)
  mul_smul r s a := (congrArg (a ≫ ·) (map_mul (F.scalars e i) r s)).trans
    (Category.assoc _ _ _).symm
  smul_zero _ := zero_comp
  smul_add _ _ _ := Preadditive.add_comp _ _ _ _ _ _
  add_smul r s a := (congrArg (a ≫ ·) (map_add (F.scalars e i) r s)).trans
    (Preadditive.comp_add _ _ _ _ _ _)
  zero_smul a := (congrArg (a ≫ ·) (map_zero (F.scalars e i))).trans comp_zero

/-- The function 1. -/
def one : F.Value e 0 :=
  e.map (F.adj.homEquiv _ _ (eqToHom (hoPull_obj_unitObject F.map))) ≫
    (shiftFunctorZero D ℤ).inv.app _

/-- The values are those of the structure sheaf: the functions on the base in degree zero. -/
def IsUnital : Prop :=
  (∀ i ≠ 0, Subsingleton (F.Value e i)) ∧ Function.Bijective fun r : R => r • F.one e

/-- `F'` is the base change of `F`, up to an isomorphism of pullback functors. -/
def IsBaseChange {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R'] (F : AffineFamily Y R)
    (F' : AffineFamily Y R') : Prop :=
  ∃ g : F'.base ⟶ F.base, Nonempty (hoPull F.map ⋙ hoPull g ≅ hoPull F'.map) ∧
    ∀ r, (hoPull g).map (F.functions r) ≍ F'.functions (algebraMap R R' r)

end AffineFamily

end SatakeTheory.MainEquivalence
