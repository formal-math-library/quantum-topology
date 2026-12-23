import Canon.Lemmas.Supergeometry.InternalTwist.OddOfTwist
import Canon.Lemmas.Supergeometry.InternalTwist.OddTransformation
import Canon.Lemmas.Supergeometry.TheoryScalars
import Mathlib.CategoryTheory.Equivalence

/-!
# Field theories of dimension `0|1` are natural transformations

A field theory of dimension `0|1` and degree `n` over a manifold is the same as a natural
transformation from the functor of internal categories of the constant twist `T⁰` to that of `T^n`.

## Main results

* `Supermanifold.EuclideanFieldTheory.isEquivalence_oddFieldTheory`: the equivalence of the two
  notions.
-/

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf

namespace ModuleSheaf

variable {S' S : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {V W : ModuleSheaf S}
  {V' : ModuleSheaf S'} {v : V.sections ⊤} {v' : V'.sections ⊤} {U : Opens S.space}

theorem IsFreeOn.coordinate_smul_self (hv : V.IsFreeOn v) (a : S.functions U) :
    hv.coordinate.app U (a • V.restrict le_top v) = a := by
  rw [map_smul, hv.coordinate_self]
  exact mul_one a

/-- A map that respects free generators respects the coordinates. -/
theorem Cohomomorphism.coordinate_app (φ : Cohomomorphism f V V') (hv : V.IsFreeOn v)
    (hv' : V'.IsFreeOn v') (h : φ.app ⊤ v = v') (x : V.sections U) :
    hv'.coordinate.app _ (φ.app U x) = f.pullback U (hv.coordinate.app U x) := by
  conv_lhs => rw [← hv.coordinate_smul x, φ.app_smul, φ.natural, h]
  exact hv'.coordinate_smul_self _

/-- A map between families that are free on even sections is cartesian if it respects these
sections. -/
theorem Cohomomorphism.isPullback_of_isFreeOn (φ : Cohomomorphism f V V') (hv : V.IsFreeOn v)
    (hv' : V'.IsFreeOn v') (hp : V.parity ⊤ v = v) (h : φ.app ⊤ v = v') : φ.IsPullback := by
  have hp' : V'.parity ⊤ v' = v' := by
    rw [← h]
    exact (φ.app_parity ⊤ v).symm.trans (congrArg (φ.app ⊤) hp)
  intro W' ψ
  have hw : W'.parity ⊤ (ψ.app ⊤ v) = ψ.app ⊤ v :=
    (ψ.app_parity ⊤ v).symm.trans (congrArg (ψ.app ⊤) hp)
  have e := hv'.lift_self hp' hw
  refine ⟨hv'.lift hp' hw, fun U x => ?_, fun L hL => hv'.operator_ext
    ((congrArg (L.app ⊤) h.symm).trans ((hL ⊤ v).trans e.symm))⟩
  rw [← hv.coordinate_smul x, φ.app_smul, ψ.app_smul, Operator.map_smul, φ.natural, ψ.natural, h]
  exact congrArg (f.pullback U _ • ·) (((hv'.lift hp' hw).natural le_top v').trans
    (congrArg (W'.restrict le_top) e))

variable (hv : V.IsFreeOn v) (hp : V.parity ⊤ v = v)

/-- The multiplication of a family that is free on an even section, its unit. -/
def IsFreeOn.square : Bilinear V V V :=
  ((mulBilinear S).precomp (hv.coordinateOperator hp) (hv.coordinateOperator hp)).postcomp
    (smulOperator V v hp)

theorem IsFreeOn.isTensor_square : (hv.square hp).IsTensor := by
  let K := hv.coordinateOperator hp
  let L := smulOperator V v hp
  have h : ∀ U x, L.app U (K.app U x) = x := fun _ => hv.coordinate_smul
  have h' : ∀ U a, K.app U (L.app U a) = a := fun _ => hv.coordinate_smul_self
  exact (isTensor_mulBilinear S).congr h h' h h' h' h fun _ _ _ => rfl

theorem IsFreeOn.square_apply (x y : V.sections U) :
    (hv.square hp).app U x y = hv.coordinate.app U x • y :=
  (mul_smul (hv.coordinate.app U x) (hv.coordinate.app U y) _).trans
    (congrArg (hv.coordinate.app U x • ·) (hv.coordinate_smul y))

theorem IsFreeOn.square_assoc (x y z : V.sections U) :
    (hv.square hp).app U ((hv.square hp).app U x y) z =
      (hv.square hp).app U x ((hv.square hp).app U y z) := by
  simp only [square_apply, map_smul, smul_eq_mul, mul_smul]

theorem IsFreeOn.square_eq_smulRight (x y : V.sections U) :
    (hv.square hp).app U x y = V.smulRight (hv.coordinate.app U y) x := by
  have h : V.parity U (V.restrict le_top v) = V.restrict le_top v := by
    rw [← V.restrict_parity, hp]
  conv_rhs => rw [← hv.coordinate_smul x, V.smulRight_smul, smulRight_of_even h]
  exact mul_smul (hv.coordinate.app U x) (hv.coordinate.app U y) _

include hp in
theorem IsFreeOn.parity_coordinate {x : V.sections U} {p : ℕ} (hx : V.HasDegree x p) :
    (S.functions U).parity (hv.coordinate.app U x) = (-1 : ℤ) ^ p • hv.coordinate.app U x :=
  ((hv.coordinateOperator hp).map_parity U x).symm.trans
    ((congrArg (hv.coordinate.app U) hx).trans (map_zsmul _ _ _))

end ModuleSheaf

open EuclideanBordism (twist)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {n : ℤ} {S : Supermanifold.{u}}

namespace OddInternalFunctor.Transformation

variable (E : (constant I X).Transformation (twist.power n).toFunctor)

/-- The field theory of a natural transformation. -/
def toFieldTheory : EuclideanFieldTheory n I X where
  space S := (E.onObjects.obj S).obj
  map f := (E.onObjects.map f).toCohomomorphism
  map_id := E.onObjects.map_id
  map_comp := E.onObjects.map_comp
  map_flip := E.onObjects.map_flip
  act {S} B := E.nu B (functionsComposite (E.onObjects.obj S))
  map_act {S' S f _ _} h := E.map_nu h (functionsComposite (E.onObjects.obj S'))
    (functionsComposite (E.onObjects.obj S)) (E.onObjects.map f).toCohomomorphism
      (E.onObjects.map f).map_right
  union_act {S B₁ _ _} w := E.nu_mu w (functionsComposite (E.onObjects.obj S))
    (functionsComposite (E.onObjects.obj S)) (functionsComposite (E.onObjects.obj S))
      (E.onObjects.obj S).right (E.nu B₁ (functionsComposite (E.onObjects.obj S)))
        (fun U e a b => ((E.onObjects.obj S).right_mul U e a b).symm)
          (E.nu_right B₁ (functionsComposite (E.onObjects.obj S)))
  one_act {S} B hB U e := by
    let v := (twist.power n).one B hB
    have h : (smulOperator _ v ((twist.power n).parity_one B hB)).app U ((functionsSheaf S).restrict
        le_top (1 : S.functions ⊤)) = ((twist.power n).obj B).restrict le_top v :=
      ((smulOperator _ v _).natural le_top _).trans (congrArg _ (smulOperator_one _))
    let Q := functionsComposite (E.onObjects.obj S)
    exact ((congrArg ((E.nu B Q).app U · e) h.symm).trans (E.nu_eps B hB Q U _ e)).trans
      (((E.onObjects.obj S).right_one U _).trans ((E.onObjects.obj S).one_left U e))
  unit := E.onObjects.one
  isFreeOn_unit := E.onObjects.isFreeOn_one
  map_unit := E.onObjects.map_one

end OddInternalFunctor.Transformation

namespace EuclideanFieldTheory

variable (Φ : EuclideanFieldTheory n I X)

/-- The inverse of a component of a morphism of field theories. -/
def Hom.inverse {Φ Ψ : EuclideanFieldTheory n I X} (_ : Hom Φ Ψ) (S : Supermanifold.{u}) :
    Operator (Ψ.space S) (Φ.space S) :=
  (Ψ.isFreeOn_unit S).lift (Ψ.parity_unit S) (Φ.parity_unit S)

theorem Hom.inverse_unit {Φ Ψ : EuclideanFieldTheory n I X} (θ : Hom Φ Ψ) (S : Supermanifold.{u}) :
    (θ.inverse S).app ⊤ (Ψ.unit S) = Φ.unit S :=
  IsFreeOn.lift_self _ _ (Φ.parity_unit S)

theorem Hom.inverse_comp {Φ Ψ : EuclideanFieldTheory n I X} (θ : Hom Φ Ψ) (S : Supermanifold.{u}) :
    (θ.inverse S).comp (θ.app S) = .id _ :=
  (Φ.isFreeOn_unit S).operator_ext
    ((congrArg ((θ.inverse S).app ⊤) (θ.app_unit S)).trans (θ.inverse_unit S))

theorem Hom.comp_inverse {Φ Ψ : EuclideanFieldTheory n I X} (θ : Hom Φ Ψ) (S : Supermanifold.{u}) :
    (θ.app S).comp (θ.inverse S) = .id _ :=
  (Ψ.isFreeOn_unit S).operator_ext
    ((congrArg ((θ.app S).app ⊤) (θ.inverse_unit S)).trans (θ.app_unit S))

/-- The functor from objects to bimodules. -/
def objectFunctor : OddBimoduleFunctor functionsFunctor.{u} functionsFunctor.{u} where
  obj S := (Φ.space S).bimodule
  map {S' S} f := (Φ.map f).bimoduleMap ((Φ.map f).isPullback_of_isFreeOn (Φ.isFreeOn_unit S)
    (Φ.isFreeOn_unit S') (Φ.parity_unit S) (Φ.map_unit f))
  map_id := Φ.map_id
  map_comp := Φ.map_comp
  map_flip := Φ.map_flip
  union S := (Φ.isFreeOn_unit S).square (Φ.parity_unit S)
  isTensor_union S := ((Φ.isFreeOn_unit S).isTensor_square (Φ.parity_unit S)).bimodule
  map_union {S' S} f U x y := by
    refine (congrArg ((Φ.map f).app U) ((Φ.isFreeOn_unit S).square_apply (Φ.parity_unit S) x
      y)).trans (((Φ.map f).app_smul U _ y).trans (Eq.trans ?_ ((Φ.isFreeOn_unit S').square_apply
        (Φ.parity_unit S') _ _).symm))
    exact congrArg (· • (Φ.map f).app U y)
      ((Φ.map f).coordinate_app (Φ.isFreeOn_unit S) (Φ.isFreeOn_unit S') (Φ.map_unit f) x).symm
  union_comm {S} U x y p q hx hy := by
    have h := (Φ.isFreeOn_unit S).parity_coordinate (Φ.parity_unit S) hx
    have h' := (Φ.isFreeOn_unit S).parity_coordinate (Φ.parity_unit S) hy
    exact (congrArg (· • (Φ.space S).restrict le_top (Φ.unit S))
      ((S.functions U).mul_comm_of_parity h h')).trans (smul_assoc _ _ _)
  union_assoc {S} _ := (Φ.isFreeOn_unit S).square_assoc (Φ.parity_unit S)
  one := Φ.unit
  map_one := Φ.map_unit
  isFreeOn_one := Φ.isFreeOn_unit
  one_union {S} U x := ((Φ.isFreeOn_unit S).square_apply (Φ.parity_unit S) _ x).trans
    ((congrArg (· • x) ((Φ.isFreeOn_unit S).coordinate_self U)).trans (one_smul _ x))

/-- On a disjoint union the sections of the twist act on products, up to the sign of the two that
pass each other. -/
theorem act_square {B C D : EuclideanBordism I X S} (w : EuclideanBordism.Union B C D)
    {U : Opens S.space} (x) {x'} {e : (Φ.space S).sections U} (e') {p q : ℕ}
    (hx : ((twist.power n).obj C).HasDegree x' p) (he : (Φ.space S).HasDegree e q) :
    let s := (Φ.isFreeOn_unit S).square (Φ.parity_unit S)
    (Φ.act D).app U (((twist.power n).union w).app U x x') (s.app U e e') =
      (-1 : ℤ) ^ (p * q) • s.app U ((Φ.act B).app U x e) ((Φ.act C).app U x' e') := by
  intro s
  rw [Φ.union_act w, IsFreeOn.square_eq_smulRight _ _ ((Φ.act B).app U x e),
    ← Bilinear.app_smulRight, ← IsFreeOn.square_eq_smulRight _ (Φ.parity_unit S),
    IsFreeOn.square_apply, IsFreeOn.square_apply, (Φ.act C).app_smul_right_of_degree
      ((Φ.isFreeOn_unit S).parity_coordinate (Φ.parity_unit S) he) hx, map_zsmul, mul_comm q]

/-- The natural transformation of a field theory. -/
def toTransformation :
    (OddInternalFunctor.constant I X).Transformation (twist.power n).toFunctor where
  onObjects := Φ.objectFunctor
  nu B Q := (Φ.act B).postcomp Q.tmulOne
  nu_balanced {S} B Q U x a e := congrArg (Q.tmulOne.app U) ((Φ.act B).app_smul _ x e).symm
  nu_left B Q U a x e := (congrArg (Q.tmulOne.app U) ((Φ.act B).app_smul_left U a x e)).trans
    (Q.tmulOne_left U a _)
  nu_right B Q U x e a := (congrArg (Q.tmulOne.app U) ((Φ.act B).app_smulRight a x e)).trans
    (Q.tmulOne_right U _ a)
  map_nu {_ _ f _ _} h Q' Q ψ hψ U x e :=
    (congrArg (ψ.app U) (Q.tmulOne_app U _)).trans ((hψ U _ _).trans
      (((congrArg (Q'.tmul.app _ _) (map_one (f.pullback U).toAlgHom)).trans
        (Q'.tmulOne_app _ _).symm).trans (congrArg (Q'.tmulOne.app _) (Φ.map_act h U x e))))
  nu_union w Q Q' Q'' m h U x x' e e' p q hx he :=
    (congrArg (Q''.tmulOne.app U) (Φ.act_square w x e' hx he)).trans
      ((map_zsmul (Q''.tmulOne.app U) _ _).trans
        (congrArg ((-1 : ℤ) ^ (p * q) • ·) (Q.app_tmulOne Q' Q'' m _ h U _ _).symm))
  nu_mu {S _ _ _} w Q₁ Q₂ Q k l hk hl U x₂ x₁ e := by
    have h := (congrArg (l.app U x₂) (Q₁.tmulOne_app U _)).trans (hl U x₂ ((Φ.act _).app U x₁ e)
      (1 : S.functions U))
    refine (congrArg (Q.tmulOne.app U) (Φ.union_act w U x₂ x₁ e)).trans (Eq.trans ?_ h.symm)
    refine Eq.trans ?_ (congrArg (k.app U · _) (Q₂.tmulOne_app U _)).symm
    refine (Q.tmulOne_app U _).trans (Eq.trans ?_ (hk U _ _ _).symm)
    exact congrArg (Q.tmul.app U _) (mul_one (1 : S.functions U)).symm
  nu_eps {S} B hB Q U a e := congrArg (Q.tmulOne.app U) <| ((Φ.act B).app_smul_left U _ _ e).trans
    (congrArg ((show S.functions U from a) • ·) (Φ.one_act B hB U e))

end EuclideanFieldTheory

namespace OddInternalFunctor.Transformation

variable {E E' : (constant I X).Transformation (twist.power n).toFunctor}

/-- The functions act on the bimodule of the empty manifold by multiplication. -/
theorem left_eq_smul (U : Opens S.space) (a : S.functions U) (x) :
    (E.onObjects.obj S).left.app U a x = a • x := by
  refine (congrArg ((E.onObjects.obj S).left.app U · x) (mul_one a).symm).trans ?_
  refine ((E.onObjects.obj S).left.app_smul_left U a (1 : S.functions U) x).trans
    (congrArg (a • ·) ?_)
  exact (congrArg ((E.onObjects.obj S).left.app U · x) (restrict_one U).symm).trans
    ((E.onObjects.obj S).one_left U x)

/-- The multiplication of the bimodules is determined by their generators. -/
theorem union_eq_smul (U : Opens S.space) (x y) : (E.onObjects.union S).app U x y =
    (E.onObjects.isFreeOn_one S).coordinate.app U x • y := by
  conv_lhs => rw [← (E.onObjects.isFreeOn_one S).coordinate_smul x, Bilinear.app_smul_left]
  exact congrArg (_ • ·) (E.onObjects.one_union U y)

/-- The transformation at a bordism is determined by the field theory. -/
theorem nu_eq (B : EuclideanBordism I X S) (Q : BimoduleSheaf.Composite (E.onObjects.obj S)
    ((constant I X).onBordisms.obj B)) (U x e) :
    (E.nu B Q).app U x e = Q.tmulOne.app U ((E.toFieldTheory.act B).app U x e) := by
  let h : EuclideanBordism.Hom (.id S) B B := 𝟙 B
  refine (congrArg₂ ((E.nu B Q).app U · ·) ((twist.power n).map_id h rfl U x)
    (E.onObjects.map_id U e)).symm.trans (E.map_nu h Q (functionsComposite (E.onObjects.obj S))
      Q.tmulOne.toCohomomorphism (fun U e y => ?_) U x e).symm
  exact (Q.tmul_eq U e y).symm.trans
    (congrArg (Q.tmul.app U · y) (E.onObjects.map_id U e)).symm

/-- An isomorphism of natural transformations as a morphism of field theories. -/
def Iso.toFieldTheory (θ : E.Iso E') : E.toFieldTheory ⟶ E'.toFieldTheory where
  app := θ.hom
  app_unit := θ.hom_one
  app_map := θ.hom_map
  app_act {S} B := θ.hom_nu B (functionsComposite (E.onObjects.obj S))
    (functionsComposite (E'.onObjects.obj S)) (θ.hom S) (θ.hom_right S)

/-- A morphism of field theories as an isomorphism of natural transformations. -/
def Iso.ofFieldTheory (θ : E.toFieldTheory ⟶ E'.toFieldTheory) : E.Iso E' where
  hom := θ.app
  inv := θ.inverse
  inv_hom S U x := congrArg (fun L : Operator _ _ => L.app U x) (θ.inverse_comp S)
  hom_inv S U x := congrArg (fun L : Operator _ _ => L.app U x) (θ.comp_inverse S)
  hom_left S U a x := (congrArg ((θ.app S).app U) (left_eq_smul U a x)).trans
    (((θ.app S).map_smul U a x).trans (left_eq_smul U a _).symm)
  hom_right S U x a := (congrArg ((θ.app S).app U)
    ((E.onObjects.obj S).right_eq_smulRight U x a)).trans (((θ.app S).app_smulRight _ x).trans
      ((E'.onObjects.obj S).right_eq_smulRight U _ a).symm)
  hom_map := θ.app_map
  hom_union S U x y := (congrArg ((θ.app S).app U) (union_eq_smul U x y)).trans
    (((θ.app S).map_smul U _ y).trans (Eq.trans (congrArg (· • (θ.app S).app U y)
      ((θ.app S).toCohomomorphism.coordinate_app (E.onObjects.isFreeOn_one S)
        (E'.onObjects.isFreeOn_one S) (θ.app_unit S) x).symm) (union_eq_smul U _ _).symm))
  hom_one := θ.app_unit
  hom_nu {S} B Q Q' L hL U x e := by
    refine (congrArg (L.app U) ((nu_eq B Q U x e).trans (Q.tmulOne_app U _))).trans
      ((hL U _ _).trans ((Q'.tmulOne_app U _).symm.trans ?_))
    exact (congrArg (Q'.tmulOne.app U) (θ.app_act B U x e)).trans (nu_eq B Q' U x _).symm

/-- The field theories of natural transformations from the constant twist. -/
def fieldTheory :
    (constant I X).Transformation (twist.power n).toFunctor ⥤ EuclideanFieldTheory n I X where
  obj E := E.toFieldTheory
  map θ := Iso.toFieldTheory θ

end OddInternalFunctor.Transformation

namespace EuclideanFieldTheory

/-- The field theory of the natural transformation of a field theory. -/
def isoToTransformation (Φ : EuclideanFieldTheory n I X) :
    Φ.toTransformation.toFieldTheory ≅ Φ where
  hom := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl,
    fun _ U _ _ => (Φ.space _).bimodule.right_one U _⟩
  inv := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl,
    fun _ U _ _ => ((Φ.space _).bimodule.right_one U _).symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- **Field theories of dimension `0|1` are natural transformations** from the constant twist `T⁰`
to `T^n`.  Both twists are functors of internal categories from the super Euclidean bordism category
of dimension `0|1` over `X` to the category `TA` of topological algebras and their bimodules.  A
natural transformation is a pair `(m, ν)` of a functor `m` from the objects to the bimodules, which
gives a bimodule `m(S)` over the functions for each parameter space `S`, and a natural
transformation `ν`, which gives a bordism `B` over `S` a map of bimodules
`T^n(B) ⊗ m(S) → m(S) ⊗ T⁰(B)`.  Its field theory consists of the families `m(S)`, on which the
sections of `T^n(B)` act by `ν`. -/
theorem isEquivalence_oddFieldTheory :
    (OddInternalFunctor.Transformation.fieldTheory :
      (OddInternalFunctor.constant I X).Transformation (twist.power n).toFunctor ⥤
        EuclideanFieldTheory n I X).IsEquivalence where
  faithful := ⟨fun {E E'} θ θ' h => by
    have e : θ.hom = θ'.hom := congrArg Hom.app h
    refine OddInternalFunctor.Transformation.Iso.ext e (funext fun S => Operator.ext
      (funext fun U => LinearMap.ext fun x => ?_))
    exact (congrArg ((θ.inv S).app U) ((θ'.hom_inv S U x).symm.trans (congrArg
      (fun k => (k S).app U ((θ'.inv S).app U x)) e.symm))).trans (θ.inv_hom S U _)⟩
  full := ⟨fun θ => ⟨OddInternalFunctor.Transformation.Iso.ofFieldTheory θ, rfl⟩⟩
  essSurj := ⟨fun Φ => ⟨Φ.toTransformation, ⟨Φ.isoToTransformation⟩⟩⟩

end EuclideanFieldTheory

end Supermanifold

end
