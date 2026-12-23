import Canon.Lemmas.Supergeometry.InternalTwist.RightFunctions
import Canon.Supergeometry.EuclideanLine.FieldTheory
import Mathlib.CategoryTheory.Equivalence

/-!
# Field theories are natural transformations

A field theory over a manifold twisted by `T` is the same as a natural transformation from the
functor of internal categories of the constant twist to that of `T`.

## Main results

* `Supermanifold.LineFieldTheory.isEquivalence_lineFieldTheory`: the equivalence of the two notions.
* `Supermanifold.LineFieldTheory.exists_iso_equiv_transformationIso`: the same for isomorphisms.
-/

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf
open LineBordism.Over (refl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {K : ModelWithCorners ℝ F H'} [K.Boundaryless]
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {T : LineTwist K Z} {g : C^∞⟮I, X; K, Z⟯} {𝕜 : Type} [RCLike 𝕜]
  {S : Supermanifold.{u}}

namespace InternalFunctor.Transformation

variable (E : (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜)

/-- The field theory of a natural transformation. -/
def toFieldTheory : LineFieldTheory T I X g 𝕜 where
  obj A := (E.onObjects.obj A).obj
  scalars := E.onObjects.scalars
  map φ := (E.onObjects.map φ.sourceObject).toCohomomorphism
  map_scalars φ := E.onObjects.map_scalars φ.sourceObject
  isPullback_map φ := (E.onObjects.map φ.sourceObject).isPullback
  map_id φ h U x := by
    obtain rfl : φ = .id _ := LineBordism.Over.Map.toMap_injective h
    exact E.onObjects.map_id _ U x
  map_comp φ ψ χ h U x := by
    obtain rfl : χ = φ.comp ψ := LineBordism.Over.Map.toMap_injective h
    exact E.onObjects.map_comp φ.sourceObject ψ.sourceObject U x
  map_flip φ h U x := by
    obtain rfl : φ = LineBordism.Over.flip _ := LineBordism.Over.Map.toMap_injective h
    exact E.onObjects.map_flip _ U x
  act {S A₀ A₁} B := E.nu B (functionsComposite (E.onObjects.obj A₁))
  act_scalars {_ _ A₁} B U x c := E.nu_scalars B (functionsComposite (E.onObjects.obj A₁)) c
    ((E.onObjects.scalars A₁).operator c)
      (fun U e y => (E.onObjects.right_scalars A₁ U c e y).symm) U x
  one_act A U x := (E.nu_eps A (functionsComposite (E.onObjects.obj A)) U _ x).trans
    (((E.onObjects.obj A).right_one U _).trans ((E.onObjects.obj A).one_left U x))
  glue_act {_ _ A₁ A₂ B₁ B₂ B} k := E.nu_mu k (functionsComposite (E.onObjects.obj A₁))
    (functionsComposite (E.onObjects.obj A₂)) (functionsComposite (E.onObjects.obj A₂))
      (E.onObjects.obj A₂).right (E.nu B₂ (functionsComposite (E.onObjects.obj A₂)))
        (fun U e a b => ((E.onObjects.obj A₂).right_mul U e a b).symm)
          (E.nu_right B₂ (functionsComposite (E.onObjects.obj A₂)))
  map_act {_ _ _ _ A₁' _ A₁ B' B} φ φ₀ φ₁ h₀ h₁ := by
    obtain h : φ₀.sourceObject = φ.sourceObject := LineObject.Over.Map.ext
      (congrArg LineObject.Map.germ h₀)
    obtain h' : φ₁.sourceObject = φ.targetObject := LineObject.Over.Map.ext
      (congrArg LineObject.Map.germ h₁)
    rw [h, h']
    exact E.map_nu φ (functionsComposite (E.onObjects.obj A₁'))
      (functionsComposite (E.onObjects.obj A₁)) (E.onObjects.map φ.targetObject).toCohomomorphism
        (E.onObjects.map φ.targetObject).map_right
  union w := E.onObjects.union w.sourceObject
  isTensor_union w := E.onObjects.isTensor_union w.sourceObject
  union_comm w w' h h' := E.onObjects.union_comm w.sourceObject w'.sourceObject
    (congrArg LineBordism.Map.onSource h) (congrArg LineBordism.Map.onSource h')
  union_assoc w₁₂ w w₂₃ w' h h' h'' := E.onObjects.union_assoc w₁₂.sourceObject w.sourceObject
    w₂₃.sourceObject w'.sourceObject (congrArg LineBordism.Map.onSource h)
    (congrArg LineBordism.Map.onSource h') (congrArg LineBordism.Map.onSource h'')
  map_union w' w φ ψ χ h h' := E.onObjects.map_union w'.sourceObject w.sourceObject φ.sourceObject
    ψ.sourceObject χ.sourceObject (congrArg LineBordism.Map.onSource h)
    (congrArg LineBordism.Map.onSource h')
  act_union {_ _ A₁ _ C₁ _ D₁ B C D} w w₀ w₁ h₀ h₀' h₁ h₁' := by
    obtain h : w₀.sourceObject = w.sourceObject := LineObject.Over.Union.ext h₀ h₀'
    obtain h' : w₁.sourceObject = w.targetObject := LineObject.Over.Union.ext h₁ h₁'
    rw [h, h']
    refine E.nu_union w (functionsComposite (E.onObjects.obj A₁))
      (functionsComposite (E.onObjects.obj C₁)) (functionsComposite (E.onObjects.obj D₁))
        (E.onObjects.union w.targetObject) fun U e y e' y' p q hy he' => ?_
    refine ((congrArg ((-1 : ℤ) ^ (p * q) • ·)
      (E.onObjects.right_union w.targetObject U e e' y y' p q hy he')).trans ?_).symm
    exact (smul_smul _ _ _).trans ((congrArg (· • _) ((mul_pow _ _ _).symm.trans
      ((congrArg (· ^ (p * q)) (by norm_num)).trans (one_pow _)))).trans (one_smul ℤ _))
  unit := E.onObjects.one
  isFreeOn_unit := E.onObjects.isFreeOn_one
  map_unit φ := E.onObjects.map_one φ.sourceObject
  unit_union w h φ e := E.onObjects.one_union w.sourceObject φ.sourceObject h
    (congrArg LineBordism.Map.onSource e)

end InternalFunctor.Transformation

namespace LineFieldTheory

variable (Φ : LineFieldTheory T I X g 𝕜)

/-- The family of an object as a bimodule over the algebra of the object and the functions. -/
def bimodule (A : LineObject.Over I X S) :
    BimoduleSheaf ((T.pullback g).algebra A) ((constantTwist I X).algebra A) where
  obj := Φ.obj A
  left := Φ.act (refl A)
  right := (Φ.obj A).mulRight
  one_left := Φ.one_act A
  right_one U x := (congrArg ((Φ.obj A).mulRight.app U x) (restrict_one U)).trans
    ((Φ.obj A).smulRight_one x)
  mul_left := Φ.glue_act (.reflRight (refl A))
  right_mul _ x a b := (smulRight_smulRight a b x).symm
  left_right _ a x b := ((Φ.act (refl A)).app_smulRight b a x).symm

/-- The functor from objects to bimodules. -/
def objectFunctor : BimoduleFunctor (constantTwist I X).toFunctor.onObjects
    (T.pullback g).toFunctor.onObjects 𝕜 where
  obj := Φ.bimodule
  scalars := Φ.scalars
  left_scalars A U a c x := Φ.act_scalars (refl A) U a c x
  right_scalars A _ c x a := (((Φ.scalars A).operator c).app_smulRight a x).symm
  map φ :=
    { toCohomomorphism := Φ.map φ.refl
      isPullback := Φ.isPullback_map _
      map_left := Φ.map_act φ.refl φ.refl φ.refl rfl rfl
      map_right := fun _ x a => (Φ.map φ.refl).app_smulRight a x }
  map_scalars φ := Φ.map_scalars φ.refl
  map_id _ := Φ.map_id _ (LineBordism.Map.eq_of_onSource rfl)
  map_comp φ ψ := Φ.map_comp φ.refl ψ.refl _ (LineBordism.Map.eq_of_onSource rfl)
  map_flip _ := Φ.map_flip _ (LineBordism.Map.eq_of_onSource rfl)
  union w := Φ.union w.refl
  isTensor_union w := Φ.isTensor_union w.refl
  left_union w U a c x y p q hx hc := (Φ.act_union w.refl w.refl w.refl rfl rfl rfl rfl
    U a c x y q p hc hx).trans (congrArg (fun n => (-1 : ℤ) ^ n • _) (mul_comm q p))
  right_union w _ x _ _ c _ _ ha hy := (Φ.union w.refl).smulRight_mul_app c x ha hy
  map_union w' w φ ψ χ h h' := Φ.map_union w'.refl w.refl φ.refl ψ.refl χ.refl
    (LineBordism.Map.eq_of_onSource h) (LineBordism.Map.eq_of_onSource h')
  union_comm w w' h h' := Φ.union_comm w.refl w'.refl (LineBordism.Map.eq_of_onSource h)
    (LineBordism.Map.eq_of_onSource h')
  union_assoc w₁₂ w w₂₃ w' h h' h'' := Φ.union_assoc w₁₂.refl w.refl w₂₃.refl w'.refl
    (LineBordism.Map.eq_of_onSource h) (LineBordism.Map.eq_of_onSource h')
    (LineBordism.Map.eq_of_onSource h'')
  one := Φ.unit
  map_one φ := Φ.map_unit φ.refl
  isFreeOn_one := Φ.isFreeOn_unit
  one_union w φ h e := Φ.unit_union w.refl h φ.refl (LineBordism.Map.eq_of_onSource e)

/-- The natural transformation of a field theory. -/
def toTransformation :
    (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜 where
  onObjects := Φ.objectFunctor
  nu B Q := (Φ.act B).postcomp Q.tmulOne
  nu_balanced B Q U x a e := congrArg (Q.tmulOne.app U) (Φ.glue_act (.reflLeft B) U x a e)
  nu_left B Q U a x e := (congrArg (Q.tmulOne.app U) (Φ.glue_act (.reflRight B) U a x e)).trans
    (Q.tmulOne_left U a _)
  nu_right B Q U x e a := (congrArg (Q.tmulOne.app U) ((Φ.act B).app_smulRight a x e)).trans
    (Q.tmulOne_right U _ a)
  nu_scalars B Q c L hL U x e := (congrArg (Q.tmulOne.app U) (Φ.act_scalars B U x c e)).trans
    ((Q.tmulOne_app U _).trans ((hL U _ _).symm.trans
      (congrArg (L.app U) (Q.tmulOne_app U _).symm)))
  map_nu {_ _ f _ _ _ _ _ _} φ Q' Q ψ h U x e :=
    (congrArg (ψ.app U) (Q.tmulOne_app U _)).trans ((h U _ _).trans
      (((congrArg (Q'.tmul.app _ _) (map_one (f.pullback U).toAlgHom)).trans
        (Q'.tmulOne_app _ _).symm).trans (congrArg (Q'.tmulOne.app _)
          (Φ.map_act φ φ.sourceObject.refl φ.targetObject.refl rfl rfl U x e))))
  nu_union w Q Q' Q'' m h U x x' e e' p q hx he := by
    refine (congrArg (Q''.tmulOne.app U) (Φ.act_union w w.sourceObject.refl w.targetObject.refl
      rfl rfl rfl rfl U x x' e e' p q hx he)).trans ((map_zsmul (Q''.tmulOne.app U) _ _).trans ?_)
    exact congrArg ((-1 : ℤ) ^ (p * q) • ·) (Q.app_tmulOne Q' Q'' m _ h U _ _).symm
  nu_mu {S _ _ _ _ _ _} g Q₁ Q₂ Q k l hk hl U x₂ x₁ e := by
    have h := (congrArg (l.app U x₂) (Q₁.tmulOne_app U _)).trans (hl U x₂ ((Φ.act _).app U x₁ e)
      (1 : S.functions U))
    refine (congrArg (Q.tmulOne.app U) (Φ.glue_act g U x₂ x₁ e)).trans (Eq.trans ?_ h.symm)
    refine Eq.trans ?_ (congrArg (k.app U · _) (Q₂.tmulOne_app U _)).symm
    refine (Q.tmulOne_app U _).trans (Eq.trans ?_ (hk U _ _ _).symm)
    exact congrArg (Q.tmul.app U _) (mul_one (1 : S.functions U)).symm
  nu_eps _ _ _ _ _ := rfl

end LineFieldTheory

namespace InternalFunctor.Transformation

variable {E E' : (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜}

/-- The algebra of an object acts on its bimodule as its identity bordism does. -/
theorem act_refl (A : LineObject.Over I X S) (U a x) : (E.toFieldTheory.act (refl A)).app U a x =
    (E.onObjects.obj A).left.app U a x :=
  (E.nu_eps A (functionsComposite (E.onObjects.obj A)) U a x).trans
    ((E.onObjects.obj A).right_one U _)

/-- The transformation at a bordism is determined by the field theory. -/
theorem nu_eq {A₀ A₁ : LineObject.Over I X S} (B : LineBordism.Over A₀ A₁)
    (Q : BimoduleSheaf.Composite (E.onObjects.obj A₁) ((constantTwist I X).bimodule B)) (U x e) :
    (E.nu B Q).app U x e = Q.tmulOne.app U ((E.toFieldTheory.act B).app U x e) := by
  refine (congrArg₂ ((E.nu B Q).app U · ·) ((T.pullback g).toFunctor.onBordisms.map_id B U x)
    (E.onObjects.map_id _ U e)).symm.trans (E.map_nu (.id B) Q
      (functionsComposite (E.onObjects.obj A₁)) Q.tmulOne.toCohomomorphism
        (fun U e y => ?_) U x e).symm
  exact (Q.tmul_eq U e y).symm.trans
    (congrArg (Q.tmul.app U · y) (E.onObjects.map_id _ U e)).symm

/-- An isomorphism of natural transformations as one of field theories. -/
def Iso.toFieldTheory (θ : E.Iso E') : E.toFieldTheory.Iso E'.toFieldTheory where
  hom A U :=
    { (θ.hom A).app U with
      map_smul' := (θ.hom A).map_smul U
      invFun := (θ.inv A).app U
      left_inv := θ.inv_hom A U
      right_inv := θ.hom_inv A U
      continuous_toFun := (θ.hom A).continuous U
      continuous_invFun := (θ.inv A).continuous U }
  hom_act {_ _ A₁} B := θ.hom_nu B (functionsComposite (E.onObjects.obj A₁))
    (functionsComposite (E'.onObjects.obj A₁)) (θ.hom A₁) (θ.hom_right A₁)
  hom_map φ := θ.hom_map φ.sourceObject
  hom_union w := θ.hom_union w.sourceObject
  hom_unit := θ.hom_one
  hom_scalars := θ.hom_scalars
  hom_restrict A _ _ := (θ.hom A).natural
  hom_parity A := (θ.hom A).map_parity

/-- The isomorphism at an object as an operator. -/
def operator (θ : E.toFieldTheory.Iso E'.toFieldTheory) (A : LineObject.Over I X S) :
    Operator (E.onObjects.obj A).obj (E'.onObjects.obj A).obj where
  app U := (θ.hom A U).toLinearMap.restrictScalars ℝ
  continuous U := (θ.hom A U).continuous
  natural := θ.hom_restrict A
  map_smul U := map_smul (θ.hom A U)
  map_parity := θ.hom_parity A

/-- An isomorphism of field theories as one of natural transformations. -/
def Iso.ofFieldTheory (θ : E.toFieldTheory.Iso E'.toFieldTheory) : E.Iso E' where
  hom := operator θ
  inv := operator θ.symm
  inv_hom A U := (θ.hom A U).symm_apply_apply
  hom_inv A U := (θ.hom A U).apply_symm_apply
  hom_scalars := θ.hom_scalars
  hom_left A U a x := (congrArg (θ.hom A U) (act_refl A U a x).symm).trans
    ((θ.hom_act (LineBordism.Over.refl A) U a x).trans (act_refl A U a _))
  hom_right A U x a := (congrArg (θ.hom A U)
    ((E.onObjects.obj A).right_eq_smulRight U x a)).trans (((operator θ A).app_smulRight _ x).trans
      ((E'.onObjects.obj A).right_eq_smulRight U _ a).symm)
  hom_map φ := θ.hom_map φ.refl
  hom_union w := θ.hom_union w.refl
  hom_one := θ.hom_unit
  hom_nu {_ _ A₁} B Q Q' L hL U x e := by
    refine (congrArg (L.app U) ((nu_eq B Q U x e).trans (Q.tmulOne_app U _))).trans
      ((hL U _ _).trans ((Q'.tmulOne_app U _).symm.trans ?_))
    exact (congrArg (Q'.tmulOne.app U) (θ.hom_act B U x e)).trans (nu_eq B Q' U x _).symm

end InternalFunctor.Transformation

/-- The field theories of natural transformations from the constant twist. -/
def InternalFunctor.Transformation.fieldTheory :
    (constantTwist I X).toFunctor.Transformation (T.pullback g).toFunctor 𝕜 ⥤
      LineFieldTheory T I X g 𝕜 where
  obj E := E.toFieldTheory
  map θ := Iso.toFieldTheory θ

/-- The field theory of the natural transformation of a field theory. -/
def LineFieldTheory.isoToTransformation (Φ : LineFieldTheory T I X g 𝕜) :
    Φ.toTransformation.toFieldTheory.Iso Φ where
  hom _ _ := .refl _ _
  hom_act {_ _ A₁} _ U _ _ := (Φ.bimodule A₁).right_one U _
  hom_map φ U x := congrArg (fun φ => (Φ.map φ).app U x) φ.source_eq
  hom_union w U x y := congrArg (fun w => (Φ.union w).app U x y) w.source_eq
  hom_unit _ _ := rfl
  hom_scalars _ _ _ _ := rfl
  hom_restrict _ _ _ _ _ := rfl
  hom_parity _ _ _ := rfl

/-- **Field theories are natural transformations** from the constant twist `T⁰` to `T`, for values
in real or complex vector spaces.  Here `T⁰` gives every bordism the functions on the parameter
space, and both twists are functors of internal categories from the super Euclidean bordism category
over `X` to the category `TA` of topological algebras and their bimodules; the map `g` from `X` to
the manifold of `T` is the identity in the source.  A natural transformation is a pair `(n, ν)` of a
functor `n`, which gives an object `A` a bimodule over `T(A)` and `T⁰(A)`, and a natural
transformation `ν`, which gives a bordism `B` from `A₀` to `A₁` a map of bimodules
`T(B) ⊗ n(A₀) → n(A₁) ⊗ T⁰(B)`.  Its field theory consists of the families `n(A)`, on which the
sections of `T(B)` act by `ν`. -/
theorem LineFieldTheory.isEquivalence_lineFieldTheory :
    (InternalFunctor.Transformation.fieldTheory : (constantTwist I X).toFunctor.Transformation
      (T.pullback g).toFunctor 𝕜 ⥤ LineFieldTheory T I X g 𝕜).IsEquivalence where
  faithful := ⟨fun {E E'} _ _ h => InternalFunctor.Transformation.Iso.ext
    (funext fun _ => funext fun A => Operator.ext (funext fun U => LinearMap.ext fun x => congrArg
      (fun θ : E.toFieldTheory.Iso E'.toFieldTheory => θ.hom A U x) h))
    (funext fun _ => funext fun A => Operator.ext (funext fun U => LinearMap.ext fun x => congrArg
      (fun θ : E.toFieldTheory.Iso E'.toFieldTheory => (θ.hom A U).symm x) h))⟩
  full := ⟨fun θ => ⟨InternalFunctor.Transformation.Iso.ofFieldTheory θ, rfl⟩⟩
  essSurj := ⟨fun Φ =>
    ⟨Φ.toTransformation, ⟨(Groupoid.isoEquivHom _ _).symm Φ.isoToTransformation⟩⟩⟩

/-- **The isomorphisms of field theories are those of natural transformations**: an isomorphism of
`Φ` and `Ψ` is the same as an isomorphism of the natural transformations `(n, ν)` that they amount
to, by the same maps of the sections of the families `n(A)`. -/
theorem LineFieldTheory.exists_iso_equiv_transformationIso (Φ Ψ : LineFieldTheory T I X g 𝕜) :
    ∃ e : Φ.Iso Ψ ≃ Φ.toTransformation.Iso Ψ.toTransformation,
      ∀ (θ : Φ.Iso Ψ) (S : Supermanifold.{u}) (A : LineObject.Over I X S) (U : Opens S.space)
        (x : (Φ.obj A).sections U), ((e θ).hom A).app U x = θ.hom A U x :=
  ⟨{ toFun θ := .ofFieldTheory
        ((Φ.isoToTransformation.trans θ).trans Ψ.isoToTransformation.symm)
     invFun η := (Φ.isoToTransformation.symm.trans η.toFieldTheory).trans Ψ.isoToTransformation
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ _ _ _ _ => rfl⟩

end Supermanifold

end
