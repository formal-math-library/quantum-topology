/-
The tensorator of a tensoring by vector spaces: the comparison of
`T (c, V) ⊗ T (c', V')` with `T (c ⊗ c', V ⊗ V')`.
-/
import Canon.Lemmas.TensorCat.Dual.VectTensoring
import Canon.Lemmas.TensorCat.FiniteModules.Bifunctor
import Canon.TensorCat.TC.Vect

/-!
# The tensorator of a tensoring by vector spaces

Let `C` be a `k`-linear monoidal category whose tensor product is right exact and linear in
each variable, and let `T : C × Vect → C` be a functor, right exact and linear in each
variable, with a natural isomorphism `p c : T (c, k) ≅ c`. There is exactly one family of
morphisms `T (c, V) ⊗ T (c', V') ⟶ T (c ⊗ c', V ⊗ V')`, natural in the two vector spaces,
which at `V = V' = k` is `p c ⊗ p c'` followed by the inverse of `p (c ⊗ c')` and by the
isomorphism `k ≅ k ⊗ k`. This file constructs it and proves that it is an isomorphism,
natural in `c` and `c'` as well.

* `TensorCat.natTrans₂_ext_of_app_unit`, `TensorCat.exists_natTrans₂_app_unit`: a functor of
  two vector space variables, right exact and linear in each, and the transformations out
  of it are determined at the pair `(k, k)`.
* `TensorCat.vectTensorator`: the morphism `T (c, V) ⊗ T (c', V') ⟶ T (c ⊗ c', V ⊗ V')`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

section TwoVariables

variable {k : Type w} [Field k]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
variable {G G' : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ L}

/-- The tensor product of finite-dimensional vector spaces is right exact and linear in each
variable. -/
theorem isRightExactBilinear_curriedTensor_fgModuleCat (k : Type w) [Field k] :
    IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} k)) :=
  (FinTensorCat.vect k).tensor_bilinear

/-- Two natural transformations out of a functor of two vector space variables, right exact
and linear in each variable, are equal as soon as their components at the pair of
one-dimensional spaces are. -/
theorem natTrans₂_ext_of_app_unit (hG : IsRightExactBilinear k G) {α β : G ⟶ G'}
    (h : (α.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k)) =
      (β.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k))) : α = β :=
  FiniteModules.natTrans_ext_of_app_ring₂ (A := k) (B := k) (hG.1 _).1 (hG.1 _).2.2
    (fun Y => (hG.2 Y).1) (fun Y => (hG.2 Y).2.2) h

/-- A morphism between the values of two linear functors at an object commutes with the
scalar multiples of the identity of that object. -/
theorem map_smul_id_comp {A : Type*} [Category A] [Preadditive A] [Linear k A] {F F' : A ⥤ L}
    [F.Additive] [F'.Additive] [F.Linear k] [F'.Linear k] (a : k) (X : A)
    (φ : F.obj X ⟶ F'.obj X) : F.map (a • 𝟙 X) ≫ φ = φ ≫ F'.map (a • 𝟙 X) := by
  rw [F.map_smul, F'.map_smul, F.map_id, F'.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- A morphism between the values at the pair of one-dimensional spaces of two functors of
two vector space variables, right exact and linear in each variable, is the component of a
natural transformation. -/
theorem exists_natTrans₂_app_unit (hG : IsRightExactBilinear k G)
    (hG' : IsRightExactBilinear k G')
    (φ : (G.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k)) ⟶
      (G'.obj (𝟙_ (FGModuleCat.{w} k))).obj (𝟙_ (FGModuleCat.{w} k))) :
    ∃ α : G ⟶ G', (α.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k)) = φ := by
  refine FiniteModules.exists_natTrans_of_commute₂ (A := k) (B := k) (hG.1 _).1 (hG.1 _).2.2
    (fun Y => (hG.2 Y).1) (fun Y => (hG.2 Y).2.2) (hG'.1 _).1 (fun Y => (hG'.2 Y).1)
    (fun e => ?_) (fun e => ?_)
  · obtain ⟨a, rfl⟩ := FiniteModules.exists_eq_smul_id_unit e
    obtain ⟨_, _, -⟩ := hG.2 (𝟙_ (FGModuleCat.{w} k))
    obtain ⟨_, _, -⟩ := hG'.2 (𝟙_ (FGModuleCat.{w} k))
    exact map_smul_id_comp (F := G.flip.obj (𝟙_ (FGModuleCat.{w} k)))
      (F' := G'.flip.obj (𝟙_ (FGModuleCat.{w} k))) a (𝟙_ (FGModuleCat.{w} k)) φ
  · obtain ⟨a, rfl⟩ := FiniteModules.exists_eq_smul_id_unit e
    obtain ⟨_, _, -⟩ := hG.1 (𝟙_ (FGModuleCat.{w} k))
    obtain ⟨_, _, -⟩ := hG'.1 (𝟙_ (FGModuleCat.{w} k))
    exact map_smul_id_comp (F := G.obj (𝟙_ (FGModuleCat.{w} k)))
      (F' := G'.obj (𝟙_ (FGModuleCat.{w} k))) a (𝟙_ (FGModuleCat.{w} k)) φ

/-- A natural transformation between functors of two vector space variables, right exact
and linear in each variable, is an isomorphism at every pair of spaces as soon as it is one
at the pair of one-dimensional spaces. -/
theorem isIso_app_app_of_isIso_app_unit (hG : IsRightExactBilinear k G)
    (hG' : IsRightExactBilinear k G') (α : G ⟶ G')
    (h : IsIso ((α.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k))))
    (V V' : FGModuleCat.{w} k) : IsIso ((α.app V).app V') := by
  have h1 : IsIso (α.app (𝟙_ (FGModuleCat.{w} k))) := by
    obtain ⟨_, -, _⟩ := hG.1 (𝟙_ (FGModuleCat.{w} k))
    obtain ⟨_, -, _⟩ := hG'.1 (𝟙_ (FGModuleCat.{w} k))
    have : IsIso ((α.app (𝟙_ (FGModuleCat.{w} k))).app (FGModuleCat.of k k)) := h
    exact FiniteModules.isIso_of_isIso_app_ring (α.app (𝟙_ (FGModuleCat.{w} k)))
  have h2 : IsIso (NatTrans.flipApp α V') := by
    obtain ⟨_, -, _⟩ := hG.2 V'
    obtain ⟨_, -, _⟩ := hG'.2 V'
    have : IsIso ((NatTrans.flipApp α V').app (FGModuleCat.of k k)) :=
      inferInstanceAs (IsIso ((α.app (𝟙_ (FGModuleCat.{w} k))).app V'))
    exact FiniteModules.isIso_of_isIso_app_ring (NatTrans.flipApp α V')
  exact inferInstanceAs (IsIso ((NatTrans.flipApp α V').app V))

end TwoVariables

section Tensorator

variable {k : Type w} [Field k]
variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The functor of two vector space variables `(V, V') ↦ T (c, V) ⊗ T (c', V')`. -/
abbrev tensorSource (T : C ⥤ FGModuleCat.{w} k ⥤ C) (c c' : C) :
    FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ C :=
  T.obj c ⋙ curriedTensor C ⋙ (Functor.whiskeringLeft _ _ _).obj (T.obj c')

/-- The functor of two vector space variables `(V, V') ↦ T (x, V ⊗ V')`. -/
abbrev tensorTarget (T : C ⥤ FGModuleCat.{w} k ⥤ C) (x : C) :
    FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ C :=
  curriedTensor (FGModuleCat.{w} k) ⋙ (Functor.whiskeringRight _ _ _).obj (T.obj x)

variable {T : C ⥤ FGModuleCat.{w} k ⥤ C} (hT : IsRightExactBilinear k T)
variable (hC : IsRightExactBilinear k (curriedTensor C))

include hT hC in
/-- The functor `(V, V') ↦ T (c, V) ⊗ T (c', V')` is right exact and linear in each
variable. -/
theorem isRightExactBilinear_tensorSource (c c' : C) :
    IsRightExactBilinear k (tensorSource T c c') :=
  ⟨fun _ => (hT.1 c').comp (hC.1 _), fun _ => (hT.1 c).comp (hC.2 _)⟩

omit [MonoidalCategory C] in
include hT in
/-- The functor `(V, V') ↦ T (x, V ⊗ V')` is right exact and linear in each variable. -/
theorem isRightExactBilinear_tensorTarget (x : C) :
    IsRightExactBilinear k (tensorTarget T x) :=
  ⟨fun V => ((isRightExactBilinear_curriedTensor_fgModuleCat k).1 V).comp (hT.1 x),
    fun V' => ((isRightExactBilinear_curriedTensor_fgModuleCat k).2 V').comp (hT.1 x)⟩

variable (p : ∀ c : C, (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ≅ c)

/-- The value of the tensorator at the pair of one-dimensional spaces: `p c ⊗ p c'`, the
inverse of `p (c ⊗ c')` and the isomorphism `k ≅ k ⊗ k`. -/
def vectTensoratorUnit (c c' : C) :
    (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ⊗ (T.obj c').obj (𝟙_ (FGModuleCat.{w} k)) ⟶
      (T.obj (c ⊗ c')).obj (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) :=
  ((p c).hom ⊗ₘ (p c').hom) ≫ (p (c ⊗ c')).inv ≫
    (T.obj (c ⊗ c')).map (λ_ (𝟙_ (FGModuleCat.{w} k))).inv

/-- The value of the tensorator at the pair of one-dimensional spaces is an isomorphism. -/
instance isIso_vectTensoratorUnit (c c' : C) : IsIso (vectTensoratorUnit p c c') := by
  unfold vectTensoratorUnit
  infer_instance

include hT hC in
/-- There is a natural transformation `T (c, V) ⊗ T (c', V') ⟶ T (c ⊗ c', V ⊗ V')` in the two
vector spaces with the prescribed value at the pair of one-dimensional spaces. -/
theorem exists_vectTensorator (c c' : C) :
    ∃ μ : tensorSource T c c' ⟶ tensorTarget T (c ⊗ c'),
      (μ.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k)) =
        vectTensoratorUnit p c c' :=
  exists_natTrans₂_app_unit (isRightExactBilinear_tensorSource hT hC c c')
    (isRightExactBilinear_tensorTarget hT (c ⊗ c')) (vectTensoratorUnit p c c')

/-- The tensorator of a tensoring by vector spaces, as a natural transformation in the two
vector spaces: it is the only one with value `vectTensoratorUnit` at the pair of
one-dimensional spaces. -/
noncomputable def vectTensoratorNat (c c' : C) :
    tensorSource T c c' ⟶ tensorTarget T (c ⊗ c') :=
  (exists_vectTensorator hT hC p c c').choose

/-- The tensorator `T (c, V) ⊗ T (c', V') ⟶ T (c ⊗ c', V ⊗ V')` of a tensoring by vector
spaces. -/
noncomputable def vectTensorator (c c' : C) (V V' : FGModuleCat.{w} k) :
    (T.obj c).obj V ⊗ (T.obj c').obj V' ⟶ (T.obj (c ⊗ c')).obj (V ⊗ V') :=
  ((vectTensoratorNat hT hC p c c').app V).app V'

/-- At the pair of one-dimensional spaces the tensorator is `p c ⊗ p c'` followed by the
inverse of `p (c ⊗ c')` and by the isomorphism `k ≅ k ⊗ k`. -/
theorem vectTensorator_unit (c c' : C) :
    vectTensorator hT hC p c c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      ((p c).hom ⊗ₘ (p c').hom) ≫ (p (c ⊗ c')).inv ≫
        (T.obj (c ⊗ c')).map (λ_ (𝟙_ (FGModuleCat.{w} k))).inv :=
  (exists_vectTensorator hT hC p c c').choose_spec

/-- The tensorator is natural in the first vector space. -/
@[reassoc]
theorem vectTensorator_naturality_left (c c' : C) {V V₁ : FGModuleCat.{w} k} (g : V ⟶ V₁)
    (V' : FGModuleCat.{w} k) :
    (T.obj c).map g ▷ (T.obj c').obj V' ≫ vectTensorator hT hC p c c' V₁ V' =
      vectTensorator hT hC p c c' V V' ≫ (T.obj (c ⊗ c')).map (g ▷ V') :=
  congrArg (fun t => t.app V') ((vectTensoratorNat hT hC p c c').naturality g)

/-- The tensorator is natural in the second vector space. -/
@[reassoc]
theorem vectTensorator_naturality_right (c c' : C) (V : FGModuleCat.{w} k)
    {V' V₁' : FGModuleCat.{w} k} (g : V' ⟶ V₁') :
    (T.obj c).obj V ◁ (T.obj c').map g ≫ vectTensorator hT hC p c c' V V₁' =
      vectTensorator hT hC p c c' V V' ≫ (T.obj (c ⊗ c')).map (V ◁ g) :=
  ((vectTensoratorNat hT hC p c c').app V).naturality g

/-- The tensorator is an isomorphism. -/
instance isIso_vectTensorator (c c' : C) (V V' : FGModuleCat.{w} k) :
    IsIso (vectTensorator hT hC p c c' V V') := by
  refine isIso_app_app_of_isIso_app_unit (isRightExactBilinear_tensorSource hT hC c c')
    (isRightExactBilinear_tensorTarget hT (c ⊗ c')) (vectTensoratorNat hT hC p c c') ?_ V V'
  change IsIso (vectTensorator hT hC p c c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)))
  rw [vectTensorator_unit]
  infer_instance

variable (hp : ∀ {c c' : C} (f : c ⟶ c'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p c').hom = (p c).hom ≫ f)

include hp in
omit [Preadditive C] [Linear k C] [MonoidalCategory C] in
/-- The inverses of a natural family of isomorphisms `T (c, k) ≅ c` are natural. -/
@[reassoc]
theorem unitIso_inv_naturality {c c' : C} (f : c ⟶ c') :
    f ≫ (p c').inv = (p c).inv ≫ (T.map f).app (𝟙_ (FGModuleCat.{w} k)) := by
  rw [Iso.comp_inv_eq, Category.assoc, hp f, Iso.inv_hom_id_assoc]

include hp in
/-- The tensorator is natural in the first object. -/
@[reassoc]
theorem vectTensorator_naturality_obj_left {c c₁ : C} (f : c ⟶ c₁) (c' : C)
    (V V' : FGModuleCat.{w} k) :
    (T.map f).app V ▷ (T.obj c').obj V' ≫ vectTensorator hT hC p c₁ c' V V' =
      vectTensorator hT hC p c c' V V' ≫ (T.map (f ▷ c')).app (V ⊗ V') := by
  have key : Functor.whiskerRight (T.map f)
        (curriedTensor C ⋙ (Functor.whiskeringLeft _ _ _).obj (T.obj c')) ≫
        vectTensoratorNat hT hC p c₁ c' =
      vectTensoratorNat hT hC p c c' ≫ Functor.whiskerLeft (curriedTensor (FGModuleCat.{w} k))
        ((Functor.whiskeringRight _ _ _).map (T.map (f ▷ c'))) := by
    apply natTrans₂_ext_of_app_unit (isRightExactBilinear_tensorSource hT hC c c')
    change (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ▷ (T.obj c').obj (𝟙_ (FGModuleCat.{w} k)) ≫
        vectTensorator hT hC p c₁ c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      vectTensorator hT hC p c c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
        (T.map (f ▷ c')).app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k))
    have h3 := (T.map (f ▷ c')).naturality (λ_ (𝟙_ (FGModuleCat.{w} k))).inv
    rw [vectTensorator_unit, vectTensorator_unit, whiskerRight_comp_tensorHom_assoc, hp f,
      ← tensorHom_comp_whiskerRight_assoc, unitIso_inv_naturality_assoc p hp (f ▷ c'),
      Category.assoc, Category.assoc, h3]
  exact congrArg (fun t => (t.app V).app V') key

include hp in
/-- The tensorator is natural in the second object. -/
@[reassoc]
theorem vectTensorator_naturality_obj_right (c : C) {c' c₁' : C} (f : c' ⟶ c₁')
    (V V' : FGModuleCat.{w} k) :
    (T.obj c).obj V ◁ (T.map f).app V' ≫ vectTensorator hT hC p c c₁' V V' =
      vectTensorator hT hC p c c' V V' ≫ (T.map (c ◁ f)).app (V ⊗ V') := by
  have key : Functor.whiskerLeft (T.obj c ⋙ curriedTensor C)
        ((Functor.whiskeringLeft _ _ _).map (T.map f)) ≫
        vectTensoratorNat hT hC p c c₁' =
      vectTensoratorNat hT hC p c c' ≫ Functor.whiskerLeft (curriedTensor (FGModuleCat.{w} k))
        ((Functor.whiskeringRight _ _ _).map (T.map (c ◁ f))) := by
    apply natTrans₂_ext_of_app_unit (isRightExactBilinear_tensorSource hT hC c c')
    change (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ◁ (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫
        vectTensorator hT hC p c c₁' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      vectTensorator hT hC p c c' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
        (T.map (c ◁ f)).app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k))
    have h3 := (T.map (c ◁ f)).naturality (λ_ (𝟙_ (FGModuleCat.{w} k))).inv
    rw [vectTensorator_unit, vectTensorator_unit, whiskerLeft_comp_tensorHom_assoc, hp f,
      ← tensorHom_comp_whiskerLeft_assoc, unitIso_inv_naturality_assoc p hp (c ◁ f),
      Category.assoc, Category.assoc, h3]
  exact congrArg (fun t => (t.app V).app V') key

end Tensorator

end TensorCat
