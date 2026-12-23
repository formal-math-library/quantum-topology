/-
Left actions on a category from an action functor given with its values on generators.
-/
import Canon.Lemmas.TensorCat.Dual.DenseAction
import Canon.Lemmas.TensorCat.Dual.RexDense

/-!
# Left actions from an action functor on generators

Let `X` be a monoidal category acting on the left on a category `Y`, let `U : X ⥤ A` be a
monoidal functor and `V : Y ⥤ P` a functor.

* `DenseLeftActionFunctor U V`: a functor of two variables `act : A ⥤ P ⥤ P` with natural
  isomorphisms `act (U x, V y) ≅ V (x ⊙ₗ y)`. The associativity and unit isomorphisms of the
  action of `X` on `Y` give isomorphisms between the iterated values of `act` on the images
  of `U` and `V` (`DenseLeftActionFunctor.assocIso`, `DenseLeftActionFunctor.unitIso`),
  natural in all variables.
* `DenseLeftActionFunctor.denseLeftActionData`: when `U` and `V` are dense for right exact
  functors and the tensor product of `A` and the functor `act` are right exact linear in
  each variable, these isomorphisms extend to all objects and form the data of a left
  action of `A` on `P`, for which `V` is a module functor over `U`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal

universe w v v₁ u₁ v₃ u₃ u

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {A : Type u} [Category.{v} A]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalLeftAction X Y]
  {P : Type u} [Category.{v} P]

/-- An action functor `act : A ⥤ P ⥤ P` together with comparison isomorphisms
`act (U x, V y) ≅ V (x ⊙ₗ y)` on the images of functors `U : X ⥤ A` and `V : Y ⥤ P`,
natural in `x` and `y`, where `X` acts on `Y` on the left. -/
structure DenseLeftActionFunctor (U : X ⥤ A) (V : Y ⥤ P) where
  /-- The action, as a functor of two variables. -/
  act : A ⥤ P ⥤ P
  /-- The comparison of the action of `U x` on `V y` with `V (x ⊙ₗ y)`. -/
  φ (x : X) (y : Y) : (act.obj (U.obj x)).obj (V.obj y) ≅ V.obj (x ⊙ₗ y)
  /-- The comparison isomorphism is natural in its first variable. -/
  φ_natural_left {x x' : X} (f : x ⟶ x') (y : Y) :
    (act.map (U.map f)).app (V.obj y) ≫ (φ x' y).hom = (φ x y).hom ≫ V.map (f ⊵ₗ y)
  /-- The comparison isomorphism is natural in its second variable. -/
  φ_natural_right (x : X) {y y' : Y} (g : y ⟶ y') :
    (act.obj (U.obj x)).map (V.map g) ≫ (φ x y').hom = (φ x y).hom ≫ V.map (x ⊴ₗ g)

namespace DenseLeftActionFunctor

attribute [reassoc] φ_natural_left φ_natural_right

variable {U : X ⥤ A} {V : Y ⥤ P} (t : DenseLeftActionFunctor U V)

/-- The inverse of the comparison isomorphism is natural in its first variable. -/
@[reassoc]
theorem φ_inv_natural_left {x x' : X} (f : x ⟶ x') (y : Y) :
    (t.φ x y).inv ≫ (t.act.map (U.map f)).app (V.obj y) = V.map (f ⊵ₗ y) ≫ (t.φ x' y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, t.φ_natural_left]

/-- The inverse of the comparison isomorphism is natural in its second variable. -/
@[reassoc]
theorem φ_inv_natural_right (x : X) {y y' : Y} (g : y ⟶ y') :
    (t.φ x y).inv ≫ (t.act.obj (U.obj x)).map (V.map g) = V.map (x ⊴ₗ g) ≫ (t.φ x y').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, t.φ_natural_right]

/-- The inverse of the comparison isomorphism is natural in both variables. -/
theorem φ_inv_naturality {x x' : X} {y y' : Y} (f : x ⟶ x') (g : y ⟶ y') :
    V.map (f ⊙ₗₘ g) ≫ (t.φ x' y').inv =
      (t.φ x y).inv ≫ (t.act.map (U.map f)).app (V.obj y) ≫
        (t.act.obj (U.obj x')).map (V.map g) := by
  rw [MonoidalLeftAction.actionHom_def, V.map_comp, Category.assoc, ← t.φ_inv_natural_right,
    ← t.φ_inv_natural_left_assoc]

variable [MonoidalCategory A] [U.Monoidal]

/-- The associativity isomorphism on the objects `U x`, `U x'`, `V y`: the image under `V`
of the associativity isomorphism of the action of `X` on `Y`, conjugated by the comparison
isomorphisms. -/
def assocIso (x x' : X) (y : Y) :
    (t.act.obj (U.obj x ⊗ U.obj x')).obj (V.obj y) ≅
      (t.act.obj (U.obj x)).obj ((t.act.obj (U.obj x')).obj (V.obj y)) :=
  (t.act.mapIso (Functor.Monoidal.μIso U x x')).app (V.obj y) ≪≫ t.φ (x ⊗ x') y ≪≫
    V.mapIso (αₗ x x' y) ≪≫ (t.φ x (x' ⊙ₗ y)).symm ≪≫
      (t.act.obj (U.obj x)).mapIso (t.φ x' y).symm

/-- The associativity isomorphism on the images of `U` and `V` is natural in its first
variable. -/
theorem assocIso_natural₁ {x₁ x₂ : X} (f : x₁ ⟶ x₂) (x' : X) (y : Y) :
    (t.act.map (U.map f ▷ U.obj x')).app (V.obj y) ≫ (t.assocIso x₂ x' y).hom =
      (t.assocIso x₁ x' y).hom ≫
        (t.act.map (U.map f)).app ((t.act.obj (U.obj x')).obj (V.obj y)) := by
  have h : (f ▷ x') ⊵ₗ y ≫ (αₗ x₂ x' y).hom = (αₗ x₁ x' y).hom ≫ f ⊵ₗ (x' ⊙ₗ y) := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, μ_natural_left, Functor.map_comp,
    NatTrans.comp_app_assoc, t.φ_natural_left_assoc, ← Functor.map_comp_assoc, h,
    Functor.map_comp_assoc, ← t.φ_inv_natural_left_assoc]
  simp only [Category.assoc]
  rw [NatTrans.naturality]

/-- The associativity isomorphism on the images of `U` and `V` is natural in its second
variable. -/
theorem assocIso_natural₂ (x : X) {x₁' x₂' : X} (g : x₁' ⟶ x₂') (y : Y) :
    (t.act.map (U.obj x ◁ U.map g)).app (V.obj y) ≫ (t.assocIso x x₂' y).hom =
      (t.assocIso x x₁' y).hom ≫
        (t.act.obj (U.obj x)).map ((t.act.map (U.map g)).app (V.obj y)) := by
  have h : (x ◁ g) ⊵ₗ y ≫ (αₗ x x₂' y).hom = (αₗ x x₁' y).hom ≫ x ⊴ₗ (g ⊵ₗ y) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, μ_natural_right, Functor.map_comp,
    NatTrans.comp_app_assoc, t.φ_natural_left_assoc, ← Functor.map_comp_assoc, h,
    Functor.map_comp_assoc, ← t.φ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, t.φ_inv_natural_left]

/-- The associativity isomorphism on the images of `U` and `V` is natural in its third
variable. -/
theorem assocIso_natural₃ (x x' : X) {y₁ y₂ : Y} (h : y₁ ⟶ y₂) :
    (t.act.obj (U.obj x ⊗ U.obj x')).map (V.map h) ≫ (t.assocIso x x' y₂).hom =
      (t.assocIso x x' y₁).hom ≫
        (t.act.obj (U.obj x)).map ((t.act.obj (U.obj x')).map (V.map h)) := by
  have h' : (x ⊗ x') ⊴ₗ h ≫ (αₗ x x' y₂).hom = (αₗ x x' y₁).hom ≫ x ⊴ₗ (x' ⊴ₗ h) := by
    rw [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [NatTrans.naturality_assoc, t.φ_natural_right_assoc, ← Functor.map_comp_assoc, h',
    Functor.map_comp_assoc, ← t.φ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, t.φ_inv_natural_right]

/-- The unit isomorphism on an object `V y`: the image under `V` of the unit isomorphism of
the action of `X` on `Y`, composed with the comparison isomorphism. -/
def unitIso (y : Y) : (t.act.obj (𝟙_ A)).obj (V.obj y) ≅ V.obj y :=
  (t.act.mapIso (Functor.Monoidal.εIso U)).app (V.obj y) ≪≫ t.φ (𝟙_ X) y ≪≫ V.mapIso (λₗ y)

/-- The unit isomorphism on the image of `V` is natural. -/
theorem unitIso_natural {y₁ y₂ : Y} (h : y₁ ⟶ y₂) :
    (t.act.obj (𝟙_ A)).map (V.map h) ≫ (t.unitIso y₂).hom = (t.unitIso y₁).hom ≫ V.map h := by
  simp only [unitIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.Monoidal.εIso_hom]
  rw [NatTrans.naturality_assoc, t.φ_natural_right_assoc, ← Functor.map_comp,
    ← MonoidalLeftAction.actionUnitIso_hom_naturality, Functor.map_comp, Category.assoc,
    Category.assoc]

section Extension

variable {k : Type w} [Field k] [Preadditive A] [Linear k A] [Preadditive P] [Linear k P]

/-- The associativity isomorphisms on the images of two dense functors extend to a natural
isomorphism of functors of three variables. -/
theorem exists_assoc (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hA : IsRightExactBilinear k (curriedTensor A)) (ht : IsRightExactBilinear k t.act) :
    ∃ γ : bifunctorComp₁₂ (curriedTensor A) t.act ≅ bifunctorComp₂₃ t.act t.act, ∀ x x' y,
      ((γ.hom.app (U.obj x)).app (U.obj x')).app (V.obj y) = (t.assocIso x x' y).hom :=
  hU.exists_natIso₃ hU hV hP (hA.bifunctorComp₁₂ ht) (ht.bifunctorComp₂₃ ht) t.assocIso
    (fun f x' y => t.assocIso_natural₁ f x' y) (fun x _ _ g y => t.assocIso_natural₂ x g y)
    (fun x x' _ _ h => t.assocIso_natural₃ x x' h)

/-- The unit isomorphisms on the image of a dense functor extend to a natural isomorphism. -/
theorem exists_unitIso (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (ht : IsRightExactBilinear k t.act) :
    ∃ γ : t.act.obj (𝟙_ A) ≅ 𝟭 P, ∀ y, γ.hom.app (V.obj y) = (t.unitIso y).hom :=
  hV.exists_natIso hP (ht.1 _) isRightExactLinear_id t.unitIso
    (fun h => t.unitIso_natural h)

/-- The data of a left action of `A` on `P` extending an action functor given with its
comparison isomorphisms on the images of dense functors `U` and `V`, when the tensor
product of `A` and the action functor are right exact linear in each variable: the
associativity and unit isomorphisms are the extensions of the images of those of the
action of `X` on `Y`. -/
noncomputable def denseLeftActionData (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hA : IsRightExactBilinear k (curriedTensor A)) (ht : IsRightExactBilinear k t.act) :
    DenseLeftActionData U V where
  act := t.act
  φ := t.φ
  φ_natural_left := t.φ_natural_left
  φ_natural_right := t.φ_natural_right
  assoc := (t.exists_assoc hU hV hP hA ht).choose
  assoc_hom_app x x' y := (t.exists_assoc hU hV hP hA ht).choose_spec x x' y
  unitIso := (t.exists_unitIso hV hP ht).choose
  unitIso_hom_app y := (t.exists_unitIso hV hP ht).choose_spec y
  exists_epi_left := hU.1
  exists_epi_right := hV.1
  epi_whiskerRight f hf b := by
    have := (hA.2 b).preservesEpimorphisms
    exact ((curriedTensor A).flip.obj b).map_epi f
  epi_whiskerLeft a _ _ g hg := by
    have := (hA.1 a).preservesEpimorphisms
    exact ((curriedTensor A).obj a).map_epi g
  epi_app f hf p := by
    have := (ht.2 p).preservesEpimorphisms
    exact (t.act.flip.obj p).map_epi f
  epi_map a _ _ g hg := by
    have := (ht.1 a).preservesEpimorphisms
    exact (t.act.obj a).map_epi g

end Extension

end DenseLeftActionFunctor

end TensorCat
