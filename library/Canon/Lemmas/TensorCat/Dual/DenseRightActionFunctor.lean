/-
Right actions on a category from an action functor given with its values on generators.
-/
import Canon.Lemmas.TensorCat.Dual.DenseRightAction
import Canon.Lemmas.TensorCat.Dual.RexDense

/-!
# Right actions from an action functor on generators

Let `X` be a monoidal category acting on the right on a category `Y`, let `U : X ⥤ B` be a
monoidal functor and `V : Y ⥤ P` a functor.

* `DenseRightActionFunctor U V`: a functor of two variables `act : B ⥤ P ⥤ P`, written
  `(b, p) ↦ p ⊙ᵣ b`, with natural isomorphisms `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)`. The associativity
  and unit isomorphisms of the action of `X` on `Y` give isomorphisms between the iterated
  values of `act` on the images of `U` and `V` (`DenseRightActionFunctor.assocIso`,
  `DenseRightActionFunctor.unitIso`), natural in all variables.
* `DenseRightActionFunctor.denseRightActionData`: when `U` and `V` are dense for right exact
  functors and the tensor product of `B` and the functor `act` are right exact linear in
  each variable, these isomorphisms extend to all objects and form the data of a right
  action of `B` on `P`, for which `V` is a module functor over `U`.

This is the mirror image of `TensorCat.DenseLeftActionFunctor`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalRightAction

open Functor.LaxMonoidal

universe w v v₁ u₁ v₃ u₃ u

section Flip

variable {k : Type w} [Field k]
variable {P₁ : Type u} [Category.{v} P₁] [Preadditive P₁] [Linear k P₁]
variable {P₂ : Type u} [Category.{v} P₂] [Preadditive P₂] [Linear k P₂]
variable {P₃ : Type u} [Category.{v} P₃] [Preadditive P₃] [Linear k P₃]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A functor of three variables that is right exact linear in each variable stays so when
its first two variables are exchanged. -/
theorem IsRightExactTrilinear.flip {F : P₁ ⥤ P₂ ⥤ P₃ ⥤ L} (hF : IsRightExactTrilinear k F) :
    IsRightExactTrilinear k F.flip :=
  ⟨fun p₂ => ⟨fun p₁ => (hF.1 p₁).1 p₂, fun p₃ => hF.2 p₂ p₃⟩, fun p₁ p₃ => (hF.1 p₁).2 p₃⟩

end Flip

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {B : Type u} [Category.{v} B]
  {Y : Type u₃} [Category.{v₃} Y] [MonoidalRightAction X Y]
  {P : Type u} [Category.{v} P]

/-- An action functor `act : B ⥤ P ⥤ P`, written `(b, p) ↦ p ⊙ᵣ b`, together with
comparison isomorphisms `V y ⊙ᵣ U x ≅ V (y ⊙ᵣ x)` on the images of functors `U : X ⥤ B`
and `V : Y ⥤ P`, natural in `x` and `y`, where `X` acts on `Y` on the right. -/
structure DenseRightActionFunctor (U : X ⥤ B) (V : Y ⥤ P) where
  /-- The action, as a functor of two variables: `(act.obj b).obj p` is `p ⊙ᵣ b`. -/
  act : B ⥤ P ⥤ P
  /-- The comparison of the action of `U x` on `V y` with `V (y ⊙ᵣ x)`. -/
  φ (y : Y) (x : X) : (act.obj (U.obj x)).obj (V.obj y) ≅ V.obj (y ⊙ᵣ x)
  /-- The comparison isomorphism is natural in the object acted on. -/
  φ_natural_left {y y' : Y} (g : y ⟶ y') (x : X) :
    (act.obj (U.obj x)).map (V.map g) ≫ (φ y' x).hom = (φ y x).hom ≫ V.map (g ⊵ᵣ x)
  /-- The comparison isomorphism is natural in the acting object. -/
  φ_natural_right (y : Y) {x x' : X} (f : x ⟶ x') :
    (act.map (U.map f)).app (V.obj y) ≫ (φ y x').hom = (φ y x).hom ≫ V.map (y ⊴ᵣ f)

namespace DenseRightActionFunctor

attribute [reassoc] φ_natural_left φ_natural_right

variable {U : X ⥤ B} {V : Y ⥤ P} (t : DenseRightActionFunctor U V)

/-- The inverse of the comparison isomorphism is natural in the object acted on. -/
@[reassoc]
theorem φ_inv_natural_left {y y' : Y} (g : y ⟶ y') (x : X) :
    (t.φ y x).inv ≫ (t.act.obj (U.obj x)).map (V.map g) = V.map (g ⊵ᵣ x) ≫ (t.φ y' x).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, t.φ_natural_left]

/-- The inverse of the comparison isomorphism is natural in the acting object. -/
@[reassoc]
theorem φ_inv_natural_right (y : Y) {x x' : X} (f : x ⟶ x') :
    (t.φ y x).inv ≫ (t.act.map (U.map f)).app (V.obj y) = V.map (y ⊴ᵣ f) ≫ (t.φ y x').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, t.φ_natural_right]

/-- The inverse of the comparison isomorphism is natural in both variables. -/
theorem φ_inv_naturality {y y' : Y} {x x' : X} (g : y ⟶ y') (f : x ⟶ x') :
    V.map (g ⊙ᵣₘ f) ≫ (t.φ y' x').inv =
      (t.φ y x).inv ≫ (t.act.obj (U.obj x)).map (V.map g) ≫
        (t.act.map (U.map f)).app (V.obj y') := by
  rw [MonoidalRightAction.actionHom_def, V.map_comp, Category.assoc,
    ← t.φ_inv_natural_right, ← t.φ_inv_natural_left_assoc]

variable [MonoidalCategory B] [U.Monoidal]

/-- The associativity isomorphism on the objects `V y`, `U x`, `U x'`: the image under `V`
of the associativity isomorphism of the action of `X` on `Y`, conjugated by the comparison
isomorphisms. -/
def assocIso (x x' : X) (y : Y) :
    (t.act.obj (U.obj x ⊗ U.obj x')).obj (V.obj y) ≅
      (t.act.obj (U.obj x')).obj ((t.act.obj (U.obj x)).obj (V.obj y)) :=
  (t.act.mapIso (Functor.Monoidal.μIso U x x')).app (V.obj y) ≪≫ t.φ y (x ⊗ x') ≪≫
    V.mapIso (αᵣ y x x') ≪≫ (t.φ (y ⊙ᵣ x) x').symm ≪≫
      (t.act.obj (U.obj x')).mapIso (t.φ y x).symm

/-- The associativity isomorphism on the images of `U` and `V` is natural in the first
acting object. -/
theorem assocIso_natural₁ {x₁ x₂ : X} (f : x₁ ⟶ x₂) (x' : X) (y : Y) :
    (t.act.map (U.map f ▷ U.obj x')).app (V.obj y) ≫ (t.assocIso x₂ x' y).hom =
      (t.assocIso x₁ x' y).hom ≫
        (t.act.obj (U.obj x')).map ((t.act.map (U.map f)).app (V.obj y)) := by
  have h : y ⊴ᵣ (f ▷ x') ≫ (αᵣ y x₂ x').hom = (αᵣ y x₁ x').hom ≫ (y ⊴ᵣ f) ⊵ᵣ x' := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, μ_natural_left, Functor.map_comp,
    NatTrans.comp_app_assoc, t.φ_natural_right_assoc, ← Functor.map_comp_assoc, h,
    Functor.map_comp_assoc, ← t.φ_inv_natural_left_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, t.φ_inv_natural_right]

/-- The associativity isomorphism on the images of `U` and `V` is natural in the second
acting object. -/
theorem assocIso_natural₂ (x : X) {x₁' x₂' : X} (g : x₁' ⟶ x₂') (y : Y) :
    (t.act.map (U.obj x ◁ U.map g)).app (V.obj y) ≫ (t.assocIso x x₂' y).hom =
      (t.assocIso x x₁' y).hom ≫
        (t.act.map (U.map g)).app ((t.act.obj (U.obj x)).obj (V.obj y)) := by
  have h : y ⊴ᵣ (x ◁ g) ≫ (αᵣ y x x₂').hom = (αᵣ y x x₁').hom ≫ (y ⊙ᵣ x) ⊴ᵣ g := by
    rw [MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, μ_natural_right, Functor.map_comp,
    NatTrans.comp_app_assoc, t.φ_natural_right_assoc, ← Functor.map_comp_assoc, h,
    Functor.map_comp_assoc, ← t.φ_inv_natural_right_assoc]
  simp only [Category.assoc]
  rw [NatTrans.naturality]

/-- The associativity isomorphism on the images of `U` and `V` is natural in the object
acted on. -/
theorem assocIso_natural₃ (x x' : X) {y₁ y₂ : Y} (h : y₁ ⟶ y₂) :
    (t.act.obj (U.obj x ⊗ U.obj x')).map (V.map h) ≫ (t.assocIso x x' y₂).hom =
      (t.assocIso x x' y₁).hom ≫
        (t.act.obj (U.obj x')).map ((t.act.obj (U.obj x)).map (V.map h)) := by
  have h' : h ⊵ᵣ (x ⊗ x') ≫ (αᵣ y₂ x x').hom = (αᵣ y₁ x x').hom ≫ (h ⊵ᵣ x) ⊵ᵣ x' := by
    rw [MonoidalRightAction.actionHomLeft_tensor, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [assocIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [NatTrans.naturality_assoc, t.φ_natural_left_assoc, ← Functor.map_comp_assoc, h',
    Functor.map_comp_assoc, ← t.φ_inv_natural_left_assoc]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, t.φ_inv_natural_left]

/-- The unit isomorphism on an object `V y`: the image under `V` of the unit isomorphism of
the action of `X` on `Y`, composed with the comparison isomorphism. -/
def unitIso (y : Y) : (t.act.obj (𝟙_ B)).obj (V.obj y) ≅ V.obj y :=
  (t.act.mapIso (Functor.Monoidal.εIso U)).app (V.obj y) ≪≫ t.φ y (𝟙_ X) ≪≫ V.mapIso (ρᵣ y)

/-- The unit isomorphism on the image of `V` is natural. -/
theorem unitIso_natural {y₁ y₂ : Y} (h : y₁ ⟶ y₂) :
    (t.act.obj (𝟙_ B)).map (V.map h) ≫ (t.unitIso y₂).hom = (t.unitIso y₁).hom ≫ V.map h := by
  simp only [unitIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.Monoidal.εIso_hom]
  rw [NatTrans.naturality_assoc, t.φ_natural_left_assoc, ← Functor.map_comp,
    ← MonoidalRightAction.actionUnitIso_hom_naturality, Functor.map_comp, Category.assoc,
    Category.assoc]

section Extension

variable {k : Type w} [Field k] [Preadditive B] [Linear k B] [Preadditive P] [Linear k P]

/-- The associativity isomorphisms on the images of two dense functors extend to a natural
isomorphism of functors of three variables. -/
theorem exists_assoc (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hB : IsRightExactBilinear k (curriedTensor B)) (ht : IsRightExactBilinear k t.act) :
    ∃ γ : bifunctorComp₁₂ (curriedTensor B) t.act ≅ (bifunctorComp₂₃ t.act t.act).flip,
      ∀ x x' y,
        ((γ.hom.app (U.obj x)).app (U.obj x')).app (V.obj y) = (t.assocIso x x' y).hom :=
  hU.exists_natIso₃ hU hV hP (hB.bifunctorComp₁₂ ht) (ht.bifunctorComp₂₃ ht).flip t.assocIso
    (fun f x' y => t.assocIso_natural₁ f x' y) (fun x _ _ g y => t.assocIso_natural₂ x g y)
    (fun x x' _ _ h => t.assocIso_natural₃ x x' h)

/-- The unit isomorphisms on the image of a dense functor extend to a natural isomorphism. -/
theorem exists_unitIso (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (ht : IsRightExactBilinear k t.act) :
    ∃ γ : t.act.obj (𝟙_ B) ≅ 𝟭 P, ∀ y, γ.hom.app (V.obj y) = (t.unitIso y).hom :=
  hV.exists_natIso hP (ht.1 _) isRightExactLinear_id t.unitIso
    (fun h => t.unitIso_natural h)

/-- The data of a right action of `B` on `P` extending an action functor given with its
comparison isomorphisms on the images of dense functors `U` and `V`, when the tensor
product of `B` and the action functor are right exact linear in each variable: the
associativity and unit isomorphisms are the extensions of the images of those of the
action of `X` on `Y`. -/
noncomputable def denseRightActionData (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hB : IsRightExactBilinear k (curriedTensor B)) (ht : IsRightExactBilinear k t.act) :
    DenseRightActionData U V where
  act := t.act
  φ := t.φ
  φ_natural_left := t.φ_natural_left
  φ_natural_right := t.φ_natural_right
  assoc := (t.exists_assoc hU hV hP hB ht).choose
  assoc_hom_app y x x' := (t.exists_assoc hU hV hP hB ht).choose_spec x x' y
  unitIso := (t.exists_unitIso hV hP ht).choose
  unitIso_hom_app y := (t.exists_unitIso hV hP ht).choose_spec y
  exists_epi_left := hU.1
  exists_epi_right := hV.1
  epi_whiskerRight f hf c := by
    have := (hB.2 c).preservesEpimorphisms
    exact ((curriedTensor B).flip.obj c).map_epi f
  epi_whiskerLeft b _ _ g hg := by
    have := (hB.1 b).preservesEpimorphisms
    exact ((curriedTensor B).obj b).map_epi g
  epi_app f hf p := by
    have := (ht.2 p).preservesEpimorphisms
    exact (t.act.flip.obj p).map_epi f
  epi_map b _ _ g hg := by
    have := (ht.1 b).preservesEpimorphisms
    exact (t.act.obj b).map_epi g

end Extension

end DenseRightActionFunctor

end TensorCat
