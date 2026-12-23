/-
The two tensor functors from a braided category to the dual category of a module category.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Realization
import Canon.Lemmas.TensorCat.Picard.AlphaFunctors
import Canon.TensorCat.DrinfeldCenter.Embedding

/-!
# The objects of a braided category as endofunctors of a module category

Let `M` be a module category over a braided category `C`. An object `b` of `C` gives the functor
`b ⊙ -`, which passes the objects of `C` by the braiding. This is a tensor functor from `C` to the
dual category with the reversed tensor product, the action through the centre of `C` written out.
The reversed braiding gives a second one.

* `TensorCat.SemisimpleModuleCat.centreMinus M`, `TensorCat.SemisimpleModuleCat.centrePlus M`: the
  two tensor functors as actions of the centre.
* `TensorCat.SemisimpleModuleCat.actEnd M b`: the functor `b ⊙ -` with its module structure.
* `TensorCat.SemisimpleModuleCat.minusAct M`, `TensorCat.SemisimpleModuleCat.plusAct M`: the two
  tensor functors written out.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction

open Functor.OplaxLeftLinear Functor.LaxMonoidal

open KongZheng (centreAct)

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  (M : SemisimpleModuleCat k C)

/-- The action of the image of `C` in its centre by the reversed braiding. -/
def centrePlus : C.carrier ⥤ (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ :=
  DrinfeldCenter.ofReverseBraided C.carrier ⋙ centreAct k C.carrier M.carrier

instance : M.centrePlus.Monoidal :=
  inferInstanceAs
    (DrinfeldCenter.ofReverseBraided C.carrier ⋙ centreAct k C.carrier M.carrier).Monoidal

/-- The action of the image of `C` in its centre by the braiding. -/
def centreMinus : C.carrier ⥤ (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ :=
  DrinfeldCenter.ofBraided C.carrier ⋙ centreAct k C.carrier M.carrier

instance : M.centreMinus.Monoidal :=
  inferInstanceAs (DrinfeldCenter.ofBraided C.carrier ⋙ centreAct k C.carrier M.carrier).Monoidal

variable {M} in
/-- The tensorator of the action by the reversed braiding. -/
theorem natTrans_μ_centrePlus_app (x y : C.carrier) (m : M.carrier) :
    (ModuleEnd.natTrans (μ M.centrePlus x y).unmop).app m =
      (αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m := by
  change ((αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m) ≫ (𝟙 (x ⊗ y)) ⊵ₗ m = _
  simp

variable {M} in
/-- The unit of the action by the reversed braiding. -/
theorem natTrans_ε_centrePlus_app (m : M.carrier) :
    (ModuleEnd.natTrans (ε M.centrePlus).unmop).app m = (λₗ m).inv := by
  change (ModuleEnd.natTrans
    (ε (DoubleCentralizer.toModuleEndMop k C.carrier M.carrier)).unmop).app m ≫
      𝟙 (𝟙_ C.carrier) ⊵ₗ m = _
  rw [DoubleCentralizer.natTrans_ε_toModuleEndMop_app]
  exact (congrArg (_ ≫ ·) (MonoidalLeftAction.id_actionHomLeft _ m)).trans (Category.comp_id _)

variable {M} in
/-- The unit of the action by the braiding. -/
theorem natTrans_ε_centreMinus_app (m : M.carrier) :
    (ModuleEnd.natTrans (ε M.centreMinus).unmop).app m = (λₗ m).inv := by
  change (ModuleEnd.natTrans
    (ε (DoubleCentralizer.toModuleEndMop k C.carrier M.carrier)).unmop).app m ≫
      𝟙 (𝟙_ C.carrier) ⊵ₗ m = _
  rw [DoubleCentralizer.natTrans_ε_toModuleEndMop_app]
  exact (congrArg (_ ≫ ·) (MonoidalLeftAction.id_actionHomLeft _ m)).trans (Category.comp_id _)

variable {M} in
/-- The tensorator of the action by the braiding. -/
theorem natTrans_μ_centreMinus_app (x y : C.carrier) (m : M.carrier) :
    (ModuleEnd.natTrans (μ M.centreMinus x y).unmop).app m =
      (αₗ y x m).inv ≫ (β_ y x).hom ⊵ₗ m := by
  change ((αₗ y x m).inv ≫ (β_ y x).hom ⊵ₗ m) ≫ (𝟙 (x ⊗ y)) ⊵ₗ m = _
  simp

/-- The module structure of `b ⊙ -` that the centre gives. -/
abbrev centreLinear (b : C.carrier) :
    (MonoidalLeftAction.actionLeft M.carrier b).LeftLinear C.carrier :=
  (M.centreMinus.obj b).unmop.leftLinear

/-- The functor `b ⊙ -` as a module functor: an object `a` of `C` passes `b` by the braiding of `b`
with `a`. -/
def actEnd (b : C.carrier) : ModuleEnd k C.carrier M.carrier where
  toFunctor := MonoidalLeftAction.actionLeft M.carrier b
  additive := (M.centreMinus.obj b).unmop.additive
  linear := (M.centreMinus.obj b).unmop.linear
  preservesFiniteColimits := (M.centreMinus.obj b).unmop.preservesFiniteColimits
  leftLinear :=
    { μₗ a m := (αₗ a b m).inv ≫ (β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom
      δₗ a m := (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom
      μₗ_naturality_left := (M.centreLinear b).μₗ_naturality_left
      μₗ_naturality_right := (M.centreLinear b).μₗ_naturality_right
      μₗ_associativity := (M.centreLinear b).μₗ_associativity
      μₗ_unitality := (M.centreLinear b).μₗ_unitality
      δₗ_naturality_left := (M.centreLinear b).δₗ_naturality_left
      δₗ_naturality_right := (M.centreLinear b).δₗ_naturality_right
      δₗ_associativity := (M.centreLinear b).δₗ_associativity
      δₗ_unitality_inv := (M.centreLinear b).δₗ_unitality_inv
      μₗ_comp_δₗ := (M.centreLinear b).μₗ_comp_δₗ
      δₗ_comp_μₗ := (M.centreLinear b).δₗ_comp_μₗ }

/-- The functor `b ↦ b ⊙ -` from `C` to the dual category with the reversed tensor product. -/
def minusAct : C.carrier ⥤ (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ where
  obj b := mop (M.actEnd b)
  map f := Quiver.Hom.mop ⟨(MonoidalLeftAction.curriedAction C.carrier M.carrier).map f,
    (M.centreMinus.map f).unmop.2⟩
  map_id := M.centreMinus.map_id
  map_comp := M.centreMinus.map_comp

/-- The unit constraints of `M` are module transformations. -/
theorem actUnit_comm (a : C.carrier) (m : M.carrier) :
    𝟙 (a ⊙ₗ m) ≫ a ⊴ₗ (λₗ m).inv =
      (λₗ (a ⊙ₗ m)).inv ≫ δₗ (M.actEnd (𝟙_ C.carrier)).toFunctor a m := by
  have h := ModuleEnd.δₗ_natTrans (ε M.centreMinus).unmop a m
  rw [natTrans_ε_centreMinus_app] at h
  exact h.trans (congrArg (· ≫ _) (natTrans_ε_centreMinus_app (a ⊙ₗ m)))

/-- The isomorphism `m ≅ 𝟙 ⊙ m`. -/
def actUnit : 𝟙_ (ModuleEnd k C.carrier M.carrier) ≅ M.actEnd (𝟙_ C.carrier) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (λₗ m).symm) fun f =>
    (MonoidalLeftAction.actionUnitIso_inv_naturality f).symm) M.actUnit_comm

/-- The associators of `M` with the braiding are natural. -/
theorem actTensor_naturality (x y : C.carrier) {m n : M.carrier} (f : m ⟶ n) :
    y ⊴ₗ x ⊴ₗ f ≫ (αₗ y x n).inv ≫ (β_ y x).hom ⊵ₗ n =
      ((αₗ y x m).inv ≫ (β_ y x).hom ⊵ₗ m) ≫ (x ⊗ y) ⊴ₗ f := by
  rw [← natTrans_μ_centreMinus_app, ← natTrans_μ_centreMinus_app]
  exact (ModuleEnd.natTrans (μ M.centreMinus x y).unmop).naturality f

/-- They are module transformations. -/
theorem actTensor_comm (x y a : C.carrier) (m : M.carrier) :
    δₗ (M.actEnd y ⊗ M.actEnd x).toFunctor a m ≫ a ⊴ₗ ((αₗ y x m).inv ≫ (β_ y x).hom ⊵ₗ m) =
      ((αₗ y x (a ⊙ₗ m)).inv ≫ (β_ y x).hom ⊵ₗ (a ⊙ₗ m)) ≫
        δₗ (M.actEnd (x ⊗ y)).toFunctor a m := by
  have h := ModuleEnd.δₗ_natTrans (μ M.centreMinus x y).unmop a m
  rw [natTrans_μ_centreMinus_app] at h
  exact h.trans (congrArg (· ≫ _) (natTrans_μ_centreMinus_app x y (a ⊙ₗ m)))

/-- The isomorphism `y ⊙ x ⊙ m ≅ (y ⊗ x) ⊙ m ≅ (x ⊗ y) ⊙ m` by the associator of `M` and the
braiding. -/
def actTensor (x y : C.carrier) : M.actEnd y ⊗ M.actEnd x ≅ M.actEnd (x ⊗ y) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => (αₗ y x m).symm ≪≫
    ((MonoidalLeftAction.curriedAction C.carrier M.carrier).mapIso (β_ y x)).app m)
      (M.actTensor_naturality x y)) (M.actTensor_comm x y)

theorem mop_actUnit_hom : M.actUnit.mop.hom = ε M.centreMinus :=
  Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => (natTrans_ε_centreMinus_app m).symm)

theorem mop_actTensor_hom (x y : C.carrier) : (M.actTensor x y).mop.hom = μ M.centreMinus x y :=
  Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => (natTrans_μ_centreMinus_app x y m).symm)

/-- The functor `b ↦ b ⊙ -` is monoidal by the associators of `M` and the braiding. -/
instance instMonoidalMinusAct : M.minusAct.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := M.actUnit.mop
      μIso x y := (M.actTensor x y).mop
      μIso_hom_natural_left f y := by
        rw [mop_actTensor_hom, mop_actTensor_hom]
        exact μ_natural_left M.centreMinus f y
      μIso_hom_natural_right x f := by
        rw [mop_actTensor_hom, mop_actTensor_hom]
        exact μ_natural_right M.centreMinus x f
      associativity x y z := by
        simp only [mop_actTensor_hom]
        exact associativity M.centreMinus x y z
      left_unitality x := by
        rw [mop_actTensor_hom, mop_actUnit_hom]
        exact left_unitality M.centreMinus x
      right_unitality x := by
        rw [mop_actTensor_hom, mop_actUnit_hom]
        exact right_unitality M.centreMinus x }

/-- The functor `b ↦ b ⊙ -` for the reversed braiding: an object `a` of `C` passes `b` by the
inverse of the braiding of `a` with `b`. -/
def plusAct : C.carrier ⥤ (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ :=
  @minusAct k _ C (reverseBraiding C.carrier) M

instance instMonoidalPlusAct : M.plusAct.Monoidal :=
  @instMonoidalMinusAct k _ C (reverseBraiding C.carrier) M

end SemisimpleModuleCat

end TensorCat
