import Canon.Models.FoundationalLemmas.LeftModule.ActionFamilies
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.SelfTensored
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Perm.Basic

/-!
# A monoid acting on a type is a left module object

In the types with the cartesian product, a monoid `M` and a type `X` on which it acts from the
left give a left module object over the algebra of `M`.  The monoid need not be commutative, so
these modules tell the left action and the order of the factors apart: at the morphism
`[0] → [1]` that picks `0` the module has the map `(m, a) ↦ m • a`, and at the two composites
`[0] → [2]` the map `(m, m', a) ↦ (m * m') • a`.

## Main definitions and results

* `FoundationalLemmas.MonoidAction.actionModule M X`: the section of the families `(M, …, M, X)`.
* `FoundationalLemmas.MonoidAction.isLeftModuleObject_actionModule`: it is a left module object
  over `FoundationalLemmas.MonoidAction.monoidAlg M`.
* `FoundationalLemmas.MonoidAction.underlyingEquiv`: its underlying object is `X`.
* `FoundationalLemmas.MonoidAction.actionModule_act`, `actionModule_act_two`: its action.
* `FoundationalLemmas.MonoidAction.actionModule_unit`: the unit of the monoid fills in.
* `FoundationalLemmas.MonoidAction.exists_order_of_factors_matters`: for the permutations of a
  set of three points the order of the factors cannot be exchanged.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

variable (M X : Type) [Monoid M] [MulAction M X]

/-- The map out of the cylinder on the base given by leaving out the marked member. -/
noncomputable def forgetHomotopy : nerve (DeltaN.{1} 1)ᵒᵖ ⊗ Δ[1] ⟶
    pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  isPullback_prodTypes.lift (nerveHomotopy (forgetX M X))
    (nerveHomotopy (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _)) (by
      refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight (forgetX M X) TypeProd.index).trans
        (Eq.trans ?_ (nerveHomotopy_comp_nerveMap_eq_whiskerRight
          (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _) (DeltaN.cut 1)).symm)
      rfl)

/-- The homotopy over the finite families of types. -/
theorem forgetHomotopy_fst : forgetHomotopy M X ≫ prodFst = nerveHomotopy (forgetX M X) :=
  isPullback_prodTypes.lift_fst _ _ _

/-- The homotopy over the base. -/
theorem forgetHomotopy_snd : forgetHomotopy M X ≫ prodTypes =
    nerveHomotopy (NatTrans.op DeltaN.skipMarked.{1} : DeltaN.addMarked.op ⟶ 𝟭 _) :=
  isPullback_prodTypes.lift_snd _ _ _

/-- The map to the edges given by leaving out the marked member. -/
noncomputable def edgesMap :
    NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj (pullback TypeProd.proj (NDelta.cut.{1} 1)) :=
  MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ forgetHomotopy M X)

/-- The edges lie over the forgetting of the marked vertex. -/
theorem edgesMap_proj :
    edgesMap M X ≫ (ihom (Δ[1] : SSet.{1})).map prodTypes = NDelta.markedArrow := by
  rw [edgesMap, ← MonoidalClosed.curry_natural_right, NDelta.markedArrow]
  refine congrArg MonoidalClosed.curry ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (forgetHomotopy_snd M X)

/-- The edges end at the algebra. -/
theorem edgesMap_arrowEnd_one : edgesMap M X ≫ arrowEnd _ 1 = monoidAlg M := by
  rw [edgesMap, curry_arrowEnd]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [comp_lift, lift_snd, lift_fst]
  change ι₁ ≫ forgetHomotopy M X = monoidAlg M
  apply isPullback_prodTypes.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (forgetHomotopy_fst M X)).trans
      ((ι₁_nerveHomotopy _).trans (monoidAlg_fst M).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (forgetHomotopy_snd M X)).trans
      ((ι₁_nerveHomotopy _).trans (monoidAlg_snd M).symm))

/-- The edges are coCartesian edges over the forgetting of the marked vertex. -/
theorem range_edgesMap_le : Subcomplex.range (edgesMap M X) ≤ selfTensored prodTypes := by
  refine selfTensored.range_le (edgesMap M X) ?_ fun y => ?_
  · rw [edgesMap_proj, ← Category.assoc, edgesMap_arrowEnd_one]
    exact ((congrArg (· ≫ NDelta.markedArrow) (monoidAlg_snd M)).trans
      (Category.id_comp _)).symm
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective y
    have h : ihomEdge ((edgesMap M X).app _ (ComposableArrows.mk₀ x)) = SSet.yonedaEquiv
        (lift (SSet.const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ forgetHomotopy M X) := by
      refine (ihomEdge_app (edgesMap M X) _).trans ?_
      rw [edgesMap, MonoidalClosed.uncurry_curry]
      refine congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)
      rw [comp_lift, lift_snd, lift_fst]
      rfl
    rw [h]
    refine IsCoCartesianEdge.of_isPullback isPullback_prodTypes ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, forgetHomotopy_fst, component_nerveHomotopy]
    exact TypeProd.isCoCartesianEdge_of_bijective _ (bijective_forgetX_map M X x)

/-- The section of the families `(M, …, M, X)` over the algebra of `M`. -/
noncomputable def actionModule : NDelta.{1} 1 ⟶ (selfTensored prodTypes : SSet.{1}) :=
  Subcomplex.lift (edgesMap M X) (range_edgesMap_le M X)

/-- The section lies over the algebra of `M`. -/
theorem actionModule_toOperad :
    actionModule M X ≫ selfTensored.toOperad prodTypes = monoidAlg M := by
  rw [selfTensored.toOperad, actionModule, Subcomplex.lift_ι_assoc, edgesMap_arrowEnd_one]

/-- The marked families of the section, over the finite families of types. -/
theorem actionModule_source_fst :
    (actionModule M X ≫ selfTensored.source prodTypes) ≫ prodFst = nerveMap (actionFam M X) := by
  rw [selfTensored.source, actionModule, Subcomplex.lift_ι_assoc, edgesMap, curry_arrowEnd]
  rw [show (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (NDelta.{1} 1)) ≫
      lift (snd _ _) (fst _ _) ≫ forgetHomotopy M X : NDelta.{1} 1 ⟶ _) =
      ι₀ ≫ forgetHomotopy M X from by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [comp_lift, lift_snd, lift_fst]
    rfl]
  exact (Category.assoc _ _ _).trans
    ((congrArg (ι₀ ≫ ·) (forgetHomotopy_fst M X)).trans (ι₀_nerveHomotopy _))

/-- The value of the marked families on an edge. -/
theorem actionModule_source_app {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) :
    prodFst.app (op ⦋1⦌) ((selfTensored.source prodTypes).app (op ⦋1⦌)
      ((actionModule M X).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      ComposableArrows.mk₁ ((actionFam M X).map f) :=
  (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (actionModule_source_fst M X)).trans
    (nerveMap_app_mk₁ (actionFam M X) f)

/-- **A monoid acting on a type is a left module object** over the algebra of the monoid, in the
types with the cartesian product. -/
theorem isLeftModuleObject_actionModule :
    IsLeftModuleObject prodTypes (monoidAlg M) (actionModule M X) := by
  refine ⟨isDeltaAlg_monoidAlg M, actionModule_toOperad M X, fun e he => ?_⟩
  refine selfTensored.isCoCartesianEdge_toBase isDeltaMonoidal_prodTypes.isCoCartesianFibration
    (IsCoCartesianEdge.of_isPullback isPullback_prodTypes ?_)
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [actionModule_source_app]
  exact TypeProd.isCoCartesianEdge_of_bijective _ (bijective_actionFam_map M X (he.1 0) he.2)

/-- The object `[n]` of the base. -/
abbrev obj (n : ℕ) : (DeltaN.{1} 1)ᵒᵖ := op (DeltaN.of fun _ => ⦋n⦌)

/-- The morphism of `(Δ¹)ᵒᵖ` given by a map of the simplex category. -/
abbrev arrow {a b : ℕ} (h : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) : obj b ⟶ obj a :=
  Quiver.Hom.op (fun _ => h)

/-- The underlying object of the module is the family with the one member at the marked cell of
`[0]`. -/
theorem leftModuleUnderlying_actionModule :
    prodFst.app (op ⦋0⦌) (leftModuleUnderlying prodTypes (actionModule M X)) =
      nerveEquiv.symm ((actionFam M X).obj (obj 0)) :=
  (congrArg (fun φ => φ.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌))
    (actionModule_source_fst M X)).trans (nerveMap_app_mk₀ _ _)

/-- The underlying object is `X`: the family at `[0]` has one member, in bijection with `X`. -/
def underlyingEquiv : ((actionFam M X).obj (obj 0)).mem (markedCell (obj 0)) ≃ X :=
  slotEquivElement 0

/-- A cell of `[1]` with the marked vertex added. -/
abbrev cell₁ (i : Fin 2) : Fin ((actionFam M X).obj (obj 1)).card :=
  cell (DeltaN.addMarked.{1}.op.obj (obj 1)) i i.2

/-- A cell of `[2]` with the marked vertex added. -/
abbrev cell₂ (i : Fin 3) : Fin ((actionFam M X).obj (obj 2)).card :=
  cell (DeltaN.addMarked.{1}.op.obj (obj 2)) i i.2

/-- Both cells of `[1]` go to the marked cell along the morphism `[0] → [1]` that picks `0`. -/
theorem index_act (i : Fin 2) :
    ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 2)))).index (cell₁ M X i) =
      some (markedCell (obj 0)) := by
  refine (cut_map_eq_some_iff' _ _ _).2 ?_
  have h0 : vert (marked (arrow (SimplexCategory.δ (1 : Fin 2)))) 0 = 0 :=
    (vert_marked _ le_rfl).trans rfl
  have h1 : vert (marked (arrow (SimplexCategory.δ (1 : Fin 2)))) 1 = 2 :=
    (vert_marked_last (arrow (SimplexCategory.δ (1 : Fin 2)))).trans rfl
  change vert _ 0 ≤ (i : ℕ) ∧ (i : ℕ) < vert _ 1
  rw [h0, h1]
  exact ⟨Nat.zero_le _, i.2⟩

/-- **The action.**  At the morphism `[0] → [1]` that picks `0` the marked families of the
module have the map `(m, a) ↦ m • a`. -/
theorem actionModule_act
    (v : ∀ i, ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 2)))).index i =
      some (markedCell (obj 0)) → ((actionFam M X).obj (obj 1)).mem i) :
    underlyingEquiv M X
        (((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 2)))).map (markedCell (obj 0)) v) =
      slotEquivFactor Nat.zero_lt_one (v (cell₁ M X 0) (index_act M X 0)) •
        slotEquivElement 1 (v (cell₁ M X 1) (index_act M X 1)) := by
  change intervalProd (slotFactor _ _ v) (vert _ 0) 1 •
    slotEquivElement 1 (v (cell₁ M X 1) (index_act M X 1)) = _
  refine congrArg (fun m : M => m • slotEquivElement 1 (v (cell₁ M X 1) (index_act M X 1))) ?_
  exact (intervalProd_succ_self _ _).trans
    (slotFactor_eq _ _ v (cell₁ M X 0) Nat.zero_lt_one (index_act M X 0))

/-- All cells of `[2]` go to the marked cell along the morphism `[0] → [2]` that picks `0`. -/
theorem index_act_two (i : Fin 3) :
    ((actionFam M X).map (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).index (cell₂ M X i) =
      some (markedCell (obj 0)) := by
  refine (cut_map_eq_some_iff' _ _ _).2 ?_
  have h0 : vert (marked (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))) 0 = 0 :=
    (vert_marked _ le_rfl).trans rfl
  have h1 : vert (marked (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))) 1 = 3 :=
    (vert_marked_last (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).trans rfl
  change vert _ 0 ≤ (i : ℕ) ∧ (i : ℕ) < vert _ 1
  rw [h0, h1]
  exact ⟨Nat.zero_le _, i.2⟩

/-- **The action is associative in the given order.**  At the morphism `[0] → [2]` that picks
`0` the marked families of the module have the map `(m, m', a) ↦ (m * m') • a`. -/
theorem actionModule_act_two
    (v : ∀ i, ((actionFam M X).map (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).index i =
      some (markedCell (obj 0)) → ((actionFam M X).obj (obj 2)).mem i) :
    underlyingEquiv M X
        (((actionFam M X).map (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).map
          (markedCell (obj 0)) v) =
      (slotEquivFactor Nat.zero_lt_two (v (cell₂ M X 0) (index_act_two M X 0)) *
          slotEquivFactor Nat.one_lt_two (v (cell₂ M X 1) (index_act_two M X 1))) •
        slotEquivElement 2 (v (cell₂ M X 2) (index_act_two M X 2)) := by
  change intervalProd (slotFactor _ _ v) (vert _ 0) 2 •
    slotEquivElement 2 (v (cell₂ M X 2) (index_act_two M X 2)) = _
  refine congrArg (fun m : M => m • slotEquivElement 2 (v (cell₂ M X 2) (index_act_two M X 2))) ?_
  refine (intervalProd_mul (b := 1) _ (Nat.zero_le 1) Nat.one_lt_two.le).symm.trans
    (congrArg₂ (· * ·) ?_ ?_)
  · exact (intervalProd_succ_self _ _).trans
      (slotFactor_eq _ _ v (cell₂ M X 0) Nat.zero_lt_two (index_act_two M X 0))
  · exact (intervalProd_succ_self _ _).trans
      (slotFactor_eq _ _ v (cell₂ M X 1) Nat.one_lt_two (index_act_two M X 1))

/-- The marked cell of `[0]` goes to the marked cell along the morphism `[1] → [0]`. -/
theorem index_unit :
    ((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).index (markedCell (obj 0)) =
      some (cell₁ M X 1) :=
  (cut_marked_markedCell (arrow (SimplexCategory.σ (0 : Fin 1)))).trans
    (congrArg some (Fin.ext rfl))

/-- **The unit.**  At the morphism `[1] → [0]` the marked families of the module have the map
`a ↦ (1, a)`: the factor is one and the element stays. -/
theorem actionModule_unit
    (v : ∀ i, ((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).index i =
      some (cell₁ M X 0) → ((actionFam M X).obj (obj 0)).mem i)
    (w : ∀ i, ((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).index i =
      some (cell₁ M X 1) → ((actionFam M X).obj (obj 0)).mem i) :
    slotEquivFactor Nat.zero_lt_one
        (((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).map (cell₁ M X 0) v) = 1 ∧
      slotEquivElement 1
          (((actionFam M X).map (arrow (SimplexCategory.σ (0 : Fin 1)))).map (cell₁ M X 1) w) =
        underlyingEquiv M X (w (markedCell (obj 0)) (index_unit M X)) := by
  refine ⟨intervalProd_self _ _, ?_⟩
  change intervalProd (slotFactor _ _ w) 0 0 •
    slotEquivElement 0 (w (markedCell (obj 0)) (index_unit M X)) = _
  rw [intervalProd_self, one_smul]
  rfl

/-- For the permutations of three points acting on the points the two orders of the factors
give different results, so the module is not one for the opposite multiplication. -/
theorem exists_order_of_factors_matters :
    ∃ (g h : Equiv.Perm (Fin 3)) (a : Fin 3), (g * h) • a ≠ (h * g) • a :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, 0, by decide⟩

end FoundationalLemmas.MonoidAction
