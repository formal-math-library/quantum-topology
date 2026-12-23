import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Models.FoundationalLemmas.LeftModule.ActionModule
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Edges of the module of an action that are not coCartesian

In the types with the cartesian product a coCartesian edge has injective maps out of the products
over its fibres. For a monoid with an element other than one the action is therefore not
coCartesian at the morphism `[0] → [1]` that picks `0`, an inclusion of an interval that does not
keep the last vertex, and neither is the multiplication at the morphism `[1] → [2]` that leaves
out `1`, which keeps the last vertex and is not an inclusion of an interval.

## Main results

* `FoundationalLemmas.MonoidAction.injective_of_isCoCartesianEdge`: coCartesian edges of the
  module have injective maps.
* `FoundationalLemmas.MonoidAction.not_isCoCartesianEdge_act`,
  `FoundationalLemmas.MonoidAction.not_isCoCartesianEdge_mul`: the two edges.
* `FoundationalLemmas.MonoidAction.exists_act_two_ne_swapped`: the action does not follow the
  opposite multiplication.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FoundationalLemmas.MonoidAction

attribute [local instance] isDeltaMonoidal_prodTypes

/-- If a morphism of families followed by another is the morphism to the pushforward, then its
maps out of the products over its fibres are injective. -/
theorem injective_map_of_comp_eq_toPush {A B : TypeProd} (f : A ⟶ B)
    (g : B ⟶ TypeProd.push f.index A.mem) (h : f ≫ g = TypeProd.toPush f.index A.mem)
    (j : Fin B.card) : Function.Injective (f.map j) := by
  have hidx : ∀ i, (f.index i).bind g.index = f.index i := fun i =>
    congrArg (fun φ : A ⟶ TypeProd.push f.index A.mem => φ.index i) h
  intro x x' hx
  funext i hi
  have key : ∀ y : ∀ i, f.index i = some j → A.mem i, ∀ z : ∀ i, (f ≫ g).index i = some j → A.mem i,
      (∀ i hi hi', z i hi' = y i hi) → (f ≫ g).map j z i hi = y i hi := fun y z hz =>
    (congrFun (congrFun (TypeProd.map_eq_of_eq h j z) i) hi).trans (hz i hi _)
  have hj : ∀ i, (f ≫ g).index i = some j → f.index i = some j := fun i h' =>
    (hidx i).symm.trans h'
  rw [← key x (fun i hi' => x i (hj i hi')) fun _ _ _ => rfl,
    ← key x' (fun i hi' => x' i (hj i hi')) fun _ _ _ => rfl]
  refine congrArg (fun w : (TypeProd.push f.index A.mem).mem j => w i hi) ?_
  refine congrArg (g.map j) (funext fun j' => funext fun hj' => ?_)
  by_cases hjj : j' = j
  · subst hjj
    exact hx
  · refine congrArg (f.map j') (funext fun i' => funext fun hi' => ?_)
    refine absurd (Option.some.inj ((hi'.symm).trans (hj i' ?_))) hjj
    rw [TypeProd.comp_index, hi']
    exact hj'

variable (M X : Type) [Monoid M] [MulAction M X]

/-- A coCartesian edge of the module has injective maps out of the products over its fibres. -/
theorem injective_of_isCoCartesianEdge {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
    (h : IsCoCartesianEdge (selfTensored.toBase prodTypes)
      ((actionModule M X).app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
    (j : Fin ((actionFam M X).obj y).card) :
    Function.Injective (((actionFam M X).map f).map j) := by
  let e : (NDelta.{1} 1) _⦋1⦌ := ComposableArrows.mk₁ f
  let a : (pullback TypeProd.proj (NDelta.cut.{1} 1)) _⦋1⦌ :=
    (selfTensored.source prodTypes).app _ ((actionModule M X).app _ e)
  have ha : IsCoCartesianEdge prodTypes a :=
    selfTensored.isCoCartesianEdge_source isDeltaMonoidal_prodTypes.isCoCartesianFibration h
  have ha₁ : prodFst.app _ a = ComposableArrows.mk₁ ((actionFam M X).map f) :=
    actionModule_source_app M X f
  let t : (nerve TypeProd) _⦋1⦌ := ComposableArrows.mk₁
    (TypeProd.toPush ((actionFam M X).map f).index ((actionFam M X).obj x).mem)
  have ht : TypeProd.proj.app _ t = (NDelta.cut.{1} 1).app _ (prodTypes.app _ a) := by
    refine Eq.trans ?_ (congrArg (fun φ => φ.app _ a) isPullback_prodTypes.w)
    change TypeProd.proj.app _ t = TypeProd.proj.app _ (prodFst.app _ a)
    rw [ha₁]
    exact (nerveMap_app_mk₁ TypeProd.index _).trans
      (nerveMap_app_mk₁ TypeProd.index ((actionFam M X).map f)).symm
  obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback isPullback_prodTypes t (prodTypes.app _ a) ht
  have hstart : (pullback TypeProd.proj (NDelta.cut.{1} 1)).δ 1 b =
      (pullback TypeProd.proj (NDelta.cut.{1} 1)).δ 1 a := by
    refine app_ext_of_isPullback isPullback_prodTypes ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hb₁, ha₁]
      exact ComposableArrows.ext₀ rfl
    · rw [δ_naturality_apply, δ_naturality_apply, hb₂]
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := ha.exists_two_simplex b hstart
    ((NDelta.{1} 1).σ 1 (prodTypes.app _ a))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hb₂.symm)
  let s : ComposableArrows TypeProd 2 := prodFst.app _ σ
  have e₁ : ComposableArrows.mk₁ (s.map' 0 1) = ComposableArrows.mk₁ ((actionFam M X).map f) := by
    refine Eq.trans ?_ (((δ_naturality_apply prodFst 2 σ).symm.trans
      (congrArg (prodFst.app _) hσ₂)).trans ha₁)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e₂ : ComposableArrows.mk₁ (s.map' 0 2) = t := by
    refine Eq.trans ?_ (((δ_naturality_apply prodFst 1 σ).symm.trans
      (congrArg (prodFst.app _) hσ₁)).trans hb₁)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e₃ : s.map' 0 2 = s.map' 0 1 ≫ s.map' 1 2 := s.map'_comp 0 1 2
  have main : ∀ (A B C : TypeProd) (u : A ⟶ B) (v : B ⟶ C),
      (ComposableArrows.mk₁ u : ComposableArrows TypeProd 1) =
          ComposableArrows.mk₁ ((actionFam M X).map f) →
        (ComposableArrows.mk₁ (u ≫ v) : ComposableArrows TypeProd 1) = t →
          Function.Injective (((actionFam M X).map f).map j) := by
    intro A B C u v hu hv
    obtain rfl : A = (actionFam M X).obj x :=
      congrArg (fun s : ComposableArrows TypeProd 1 => s.obj 0) hu
    obtain rfl : B = (actionFam M X).obj y :=
      congrArg (fun s : ComposableArrows TypeProd 1 => s.obj 1) hu
    obtain rfl : u = (actionFam M X).map f :=
      eq_of_heq (congr_arg_heq (fun s : ComposableArrows TypeProd 1 => s.hom) hu)
    obtain rfl : C = TypeProd.push ((actionFam M X).map f).index ((actionFam M X).obj x).mem :=
      congrArg (fun s : ComposableArrows TypeProd 1 => s.obj 1) hv
    exact injective_map_of_comp_eq_toPush _ v
      (eq_of_heq (congr_arg_heq (fun s : ComposableArrows TypeProd 1 => s.hom) hv)) j
  exact main _ _ _ (s.map' 0 1) (s.map' 1 2) e₁ (by rw [← e₃]; exact e₂)

/-- The element with the two given factors and the given element. -/
def point₂ (m m' : M) (a : X) {n : ℕ} (i : ℕ) : Slot M X n i :=
  (fun _ => if i = 0 then m else m', fun _ => a)

/-- **The action is not coCartesian.**  The morphism `[0] → [1]` that picks `0` is an inclusion
of an interval that does not keep the last vertex; its edge of the module is not coCartesian over
the base when the monoid has an element other than one. -/
theorem not_isCoCartesianEdge_act (m : M) (hm : m ≠ 1) (a : X) :
    ¬ IsCoCartesianEdge (selfTensored.toBase prodTypes)
      ((actionModule M X).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (SimplexCategory.δ (1 : Fin 2))))) := fun h => by
  have hinj := injective_of_isCoCartesianEdge M X _ h (markedCell (obj 0))
  let v : ∀ i : Fin ((actionFam M X).obj (obj 1)).card,
      ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 2)))).index i =
        some (markedCell (obj 0)) → ((actionFam M X).obj (obj 1)).mem i :=
    fun i _ => point₂ M X m 1 a i
  let w : ∀ i : Fin ((actionFam M X).obj (obj 1)).card,
      ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 2)))).index i =
        some (markedCell (obj 0)) → ((actionFam M X).obj (obj 1)).mem i :=
    fun i _ => point₂ M X 1 1 (m • a) i
  have hvw := @hinj v w ((underlyingEquiv M X).injective (((actionModule_act M X v).trans
    (one_smul M (m • a)).symm).trans (actionModule_act M X w).symm))
  exact hm (congrArg (fun s : Slot M X 1 0 => s.1 Nat.zero_lt_one)
    (congrFun (congrFun hvw (cell₁ M X 0)) (index_act M X 0)))

/-- The two cells before the marked one of `[2]` go to the first cell along `[1] → [2]` that
leaves out `1`. -/
theorem index_mul (i : Fin 2) :
    ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 3)))).index (cell₂ M X i.castSucc) =
      some (cell₁ M X 0) := by
  refine (cut_map_eq_some_iff' _ _ _).2 ?_
  have h0 : vert (marked (arrow (SimplexCategory.δ (1 : Fin 3)))) 0 = 0 :=
    (vert_marked _ (Nat.zero_le 1)).trans rfl
  have h1 : vert (marked (arrow (SimplexCategory.δ (1 : Fin 3)))) 1 = 2 :=
    (vert_marked _ le_rfl).trans rfl
  change vert _ 0 ≤ (i : ℕ) ∧ (i : ℕ) < vert _ 1
  rw [h0, h1]
  exact ⟨Nat.zero_le _, i.2⟩

/-- At the morphism `[1] → [2]` that leaves out `1` the factors are multiplied in order. -/
theorem actionModule_mul
    (v : ∀ i, ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 3)))).index i =
      some (cell₁ M X 0) → ((actionFam M X).obj (obj 2)).mem i) :
    slotEquivFactor Nat.zero_lt_one
        (((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 3)))).map (cell₁ M X 0) v) =
      slotEquivFactor Nat.zero_lt_two (v (cell₂ M X 0) (index_mul M X 0)) *
        slotEquivFactor Nat.one_lt_two (v (cell₂ M X 1) (index_mul M X 1)) :=
  (intervalProd_mul (b := 1) _ (Nat.zero_le 1) Nat.one_lt_two.le).symm.trans
    (congrArg₂ (· * ·)
      ((intervalProd_succ_self _ _).trans
        (slotFactor_eq _ _ v (cell₂ M X 0) Nat.zero_lt_two (index_mul M X 0)))
      ((intervalProd_succ_self _ _).trans
        (slotFactor_eq _ _ v (cell₂ M X 1) Nat.one_lt_two (index_mul M X 1))))

/-- **The multiplication is not coCartesian.**  The morphism `[1] → [2]` that leaves out `1`
keeps the last vertex and is not an inclusion of an interval; its edge of the module is not
coCartesian over the base when the monoid has an element other than one. -/
theorem not_isCoCartesianEdge_mul (m : M) (hm : m ≠ 1) (a : X) :
    ¬ IsCoCartesianEdge (selfTensored.toBase prodTypes)
      ((actionModule M X).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (arrow (SimplexCategory.δ (1 : Fin 3))))) := fun h => by
  have hinj := injective_of_isCoCartesianEdge M X _ h (cell₁ M X 0)
  let v : ∀ i : Fin ((actionFam M X).obj (obj 2)).card,
      ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 3)))).index i = some (cell₁ M X 0) →
        ((actionFam M X).obj (obj 2)).mem i :=
    fun i _ => point₂ M X m 1 a i
  let w : ∀ i : Fin ((actionFam M X).obj (obj 2)).card,
      ((actionFam M X).map (arrow (SimplexCategory.δ (1 : Fin 3)))).index i = some (cell₁ M X 0) →
        ((actionFam M X).obj (obj 2)).mem i :=
    fun i _ => point₂ M X 1 m a i
  have h2 : ∀ s s' : ((actionFam M X).obj (obj 1)).mem (cell₁ M X 0),
      slotEquivFactor Nat.zero_lt_one s = slotEquivFactor Nat.zero_lt_one s' → s = s' :=
    fun _ _ e => (slotEquivFactor Nat.zero_lt_one).injective e
  have hvw := @hinj v w (h2 _ _ (((actionModule_mul M X v).trans
    ((mul_one m).trans (one_mul m).symm)).trans (actionModule_mul M X w).symm))
  exact hm (congrArg (fun s : Slot M X 2 0 => s.1 Nat.zero_lt_two)
    (congrFun (congrFun hvw (cell₂ M X 0)) (index_mul M X 0)))

/-- **The action is not by the opposite multiplication**: for the permutations of three points
acting on the points, the map of the module at `[0] → [2]` differs from `(g, h, a) ↦ h • g • a`. -/
theorem exists_act_two_ne_swapped :
    ∃ v, underlyingEquiv (Equiv.Perm (Fin 3)) (Fin 3)
        (((actionFam (Equiv.Perm (Fin 3)) (Fin 3)).map
          (arrow (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0))).map (markedCell (obj 0)) v) ≠
      slotEquivFactor Nat.one_lt_two (v (cell₂ _ _ 1) (index_act_two _ _ 1)) •
        slotEquivFactor Nat.zero_lt_two (v (cell₂ _ _ 0) (index_act_two _ _ 0)) •
          slotEquivElement 2 (v (cell₂ _ _ 2) (index_act_two _ _ 2)) := by
  obtain ⟨g, h, a, hne⟩ := exists_order_of_factors_matters
  refine ⟨fun i _ => point₂ _ _ g h a i, fun e => hne ?_⟩
  exact ((actionModule_act_two _ _ fun i _ => point₂ _ _ g h a i).symm.trans e).trans
    (smul_smul h g a)

end FoundationalLemmas.MonoidAction
