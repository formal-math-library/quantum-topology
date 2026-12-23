/-
The exchange relation of two edges in the graph algebra, on entries with their legs in one order.
-/
import Canon.Lemmas.Supplements.FockRosly.EndCrossing

/-!
# The entries of the edges, with their legs in one order

The generators of the algebra of a ciliated graph carry their legs in the order of the half-edges:
for a loop that leaves its vertex before it arrives the leg in `W` comes first. Here the legs of
such a loop cross, so that the entries of every edge have their legs in the order `W* ⊗ W`. The leg
in `W` is also twisted, as the product of two entries of one edge needs. Two edges are then
exchanged by the crossings of their half-edges, whatever the orientation.

## Main definitions

* `Supplements.FockRosly.turnedEntry Γ θ S e W`: the entries of the edge `e` in `W`.
* `Supplements.FockRosly.turnedProduct Γ θ S e f W W'`: the products of two of them.
* `Supplements.FockRosly.edgeExchange Γ e f a b W W'`: the crossing of the legs of two edges, as a
  map of modules.

## Main results

* `Supplements.FockRosly.turnedProduct_exchange`: the exchange of two edges.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory.FockRosly

noncomputable section

namespace Supplements.FockRosly

section Modules

variable {R : Type*} [CommRing R] {X X' Y Y' : ModuleCat R}

/-- The operator on `Y ⊗ X` of a crossing of `X` with `Y`. -/
def crossOp (c : X ⊗ Y ≅ Y ⊗ X) : Module.End R (Y ⊗[R] X) :=
  c.hom.hom ∘ₗ (TensorProduct.comm R Y X).toLinearMap

theorem crossOp_crossLeft (f : X ⊗ Y ≅ Y ⊗ X) (f' : X' ⊗ Y ≅ Y ⊗ X') :
    crossOp (crossLeft f f') = front X' (crossOp f) ∘ₗ past X (crossOp f') := by
  refine TensorProduct.ext_threefold' fun y x x' => ?_
  have h := LinearMap.congr_fun
    (f := front X' (crossOp f) ∘ₗ (TensorProduct.leftComm R X Y X').toLinearMap ∘ₗ
      TensorProduct.mk R X (Y ⊗[R] X') x)
    (g := ((α_ X Y X').inv ≫ f.hom ▷ X' ≫ (α_ Y X X').hom).hom ∘ₗ
      TensorProduct.mk R X (Y ⊗[R] X') x)
    (TensorProduct.ext' fun _ _ => rfl)
  exact (h (f'.hom.hom (x' ⊗ₜ y))).symm

theorem crossOp_crossRight (g : X ⊗ Y ≅ Y ⊗ X) (g' : X ⊗ Y' ≅ Y' ⊗ X) :
    crossOp (crossRight g g') = onSecond (crossOp g') ∘ₗ onFirst (crossOp g) := by
  refine TensorProduct.ext_threefold fun y y' x => ?_
  have h := LinearMap.congr_fun
    (f := onSecond (crossOp g') ∘ₗ (TensorProduct.assoc R Y Y' X).symm.toLinearMap ∘ₗ
      (TensorProduct.leftComm R Y' Y X).toLinearMap ∘ₗ
        TensorProduct.mk R Y' (Y ⊗[R] X) y')
    (g := ((α_ Y X Y').hom ≫ Y ◁ g'.hom ≫ (α_ Y Y' X).inv).hom ∘ₗ
      (TensorProduct.mk R (Y ⊗[R] X) Y').flip y')
    (TensorProduct.ext' fun _ _ => rfl)
  exact (h (g.hom.hom (x ⊗ₜ y))).symm

/-- The crossing of two pairs on the slots. -/
theorem crossOp_crossPairs (c₁₁ : X ⊗ Y ≅ Y ⊗ X) (c₁₂ : X ⊗ Y' ≅ Y' ⊗ X)
    (c₂₁ : X' ⊗ Y ≅ Y ⊗ X') (c₂₂ : X' ⊗ Y' ≅ Y' ⊗ X') :
    crossOp (crossPairs c₁₁ c₁₂ c₂₁ c₂₂) = slot21 (crossOp c₁₂) * slot11 (crossOp c₁₁) *
      slot22 (crossOp c₂₂) * slot12 (crossOp c₂₁) := by
  rw [crossPairs, crossOp_crossLeft, crossOp_crossRight, crossOp_crossRight]
  refine (congrArg₂ (· ∘ₗ ·) ?_ ?_).trans (mul_assoc _ _ _).symm
  · exact (front_comp_front (B := X') (onSecond (C := Y) _) (onFirst (D := Y') _)).symm.trans
      (congrArg₂ (· ∘ₗ ·) (front_onSecond _) (front_onFirst _))
  · exact (past_comp_past (X := X) (onSecond (C := Y) _) (onFirst (D := Y') _)).symm.trans
      (congrArg₂ (· ∘ₗ ·) (past_onSecond _) (past_onFirst _))

end Modules

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type*} [Finite V] [Finite H]
  {Γ : CiliatedGraph V H} {k : H}

variable (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α))

/-- The legs of an entry, those at the end `a` first, in the order `W* ⊗ W` and with a twist of the
leg in `W`. -/
def turnLegs : ∀ (a : Bool) (W : HadicWeightRep Λ B α), legExt a W ⊗ legExt (!a) W ≅ dual W ⊗ W
  | false, W => β_ W (dual W) ≪≫ whiskerLeftIso (dual W) (θ.app W)
  | true, W => whiskerLeftIso (dual W) (θ.app W)

theorem slides_turnLegs {e : H} {a : Bool} (ha : firstSide Γ e = a) (hk : ∀ b, k ≠ Γ.edgeEnd e b)
    (W Z : HadicWeightRep Λ B α) :
    Slides (forget.map (turnLegs θ a W).hom)
      (crossLeft (endCrossing Γ (Γ.edgeEnd e a) k (legExt a W) Z)
        (endCrossing Γ (Γ.edgeEnd e !a) k (legExt (!a) W) Z))
      (crossLeft (endCrossing Γ (Γ.edgeEnd e true) k (dual W) Z)
        (endCrossing Γ (Γ.edgeEnd e false) k W Z)) := by
  have h₁ : Slides (forget.obj (dual W) ◁ forget.map (θ.hom.app W))
      (crossLeft (endCrossing Γ (Γ.edgeEnd e true) k (dual W) Z)
        (endCrossing Γ (Γ.edgeEnd e false) k W Z))
      (crossLeft (endCrossing Γ (Γ.edgeEnd e true) k (dual W) Z)
        (endCrossing Γ (Γ.edgeEnd e false) k W Z)) :=
    (slides_endCrossing (θ.hom.app W) Γ (Γ.edgeEnd e false) k Z).whiskerLeft _
  cases a
  · have h : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true) := by
      by_contra h
      exact Bool.noConfusion ((if_neg h).symm.trans ha)
    exact (slides_braiding_endCrossing h (hk false) (hk true) W (dual W) Z).comp h₁
  · exact h₁

/-- The legs of an entry of `e` may be turned before or after they cross the legs of an entry of
another edge. -/
theorem slides_turnLegs_pair {e f : H} (hne : ∀ x y, Γ.edgeEnd f y ≠ Γ.edgeEnd e x) {a : Bool}
    (ha : firstSide Γ e = a) (b : Bool) (W W' : HadicWeightRep Λ B α) :
    Slides (forget.map (turnLegs θ a W).hom) (edgeCrossing Γ e f a b W W')
      (edgeCrossing Γ e f true b W W') := by
  unfold edgeCrossing crossPairs
  rw [crossLeft_crossRight, crossLeft_crossRight]
  exact (slides_turnLegs θ ha (fun x => hne x b) W (legExt b W')).tensor_strand
    (slides_turnLegs θ ha (fun x => hne x !b) W (legExt (!b) W'))

/-- The same for the legs of both entries. -/
theorem turnLegs_comp_edgeCrossing {e f : H} (hne : ∀ x y, Γ.edgeEnd f y ≠ Γ.edgeEnd e x)
    {a b : Bool} (ha : firstSide Γ e = a) (hb : firstSide Γ f = b) (W W' : HadicWeightRep Λ B α) :
    (forget.map (turnLegs θ a W).hom ⊗ₘ forget.map (turnLegs θ b W').hom) ≫
        (edgeCrossing Γ e f true true W W').hom =
      (edgeCrossing Γ e f a b W W').hom ≫
        (forget.map (turnLegs θ b W').hom ⊗ₘ forget.map (turnLegs θ a W).hom) := by
  exact Commutes.of_slides (edgeCrossing_symm Γ e f true b W W')
    (edgeCrossing_symm Γ e f true true W W') (slides_turnLegs_pair θ hne ha b W W')
    (slides_turnLegs_pair θ (fun x y => (hne y x).symm) hb true W' W)

theorem crossOp_endCrossing (Γ : CiliatedGraph V H) (h k : H) (X Y : HadicWeightRep Λ B α) :
    (show Module.End ℂ⟦X⟧ (Y.M ⊗[ℂ⟦X⟧] X.M) from crossOp (endCrossing Γ h k X Y)) *
      slotFlip (crossIf (Γ.Before k h) Y X) = crossIf (Γ.Before h k) X Y := by
  by_cases h₁ : Γ.Before h k
  · rw [endCrossing_of_before h₁, crossIf_pos h₁, crossIf_neg (before_asymm Γ h₁), slotFlip_id]
    rfl
  rw [crossIf_neg h₁]
  by_cases h₂ : Γ.Before k h
  · rw [endCrossing_of_after h₂, crossIf_pos h₂]
    refine LinearMap.ext fun z => ?_
    exact (congrArg (fun u => (β_ Y X).inv.hom u) (TensorProduct.comm_comm _ _ _ _)).trans
      ((LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom (β_ Y X).hom_inv_id) _).trans
        (TensorProduct.comm_comm _ _ _ z))
  · rw [endCrossing_of_not h₁ h₂, crossIf_neg h₂, slotFlip_id]
    exact TensorProduct.ext' fun _ _ => rfl

/-- The crossing of the legs of two entries, as a map of modules. -/
def edgeExchange (Γ : CiliatedGraph V H) (e f : H) (a b : Bool) (W W' : HadicWeightRep Λ B α) :
    ((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
        ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M) →ₗ[ℂ⟦X⟧]
      ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M) ⊗[ℂ⟦X⟧]
        ((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) :=
  (edgeCrossing Γ e f a b W W').hom.hom

/-- The crossings of the legs of an entry of `f` over those legs of an entry of `e` on their left
that come after them. -/
def endSorting (Γ : CiliatedGraph V H) (e f : H) (a b : Bool) (W W' : HadicWeightRep Λ B α) :
    Module.End ℂ⟦X⟧ (((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M) ⊗[ℂ⟦X⟧]
      ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M)) :=
  slot21 (crossIf (Γ.Before (Γ.edgeEnd f b) (Γ.edgeEnd e !a)) (legExt b W') (legExt (!a) W)) *
    slot11 (crossIf (Γ.Before (Γ.edgeEnd f b) (Γ.edgeEnd e a)) (legExt b W') (legExt a W)) *
    slot22 (crossIf (Γ.Before (Γ.edgeEnd f !b) (Γ.edgeEnd e !a)) (legExt (!b) W')
      (legExt (!a) W)) *
    slot12 (crossIf (Γ.Before (Γ.edgeEnd f !b) (Γ.edgeEnd e a)) (legExt (!b) W') (legExt a W))

theorem surjective_endSorting (Γ : CiliatedGraph V H) (e f : H) (a b : Bool)
    (W W' : HadicWeightRep Λ B α) : Function.Surjective (endSorting Γ e f a b W W') :=
  surjective_slots (surjective_crossIf _ _ _) (surjective_crossIf _ _ _) (surjective_crossIf _ _ _)
    (surjective_crossIf _ _ _)

theorem edgeExchange_comp_endSorting {e f : H} {a b : Bool} (ha : firstSide Γ e = a)
    (hb : firstSide Γ f = b) (W W' : HadicWeightRep Λ B α) :
    edgeExchange Γ e f a b W W' ∘ₗ endSorting Γ e f a b W W' = endSorting Γ f e b a W' W ∘ₗ
      (TensorProduct.comm ℂ⟦X⟧ ((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M)
        ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M)).toLinearMap := by
  have ha' : ¬Γ.Before (Γ.edgeEnd e !a) (Γ.edgeEnd e a) := ha ▸ not_before_firstSide Γ e
  have hb' : ¬Γ.Before (Γ.edgeEnd f !b) (Γ.edgeEnd f b) := hb ▸ not_before_firstSide Γ f
  have c {h k l m : H} (i : Γ.Before h k → ¬Γ.Before l m) (X Y Z T : HadicWeightRep Λ B α) :
      crossIf (Γ.Before h k) X Y = LinearMap.id ∨ crossIf (Γ.Before l m) Z T = LinearMap.id := by
    by_cases j : Γ.Before h k
    · exact .inr (crossIf_neg (i j) Z T)
    · exact .inl (crossIf_neg j X Y)
  have hK : edgeExchange Γ e f a b W W' ∘ₗ (TensorProduct.comm ℂ⟦X⟧
      ((legExt b W').M ⊗[ℂ⟦X⟧] (legExt (!b) W').M)
      ((legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M)).toLinearMap = _ :=
    crossOp_crossPairs (endCrossing Γ (Γ.edgeEnd e a) (Γ.edgeEnd f b) (legExt a W) (legExt b W'))
      (endCrossing Γ (Γ.edgeEnd e a) (Γ.edgeEnd f !b) (legExt a W) (legExt (!b) W'))
      (endCrossing Γ (Γ.edgeEnd e !a) (Γ.edgeEnd f b) (legExt (!a) W) (legExt b W'))
      (endCrossing Γ (Γ.edgeEnd e !a) (Γ.edgeEnd f !b) (legExt (!a) W) (legExt (!b) W'))
  exact comp_slots hK (crossOp_endCrossing Γ _ _ _ _) (crossOp_endCrossing Γ _ _ _ _)
    (crossOp_endCrossing Γ _ _ _ _) (crossOp_endCrossing Γ _ _ _ _)
    (c (fun i j => ha' (before_trans Γ i j)) ..) (c (fun i j => hb' (before_trans Γ j i)) ..)
    (c (fun i j => hb' (before_trans Γ j i)) ..) (c (fun i j => ha' (before_trans Γ i j)) ..)

variable {S : Set H}

theorem reorder_eq_endSorting (hS : Γ.IsOrientation S) {e f : S} (hne : e ≠ f) {a b : Bool}
    (ha : firstSide Γ e.1 = a) (hb : firstSide Γ f.1 = b) (W W' : HadicWeightRep Λ B α) :
    Γ.reorder e.1 f.1 W W' ∘ₗ TensorProduct.map (edgePair a W) (edgePair b W') =
      TensorProduct.map (edgePair a W) (edgePair b W') ∘ₗ endSorting Γ e.1 f.1 a b W W' := by
  have h (x y : Bool) : Crosses Γ e.1 f.1 x y ↔ Γ.Before (Γ.edgeEnd f.1 y) (Γ.edgeEnd e.1 x) :=
    or_iff_left fun h => hne (edgeEnd_injective Γ hS h.2).1.symm
  rw [reorder_edgePair W W' a b Γ ha hb]
  simp only [h]
  rfl

/-- **The exchange of two edges**, on their legs in the order of the half-edges. -/
theorem legProduct_edgeExchange (hS : Γ.IsOrientation S) {e f : S} (hne : e ≠ f) {a b : Bool}
    (ha : firstSide Γ e.1 = a) (hb : firstSide Γ f.1 = b) (W W' : HadicWeightRep Λ B α) :
    legProduct Γ a b e f W W' =
      legProduct Γ b a f e W' W ∘ₗ edgeExchange Γ e.1 f.1 a b W W' := by
  refine (LinearMap.cancel_right (surjective_endSorting Γ e.1 f.1 a b W W')).1 ?_
  rw [LinearMap.comp_assoc, edgeExchange_comp_endSorting ha hb]
  refine LinearMap.ext fun u => ?_
  have h₄ := LinearMap.congr_fun (reorder_eq_endSorting hS hne ha hb W W') u
  have h₅ := LinearMap.congr_fun (reorder_eq_endSorting hS hne.symm hb ha W' W)
    (TensorProduct.comm ℂ⟦X⟧ _ _ u)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, legProduct, AlgHom.toLinearMap_apply]
    at h₄ h₅ ⊢
  rw [← h₄, ← h₅, mk_freeProduct_reorder hne, TensorProduct.map_comm]

/-- The turning of the legs, as an equivalence of modules. -/
def turnEquiv (a : Bool) (W : HadicWeightRep Λ B α) :
    (legExt a W).M ⊗[ℂ⟦X⟧] (legExt (!a) W).M ≃ₗ[ℂ⟦X⟧] EntrySpace W :=
  .ofLinearMap (turnLegs θ a W).hom.hom (turnLegs θ a W).inv.hom
    (congrArg HadicWeightRep.Hom.hom (turnLegs θ a W).inv_hom_id)
    (congrArg HadicWeightRep.Hom.hom (turnLegs θ a W).hom_inv_id)

variable (Γ) in
/-- The legs of an entry of `e` in the order of its half-edges, from those in the order `W* ⊗ W`:
the legs of a loop that leaves first cross back, and the twist of the leg in `W` is undone. -/
def unturn (e : H) (W : HadicWeightRep Λ B α) : Module.End ℂ⟦X⟧ (EntrySpace W) :=
  edgePair (firstSide Γ e) W ∘ₗ (turnEquiv θ (firstSide Γ e) W).symm.toLinearMap

theorem unturn_turnEquiv {e : H} {a : Bool} (ha : firstSide Γ e = a) (W : HadicWeightRep Λ B α) :
    unturn Γ θ e W ∘ₗ (turnEquiv θ a W).toLinearMap = edgePair a W := by
  subst ha
  exact LinearMap.ext fun z => congrArg (edgePair _ W) ((turnEquiv θ _ W).symm_apply_apply z)

variable (Γ S) in
/-- The entries of an edge, with its legs at the target and at the source in the order of
`W* ⊗ W`. -/
def turnedEntry (e : S) (W : HadicWeightRep Λ B α) :
    EntrySpace W →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W ∘ₗ unturn Γ θ e.1 W

variable (Γ S) in
/-- The products of two such entries. -/
def turnedProduct (e f : S) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧]
      RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S e f W W' ∘ₗ
    TensorProduct.map (unturn Γ θ e.1 W) (unturn Γ θ f.1 W')

theorem turnedProduct_tmul (e f : S) {W W' : HadicWeightRep Λ B α} (z : EntrySpace W)
    (z' : EntrySpace W') : turnedProduct Γ θ S e f W W' (z ⊗ₜ[ℂ⟦X⟧] z') =
      turnedEntry Γ θ S e W z * turnedEntry Γ θ S f W' z' :=
  map_mul (RelationAlgebra.mk Γ S) _ _

theorem turnedProduct_turnEquiv {e f : S} {a b : Bool} (ha : firstSide Γ e.1 = a)
    (hb : firstSide Γ f.1 = b) (W W' : HadicWeightRep Λ B α) :
    turnedProduct Γ θ S e f W W' ∘ₗ
        (TensorProduct.congr (turnEquiv θ a W) (turnEquiv θ b W')).toLinearMap =
      legProduct Γ a b e f W W' := by
  refine TensorProduct.ext' fun z z' => ?_
  have h₁ := LinearMap.congr_fun (unturn_turnEquiv θ ha W) z
  have h₂ := LinearMap.congr_fun (unturn_turnEquiv θ hb W') z'
  exact congrArg₂ (fun z z' => RelationAlgebra.mk Γ S (freeProduct S e f W W' (z ⊗ₜ z'))) h₁ h₂

/-- **The exchange of two edges**, on the entries with their legs in the order of `W* ⊗ W`. -/
theorem turnedProduct_exchange (hS : Γ.IsOrientation S) {e f : S} (hne : e ≠ f)
    (W W' : HadicWeightRep Λ B α) :
    turnedProduct Γ θ S e f W W' =
      turnedProduct Γ θ S f e W' W ∘ₗ edgeExchange Γ e.1 f.1 true true W W' := by
  refine (LinearMap.cancel_right (TensorProduct.congr (turnEquiv θ (firstSide Γ e.1) W)
    (turnEquiv θ (firstSide Γ f.1) W')).surjective).1 ?_
  rw [turnedProduct_turnEquiv θ rfl rfl, legProduct_edgeExchange hS hne rfl rfl,
    ← turnedProduct_turnEquiv θ rfl rfl]
  exact congrArg (turnedProduct Γ θ S f e W' W ∘ₗ ·) (congrArg ModuleCat.Hom.hom
    (turnLegs_comp_edgeCrossing θ (fun x y i => hne (edgeEnd_injective Γ hS i).1.symm) rfl
      rfl W W')).symm

end Supplements.FockRosly
