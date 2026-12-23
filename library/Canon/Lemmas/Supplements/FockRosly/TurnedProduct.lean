/-
The product of two entries of one edge in the graph algebra.
-/
import Canon.Lemmas.Supplements.FockRosly.TurnedEntries
import Canon.Lemmas.FurtherNotions.FockRosly.LeavingLoops
import Canon.Lemmas.FurtherNotions.FockRosly.Twist

/-!
# The product of two entries of one edge

With their legs in the order `W* ⊗ W`, the entries of an edge multiply as in the coend algebra: in
`(W* ⊗ W) ⊗ (W'* ⊗ W')` the legs `W` and `W*` cross the leg `W'*` and the result is an entry of
`W ⊗ W'`. The leg `W*` crosses by the braiding. The leg `W` crosses as the source of the edge does
its target: by the braiding for a loop that leaves first, which gives the coend algebra itself, by
the inverse braiding for a loop that arrives first, and by the flip for an edge of two vertices.

## Main definitions

* `Supplements.FockRosly.middleCrossing c c' Y'`: the braid of four factors in which the first two
  cross the third.
* `Supplements.FockRosly.selfBraid Γ e c`: the braid of a product of two entries of the edge `e`.

## Main results

* `Supplements.FockRosly.turnedProduct_self`: the product of two entries of one edge.
* `Supplements.FockRosly.selfBraid_of_before`: for an edge that leaves first its braid is that of
  the coend algebra.
* `Supplements.FockRosly.isEntryNatural_turnedEntry`, `turnedEntry_trivial`: the entries are
  natural in the representation, and scalars in the trivial one.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory.FockRosly

noncomputable section

namespace Supplements.FockRosly

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] {X X' Y Y' : C}

/-- The braid of four factors `(X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (Y ⊗ X) ⊗ (X' ⊗ Y')` in which `X'`, then `X`,
crosses `Y`. -/
def middleCrossing (c : X ⊗ Y ≅ Y ⊗ X) (c' : X' ⊗ Y ≅ Y ⊗ X') (Y' : C) :
    (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (Y ⊗ X) ⊗ (X' ⊗ Y') :=
  (α_ (X ⊗ X') Y Y').inv ≫ (crossLeft c c').hom ▷ Y' ≫ (α_ Y (X ⊗ X') Y').hom ≫
    Y ◁ (α_ X X' Y').hom ≫ (α_ Y X (X' ⊗ Y')).inv

/-- The braid of the coend algebra. -/
theorem coendBraid_eq_middleCrossing [BraidedCategory C] (X X' Y Y' : C) :
    coendBraid X X' Y Y' = middleCrossing (β_ X Y) (β_ X' Y) Y' := by
  simp [coendBraid, middleCrossing, crossLeft, braiding_tensor_left_hom]

/-- Another crossing of the first factor. -/
theorem middleCrossing_comp (c d : X ⊗ Y ≅ Y ⊗ X) (c' : X' ⊗ Y ≅ Y ⊗ X') (Y' : C) :
    middleCrossing c c' Y' = middleCrossing d c' Y' ≫ (d.inv ≫ c.hom) ▷ (X' ⊗ Y') := by
  have h : (crossLeft c c').hom = (crossLeft d c').hom ≫ (α_ Y X X').inv ≫
      (d.inv ≫ c.hom) ▷ X' ≫ (α_ Y X X').hom := by
    simp [crossLeft]
  rw [middleCrossing, h, middleCrossing]
  monoidal

/-- The braid is natural. -/
theorem middleCrossing_naturality {Z Z' W W' : C} {x : X ⟶ Z} {x' : X' ⟶ Z'} {y : Y ⟶ W}
    {c : X ⊗ Y ≅ Y ⊗ X} {c' : X' ⊗ Y ≅ Y ⊗ X'} {d : Z ⊗ W ≅ W ⊗ Z} {d' : Z' ⊗ W ≅ W ⊗ Z'}
    (h : Commutes x y c d) (h' : Commutes x' y c' d') (y' : Y' ⟶ W') :
    ((x ⊗ₘ x') ⊗ₘ (y ⊗ₘ y')) ≫ middleCrossing d d' W' =
      middleCrossing c c' Y' ≫ ((y ⊗ₘ x) ⊗ₘ (x' ⊗ₘ y')) := by
  have h₁ : (((x ⊗ₘ x') ⊗ₘ y) ⊗ₘ y') ≫ (crossLeft d d').hom ▷ W' =
      (crossLeft c c').hom ▷ Y' ≫ ((y ⊗ₘ (x ⊗ₘ x')) ⊗ₘ y') := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      h.crossLeft h', Category.comp_id, Category.id_comp]
  have h₂ : (y ⊗ₘ ((x ⊗ₘ x') ⊗ₘ y')) ≫ W ◁ (α_ Z Z' W').hom =
      Y ◁ (α_ X X' Y').hom ≫ (y ⊗ₘ (x ⊗ₘ (x' ⊗ₘ y'))) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      associator_naturality, Category.comp_id, Category.id_comp]
  simp only [middleCrossing, Category.assoc]
  rw [associator_inv_naturality_assoc, reassoc_of% h₁, associator_naturality_assoc, reassoc_of% h₂,
    associator_inv_naturality]

end Monoidal

section Modules

variable {R : Type*} [CommRing R] {X X' Y Y' : ModuleCat R}

/-- The braid undoes the crossing of the third factor over the second, then over the first. -/
theorem middleCrossing_slots (c : X ⊗ Y ≅ Y ⊗ X) (c' : X' ⊗ Y ≅ Y ⊗ X') (x : X) (x' : X') (y : Y)
    (y' : Y') :
    (middleCrossing c c' Y').hom ((slot21 (crossOp c'.symm) * slot11 (crossOp c.symm) :
        Module.End R ((X ⊗[R] X') ⊗[R] (Y ⊗[R] Y'))) ((x ⊗ₜ[R] x') ⊗ₜ[R] (y ⊗ₜ[R] y'))) =
      (y ⊗ₜ[R] x) ⊗ₜ[R] (x' ⊗ₜ[R] y') := by
  have hQ : (slot21 (crossOp c'.symm) * slot11 (crossOp c.symm) :
      Module.End R ((X ⊗[R] X') ⊗[R] (Y ⊗[R] Y'))) =
        front Y' (crossOp (crossLeft c c').symm) := by
    rw [crossLeft_symm, crossOp_crossRight]
    exact (congrArg₂ (· ∘ₗ ·) (front_onSecond _) (front_onFirst _)).symm.trans
      (front_comp_front (B := Y') (onSecond (C := X) _) (onFirst (D := X') _))
  rw [hQ]
  let r := (α_ Y (X ⊗ X') Y').hom ≫ Y ◁ (α_ X X' Y').hom ≫ (α_ Y X (X' ⊗ Y')).inv
  have h := congrArg (fun u => ((crossLeft c c').hom ▷ Y' ≫ r).hom u)
    ((TensorProduct.assoc R (X ⊗[R] X') Y Y').symm_apply_apply
      ((crossLeft c c').inv.hom (y ⊗ₜ (x ⊗ₜ x')) ⊗ₜ[R] y'))
  have h' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (crossLeft c c').inv_hom_id)
    (y ⊗ₜ (x ⊗ₜ x'))
  exact h.trans (congrArg (fun u => r.hom (u ⊗ₜ[R] y')) h')

end Modules

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type*} [Finite V] [Finite H]
  {Γ : CiliatedGraph V H} {S : Set H}

variable (Γ) in
/-- The braid of a product of two entries of `e`, with their legs in the order `W* ⊗ W`: the second
leg crosses the third by the crossing of the source of `e` with its target, then the first crosses
it by `c`. -/
def selfBraid (e : H) {W W' : HadicWeightRep Λ B α} (c : dual W ⊗ dual W' ≅ dual W' ⊗ dual W) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧]
      ((dual W').M ⊗[ℂ⟦X⟧] (dual W).M) ⊗[ℂ⟦X⟧] (W.M ⊗[ℂ⟦X⟧] W'.M) :=
  (middleCrossing (moduleCrossing c) (endCrossing Γ (Γ.edgeEnd e false) (Γ.edgeEnd e true) W
    (dual W')) (forget.obj W')).hom

/-- The product of two entries of an edge that does not leave before it arrives. -/
theorem legProduct_self_true {e : S} (he : firstSide Γ e.1 = true) (W W' : HadicWeightRep Λ B α) :
    legProduct Γ true true e e W W' = (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ
      freeEntry S e (W ⊗ W') ∘ₗ TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
        selfBraid Γ e.1 (β_ (dual W') (dual W)).symm := by
  have hb : ¬Γ.Before (Γ.edgeEnd e.1 false) (Γ.edgeEnd e.1 true) := fun h =>
    Bool.noConfusion (he.symm.trans (if_pos h))
  have c₁₁ : Crosses Γ e.1 e.1 true true ↔ True := iff_of_true (.inr ⟨rfl, rfl⟩) trivial
  have c₂₁ : Crosses Γ e.1 e.1 (!true) true ↔
      Γ.Before (Γ.edgeEnd e.1 true) (Γ.edgeEnd e.1 false) := or_iff_left fun h => Γ.flip_ne _ h.2
  have c₂₂ : Crosses Γ e.1 e.1 (!true) (!true) ↔ False :=
    iff_false_intro fun h => h.elim (fun i => before_asymm Γ i i) fun h => nomatch h.1
  have c₁₂ : Crosses Γ e.1 e.1 true (!true) ↔ False :=
    iff_false_intro fun h => h.elim hb fun h => nomatch h.1
  let Q : Module.End ℂ⟦X⟧ (((dual W).M ⊗[ℂ⟦X⟧] W.M) ⊗[ℂ⟦X⟧] ((dual W').M ⊗[ℂ⟦X⟧] W'.M)) :=
    slot21 (crossIf (Γ.Before (Γ.edgeEnd e.1 true) (Γ.edgeEnd e.1 false)) (dual W') W) *
      slot11 (crossIf True (dual W') (dual W)) * slot22 (crossIf False W' W) *
        slot12 (crossIf False W' (dual W))
  have hr : Γ.reorder e.1 e.1 W W' ∘ₗ TensorProduct.map (edgePair true W) (edgePair true W') =
      TensorProduct.map (edgePair true W) (edgePair true W') ∘ₗ Q := by
    rw [reorder_edgePair W W' true true Γ he he]
    simp only [c₁₁, c₂₁, c₂₂, c₁₂]
    rfl
  have hs : Function.Surjective Q := surjective_slots (surjective_crossIf _ _ _)
    (surjective_crossIf _ _ _) (surjective_crossIf _ _ _) (surjective_crossIf _ _ _)
  have hQ : selfBraid Γ e.1 (β_ (dual W') (dual W)).symm ∘ₗ Q = (TensorProduct.congr
      (TensorProduct.comm ℂ⟦X⟧ _ _) (.refl ℂ⟦X⟧ _)).toLinearMap ∘ₗ
        (TensorProduct.tensorTensorTensorComm ℂ⟦X⟧ _ _ _ _).toLinearMap := by
    have h := crossOp_endCrossing Γ (Γ.edgeEnd e.1 true) (Γ.edgeEnd e.1 false) (dual W') W
    rw [crossIf_neg hb, slotFlip_id, ← endCrossing_symm] at h
    have hQ : Q = slot21 (crossOp (endCrossing Γ (Γ.edgeEnd e.1 false) (Γ.edgeEnd e.1 true) W
        (dual W')).symm) * slot11 (crossOp (moduleCrossing (β_ (dual W') (dual W)))) := by
      unfold Q
      rw [crossIf_pos trivial, crossIf_neg not_false, crossIf_neg not_false, slot22_id, slot12_id,
        mul_one, mul_one]
      exact congrArg (slot21 · * slot11 (crossingOp (dual W') (dual W))) h.symm
    refine TensorProduct.ext_fourfold' fun φ v ψ w => ?_
    have h' := middleCrossing_slots (Y' := forget.obj W')
      (moduleCrossing (β_ (dual W') (dual W)).symm)
      (endCrossing Γ (Γ.edgeEnd e.1 false) (Γ.edgeEnd e.1 true) W (dual W')) φ v ψ w
    rw [hQ]
    exact h'
  clear_value Q
  refine (LinearMap.cancel_right hs).1 (TensorProduct.ext_fourfold' fun φ v ψ w => ?_)
  have h₁ := LinearMap.congr_fun hr ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  have h₂ := LinearMap.congr_fun hQ ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))
  refine (congrArg (fun x => RelationAlgebra.mk Γ S (freeProduct S e e W W' x)) h₁.symm).trans ?_
  have h₃ := mk_freeProduct_self (Γ := Γ) e W W' φ v ψ w
  refine h₃.trans ?_
  exact congrArg (fun x => RelationAlgebra.mk Γ S (freeEntry S e (W ⊗ W')
    (TensorProduct.map (tensorForm W' W) LinearMap.id x))) h₂.symm

variable (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α))

theorem turnedEntry_turnEquiv {e : S} {a : Bool} (ha : firstSide Γ e.1 = a)
    (W : HadicWeightRep Λ B α) :
    turnedEntry Γ θ S e W ∘ₗ (turnEquiv θ a W).toLinearMap =
      (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W ∘ₗ edgePair a W :=
  congrArg ((RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W ∘ₗ ·)
    (unturn_turnEquiv θ ha W)

/-- Maps of entries that are natural in the representation stay so when the legs are turned. -/
theorem isEntryNatural_unturn {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]
    {Φ : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] N} (hΦ : IsEntryNatural Φ) (e : H) :
    IsEntryNatural fun W => Φ W ∘ₗ unturn Γ θ e W := by
  intro W W' g φ v
  let g' : dual W' ⟶ dual W := FurtherTheory.dualHom g
  have key {A : HadicWeightRep Λ B α} {a : Bool} (ha : firstSide Γ e = a) (t : A ≅ dual W' ⊗ W)
      (p : A ⟶ legExt a W ⊗ legExt (!a) W) (q : A ⟶ legExt a W' ⊗ legExt (!a) W')
      (hp : p ≫ (turnLegs θ a W).hom = t.hom ≫ g' ▷ W)
      (hq : q ≫ (turnLegs θ a W').hom = t.hom ≫ dual W' ◁ g)
      (hpq : Φ W ∘ₗ edgePair a W ∘ₗ p.hom = Φ W' ∘ₗ edgePair a W' ∘ₗ q.hom) :
      Φ W (unturn Γ θ e W (g'.hom φ ⊗ₜ[ℂ⟦X⟧] v)) =
        Φ W' (unturn Γ θ e W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v)) := by
    let z : A.M := t.inv.hom (φ ⊗ₜ[ℂ⟦X⟧] v)
    have hz : t.hom.hom z = φ ⊗ₜ[ℂ⟦X⟧] v :=
      LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom t.inv_hom_id) (φ ⊗ₜ[ℂ⟦X⟧] v)
    have h₁ := (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom hp) z).trans
      (congrArg (g' ▷ W).hom hz)
    have h₂ := (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom hq) z).trans
      (congrArg (dual W' ◁ g).hom hz)
    exact (congrArg (fun u => Φ W (unturn Γ θ e W u)) h₁).symm.trans
      ((congrArg (Φ W) (LinearMap.congr_fun (unturn_turnEquiv θ ha W) (p.hom z))).trans
        ((LinearMap.congr_fun hpq z).trans
          ((congrArg (Φ W') (LinearMap.congr_fun (unturn_turnEquiv θ ha W') (q.hom z))).symm.trans
            (congrArg (fun u => Φ W' (unturn Γ θ e W' u)) h₂))))
  have hθ : g ≫ θ.hom.app W' = θ.hom.app W ≫ g := θ.hom.naturality g
  have h₁ : g' ▷ W ≫ dual W ◁ θ.hom.app W = dual W' ◁ θ.hom.app W ≫ g' ▷ W :=
    (whisker_exchange g' (θ.hom.app W)).symm
  have h₂ : dual W' ◁ g ≫ dual W' ◁ θ.hom.app W' = dual W' ◁ θ.hom.app W ≫ dual W' ◁ g := by
    rw [← MonoidalCategory.whiskerLeft_comp, hθ, MonoidalCategory.whiskerLeft_comp]
  rcases ha : firstSide Γ e with _ | _
  · have h₃ : W ◁ g' ≫ (β_ W (dual W)).hom ≫ dual W ◁ θ.hom.app W =
        ((β_ W (dual W')).hom ≫ dual W' ◁ θ.hom.app W) ≫ g' ▷ W := by
      rw [braiding_naturality_right_assoc, h₁, Category.assoc]
    have h₄ : g ▷ dual W' ≫ (β_ W' (dual W')).hom ≫ dual W' ◁ θ.hom.app W' =
        ((β_ W (dual W')).hom ≫ dual W' ◁ θ.hom.app W) ≫ dual W' ◁ g := by
      rw [braiding_naturality_left_assoc, h₂, Category.assoc]
    exact key ha (β_ W (dual W') ≪≫ whiskerLeftIso (dual W') (θ.app W)) (W ◁ g') (g ▷ dual W')
      h₃ h₄ (TensorProduct.ext' fun v φ => hΦ W W' g φ v)
  · exact key ha (whiskerLeftIso (dual W') (θ.app W)) (g' ▷ W) (dual W' ◁ g) h₁ h₂
      (TensorProduct.ext' (hΦ W W' g))

/-- The entries with turned legs are natural in the representation. -/
theorem isEntryNatural_turnedEntry (e : S) :
    IsEntryNatural (turnedEntry (Λ := Λ) (B := B) (α := α) Γ θ S e) :=
  isEntryNatural_unturn θ (Φ := fun W => (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W)
    (fun W W' g φ v => RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)) e.1

open FurtherNotions (dualTensor dualTensor_apply)

open FurtherNotions.FockRosly (turn_comp_coendBraid)

variable {θ}

/-- For maps of entries that are natural, a full twist of the two dual legs and twists of the other
two are a twist of their product. -/
theorem map_fullTwist (hθ : TensorCat.IsTwist θ) {N : Type*} [AddCommMonoid N] [Module ℂ⟦X⟧ N]
    {Φ : ∀ W : HadicWeightRep Λ B α, EntryPair W →ₗ[ℂ⟦X⟧] N} (hΦ : IsEntryNatural Φ)
    {W W' : HadicWeightRep Λ B α} (x : (dual W' ⊗ dual W).M ⊗[ℂ⟦X⟧] (W ⊗ W').M) :
    Φ (W ⊗ W') (TensorProduct.map (tensorForm W' W) LinearMap.id
        ((((β_ (dual W') (dual W)).hom ≫ (β_ (dual W) (dual W')).hom) ⊗ₘ
          (θ.hom.app W ⊗ₘ θ.hom.app W')).hom x)) =
      Φ (W ⊗ W') ((dualTensor W W' ⊗ₘ θ.hom.app (W ⊗ W')).hom x) := by
  have hβ (W W' : HadicWeightRep Λ B α) (y : (dual W ⊗ dual W').M) :
      LinearMap.dualMap (β_ W W').hom.hom (tensorForm W W' y) =
        tensorForm W' W ((β_ (dual W) (dual W')).hom.hom y) :=
    @dualMap_braiding_tensorForm _ _ _ _ _ _ _ _ _ _ (reverseBraiding _) W W' y
  let f : W ⟶ W := θ.hom.app W
  let f' : W' ⟶ W' := θ.hom.app W'
  have hg : θ.hom.app (W ⊗ W') = (f ⊗ₘ f') ≫ (β_ W W').hom ≫ (β_ W' W).hom := by
    rw [braiding_naturality_assoc, braiding_naturality]
    exact hθ W W'
  refine LinearMap.congr_fun (f := Φ (W ⊗ W') ∘ₗ
      TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
        (((β_ (dual W') (dual W)).hom ≫ (β_ (dual W) (dual W')).hom) ⊗ₘ (f ⊗ₘ f')).hom)
    (g := Φ (W ⊗ W') ∘ₗ (dualTensor W W' ⊗ₘ θ.hom.app (W ⊗ W')).hom)
    (TensorProduct.ext' fun y t => ?_) x
  have h₁ := (congrArg (LinearMap.dualMap (β_ W W').hom.hom) (hβ W' W y)).trans (hβ W W' _)
  have h₂ := hΦ _ _ ((β_ W W').hom ≫ (β_ W' W).hom) (tensorForm W' W y) ((f ⊗ₘ f').hom t)
  exact (congrArg (fun φ : Module.Dual ℂ⟦X⟧ (W ⊗ W').M =>
    Φ (W ⊗ W') (φ ⊗ₜ[ℂ⟦X⟧] (f ⊗ₘ f').hom t)) h₁.symm).trans (h₂.trans
      (congrArg₂ (fun (φ : Module.Dual ℂ⟦X⟧ (W ⊗ W').M) v =>
        Φ (W ⊗ W') (φ ⊗ₜ[ℂ⟦X⟧] v)) (dualTensor_apply y)
          (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom hg) t)).symm)

/-- Twists of the legs in `W` and `W'` may be taken after the braid of a product, where another
crossing of the dual legs leaves their full twist. -/
theorem selfBraid_twist (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)) (e : H)
    {W W' : HadicWeightRep Λ B α} (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    selfBraid Γ e (β_ (dual W) (dual W'))
        ((dual W ◁ θ.hom.app W ⊗ₘ dual W' ◁ θ.hom.app W').hom z) =
      (((β_ (dual W') (dual W)).hom ≫ (β_ (dual W) (dual W')).hom) ⊗ₘ
        (θ.hom.app W ⊗ₘ θ.hom.app W')).hom (selfBraid Γ e (β_ (dual W') (dual W)).symm z) := by
  have h₁ := middleCrossing_naturality (commutes_braiding (𝟙 (dual W)) (𝟙 (dual W')))
    (commutes_endCrossing (θ.hom.app W) (𝟙 (dual W')) Γ (Γ.edgeEnd e false) (Γ.edgeEnd e true))
    (forget.map (θ.hom.app W'))
  have h₂ := h₁.trans (congrArg (· ≫ _) (middleCrossing_comp _
    (moduleCrossing (β_ (dual W') (dual W)).symm) _ _))
  simp only [forget.map_id, id_tensorHom, MonoidalCategory.whiskerLeft_id] at h₂
  rw [Category.assoc, ← MonoidalCategory.tensorHom_def] at h₂
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h₂) z

/-- **The braid of an edge that leaves first** is that of the product of the coend algebra. -/
theorem selfBraid_of_before {e : H} (he : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true))
    (W W' : HadicWeightRep Λ B α) :
    selfBraid Γ e (β_ (dual W) (dual W')) = (coendBraid (dual W) W (dual W') W').hom := by
  rw [selfBraid, endCrossing_of_before he, coendBraid_eq_middleCrossing]
  rfl

/-- **The product of two entries of one edge**, with their legs in the order of `W* ⊗ W`. -/
theorem turnedProduct_self (hθ : TensorCat.IsTwist θ) (e : S) (W W' : HadicWeightRep Λ B α) :
    turnedProduct Γ θ S e e W W' = turnedEntry Γ θ S e (W ⊗ W') ∘ₗ
      TensorProduct.map (tensorForm W' W) LinearMap.id ∘ₗ
        selfBraid Γ e.1 (β_ (dual W) (dual W')) := by
  have hΦ := isEntryNatural_turnedEntry (Γ := Γ) θ e
  refine (LinearMap.cancel_right (TensorProduct.congr (turnEquiv θ (firstSide Γ e.1) W)
    (turnEquiv θ (firstSide Γ e.1) W')).surjective).1 ?_
  rw [turnedProduct_turnEquiv θ rfl rfl]
  have hd (y : (dual W' ⊗ dual W).M ⊗[ℂ⟦X⟧] (W ⊗ W').M) :
      (dualTensor W W' ▷ (W ⊗ W')).hom y = TensorProduct.map (tensorForm W' W) LinearMap.id y :=
    congrArg (fun f => TensorProduct.map f LinearMap.id y) (LinearMap.ext dualTensor_apply)
  rcases he : firstSide Γ e.1 with _ | _
  · have hb : Γ.Before e.1 (Γ.flip e.1) := by
      by_contra h
      exact Bool.noConfusion ((if_neg h).symm.trans he)
    rw [legProduct_self_leaving hb, selfBraid_of_before hb]
    refine LinearMap.ext fun z => ?_
    let y := (loopCrossing W (dual W) W' (dual W')).hom z
    have h₁ := LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom (turn_comp_coendBraid (X := W)
      (Y := W') (dual W) (dual W') (θ.hom.app W) (θ.hom.app W'))) z
    have h₂ := map_fullTwist hθ hΦ ((β_ (W ⊗ W') (dual W' ⊗ dual W)).hom.hom y)
    have h₃ := LinearMap.congr_fun (turnedEntry_turnEquiv θ he (W ⊗ W'))
      (((W ⊗ W') ◁ dualTensor W W').hom y)
    have h₄ : (W ⊗ W') ◁ dualTensor W W' ≫ (β_ (W ⊗ W') (dual (W ⊗ W'))).hom ≫
          dual (W ⊗ W') ◁ θ.hom.app (W ⊗ W') =
        (β_ (W ⊗ W') (dual W' ⊗ dual W)).hom ≫ (dualTensor W W' ⊗ₘ θ.hom.app (W ⊗ W')) := by
      rw [braiding_naturality_right_assoc, MonoidalCategory.tensorHom_def]
    have h₅ := congrArg (turnedEntry Γ θ S e (W ⊗ W'))
      (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₄) y)
    have h₆ : ((W ⊗ W') ◁ dualTensor W W').hom y =
        TensorProduct.map LinearMap.id (tensorForm W' W) y :=
      congrArg (fun f => TensorProduct.map LinearMap.id f y) (LinearMap.ext dualTensor_apply)
    have h₇ := congrArg (fun u => RelationAlgebra.mk Γ S (freeEntry S e (W ⊗ W')
      (edgePair false (W ⊗ W') u))) h₆
    exact h₇.symm.trans (h₃.symm.trans (h₅.trans (h₂.symm.trans (congrArg (fun u =>
      turnedEntry Γ θ S e (W ⊗ W') (TensorProduct.map (tensorForm W' W) LinearMap.id u)) h₁.symm))))
  · rw [legProduct_self_true he]
    refine LinearMap.ext fun z => ?_
    let y := selfBraid Γ e.1 (β_ (dual W') (dual W)).symm z
    have h₁ := selfBraid_twist (Γ := Γ) θ e.1 z
    have h₂ := map_fullTwist hθ hΦ y
    rw [MonoidalCategory.tensorHom_def (dualTensor W W')] at h₂
    have h₃ := LinearMap.congr_fun (turnedEntry_turnEquiv θ he (W ⊗ W'))
      ((dualTensor W W' ▷ (W ⊗ W')).hom y)
    have h₄ := congrArg (fun u => RelationAlgebra.mk Γ S (freeEntry S e (W ⊗ W') u)) (hd y)
    exact h₄.symm.trans (h₃.symm.trans (h₂.symm.trans (congrArg (fun u =>
      turnedEntry Γ θ S e (W ⊗ W') (TensorProduct.map (tensorForm W' W) LinearMap.id u)) h₁.symm)))

/-- The entries with turned legs in the trivial representation are scalars. -/
theorem turnedEntry_trivial (hθ : TensorCat.IsTwist θ) (e : S) (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧)
    (r : ℂ⟦X⟧) : turnedEntry Γ θ S e (HadicWeightRep.trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] r) =
      algebraMap ℂ⟦X⟧ (RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S) (φ r) := by
  have h : RelationAlgebra.mk Γ S (freeEntry S e (HadicWeightRep.trivial Λ B α)
      (φ ⊗ₜ[ℂ⟦X⟧] r)) = algebraMap ℂ⟦X⟧ _ (φ r) :=
    (RingQuot.mkAlgHom_rel ℂ⟦X⟧ (.inr (.inl ⟨e, φ, r, rfl, rfl⟩))).trans (AlgHom.commutes _ _)
  have h₁ : dual (𝟙_ (HadicWeightRep Λ B α)) ◁ θ.hom.app (𝟙_ (HadicWeightRep Λ B α)) = 𝟙 _ :=
    (congrArg (dual (𝟙_ (HadicWeightRep Λ B α)) ◁ ·) hθ.app_unit).trans
      (MonoidalCategory.whiskerLeft_id _ _)
  rcases he : firstSide Γ e.1 with _ | _
  · have h₂ := (congrArg ((β_ (𝟙_ (HadicWeightRep Λ B α)) (dual (𝟙_ _))).hom ≫ ·) h₁).trans
      ((Category.comp_id _).trans (braiding_tensorUnit_left _))
    have h₃ : (r • φ) ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) = φ ⊗ₜ[ℂ⟦X⟧] r := by
      rw [smul_tmul, smul_eq_mul, mul_one]
    have h₄ := (LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₂) (r ⊗ₜ[ℂ⟦X⟧] φ)).trans h₃
    exact (congrArg (turnedEntry Γ θ S e (HadicWeightRep.trivial Λ B α)) h₄).symm.trans
      ((LinearMap.congr_fun (turnedEntry_turnEquiv θ he (HadicWeightRep.trivial Λ B α))
        (r ⊗ₜ[ℂ⟦X⟧] φ)).trans h)
  · have h₂ := LinearMap.congr_fun (congrArg HadicWeightRep.Hom.hom h₁) (φ ⊗ₜ[ℂ⟦X⟧] r)
    exact (congrArg (turnedEntry Γ θ S e (HadicWeightRep.trivial Λ B α)) h₂).symm.trans
      ((LinearMap.congr_fun (turnedEntry_turnEquiv θ he (HadicWeightRep.trivial Λ B α))
        (φ ⊗ₜ[ℂ⟦X⟧] r)).trans h)

end Supplements.FockRosly
