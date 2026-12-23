import Canon.Other.Proofs.Lemmas.Category.AdjunctionFrobenius

/-!
# Twisting the loop of an adjunction

Let `T : r ≅ b ≫ r` and `U : l ≫ b ≅ l` be isomorphisms for an endomorphism `b` with `T` squaring
to `u : 𝟙 ≅ b ≫ b`. The twist of `l ≫ r` is `T` followed by `U`. When the counit of `l ⊣ r`
between two copies of `b` is the counit, the twist is a morphism of monoids; when it preserves the
counit of `r ⊣ l`, the unit of that adjunction is unchanged as well, and it is a morphism of
comonoids.

## Main definitions

* `BicatTwist.loopTwist`: the twist, as an isomorphism.

## Main results

* `BicatTwist.isMonHom`, `BicatTwist.isComonHom`.
* `BicatTwist.unit_twist_of_slide`: either leg of a unit may be twisted.
-/

namespace Canon.BicatTwist

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {l : x ⟶ y} {r : y ⟶ x} {b : y ⟶ y}
  {T : r ≅ b ≫ r} {U : l ≫ b ≅ l} {d : 𝟙 y ≅ b ≫ b}

variable (T U) in
/-- The twist of the loop by isomorphisms of its two legs. -/
def loopTwist : l ≫ r ≅ l ≫ r :=
  whiskerLeftIso l T ≪≫ (α_ l b r).symm ≪≫ whiskerRightIso U r

variable (hT : T.hom ≫ b ◁ T.hom = (λ_ r).inv ≫ d.hom ▷ r ≫ (α_ b b r).hom)

section Square

include hT

/-- A twist and a cancellation is the twist back. -/
theorem twist_cancel : b ◁ T.hom ⊗≫ d.inv ▷ r ≫ (λ_ r).hom = T.inv := by
  rw [← cancel_epi T.hom, T.hom_inv_id]
  calc _ = (T.hom ≫ b ◁ T.hom) ⊗≫ d.inv ▷ r ≫ (λ_ r).hom := by bicategory
    _ = 𝟙 _ ⊗≫ (d.hom ≫ d.inv) ▷ r ⊗≫ 𝟙 _ := by rw [hT]; bicategory
    _ = _ := by rw [d.hom_inv_id]; bicategory

/-- A creation and a twist back is the twist. -/
theorem create_untwist : (λ_ r).inv ≫ d.hom ▷ r ⊗≫ b ◁ T.inv = T.hom := by
  calc _ = ((λ_ r).inv ≫ d.hom ▷ r ≫ (α_ b b r).hom) ≫ b ◁ T.inv := by bicategory
    _ = _ := by
        rw [← hT, Category.assoc, ← Bicategory.whiskerLeft_comp, T.hom_inv_id]
        simp

/-- Two twists back cancel. -/
theorem untwist_untwist : b ◁ T.inv ≫ T.inv = (α_ b b r).inv ≫ d.inv ▷ r ≫ (λ_ r).hom := by
  rw [← cancel_epi (b ◁ T.hom), ← Bicategory.whiskerLeft_comp_assoc, T.hom_inv_id]
  simp only [Bicategory.whiskerLeft_id, Category.id_comp]
  exact (twist_cancel hT).symm.trans (by bicategory)

end Square

section Counit

variable {σ : r ≫ l ⟶ 𝟙 y}
  (hσ : r ◁ U.hom ≫ σ = 𝟙 _ ⊗≫ T.hom ▷ (l ≫ b) ⊗≫ b ◁ (σ ▷ b) ⊗≫ d.inv)

include hT hσ

/-- A twist before the counit is a twist around the counit. -/
theorem twist_whisker_counit :
    r ◁ (loopTwist T U).hom ⊗≫ σ ▷ r ⊗≫ 𝟙 r =
      𝟙 (r ≫ l ≫ r) ⊗≫ T.hom ▷ (l ≫ r) ⊗≫ b ◁ (σ ▷ r) ⊗≫ T.inv := by
  calc _ = 𝟙 _ ⊗≫ r ◁ (l ◁ T.hom) ⊗≫ (r ◁ U.hom ≫ σ) ▷ r ⊗≫ 𝟙 r := by
        simp only [loopTwist, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
          whiskerRightIso_hom]
        bicategory
    _ = 𝟙 _ ⊗≫ (r ◁ (l ◁ T.hom) ≫ T.hom ▷ (l ≫ b ≫ r)) ⊗≫ b ◁ (σ ▷ (b ≫ r)) ⊗≫
        d.inv ▷ r ⊗≫ 𝟙 r := by
      rw [hσ]; bicategory
    _ = 𝟙 _ ⊗≫ T.hom ▷ (l ≫ r) ⊗≫ b ◁ ((r ≫ l) ◁ T.hom ≫ σ ▷ (b ≫ r)) ⊗≫
        d.inv ▷ r ⊗≫ 𝟙 r := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ T.hom ▷ (l ≫ r) ⊗≫ b ◁ (σ ▷ r) ⊗≫
        (b ◁ T.hom ⊗≫ d.inv ▷ r ≫ (λ_ r).hom) := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [twist_cancel hT]

/-- The twist fixes the unit. -/
theorem unit_twist {η : 𝟙 x ⟶ l ≫ r}
    (hl : leftZigzag η σ = (λ_ l).hom ≫ (ρ_ l).inv)
    (hr : rightZigzag η σ = (ρ_ r).hom ≫ (λ_ r).inv) : η ≫ (loopTwist T U).hom = η := by
  let η' := η ≫ (loopTwist T U).hom
  have mate : 𝟙 r ⊗≫ r ◁ η' ⊗≫ σ ▷ r ⊗≫ 𝟙 r = 𝟙 r := by
    calc _ = 𝟙 _ ⊗≫ r ◁ η ⊗≫
          (r ◁ (loopTwist T U).hom ⊗≫ σ ▷ r ⊗≫ 𝟙 r) := by
          dsimp only [η']; bicategory
      _ = 𝟙 _ ⊗≫ (r ◁ η ≫ T.hom ▷ (l ≫ r)) ⊗≫ b ◁ (σ ▷ r) ⊗≫ T.inv := by
          rw [twist_whisker_counit hT hσ]; bicategory
      _ = T.hom ⊗≫ b ◁ rightZigzag η σ ⊗≫ T.inv := by
          rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
      _ = T.hom ≫ T.inv := by rw [hr]; bicategory
      _ = _ := T.hom_inv_id
  calc η' = η' ⊗≫ leftZigzag η σ ▷ r ⊗≫ 𝟙 (l ≫ r) := by rw [hl]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 x ◁ η' ≫ η ▷ (l ≫ r)) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 _ := by
        dsimp [leftZigzag]; bicategory
    _ = η ⊗≫ l ◁ (𝟙 r ⊗≫ r ◁ η' ⊗≫ σ ▷ r ⊗≫ 𝟙 r) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = η := by rw [mate]; bicategory

/-- The twist respects the multiplication of the loop. -/
theorem mul_twist :
    (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) ≫ (loopTwist T U).hom =
      ((l ≫ r) ◁ (loopTwist T U).hom ≫ (loopTwist T U).hom ▷ (l ≫ r)) ≫
        (𝟙 ((l ≫ r) ≫ l ≫ r) ⊗≫ l ◁ σ ▷ r ⊗≫ 𝟙 (l ≫ r)) := by
  set φ := (loopTwist T U).hom with hφ
  have hφ' : φ = l ◁ T.hom ≫ (α_ l b r).inv ≫ U.hom ▷ r := rfl
  symm
  calc _ = 𝟙 _ ⊗≫ (l ≫ r) ◁ φ ⊗≫ l ◁ T.hom ▷ (l ≫ r) ⊗≫
        (U.hom ▷ (r ≫ l ≫ r) ≫ l ◁ (𝟙 (r ≫ l ≫ r) ⊗≫ σ ▷ r ⊗≫ 𝟙 r)) ⊗≫ 𝟙 _ := by
        conv_lhs => arg 1; arg 2; rw [hφ']
        bicategory
    _ = 𝟙 _ ⊗≫ l ◁ (r ◁ φ ≫ T.hom ▷ (l ≫ r)) ⊗≫ (l ≫ b) ◁ (σ ▷ r) ⊗≫ U.hom ▷ r := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ l ◁ T.hom ▷ (l ≫ r) ⊗≫
        (l ≫ b) ◁ (r ◁ φ ⊗≫ σ ▷ r ⊗≫ 𝟙 r) ⊗≫ U.hom ▷ r := by
        rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ l ◁ (T.hom ≫ b ◁ T.hom) ▷ (l ≫ r) ⊗≫
        (l ≫ b ≫ b) ◁ (σ ▷ r) ⊗≫ (l ≫ b) ◁ T.inv ⊗≫ U.hom ▷ r := by
        rw [hφ, twist_whisker_counit hT hσ]; bicategory
    _ = 𝟙 _ ⊗≫ l ◁ (d.hom ▷ (r ≫ l ≫ r) ≫ (b ≫ b) ◁ (𝟙 (r ≫ l ≫ r) ⊗≫ σ ▷ r ⊗≫ 𝟙 r)) ⊗≫
        (l ≫ b) ◁ T.inv ⊗≫ U.hom ▷ r := by
        rw [hT]; bicategory
    _ = 𝟙 _ ⊗≫ l ◁ σ ▷ r ⊗≫ l ◁ ((λ_ r).inv ≫ d.hom ▷ r ⊗≫ b ◁ T.inv) ⊗≫ U.hom ▷ r := by
        rw [← whisker_exchange]; bicategory
    _ = _ := by rw [create_untwist hT, hφ']; bicategory

end Counit

section Unit

include hT

/-- If the twist preserves the counit of the second adjunction, its unit is unchanged. -/
theorem unit_invariant {κ : 𝟙 y ⟶ r ≫ l} {ε : l ≫ r ⟶ 𝟙 x}
    (hl : leftZigzag κ ε = (λ_ r).hom ≫ (ρ_ r).inv)
    (hr : rightZigzag κ ε = (ρ_ l).hom ≫ (λ_ l).inv)
    (hε : U.hom ▷ r ≫ ε = (α_ l b r).hom ≫ l ◁ T.inv ≫ ε) :
    κ ≫ r ◁ U.inv = 𝟙 (𝟙 y) ⊗≫ d.hom ⊗≫ b ◁ (κ ▷ b) ⊗≫ T.inv ▷ (l ≫ b) ⊗≫ 𝟙 (r ≫ l ≫ b) := by
  rw [← cancel_mono (r ◁ U.hom), Category.assoc, ← Bicategory.whiskerLeft_comp,
    U.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id]
  let τ := (𝟙 (𝟙 y) ⊗≫ d.hom ⊗≫ b ◁ (κ ▷ b) ⊗≫ T.inv ▷ (l ≫ b) ⊗≫ 𝟙 (r ≫ l ≫ b)) ≫ r ◁ U.hom
  have mate : 𝟙 r ⊗≫ τ ▷ r ⊗≫ r ◁ ε ⊗≫ 𝟙 r = 𝟙 r := by
    calc _ = 𝟙 _ ⊗≫ d.hom ▷ r ⊗≫ b ◁ (κ ▷ (b ≫ r)) ⊗≫ T.inv ▷ ((l ≫ b) ≫ r) ⊗≫
          r ◁ (U.hom ▷ r ≫ ε) ⊗≫ 𝟙 r := by
          dsimp only [τ]; bicategory
      _ = 𝟙 _ ⊗≫ d.hom ▷ r ⊗≫ b ◁ (κ ▷ (b ≫ r)) ⊗≫
          (T.inv ▷ ((l ≫ b) ≫ r) ≫ r ◁ ((α_ l b r).hom ≫ l ◁ T.inv ≫ ε)) ⊗≫ 𝟙 r := by
          rw [hε]; bicategory
      _ = 𝟙 _ ⊗≫ d.hom ▷ r ⊗≫ b ◁ (κ ▷ (b ≫ r) ≫ (r ≫ l) ◁ T.inv) ⊗≫
          b ◁ (r ◁ ε) ⊗≫ T.inv := by
          rw [← whisker_exchange]; bicategory
      _ = ((λ_ r).inv ≫ d.hom ▷ r ⊗≫ b ◁ T.inv) ⊗≫ b ◁ leftZigzag κ ε ⊗≫ T.inv := by
          rw [← whisker_exchange]; dsimp [leftZigzag]; bicategory
      _ = T.hom ≫ T.inv := by rw [create_untwist hT, hl]; bicategory
      _ = _ := T.hom_inv_id
  symm
  calc τ = τ ⊗≫ r ◁ rightZigzag κ ε ⊗≫ 𝟙 (r ≫ l) := by rw [hr]; bicategory
    _ = 𝟙 _ ⊗≫ (τ ▷ 𝟙 y ≫ (r ≫ l) ◁ κ) ⊗≫ r ◁ ε ▷ l ⊗≫ 𝟙 _ := by
        dsimp [rightZigzag]; bicategory
    _ = κ ⊗≫ (𝟙 r ⊗≫ τ ▷ r ⊗≫ r ◁ ε ⊗≫ 𝟙 r) ▷ l ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = κ := by rw [mate]; bicategory

variable {κ : 𝟙 y ⟶ r ≫ l}
  (hκ : κ ≫ r ◁ U.inv = 𝟙 (𝟙 y) ⊗≫ d.hom ⊗≫ b ◁ (κ ▷ b) ⊗≫ T.inv ▷ (l ≫ b) ⊗≫ 𝟙 (r ≫ l ≫ b))

include hκ

/-- A twist after the unit is a twist around the unit. -/
theorem twist_whisker_unit :
    𝟙 r ⊗≫ κ ▷ r ⊗≫ r ◁ (loopTwist T U).inv ⊗≫ 𝟙 (r ≫ l ≫ r) =
      T.hom ⊗≫ b ◁ (κ ▷ r) ⊗≫ T.inv ▷ (l ≫ r) ⊗≫ 𝟙 (r ≫ l ≫ r) := by
  calc _ = 𝟙 _ ⊗≫ (κ ≫ r ◁ U.inv) ▷ r ⊗≫ r ◁ (l ◁ T.inv) ⊗≫ 𝟙 _ := by
        simp only [loopTwist, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv,
          whiskerRightIso_inv]
        bicategory
    _ = 𝟙 _ ⊗≫ d.hom ▷ r ⊗≫ b ◁ (κ ▷ (b ≫ r)) ⊗≫
        (T.inv ▷ (l ≫ b ≫ r) ≫ r ◁ (l ◁ T.inv)) ⊗≫ 𝟙 _ := by
      rw [hκ]; bicategory
    _ = 𝟙 _ ⊗≫ d.hom ▷ r ⊗≫ b ◁ (κ ▷ (b ≫ r) ≫ (r ≫ l) ◁ T.inv) ⊗≫
        T.inv ▷ (l ≫ r) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = ((λ_ r).inv ≫ d.hom ▷ r ⊗≫ b ◁ T.inv) ⊗≫ b ◁ (κ ▷ r) ⊗≫
        T.inv ▷ (l ≫ r) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [create_untwist hT]

/-- The twist back respects the comultiplication of the loop. -/
theorem comul_twist :
    (loopTwist T U).inv ≫ (𝟙 (l ≫ r) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) =
      (𝟙 (l ≫ r) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 ((l ≫ r) ≫ l ≫ r)) ≫
        (l ≫ r) ◁ (loopTwist T U).inv ≫ (loopTwist T U).inv ▷ (l ≫ r) := by
  set ψ := (loopTwist T U).inv with hψ
  have hψ' : ψ = (U.inv ▷ r ≫ (α_ l b r).hom) ≫ l ◁ T.inv := rfl
  symm
  calc _ = 𝟙 _ ⊗≫ l ◁ (𝟙 r ⊗≫ κ ▷ r ⊗≫ r ◁ ψ ⊗≫ 𝟙 (r ≫ l ≫ r)) ⊗≫ ψ ▷ (l ≫ r) := by bicategory
    _ = 𝟙 _ ⊗≫ (l ◁ (T.hom ⊗≫ b ◁ (κ ▷ r) ⊗≫ T.inv ▷ (l ≫ r) ⊗≫ 𝟙 (r ≫ l ≫ r)) ≫
          U.inv ▷ (r ≫ l ≫ r)) ⊗≫ l ◁ T.inv ▷ (l ≫ r) ⊗≫ 𝟙 _ := by
        rw [hψ, twist_whisker_unit hT hκ, ← hψ, hψ']; bicategory
    _ = U.inv ▷ r ⊗≫ (l ≫ b) ◁ T.hom ⊗≫ (l ≫ b ≫ b) ◁ (κ ▷ r) ⊗≫
          l ◁ ((b ◁ T.inv ≫ T.inv) ▷ (l ≫ r)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = U.inv ▷ r ⊗≫ (l ≫ b) ◁ T.hom ⊗≫
          l ◁ ((b ≫ b) ◁ (𝟙 r ⊗≫ κ ▷ r ⊗≫ 𝟙 (r ≫ l ≫ r)) ≫ d.inv ▷ (r ≫ l ≫ r)) ⊗≫ 𝟙 _ := by
        rw [untwist_untwist hT]; bicategory
    _ = U.inv ▷ r ⊗≫ l ◁ (b ◁ T.hom ⊗≫ d.inv ▷ r ≫ (λ_ r).hom) ⊗≫ l ◁ κ ▷ r ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [twist_cancel hT, hψ']; bicategory

end Unit

/-- The counit between two twists, with the coherence isomorphisms written out. -/
theorem twisted_counit_eq (σ : r ≫ l ⟶ 𝟙 y) :
    (T.hom ▷ (l ≫ b) ≫ (α_ b r (l ≫ b)).hom ≫ b ◁ (α_ r l b).inv) ≫ b ◁ (σ ▷ b) ≫
        (b ◁ (λ_ b).hom ≫ d.inv) =
      𝟙 _ ⊗≫ T.hom ▷ (l ≫ b) ⊗≫ b ◁ (σ ▷ b) ⊗≫ d.inv := by
  bicategory

/-- The unit between two twists, with the coherence isomorphisms written out. -/
theorem twisted_unit_eq (κ : 𝟙 y ⟶ r ≫ l) :
    (d.hom ≫ b ◁ (λ_ b).inv) ≫ b ◁ (κ ▷ b) ≫
        (b ◁ (α_ r l b).hom ≫ (α_ b r (l ≫ b)).inv ≫ T.inv ▷ (l ≫ b)) =
      𝟙 (𝟙 y) ⊗≫ d.hom ⊗≫ b ◁ (κ ▷ b) ⊗≫ T.inv ▷ (l ≫ b) ⊗≫ 𝟙 (r ≫ l ≫ b) := by
  bicategory

/-- If a unit and a counit satisfy both triangles and the counit moves past `b` through the twists
of the two legs, twisting either leg after the unit gives the same. -/
theorem unit_twist_of_slide {P U : B} {e : P ⟶ U} {c : U ⟶ P}
    {b : P ⟶ P} (s : e ≫ c ⟶ 𝟙 P) (k : 𝟙 U ⟶ c ≫ e) (u : e ⟶ b ≫ e) (w : c ⟶ c ≫ b)
    (h₁ : (λ_ c).inv ≫ k ▷ c ⊗≫ c ◁ s ≫ (ρ_ c).hom = 𝟙 c)
    (h₂ : (ρ_ e).inv ≫ e ◁ k ⊗≫ s ▷ e ≫ (λ_ e).hom = 𝟙 e)
    (h₃ : u ▷ c ⊗≫ b ◁ s ≫ (ρ_ b).hom = e ◁ w ⊗≫ s ▷ b ≫ (λ_ b).hom) :
    k ≫ c ◁ u = k ≫ w ▷ e ≫ (α_ c b e).hom := by
  calc k ≫ c ◁ u = (k ≫ c ◁ u) ⊗≫ c ◁ b ◁ ((ρ_ e).inv ≫ e ◁ k ⊗≫ s ▷ e ≫ (λ_ e).hom) ⊗≫
        𝟙 _ := by rw [h₂]; bicategory
    _ = 𝟙 _ ⊗≫ ((k ≫ c ◁ u) ▷ 𝟙 U ≫ (c ≫ b ≫ e) ◁ k) ⊗≫ c ◁ (b ◁ s) ▷ e ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 U ◁ k ≫ (k ≫ c ◁ u) ▷ (c ≫ e)) ⊗≫ c ◁ (b ◁ s) ▷ e ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = k ⊗≫ k ▷ c ▷ e ⊗≫ c ◁ (u ▷ c ⊗≫ b ◁ s ≫ (ρ_ b).hom) ▷ e ⊗≫ 𝟙 _ := by
      bicategory
    _ = k ⊗≫ k ▷ c ▷ e ⊗≫ c ◁ (e ◁ w ⊗≫ s ▷ b ≫ (λ_ b).hom) ▷ e ⊗≫ 𝟙 _ := by rw [h₃]
    _ = k ⊗≫ (k ▷ c ≫ (c ≫ e) ◁ w) ▷ e ⊗≫ c ◁ s ▷ b ▷ e ⊗≫ 𝟙 _ := by bicategory
    _ = k ⊗≫ (𝟙 U ◁ w ≫ k ▷ (c ≫ b)) ▷ e ⊗≫ c ◁ s ▷ b ▷ e ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = k ≫ w ▷ e ⊗≫ ((λ_ c).inv ≫ k ▷ c ⊗≫ c ◁ s ≫ (ρ_ c).hom) ▷ b ▷ e ⊗≫ 𝟙 _ := by
      bicategory
    _ = k ≫ w ▷ e ≫ (α_ c b e).hom := by rw [h₁]; bicategory

/-- The twist is a morphism of monoids. -/
theorem isMonHom (adj : l ⊣ r)
    (hT : T.hom ≫ b ◁ T.hom = (λ_ r).inv ≫ d.hom ▷ r ≫ (α_ b b r).hom)
    (hσ : r ◁ U.hom ≫ adj.counit = 𝟙 _ ⊗≫ T.hom ▷ (l ≫ b) ⊗≫ b ◁ (adj.counit ▷ b) ⊗≫ d.inv) :
    @IsMonHom (x ⟶ x) _ _ (l ≫ r) (l ≫ r) adj.monObj adj.monObj (loopTwist T U).hom :=
  @IsMonHom.mk (x ⟶ x) _ _ (l ≫ r) (l ≫ r) adj.monObj adj.monObj _
    (unit_twist hT hσ adj.left_triangle adj.right_triangle)
    ((mul_twist hT hσ).trans (congrArg (· ≫ _) (whisker_exchange _ _)))

/-- A twist which is its own inverse and preserves the counit is a morphism of comonoids. -/
theorem isComonHom (adj : r ⊣ l)
    (hT : T.hom ≫ b ◁ T.hom = (λ_ r).inv ≫ d.hom ▷ r ≫ (α_ b b r).hom)
    (hε : U.hom ▷ r ≫ adj.counit = (α_ l b r).hom ≫ l ◁ T.inv ≫ adj.counit)
    (hinv : (loopTwist T U).hom ≫ (loopTwist T U).hom = 𝟙 _) :
    @IsComonHom (x ⟶ x) _ _ (l ≫ r) (l ≫ r) adj.comonObj_o adj.comonObj_o (loopTwist T U).hom := by
  have e : (loopTwist T U).hom = (loopTwist T U).inv := by
    rw [← cancel_mono (loopTwist T U).hom, hinv, Iso.inv_hom_id]
  refine @IsComonHom.mk (x ⟶ x) _ _ (l ≫ r) (l ≫ r) adj.comonObj_o adj.comonObj_o _ ?_ ?_
  · change (loopTwist T U).hom ≫ adj.counit = adj.counit
    simp only [loopTwist, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [hε, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, T.hom_inv_id]
    simp
  · rw [e]
    exact (comul_twist hT (unit_invariant hT adj.left_triangle adj.right_triangle hε)).trans
      (congrArg (_ ≫ ·) (whisker_exchange _ _))

end Canon.BicatTwist
