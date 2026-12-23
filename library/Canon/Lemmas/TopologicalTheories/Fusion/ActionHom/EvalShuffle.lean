/-
The first part of the shuffle as a cell fixed by the hexagon law.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.ShuffleUnits

/-!
# The first part of the shuffle

The cells of the shuffle equation that rewrite the braiding past the first two objects satisfy
the equation that fixes the mate of the associativity cell of alpha induction.

* `FarTopology.Fusion.core_square_unit`: a square against its inverse, through units.
* `FarTopology.Fusion.core_evalShuffle`: the equation.
* `FarTopology.Fusion.core_evalShuffle_unique`: the cell it fixes.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {o o₁ n n₂ p n₃ o₂ t s q s₂ q₂ s₃ o₃ n₄ : B}
  {i : o ⟶ o₁} {i₁ : o₁ ⟶ n} {bA : n ⟶ n₂} {a : n₂ ⟶ p} {j : p ⟶ n₂} {P : o ⟶ s} {r : s ⟶ q}
  {e : q ⟶ n} {g : s ⟶ s₂} {G : q ⟶ q₂} {r₂ : s₂ ⟶ q₂} {a₅ : q₂ ⟶ s₂} {a₅' : q ⟶ s}
  {a₆ : s₂ ⟶ s₃} {P₂ : s₃ ⟶ s₂} {e₂ : q₂ ⟶ n₄} {i₂ : s₃ ⟶ o₃} {i₃ : o₃ ⟶ n₄} {a₃ : n₄ ⟶ o₃}
  {bB : n₄ ⟶ n₃} {bC : o₃ ⟶ o₂} {i₄ : o₂ ⟶ n₃} {a₄ : n₃ ⟶ o₂} {Gi : n₂ ⟶ n₃} {Q₁ : n₃ ⟶ n₂}
  {a₇ : o₂ ⟶ t} {j₇ : t ⟶ o₂} {Px : t ⟶ p} {Qx : p ⟶ t}

/-- An inverse square through the units of its ends. -/
theorem core_square_unit {a' b' p' q' : B} {x : a' ⟶ b'} {y : b' ⟶ a'} {x' : p' ⟶ q'}
    {y' : q' ⟶ p'} {u : a' ⟶ p'} {v : b' ⟶ q'} (η : 𝟙 a' ≅ x ≫ y) (η' : 𝟙 p' ≅ x' ≫ y')
    (n : u ≫ x' ≅ x ≫ v) (Z : v ≫ y' ≅ y ≫ u)
    (h : u ◁ η'.hom ≫ ((α_ u x' y').inv ≫ n.hom ▷ y' ≫ (α_ x v y').hom ≫ x ◁ Z.hom ≫
        (α_ x y u).inv) = ((ρ_ u).hom ≫ (λ_ u).inv) ≫ η.hom ▷ u) :
    𝟙 u ⊗≫ u ◁ η'.hom ⊗≫ n.hom ▷ y' ⊗≫ 𝟙 (x ≫ v ≫ y') =
      𝟙 u ⊗≫ η.hom ▷ u ⊗≫ x ◁ Z.inv ⊗≫ 𝟙 (x ≫ v ≫ y') := by
  calc
    _ = 𝟙 u ⊗≫ (u ◁ η'.hom ≫ ((α_ u x' y').inv ≫ n.hom ▷ y' ≫ (α_ x v y').hom ≫ x ◁ Z.hom ≫
          (α_ x y u).inv)) ⊗≫ x ◁ Z.inv ⊗≫ 𝟙 _ := by
      symm
      calc
        _ = 𝟙 u ⊗≫ u ◁ η'.hom ⊗≫ n.hom ▷ y' ⊗≫ x ◁ (Z.hom ≫ Z.inv) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [h]; bicategory

/-- The cells of the shuffle before the second braiding. -/
abbrev evalShuffle (conj₁ : (P ≫ r) ≫ e ≅ i ≫ i₁) (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB)
    (κ : Gi ≫ Q₁ ≅ 𝟙 n₂) (η₃ : 𝟙 p ≅ Qx ≫ Px) (π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇)
    (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₅ : G ≫ a₅ ≅ a₅' ≫ g)
    (εM : r ≫ a₅' ⟶ 𝟙 s) :
    i ≫ i₁ ≫ bA ≫ a ⟶ ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ≫ Px :=
  𝟙 _ ⊗≫ conj₁.inv ▷ (bA ≫ a) ⊗≫ ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ a ⊗≫
    ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a) ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom ⊗≫
    ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ Px ⊗≫ ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ Px) ⊗≫
    ((P ≫ r ≫ G) ◁ LM) ▷ (bC ≫ a₇ ≫ Px) ⊗≫ ((P ≫ r) ◁ n₅.hom) ▷ (a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ Px) ⊗≫
    (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ Px) ⊗≫ 𝟙 _

/-- The shuffle after cancelling the first conjugate and the first hexagonator. -/
theorem core_evalShuffle_head (conj₁ : (P ≫ r) ≫ e ≅ i ≫ i₁) (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB)
    (κ : Gi ≫ Q₁ ≅ 𝟙 n₂) (ζ : 𝟙 n₃ ≅ Q₁ ≫ Gi) (ηa : 𝟙 n₂ ≅ a ≫ j)
    (hκ : Gi ◁ ζ.hom ⊗≫ κ.hom ▷ Gi = (ρ_ Gi).hom ≫ (λ_ Gi).inv)
    {X : o ⟶ n₃} (T : P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a ≫ j ≫ Gi ⟶ X) :
    𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ ((P ≫ r) ◁ hS.inv) ⊗≫
        conj₁.hom ▷ (bA ≫ Gi) ⊗≫ ((i ≫ i₁ ≫ bA) ◁ ηa.hom) ▷ Gi ⊗≫
        conj₁.inv ▷ (bA ≫ a ≫ j ≫ Gi) ⊗≫
        ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ j ≫ Gi) ⊗≫
        ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ j ≫ Gi) ⊗≫ T =
      𝟙 _ ⊗≫ ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ ζ.hom) ⊗≫
        ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁) ◁ ηa.hom) ▷ Gi ⊗≫ T := by
  have hk : κ.inv ▷ Gi ⊗≫ 𝟙 (Gi ≫ Q₁ ≫ Gi) = 𝟙 (𝟙 n₂ ≫ Gi) ⊗≫ Gi ◁ ζ.hom ⊗≫
      𝟙 (Gi ≫ Q₁ ≫ Gi) := by
    calc
      _ = 𝟙 (𝟙 n₂ ≫ Gi) ⊗≫ ((ρ_ Gi).hom ≫ (λ_ Gi).inv) ⊗≫ κ.inv ▷ Gi ⊗≫
            𝟙 (Gi ≫ Q₁ ≫ Gi) := by bicategory
      _ = 𝟙 (𝟙 n₂ ≫ Gi) ⊗≫ Gi ◁ ζ.hom ⊗≫ (κ.hom ≫ κ.inv) ▷ Gi ⊗≫
            𝟙 (Gi ≫ Q₁ ≫ Gi) := by rw [← hκ]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ hS.inv) ⊗≫
          (((conj₁.hom ▷ (bA ≫ 𝟙 n₂)) ≫ (i ≫ i₁) ◁ (bA ◁ ηa.hom)) ⊗≫
            conj₁.inv ▷ (bA ≫ a ≫ j)) ▷ Gi ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ j ≫ Gi) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ j ≫ Gi) ⊗≫ T := by bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ hS.inv) ⊗≫
          ((((P ≫ r) ≫ e) ◁ (bA ◁ ηa.hom)) ⊗≫
            (conj₁.hom ≫ conj₁.inv) ▷ (bA ≫ a ≫ j)) ▷ Gi ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ j ≫ Gi) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ j ≫ Gi) ⊗≫ T := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ hS.inv) ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ (𝟙 n₂ ◁ ηa.hom ≫ κ.inv ▷ (a ≫ j))) ▷ Gi ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ j ≫ Gi) ⊗≫ T := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ hS.inv) ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ (κ.inv ▷ Gi ⊗≫ 𝟙 (Gi ≫ Q₁ ≫ Gi))) ⊗≫
          ((P ≫ r ≫ e ≫ bA ≫ Gi ≫ Q₁) ◁ ηa.hom) ▷ Gi ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ j ≫ Gi) ⊗≫ T := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ hS.inv) ⊗≫
          ((P ≫ r) ◁ ((e ≫ bA ≫ Gi) ◁ (ζ.hom ⊗≫ (Q₁ ◁ ηa.hom) ▷ Gi ⊗≫
            𝟙 (Q₁ ≫ a ≫ j ≫ Gi)) ≫ hS.hom ▷ (Q₁ ≫ a ≫ j ≫ Gi))) ⊗≫ T := by
      rw [hk]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ (hS.inv ≫ hS.hom)) ⊗≫
          ((P ≫ r) ◁ ((G ≫ e₂ ≫ bB) ◁ (ζ.hom ⊗≫ (Q₁ ◁ ηa.hom) ▷ Gi ⊗≫
            𝟙 (Q₁ ≫ a ≫ j ≫ Gi)))) ⊗≫ T := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- **The shuffle satisfies the equation that fixes the mate.** -/
theorem core_evalShuffle (conj₁ : (P ≫ r) ≫ e ≅ i ≫ i₁) (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB)
    (κ : Gi ≫ Q₁ ≅ 𝟙 n₂) (η₃ : 𝟙 p ≅ Qx ≫ Px) (π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇)
    (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₅ : G ≫ a₅ ≅ a₅' ≫ g)
    (εM : r ≫ a₅' ⟶ 𝟙 s) (ζ : 𝟙 n₃ ≅ Q₁ ≫ Gi) (ηa : 𝟙 n₂ ≅ a ≫ j)
    (hκ : Gi ◁ ζ.hom ⊗≫ κ.hom ▷ Gi = (ρ_ Gi).hom ≫ (λ_ Gi).inv)
    (conj₄ : (Px ≫ j) ≫ Gi ⟶ j₇ ≫ i₄) (η₄ : 𝟙 n₃ ⟶ a₄ ≫ i₄) (η₇ : 𝟙 o₂ ≅ a₇ ≫ j₇)
    (hW : (ζ.hom ⊗≫ Q₁ ◁ (ηa.hom ⊗≫ a ◁ η₃.hom ▷ j ⊗≫ 𝟙 ((a ≫ Qx) ≫ Px ≫ j)) ▷ Gi ⊗≫
          𝟙 ((Q₁ ≫ a ≫ Qx) ≫ (Px ≫ j) ≫ Gi)) ≫
        π.hom ▷ ((Px ≫ j) ≫ Gi) ≫ (a₄ ≫ a₇) ◁ conj₄ =
      η₄ ⊗≫ a₄ ◁ η₇.hom ▷ i₄ ⊗≫ 𝟙 ((a₄ ≫ a₇) ≫ j₇ ≫ i₄))
    (u₃ : 𝟙 n₄ ⟶ a₃ ≫ i₃) (nI : bC ≫ i₄ ≅ i₃ ≫ bB)
    (h₇ : 𝟙 bB ⊗≫ bB ◁ η₄ ⊗≫ n₇.hom ▷ i₄ ⊗≫ 𝟙 (a₃ ≫ bC ≫ i₄) =
      𝟙 bB ⊗≫ u₃ ▷ bB ⊗≫ a₃ ◁ nI.inv ⊗≫ 𝟙 (a₃ ≫ bC ≫ i₄))
    (η₅ : 𝟙 q₂ ⟶ a₅ ≫ r₂) (ηL : 𝟙 s₂ ≅ a₆ ≫ P₂) (conj₂ : (P₂ ≫ r₂) ≫ e₂ ⟶ i₂ ≫ i₃)
    (hY : 𝟙 e₂ ⊗≫ e₂ ◁ u₃ ⊗≫ LM ▷ i₃ ⊗≫ 𝟙 (a₅ ≫ a₆ ≫ i₂ ≫ i₃) =
      𝟙 e₂ ⊗≫ η₅ ▷ e₂ ⊗≫ a₅ ◁ ηL.hom ▷ (r₂ ≫ e₂) ⊗≫ (a₅ ≫ a₆) ◁ conj₂ ⊗≫
        𝟙 (a₅ ≫ a₆ ≫ i₂ ≫ i₃))
    (η₅' : 𝟙 q ⟶ a₅' ≫ r) (nM : g ≫ r₂ ≅ r ≫ G)
    (h₅ : 𝟙 G ⊗≫ G ◁ η₅ ⊗≫ n₅.hom ▷ r₂ ⊗≫ 𝟙 (a₅' ≫ g ≫ r₂) =
      𝟙 G ⊗≫ η₅' ▷ G ⊗≫ a₅' ◁ nM.inv ⊗≫ 𝟙 (a₅' ≫ g ≫ r₂))
    (hε : r ◁ η₅' ⊗≫ εM ▷ r = (ρ_ r).hom ≫ (λ_ r).inv) :
    𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ≫ r) ◁ hS.inv ⊗≫ conj₁.hom ▷ (bA ≫ Gi) ⊗≫
        ((i ≫ i₁ ≫ bA) ◁ ηa.hom) ▷ Gi ⊗≫
        evalShuffle conj₁ hS κ η₃ π n₇ LM n₅ εM ▷ (j ≫ Gi) ⊗≫
        ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ◁ conj₄ ⊗≫
        𝟙 (P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) =
      𝟙 (P ≫ r ≫ G ≫ e₂ ≫ bB) ⊗≫ (P ◁ nM.inv) ▷ (e₂ ≫ bB) ⊗≫
        ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫ ((P ≫ g ≫ a₆) ◁ conj₂) ▷ bB ⊗≫
        (P ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv ⊗≫ ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫
        𝟙 (P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) := by
  let T : P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a ≫ j ≫ Gi ⟶
      P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄ :=
    𝟙 _ ⊗≫ ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom) ▷ (j ≫ Gi) ⊗≫
      ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ (Px ≫ j ≫ Gi) ⊗≫
      ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
      ((P ≫ r ≫ G) ◁ LM) ▷ (bC ≫ a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
      ((P ≫ r) ◁ n₅.hom) ▷ (a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
      (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
      (P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇) ◁ conj₄ ⊗≫ 𝟙 _
  let U : (G ≫ e₂ ≫ a₃) ≫ bC ⟶ (a₅' ≫ g ≫ a₆ ≫ i₂) ≫ bC :=
    (𝟙 (G ≫ e₂ ≫ a₃) ⊗≫ G ◁ LM ⊗≫ n₅.hom ▷ (a₆ ≫ i₂) ⊗≫
      𝟙 (a₅' ≫ g ≫ a₆ ≫ i₂)) ▷ bC
  calc
    _ = 𝟙 _ ⊗≫ (P ≫ r) ◁ hS.inv ⊗≫ conj₁.hom ▷ (bA ≫ Gi) ⊗≫
          ((i ≫ i₁ ≫ bA) ◁ ηa.hom) ▷ Gi ⊗≫ conj₁.inv ▷ (bA ≫ a ≫ j ≫ Gi) ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ j ≫ Gi) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ j ≫ Gi) ⊗≫ T := by
      dsimp only [T]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ ζ.hom ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁) ◁ ηa.hom) ▷ Gi ⊗≫ T :=
      core_evalShuffle_head conj₁ hS κ ζ ηa hκ T
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB) ◁
            ((ζ.hom ⊗≫ Q₁ ◁ (ηa.hom ⊗≫ a ◁ η₃.hom ▷ j ⊗≫ 𝟙 ((a ≫ Qx) ≫ Px ≫ j)) ▷ Gi ⊗≫
              𝟙 ((Q₁ ≫ a ≫ Qx) ≫ (Px ≫ j) ≫ Gi)) ≫ π.hom ▷ ((Px ≫ j) ≫ Gi)) ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
          ((P ≫ r) ◁ ((𝟙 (G ≫ e₂ ≫ a₃) ⊗≫ G ◁ LM ⊗≫ n₅.hom ▷ (a₆ ≫ i₂) ⊗≫
            𝟙 (a₅' ≫ g ≫ a₆ ≫ i₂)) ▷ bC)) ▷ (a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
          ((𝟙 (P ≫ (r ≫ a₅') ≫ g ≫ a₆ ≫ i₂ ≫ bC) ⊗≫ (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC) ⊗≫
            𝟙 (P ≫ 𝟙 s ≫ g ≫ a₆ ≫ i₂ ≫ bC)) ▷ (a₇ ≫ (Px ≫ j) ≫ Gi) ≫
            (P ≫ 𝟙 s ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ (a₇ ◁ conj₄)) ⊗≫ 𝟙 _ := by
      dsimp only [T]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB) ◁
            ((ζ.hom ⊗≫ Q₁ ◁ (ηa.hom ⊗≫ a ◁ η₃.hom ▷ j ⊗≫ 𝟙 ((a ≫ Qx) ≫ Px ≫ j)) ▷ Gi ⊗≫
              𝟙 ((Q₁ ≫ a ≫ Qx) ≫ (Px ≫ j) ≫ Gi)) ≫ π.hom ▷ ((Px ≫ j) ≫ Gi)) ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ Px ≫ j ≫ Gi) ⊗≫
          (((P ≫ r) ◁ U) ▷ (a₇ ≫ (Px ≫ j) ≫ Gi) ≫
            ((P ≫ r) ≫ (a₅' ≫ g ≫ a₆ ≫ i₂) ≫ bC) ◁ (a₇ ◁ conj₄)) ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [U]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB) ◁
            ((ζ.hom ⊗≫ Q₁ ◁ (ηa.hom ⊗≫ a ◁ η₃.hom ▷ j ⊗≫ 𝟙 ((a ≫ Qx) ≫ Px ≫ j)) ▷ Gi ⊗≫
              𝟙 ((Q₁ ≫ a ≫ Qx) ≫ (Px ≫ j) ≫ Gi)) ≫ π.hom ▷ ((Px ≫ j) ≫ Gi)) ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ (n₇.hom ▷ (a₇ ≫ (Px ≫ j) ≫ Gi) ≫
            (a₃ ≫ bC) ◁ (a₇ ◁ conj₄))) ⊗≫
          ((P ≫ r) ◁ U) ▷ (a₇ ≫ j₇ ≫ i₄) ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [U]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB) ◁
            ((ζ.hom ⊗≫ Q₁ ◁ (ηa.hom ⊗≫ a ◁ η₃.hom ▷ j ⊗≫ 𝟙 ((a ≫ Qx) ≫ Px ≫ j)) ▷ Gi ⊗≫
              𝟙 ((Q₁ ≫ a ≫ Qx) ≫ (Px ≫ j) ≫ Gi)) ≫
              π.hom ▷ ((Px ≫ j) ≫ Gi) ≫ (a₄ ≫ a₇) ◁ conj₄) ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ j₇ ≫ i₄) ⊗≫
          ((P ≫ r) ◁ U) ▷ (a₇ ≫ j₇ ≫ i₄) ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ η₄ ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ (((bB ≫ a₄) ◁ η₇.hom) ≫ n₇.hom ▷ (a₇ ≫ j₇))) ▷ i₄ ⊗≫
          ((P ≫ r) ◁ U) ▷ (a₇ ≫ j₇ ≫ i₄) ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) ⊗≫ 𝟙 _ := by
      rw [hW]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂) ◁ (𝟙 bB ⊗≫ bB ◁ η₄ ⊗≫ n₇.hom ▷ i₄ ⊗≫
            𝟙 (a₃ ≫ bC ≫ i₄)) ⊗≫
          ((((P ≫ r) ≫ (G ≫ e₂ ≫ a₃) ≫ bC) ◁ η₇.hom ≫
            ((P ≫ r) ◁ U) ▷ (a₇ ≫ j₇))) ▷ i₄ ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇ ≫ i₄) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (P ≫ r ≫ G ≫ e₂) ◁ (𝟙 bB ⊗≫ u₃ ▷ bB ⊗≫ a₃ ◁ nI.inv ⊗≫
            𝟙 (a₃ ≫ bC ≫ i₄)) ⊗≫
          ((P ≫ r) ◁ U) ▷ i₄ ⊗≫
          ((((P ≫ r) ≫ (a₅' ≫ g ≫ a₆ ≫ i₂) ≫ bC) ◁ η₇.hom) ⊗≫
            (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ j₇)) ▷ i₄ ⊗≫ 𝟙 _ := by
      rw [h₇, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r ≫ G ≫ e₂) ◁ u₃) ▷ bB ⊗≫
          (P ≫ r) ◁ (((G ≫ e₂ ≫ a₃) ◁ nI.inv) ≫
            (𝟙 (G ≫ e₂ ≫ a₃) ⊗≫ G ◁ LM ⊗≫ n₅.hom ▷ (a₆ ≫ i₂) ⊗≫ 𝟙 (a₅' ≫ g ≫ a₆ ≫ i₂))
              ▷ (bC ≫ i₄)) ⊗≫
          (((P ≫ (r ≫ a₅') ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ≫
            (𝟙 (P ≫ (r ≫ a₅') ≫ g ≫ a₆ ≫ i₂ ≫ bC) ⊗≫ (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ bC) ⊗≫
              𝟙 (P ≫ 𝟙 s ≫ g ≫ a₆ ≫ i₂ ≫ bC)) ▷
              (a₇ ≫ j₇)) ▷ i₄ ⊗≫ 𝟙 _ := by
      dsimp only [U]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r ≫ G) ◁ (𝟙 e₂ ⊗≫ e₂ ◁ u₃ ⊗≫ LM ▷ i₃ ⊗≫
            𝟙 (a₅ ≫ a₆ ≫ i₂ ≫ i₃))) ▷ bB ⊗≫
          ((P ≫ r) ◁ n₅.hom) ▷ (a₆ ≫ i₂ ≫ i₃ ≫ bB) ⊗≫
          (((P ≫ (r ≫ a₅') ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv) ≫
            (𝟙 (P ≫ (r ≫ a₅') ≫ g ≫ a₆ ≫ i₂) ⊗≫ (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂) ⊗≫
              𝟙 (P ≫ 𝟙 s ≫ g ≫ a₆ ≫ i₂)) ▷ (bC ≫ i₄)) ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r ≫ G) ◁ η₅) ▷ (e₂ ≫ bB) ⊗≫
          ((P ≫ r) ◁ ((G ≫ a₅) ◁ (ηL.hom ▷ (r₂ ≫ e₂) ⊗≫ a₆ ◁ conj₂ ⊗≫
              𝟙 (a₆ ≫ i₂ ≫ i₃)) ≫
            n₅.hom ▷ (a₆ ≫ i₂ ≫ i₃))) ▷ bB ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ i₂ ≫ i₃ ≫ bB) ⊗≫ (P ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ 𝟙 _ := by
      rw [hY, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((P ≫ r) ◁ (𝟙 G ⊗≫ G ◁ η₅ ⊗≫ n₅.hom ▷ r₂ ⊗≫
            𝟙 (a₅' ≫ g ≫ r₂))) ▷ (e₂ ≫ bB) ⊗≫
          (((P ≫ (r ≫ a₅') ≫ g) ◁ (ηL.hom ▷ (r₂ ≫ e₂) ⊗≫ a₆ ◁ conj₂ ⊗≫
              𝟙 (a₆ ≫ i₂ ≫ i₃))) ≫
            (𝟙 (P ≫ (r ≫ a₅') ≫ g) ⊗≫ (P ◁ εM) ▷ g ⊗≫ 𝟙 (P ≫ 𝟙 s ≫ g)) ▷
              (a₆ ≫ i₂ ≫ i₃)) ▷ bB ⊗≫
          (P ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange n₅.hom]; bicategory
    _ = 𝟙 _ ⊗≫ (P ◁ ((r ◁ η₅') ▷ G ⊗≫ ((r ≫ a₅') ◁ nM.inv ≫ εM ▷ (g ≫ r₂)))) ▷ (e₂ ≫ bB) ⊗≫
          ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫ ((P ≫ g ≫ a₆) ◁ conj₂) ▷ bB ⊗≫
          (P ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ 𝟙 _ := by
      rw [h₅, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (P ◁ ((r ◁ η₅' ⊗≫ εM ▷ r) ▷ G)) ▷ (e₂ ≫ bB) ⊗≫
          (P ◁ nM.inv) ▷ (e₂ ≫ bB) ⊗≫
          ((P ≫ g) ◁ ηL.hom) ▷ (r₂ ≫ e₂ ≫ bB) ⊗≫ ((P ≫ g ≫ a₆) ◁ conj₂) ▷ bB ⊗≫
          (P ≫ g ≫ a₆ ≫ i₂) ◁ nI.inv ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ η₇.hom) ▷ i₄ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [hε]; bicategory

/-- A cell with the equation of the shuffle is the shuffle. -/
theorem core_evalShuffle_unique {z w : B} {f f' : o ⟶ z} {k : z ⟶ w} {k' : w ⟶ z}
    (η : 𝟙 z ≅ k ≫ k') (ε : k' ≫ k ≅ 𝟙 w) {μ μ' : f ⟶ f'} {X Y : o ⟶ w}
    (α : X ⟶ f ≫ k) (γ : f' ≫ k ⟶ Y) [IsIso α] [IsIso γ]
    (h : α ≫ μ ▷ k ≫ γ = α ≫ μ' ▷ k ≫ γ) : μ = μ' := by
  refine (postcompEquivalenceOfIso η ε o).functor.map_injective ?_
  exact (cancel_mono γ).1 ((cancel_epi α).1 h)

end FarTopology.Fusion
