/-
The shuffle equation as the associativity equation of two successive alpha inductions.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaHexagon
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.EvalShuffle

/-!
# The shuffle for two successive braidings

Over plain cells: the two sides of the shuffle equation at four objects are the two sides of the
equation that compares two successive alpha inductions with one.

* `FarTopology.Fusion.core_joinSplit`: an inverse join against a mate.
* `FarTopology.Fusion.core_sideA`: the side of the single braiding.
* `FarTopology.Fusion.core_sideB`: the side of the two braidings.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- An inverse join between a commutation and a square is the mate followed by the square. -/
theorem core_joinSplit {v₂ v₃ v₄ p₅ p₆ w₅ w₆ : B} {ax : v₂ ⟶ v₃} {jx : v₃ ⟶ v₂} {Qc : v₃ ⟶ p₅}
    {g₅ : p₅ ⟶ p₆} {r₈ : p₅ ⟶ w₅} {r₉ : p₆ ⟶ w₆} {a₈ : w₅ ⟶ p₅} {a₉ : w₆ ⟶ p₆} {F₅ : w₅ ⟶ w₆}
    {i₆ : v₂ ⟶ v₄} {F₄ : v₄ ⟶ w₅} (ηx : 𝟙 v₂ ≅ ax ≫ jx) (εx : jx ≫ ax ≅ 𝟙 v₃)
    (hx : ηx.hom ▷ ax ⊗≫ ax ◁ εx.hom = (λ_ ax).hom ≫ (ρ_ ax).inv)
    (η₈ : 𝟙 w₅ ≅ a₈ ≫ r₈) (η₉ : 𝟙 w₆ ≅ a₉ ≫ r₉) (n₉ : F₅ ≫ a₉ ≅ a₈ ≫ g₅)
    (Z : g₅ ≫ r₉ ≅ r₈ ≫ F₅)
    (h₉ : 𝟙 F₅ ⊗≫ F₅ ◁ η₉.hom ⊗≫ n₉.hom ▷ r₉ ⊗≫ 𝟙 (a₈ ≫ g₅ ≫ r₉) =
      𝟙 F₅ ⊗≫ η₈.hom ▷ F₅ ⊗≫ a₈ ◁ Z.inv ⊗≫ 𝟙 (a₈ ≫ g₅ ≫ r₉))
    (RM : ax ≫ Qc ⟶ i₆ ≫ F₄ ≫ a₈) :
    𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z.hom ⊗≫
        ax ◁ (𝟙 (Qc ≫ r₈) ⊗≫ εx.inv ▷ (Qc ≫ r₈) ⊗≫ jx ◁ RM ▷ r₈ ⊗≫
          (jx ≫ i₆ ≫ F₄) ◁ η₈.inv ⊗≫ 𝟙 (jx ≫ i₆ ≫ F₄)) ▷ F₅ ⊗≫
        ηx.inv ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ F₄ ≫ F₅) =
      𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ RM ▷ (g₅ ≫ r₉) ⊗≫ (i₆ ≫ F₄) ◁ n₉.inv ▷ r₉ ⊗≫
        (i₆ ≫ F₄ ≫ F₅) ◁ η₉.inv ⊗≫ 𝟙 (i₆ ≫ F₄ ≫ F₅) := by
  have hx' : ax ◁ εx.inv ⊗≫ ηx.inv ▷ ax = (ρ_ ax).hom ≫ (λ_ ax).inv := by
    calc
      _ = 𝟙 (ax ≫ 𝟙 v₃) ⊗≫ ((λ_ ax).hom ≫ (ρ_ ax).inv) ⊗≫ ax ◁ εx.inv ⊗≫ ηx.inv ▷ ax ⊗≫
            𝟙 (𝟙 v₂ ≫ ax) := by bicategory
      _ = 𝟙 (ax ≫ 𝟙 v₃) ⊗≫ ηx.hom ▷ ax ⊗≫ ax ◁ (εx.hom ≫ εx.inv) ⊗≫ ηx.inv ▷ ax ⊗≫
            𝟙 (𝟙 v₂ ≫ ax) := by rw [← hx]; bicategory
      _ = 𝟙 (ax ≫ 𝟙 v₃) ⊗≫ (ηx.hom ≫ ηx.inv) ▷ ax ⊗≫ 𝟙 (𝟙 v₂ ≫ ax) := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have h₉' : (F₅ ◁ η₉.hom ⊗≫ n₉.hom ▷ r₉ ⊗≫ 𝟙 (a₈ ≫ g₅ ≫ r₉)) ≫
      (𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫ 𝟙 F₅) = (ρ_ F₅).hom := by
    calc
      _ = 𝟙 (F₅ ≫ 𝟙 w₆) ⊗≫ (𝟙 F₅ ⊗≫ F₅ ◁ η₉.hom ⊗≫ n₉.hom ▷ r₉ ⊗≫ 𝟙 (a₈ ≫ g₅ ≫ r₉)) ⊗≫
            a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫ 𝟙 F₅ := by bicategory
      _ = 𝟙 (F₅ ≫ 𝟙 w₆) ⊗≫ η₈.hom ▷ F₅ ⊗≫ a₈ ◁ (Z.inv ≫ Z.hom) ⊗≫ η₈.inv ▷ F₅ ⊗≫
            𝟙 F₅ := by rw [h₉]; bicategory
      _ = 𝟙 (F₅ ≫ 𝟙 w₆) ⊗≫ (η₈.hom ≫ η₈.inv) ▷ F₅ ⊗≫ 𝟙 F₅ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have h₉'' : 𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫ 𝟙 F₅ =
      𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ n₉.inv ▷ r₉ ⊗≫ F₅ ◁ η₉.inv ⊗≫ 𝟙 F₅ := by
    calc
      _ = 𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ (n₉.inv ≫ n₉.hom) ▷ r₉ ⊗≫ a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫
            𝟙 F₅ := by rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ n₉.inv ▷ r₉ ⊗≫ F₅ ◁ (η₉.inv ≫ η₉.hom) ⊗≫ n₉.hom ▷ r₉ ⊗≫
            a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫ 𝟙 F₅ := by
        rw [Iso.inv_hom_id η₉]; bicategory
      _ = 𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ n₉.inv ▷ r₉ ⊗≫ F₅ ◁ η₉.inv ⊗≫
            ((F₅ ◁ η₉.hom ⊗≫ n₉.hom ▷ r₉ ⊗≫ 𝟙 (a₈ ≫ g₅ ≫ r₉)) ≫
              (𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫ 𝟙 F₅)) ⊗≫ 𝟙 F₅ := by
        bicategory
      _ = _ := by rw [h₉']; bicategory
  calc
    _ = 𝟙 _ ⊗≫ (ax ≫ Qc) ◁ Z.hom ⊗≫ (ax ◁ εx.inv) ▷ (Qc ≫ r₈ ≫ F₅) ⊗≫
          (((ax ≫ jx) ◁ (RM ▷ r₈ ⊗≫ (i₆ ≫ F₄) ◁ η₈.inv ⊗≫ 𝟙 (i₆ ≫ F₄))) ≫
            ηx.inv ▷ (i₆ ≫ F₄)) ▷ F₅ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (ax ≫ Qc) ◁ Z.hom ⊗≫ (ax ◁ εx.inv ⊗≫ ηx.inv ▷ ax) ▷ (Qc ≫ r₈ ≫ F₅) ⊗≫
          (RM ▷ r₈ ⊗≫ (i₆ ≫ F₄) ◁ η₈.inv ⊗≫ 𝟙 (i₆ ≫ F₄)) ▷ F₅ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((ax ≫ Qc) ◁ Z.hom ≫ RM ▷ (r₈ ≫ F₅)) ⊗≫
          ((i₆ ≫ F₄) ◁ η₈.inv) ▷ F₅ ⊗≫ 𝟙 _ := by rw [hx']; bicategory
    _ = 𝟙 _ ⊗≫ RM ▷ (g₅ ≫ r₉) ⊗≫ (i₆ ≫ F₄) ◁
          (𝟙 (a₈ ≫ g₅ ≫ r₉) ⊗≫ a₈ ◁ Z.hom ⊗≫ η₈.inv ▷ F₅ ⊗≫ 𝟙 F₅) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [h₉'']; bicategory

section Sides

variable {o o₁ n n₂ p n₃ o₂ t s q s₂ q₂ s₃ o₃ n₄ k k₁ p₆ t₅ p₅ o₅ o₄ s₄ v₄ v₁ w₅ w₆ u₁ u₂ z : B}
  {i : o ⟶ o₁} {i₁ : o₁ ⟶ n} {bA : n ⟶ n₂} {a : n₂ ⟶ p} {b₀ : p ⟶ k} {Rx : k ⟶ p₆}
  {a₁ : n ⟶ o₁} {bb : o₁ ⟶ k₁} {a₂ : k₁ ⟶ k} {j' : k ⟶ k₁} {jP : k₁ ⟶ z} {aP : z ⟶ w₆}
  {aT : z ⟶ k₁} {a₉ : w₆ ⟶ p₆} {r₉ : p₆ ⟶ w₆}
  {P : o ⟶ s} {r : s ⟶ q} {e : q ⟶ n} {A₆ : s ⟶ o} {a₅' : q ⟶ s} {Bm : o ⟶ u₁}
  {ru : u₁ ⟶ u₂} {bG : u₂ ⟶ z} {W : o ⟶ u₁}

/-- The side of the shuffle with one braiding of a tensor product. -/
abbrev shuffleSideA (R : a₁ ≫ bb ≫ a₂ ≅ bA ≫ a ≫ b₀) (LM : e ≫ a₁ ⟶ a₅' ≫ A₆ ≫ i)
    (RM : a₂ ≫ Rx ⟶ jP ≫ aP ≫ a₉) (hS : i ≫ bb ≫ jP ≅ Bm ≫ ru ≫ bG) :
    e ≫ bA ≫ a ≫ b₀ ≫ Rx ⟶ a₅' ≫ A₆ ≫ Bm ≫ ru ≫ bG ≫ aP ≫ a₉ :=
  𝟙 _ ⊗≫ (e ◁ R.inv) ▷ Rx ⊗≫ LM ▷ (bb ≫ a₂ ≫ Rx) ⊗≫ (a₅' ≫ A₆ ≫ i ≫ bb) ◁ RM ⊗≫
    ((a₅' ≫ A₆) ◁ hS.hom) ▷ (aP ≫ a₉) ⊗≫ 𝟙 _

/-- **The single braiding is its side of the shuffle between conjugates.** -/
theorem core_sideA (R : a₁ ≫ bb ≫ a₂ ≅ bA ≫ a ≫ b₀) (LM : e ≫ a₁ ⟶ a₅' ≫ A₆ ≫ i)
    (RM : a₂ ≫ Rx ⟶ jP ≫ aP ≫ a₉) (hS : i ≫ bb ≫ jP ≅ Bm ≫ ru ≫ bG)
    (conj : (P ≫ r) ≫ e ≅ i ≫ i₁) (J₀ : j' ≫ jP ≫ aP ≅ Rx ≫ r₉) (K : i₁ ≫ a₁ ⟶ 𝟙 o₁)
    (εM : r ≫ a₅' ⟶ 𝟙 s) (εL : P ≫ A₆ ⟶ 𝟙 o) (u' : 𝟙 k₁ ≅ a₂ ≫ j') (uP : 𝟙 z ≅ aT ≫ jP)
    (kP : jP ≫ aT ≅ 𝟙 k₁) (η₉ : 𝟙 w₆ ≅ a₉ ≫ r₉) (d : Bm ⟶ W)
    (hLM : 𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ conj.inv ▷ a₁ ⊗≫ (P ≫ r) ◁ LM ⊗≫ (P ◁ εM) ▷ (A₆ ≫ i) ⊗≫ εL ▷ i ⊗≫
        𝟙 i = 𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ i ◁ K ⊗≫ 𝟙 i)
    (hZ : 𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ a₂ ◁ J₀.hom ⊗≫ RM ▷ r₉ ⊗≫
        (jP ≫ aP) ◁ η₉.inv ⊗≫ 𝟙 (jP ≫ aP) =
      𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ u'.inv ▷ (jP ≫ aP) ⊗≫ 𝟙 (jP ≫ aP))
    (hk : kP.inv ▷ jP ⊗≫ 𝟙 (jP ≫ aT ≫ jP) =
      𝟙 (𝟙 k₁ ≫ jP) ⊗≫ jP ◁ uP.hom ⊗≫ 𝟙 (jP ≫ aT ≫ jP)) :
    𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
        ((i ≫ i₁ ≫ a₁ ≫ bb) ◁ u'.inv) ▷ (jP ≫ aP) ⊗≫ (i ◁ K) ▷ (bb ≫ jP ≫ aP) ⊗≫
        ((i ≫ bb) ◁ kP.inv) ▷ (jP ≫ aP) ⊗≫ hS.hom ▷ (aT ≫ jP ≫ aP) ⊗≫
        d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP) =
      𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        (P ≫ r ≫ e ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
        ((P ≫ r) ◁ shuffleSideA R LM RM hS) ▷ r₉ ⊗≫
        (P ◁ εM) ▷ (A₆ ≫ Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
        εL ▷ (Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫ (Bm ≫ ru ≫ bG ≫ aP) ◁ η₉.inv ⊗≫
        ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP) := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          (P ≫ r ≫ e) ◁ (((bA ≫ a ≫ b₀) ◁ J₀.hom) ≫ R.inv ▷ (Rx ≫ r₉)) ⊗≫
          ((P ≫ r) ◁ LM) ▷ (bb ≫ a₂ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ a₅' ≫ A₆ ≫ i ≫ bb) ◁ RM) ▷ r₉ ⊗≫
          ((𝟙 (P ≫ (r ≫ a₅') ≫ A₆) ⊗≫ (P ◁ εM) ▷ A₆ ⊗≫ 𝟙 (P ≫ 𝟙 s ≫ A₆)) ⊗≫
            εL) ▷ ((i ≫ bb ≫ jP) ≫ aP ≫ a₉ ≫ r₉) ⊗≫
          ((hS.hom ▷ (aP ≫ a₉ ≫ r₉)) ≫ (Bm ≫ ru ≫ bG) ◁ (aP ◁ η₉.inv)) ⊗≫
          ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      simp only [shuffleSideA]
      symm
      calc
        _ = 𝟙 _ ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
              (P ≫ r ≫ e) ◁ (((bA ≫ a ≫ b₀) ◁ J₀.hom) ≫ R.inv ▷ (Rx ≫ r₉)) ⊗≫
              ((P ≫ r) ◁ LM) ▷ (bb ≫ a₂ ≫ Rx ≫ r₉) ⊗≫
              ((P ≫ r ≫ a₅' ≫ A₆ ≫ i ≫ bb) ◁ RM) ▷ r₉ ⊗≫
              (((𝟙 (P ≫ (r ≫ a₅') ≫ A₆) ⊗≫ (P ◁ εM) ▷ A₆ ⊗≫ 𝟙 (P ≫ 𝟙 s ≫ A₆)) ⊗≫
                εL) ▷ ((i ≫ bb ≫ jP) ≫ aP ≫ a₉ ≫ r₉) ≫
                𝟙 o ◁ (hS.hom ▷ (aP ≫ a₉ ≫ r₉))) ⊗≫
              (Bm ≫ ru ≫ bG ≫ aP) ◁ η₉.inv ⊗≫ ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
              d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((conj.inv ▷ ((bA ≫ a ≫ b₀) ≫ j' ≫ jP ≫ aP)) ≫
            ((P ≫ r) ≫ e) ◁ (R.inv ▷ (j' ≫ jP ≫ aP))) ⊗≫
          (P ≫ r ≫ e ≫ a₁ ≫ bb ≫ a₂) ◁ J₀.hom ⊗≫
          ((P ≫ r) ◁ LM) ▷ (bb ≫ a₂ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ a₅' ≫ A₆ ≫ i ≫ bb) ◁ RM) ▷ r₉ ⊗≫
          (((𝟙 (P ≫ (r ≫ a₅') ≫ A₆) ⊗≫ (P ◁ εM) ▷ A₆ ⊗≫ 𝟙 (P ≫ 𝟙 s ≫ A₆)) ⊗≫
              εL) ▷ ((i ≫ bb ≫ jP) ≫ aP ≫ a₉ ≫ r₉) ≫
            𝟙 o ◁ ((i ≫ bb ≫ jP) ◁ (aP ◁ η₉.inv))) ⊗≫
          hS.hom ▷ aP ⊗≫ ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange hS.hom]; bicategory
    _ = 𝟙 _ ⊗≫ ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
          (conj.inv ▷ a₁) ▷ (bb ≫ a₂ ≫ j' ≫ jP ≫ aP) ⊗≫
          (((P ≫ r) ◁ (e ≫ a₁) ◁ (bb ◁ a₂ ◁ J₀.hom)) ≫
            (P ≫ r) ◁ (LM ▷ (bb ≫ a₂ ≫ Rx ≫ r₉))) ⊗≫
          ((P ≫ r ≫ a₅' ≫ A₆ ≫ i ≫ bb) ◁
            (RM ▷ r₉ ⊗≫ (jP ≫ aP) ◁ η₉.inv ⊗≫ 𝟙 (jP ≫ aP))) ⊗≫
          ((𝟙 (P ≫ (r ≫ a₅') ≫ A₆) ⊗≫ (P ◁ εM) ▷ A₆ ⊗≫ 𝟙 (P ≫ 𝟙 s ≫ A₆)) ⊗≫
              εL) ▷ (i ≫ bb ≫ jP ≫ aP) ⊗≫
          hS.hom ▷ aP ⊗≫ ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange conj.inv, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
          ((conj.inv ▷ a₁) ⊗≫ (P ≫ r) ◁ LM ⊗≫ 𝟙 ((P ≫ (r ≫ a₅') ≫ A₆) ≫ i)) ▷
            (bb ≫ a₂ ≫ j' ≫ jP ≫ aP) ⊗≫
          (((P ≫ (r ≫ a₅') ≫ A₆) ◁ ((i ≫ bb) ◁ (𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ a₂ ◁ J₀.hom ⊗≫
              RM ▷ r₉ ⊗≫ (jP ≫ aP) ◁ η₉.inv ⊗≫ 𝟙 (jP ≫ aP)))) ≫
            ((𝟙 (P ≫ (r ≫ a₅') ≫ A₆) ⊗≫ (P ◁ εM) ▷ A₆ ⊗≫ 𝟙 (P ≫ 𝟙 s ≫ A₆)) ⊗≫
              εL) ▷ ((i ≫ bb) ≫ jP ≫ aP)) ⊗≫
          hS.hom ▷ aP ⊗≫ ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [← Bicategory.whiskerLeft_comp, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
          (𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ conj.inv ▷ a₁ ⊗≫ (P ≫ r) ◁ LM ⊗≫ (P ◁ εM) ▷ (A₆ ≫ i) ⊗≫ εL ▷ i ⊗≫
            𝟙 i) ▷ (bb ≫ a₂ ≫ j' ≫ jP ≫ aP) ⊗≫
          (i ≫ bb) ◁ (𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ a₂ ◁ J₀.hom ⊗≫
              RM ▷ r₉ ⊗≫ (jP ≫ aP) ◁ η₉.inv ⊗≫ 𝟙 (jP ≫ aP)) ⊗≫
          hS.hom ▷ aP ⊗≫ ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
          (((i ◁ K) ▷ bb) ▷ (a₂ ≫ j' ≫ jP ≫ aP) ≫
            ((i ≫ 𝟙 o₁) ≫ bb) ◁ (𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ u'.inv ▷ (jP ≫ aP) ⊗≫
              𝟙 (jP ≫ aP))) ⊗≫
          ((hS.hom ▷ 𝟙 z) ≫ (Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [hLM, hZ]; bicategory
    _ = 𝟙 _ ⊗≫ ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
          ((i ≫ i₁ ≫ a₁ ≫ bb) ◁ u'.inv) ▷ (jP ≫ aP) ⊗≫ (i ◁ K) ▷ (bb ≫ jP ≫ aP) ⊗≫
          ((i ≫ bb) ◁ (𝟙 (𝟙 k₁ ≫ jP) ⊗≫ jP ◁ uP.hom ⊗≫ 𝟙 (jP ≫ aT ≫ jP))) ▷ aP ⊗≫
          hS.hom ▷ (aT ≫ jP ≫ aP) ⊗≫
          d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; bicategory
    _ = _ := by rw [← hk]; bicategory

section SideB

variable {Gi : n₂ ⟶ n₃} {Q₁ : n₃ ⟶ n₂} {Qx : p ⟶ t} {Px : t ⟶ p} {bB : n₄ ⟶ n₃} {a₄ : n₃ ⟶ o₂}
  {a₇ : o₂ ⟶ t} {a₃ : n₄ ⟶ o₃} {bC : o₃ ⟶ o₂} {g : s ⟶ s₂} {G : q ⟶ q₂} {a₅ : q₂ ⟶ s₂}
  {a₆ : s₂ ⟶ s₃} {e₂ : q₂ ⟶ n₄} {i₂ : s₃ ⟶ o₃} {gt : t ⟶ t₅} {Qc : t₅ ⟶ p₅} {g₅ : p₅ ⟶ p₆}
  {ay : p₆ ⟶ k} {hh : o₂ ⟶ o₅} {ax : o₅ ⟶ t₅} {hh' : o₃ ⟶ o₄} {bx : o₄ ⟶ o₅} {g' : s₃ ⟶ s₄}
  {ic : s₄ ⟶ o₄} {i₆ : o₅ ⟶ v₄} {F₄ : v₄ ⟶ w₅} {a₈ : w₅ ⟶ p₅} {F₅ : w₅ ⟶ w₆} {i₇ : o₄ ⟶ v₁}
  {F₃ : v₁ ⟶ v₄} {Pc : s₄ ⟶ u₁} {qu : u₂ ⟶ v₁} {a₀ : v₁ ⟶ u₂} {J₂ : u₁ ⟶ s₄}

/-- The side of the shuffle with two braidings. -/
abbrev shuffleSideB (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB) (κ : Gi ≫ Q₁ ≅ 𝟙 n₂)
    (η₃ : 𝟙 p ≅ Qx ≫ Px) (π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇)
    (hX : Px ≫ b₀ ≫ Rx ≅ gt ≫ Qc ≫ g₅) (n₆ : a₇ ≫ gt ⟶ hh ≫ ax) (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC)
    (n₈ : bC ≫ hh ⟶ hh' ≫ bx) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₁₀ : i₂ ≫ hh' ⟶ g' ≫ ic)
    (n₅ : G ≫ a₅ ≅ a₅' ≫ g) (RM₂ : ax ≫ Qc ⟶ i₆ ≫ F₄ ≫ a₈) (n₉ : F₅ ≫ a₉ ≅ a₈ ≫ g₅)
    (N : bx ≫ i₆ ⟶ i₇ ≫ F₃) (c₅ : ic ≫ i₇ ⟶ (Pc ≫ ru) ≫ qu)
    (hR : F₃ ≫ F₄ ≫ F₅ ⟶ a₀ ≫ bG ≫ aP) (κ₅ : qu ≫ a₀ ⟶ 𝟙 u₂)
    (hRm : g ≫ a₆ ≫ g' ⟶ A₆ ≫ Bm ≫ J₂) (η₁ : 𝟙 u₁ ≅ J₂ ≫ Pc) :
    e ≫ bA ≫ a ≫ b₀ ≫ Rx ⟶ a₅' ≫ A₆ ≫ Bm ≫ ru ≫ bG ≫ aP ≫ a₉ :=
  𝟙 _ ⊗≫ ((e ≫ bA) ◁ κ.inv) ▷ (a ≫ b₀ ≫ Rx) ⊗≫ hS.hom ▷ (Q₁ ≫ a ≫ b₀ ≫ Rx) ⊗≫
    ((G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom) ▷ (b₀ ≫ Rx) ⊗≫
    ((G ≫ e₂ ≫ bB) ◁ π.hom) ▷ (Px ≫ b₀ ≫ Rx) ⊗≫
    (G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ◁ hX.hom ⊗≫
    ((G ≫ e₂ ≫ bB ≫ a₄) ◁ n₆) ▷ (Qc ≫ g₅) ⊗≫
    ((G ≫ e₂) ◁ n₇.hom) ▷ (hh ≫ ax ≫ Qc ≫ g₅) ⊗≫
    ((G ≫ e₂ ≫ a₃) ◁ n₈) ▷ (ax ≫ Qc ≫ g₅) ⊗≫
    (G ◁ LM) ▷ (hh' ≫ bx ≫ ax ≫ Qc ≫ g₅) ⊗≫
    ((G ≫ a₅ ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax ≫ Qc ≫ g₅) ⊗≫
    n₅.hom ▷ (a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ⊗≫
    ((a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ RM₂) ▷ g₅ ⊗≫
    (a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄) ◁ n₉.inv ⊗≫
    ((a₅' ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅ ≫ a₉) ⊗≫
    ((a₅' ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (F₃ ≫ F₄ ≫ F₅ ≫ a₉) ⊗≫
    ((a₅' ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ qu) ◁ hR) ▷ a₉ ⊗≫
    ((a₅' ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP ≫ a₉) ⊗≫
    (a₅' ◁ hRm) ▷ (Pc ≫ ru ≫ bG ≫ aP ≫ a₉) ⊗≫
    ((a₅' ≫ A₆ ≫ Bm) ◁ η₁.inv) ▷ (ru ≫ bG ≫ aP ≫ a₉) ⊗≫ 𝟙 _

/-- The squares below a comparison interleaved with the mate. -/
theorem core_interleave (n₆ : a₇ ≫ gt ⟶ hh ≫ ax) (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC)
    (n₈ : bC ≫ hh ⟶ hh' ≫ bx) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₁₀ : i₂ ≫ hh' ⟶ g' ≫ ic)
    (n₅ : G ≫ a₅ ≅ a₅' ≫ g) (εM : r ≫ a₅' ⟶ 𝟙 s) :
    𝟙 (r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇ ≫ gt) ⊗≫
        ((r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ gt) ⊗≫ ((r ≫ G) ◁ LM) ▷ (bC ≫ a₇ ≫ gt) ⊗≫
        (r ◁ n₅.hom) ▷ (a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ gt) ⊗≫ εM ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ gt) ⊗≫
        (g ≫ a₆ ≫ i₂ ≫ bC) ◁ n₆ ⊗≫ ((g ≫ a₆ ≫ i₂) ◁ n₈) ▷ ax ⊗≫
        ((g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax) ⊗≫ 𝟙 (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) =
      𝟙 (r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇ ≫ gt) ⊗≫ (r ≫ G ≫ e₂ ≫ bB ≫ a₄) ◁ n₆ ⊗≫
        ((r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (hh ≫ ax) ⊗≫ ((r ≫ G ≫ e₂ ≫ a₃) ◁ n₈) ▷ ax ⊗≫
        ((r ≫ G) ◁ LM) ▷ (hh' ≫ bx ≫ ax) ⊗≫ ((r ≫ G ≫ a₅ ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax) ⊗≫
        (r ◁ n₅.hom) ▷ (a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ⊗≫
        εM ▷ (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ⊗≫ 𝟙 (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) := by
  let X₄ : r ≫ G ≫ a₅ ⟶ g := 𝟙 _ ⊗≫ r ◁ n₅.hom ⊗≫ εM ▷ g ⊗≫ 𝟙 _
  let D : r ≫ G ≫ e₂ ≫ a₃ ⟶ g ≫ a₆ ≫ i₂ :=
    𝟙 _ ⊗≫ (r ≫ G) ◁ LM ⊗≫ X₄ ▷ (a₆ ≫ i₂) ⊗≫ 𝟙 _
  let C₃ : r ≫ G ≫ e₂ ≫ bB ≫ a₄ ⟶ (g ≫ a₆ ≫ i₂) ≫ bC :=
    𝟙 _ ⊗≫ (r ≫ G ≫ e₂) ◁ n₇.hom ⊗≫ D ▷ bC ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (C₃ ▷ (a₇ ≫ gt) ≫ ((g ≫ a₆ ≫ i₂) ≫ bC) ◁ n₆) ⊗≫
          ((g ≫ a₆ ≫ i₂) ◁ n₈) ▷ ax ⊗≫ ((g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax) ⊗≫ 𝟙 _ := by
      dsimp only [C₃, D, X₄]; bicategory
    _ = 𝟙 _ ⊗≫ (r ≫ G ≫ e₂ ≫ bB ≫ a₄) ◁ n₆ ⊗≫
          ((r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (hh ≫ ax) ⊗≫
          ((D ▷ (bC ≫ hh)) ≫ (g ≫ a₆ ≫ i₂) ◁ n₈) ▷ ax ⊗≫
          ((g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [C₃]; bicategory
    _ = 𝟙 _ ⊗≫ (r ≫ G ≫ e₂ ≫ bB ≫ a₄) ◁ n₆ ⊗≫
          ((r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (hh ≫ ax) ⊗≫
          ((r ≫ G ≫ e₂ ≫ a₃) ◁ n₈) ▷ ax ⊗≫ ((r ≫ G) ◁ LM) ▷ (hh' ≫ bx ≫ ax) ⊗≫
          ((X₄ ▷ (a₆ ≫ i₂ ≫ hh')) ≫ g ◁ (a₆ ◁ n₁₀)) ▷ (bx ≫ ax) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [D]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; dsimp only [X₄]; bicategory

/-- A comparison after a cell moves before it. -/
theorem core_postMove {m₀ : B} {M : o ⟶ m₀} {gt : m₀ ⟶ t₅} {Px : m₀ ⟶ p} {N : o ⟶ t₅}
    (C : i ≫ i₁ ≫ bA ≫ a ⟶ M ≫ Px) (A : M ≫ gt ⟶ N) (hX : Px ≫ b₀ ≫ Rx ≅ gt ≫ Qc ≫ g₅)
    (J₀ : j' ≫ jP ≫ aP ≅ Rx ≫ r₉) (φ : Px ≫ b₀ ⟶ gt ≫ Qc ≫ g₅ ≫ ay) (ηy : 𝟙 p₆ ≅ ay ≫ Rx)
    (hφ : φ ▷ Rx ⊗≫ (gt ≫ Qc ≫ g₅) ◁ ηy.inv ⊗≫ 𝟙 (gt ≫ Qc ≫ g₅) =
      𝟙 ((Px ≫ b₀) ≫ Rx) ⊗≫ hX.hom) :
    𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ C ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        (M ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫ A ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        (N ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫ ((N ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
        𝟙 (N ≫ Qc ≫ g₅ ≫ r₉) =
      𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ (i ≫ i₁ ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
        C ▷ (b₀ ≫ Rx ≫ r₉) ⊗≫ (M ◁ hX.hom) ▷ r₉ ⊗≫ A ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫
        𝟙 (N ≫ Qc ≫ g₅ ≫ r₉) := by
  calc
    _ = 𝟙 _ ⊗≫ C ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ (M ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫
          (A ▷ ((Qc ≫ g₅ ≫ ay) ≫ j' ≫ jP ≫ aP) ≫ N ◁ ((Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
            ((Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫ 𝟙 (Qc ≫ g₅ ≫ r₉))) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ C ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          M ◁ (φ ▷ (j' ≫ jP ≫ aP) ≫ (gt ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom) ⊗≫
          ((M ≫ gt ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫ A ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (C ▷ (b₀ ≫ j' ≫ jP ≫ aP) ≫ (M ≫ Px) ◁ (b₀ ◁ J₀.hom)) ⊗≫
          (M ◁ (φ ▷ Rx ⊗≫ (gt ≫ Qc ≫ g₅) ◁ ηy.inv ⊗≫ 𝟙 (gt ≫ Qc ≫ g₅))) ▷ r₉ ⊗≫
          A ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange φ]; bicategory
    _ = _ := by rw [hφ, ← whisker_exchange]; bicategory

/-- The braidings moved to the places of the shuffle. -/
theorem core_sideB_head (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB) (κ : Gi ≫ Q₁ ≅ 𝟙 n₂)
    (η₃ : 𝟙 p ≅ Qx ≫ Px) (π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇)
    (hX : Px ≫ b₀ ≫ Rx ≅ gt ≫ Qc ≫ g₅) (n₆ : a₇ ≫ gt ⟶ hh ≫ ax) (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC)
    (n₈ : bC ≫ hh ⟶ hh' ≫ bx) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₁₀ : i₂ ≫ hh' ⟶ g' ≫ ic)
    (n₅ : G ≫ a₅ ≅ a₅' ≫ g) (conj : (P ≫ r) ≫ e ≅ i ≫ i₁) (J₀ : j' ≫ jP ≫ aP ≅ Rx ≫ r₉)
    (εM : r ≫ a₅' ⟶ 𝟙 s) (φ : Px ≫ b₀ ⟶ gt ≫ Qc ≫ g₅ ≫ ay) (ηy : 𝟙 p₆ ≅ ay ≫ Rx)
    (hφ : φ ▷ Rx ⊗≫ (gt ≫ Qc ≫ g₅) ◁ ηy.inv ⊗≫ 𝟙 (gt ≫ Qc ≫ g₅) =
      𝟙 ((Px ≫ b₀) ≫ Rx) ⊗≫ hX.hom) :
    𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        evalShuffle conj hS κ η₃ π n₇ LM n₅ εM ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇) ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ n₆) ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ i₂) ◁ n₈) ▷ (ax ≫ Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
        𝟙 (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) =
      𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          (P ≫ r ≫ e ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom) ▷ (b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ (Px ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ◁ hX.hom) ▷ r₉ ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄) ◁ n₆) ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (hh ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ a₃) ◁ n₈) ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G) ◁ LM) ▷ (hh' ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ a₅ ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r) ◁ n₅.hom) ▷ (a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          (P ◁ εM) ▷ (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          𝟙 (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) := by
  let C₁ : i ≫ i₁ ≫ bA ≫ a ⟶ (P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ≫ Px :=
    𝟙 _ ⊗≫ conj.inv ▷ (bA ≫ a) ⊗≫ ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ a ⊗≫
      ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a) ⊗≫ (P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom ⊗≫
      ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ Px ⊗≫ 𝟙 _
  let C₃ : r ≫ G ≫ e₂ ≫ bB ≫ a₄ ⟶ g ≫ a₆ ≫ i₂ ≫ bC :=
    𝟙 _ ⊗≫ (r ≫ G ≫ e₂) ◁ n₇.hom ⊗≫ ((r ≫ G) ◁ LM) ▷ bC ⊗≫
      (r ◁ n₅.hom) ▷ (a₆ ≫ i₂ ≫ bC) ⊗≫ εM ▷ (g ≫ a₆ ≫ i₂ ≫ bC) ⊗≫ 𝟙 _
  let A : r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇ ≫ gt ⟶ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax :=
    𝟙 _ ⊗≫ C₃ ▷ (a₇ ≫ gt) ⊗≫ (g ≫ a₆ ≫ i₂ ≫ bC) ◁ n₆ ⊗≫
      ((g ≫ a₆ ≫ i₂) ◁ n₈) ▷ ax ⊗≫ ((g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax) ⊗≫ 𝟙 _
  let A' : (P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ≫ gt ⟶ P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax :=
    𝟙 _ ⊗≫ P ◁ A ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ C₁ ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          ((P ◁ (C₃ ▷ (a₇ ≫ Px ≫ b₀) ≫ (g ≫ a₆ ≫ i₂ ≫ bC) ◁ (a₇ ◁ φ)))) ▷
            (j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ n₆) ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂) ◁ n₈) ▷ (ax ≫ Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
          (((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫ 𝟙 _ := by
      dsimp only [evalShuffle, C₁, C₃]; bicategory
    _ = 𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          (𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ C₁ ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
            ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫
            A' ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
            ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
            (((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
            𝟙 ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ r₉)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; dsimp only [A, A']; bicategory
    _ = 𝟙 _ ⊗≫ ((i ≫ i₁) ◁ ((bA ≫ a ≫ b₀) ◁ J₀.hom) ≫
            conj.inv ▷ ((bA ≫ a ≫ b₀) ≫ Rx ≫ r₉)) ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom) ▷ (b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ (Px ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ◁ hX.hom) ▷ r₉ ⊗≫
          (P ◁ A) ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫ 𝟙 _ := by
      refine Eq.trans ?_ ((congrArg (fun x => 𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ x ⊗≫
        𝟙 (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉))
        (core_postMove C₁ A' hX J₀ φ ηy hφ)).trans ?_)
      · bicategory
      · dsimp only [C₁, A']; bicategory
    _ = 𝟙 _ ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          (P ≫ r ≫ e ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom) ▷ (b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ (Px ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ◁ hX.hom) ▷ r₉ ⊗≫
          (P ◁ (𝟙 (r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇ ≫ gt) ⊗≫
            ((r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (a₇ ≫ gt) ⊗≫ ((r ≫ G) ◁ LM) ▷ (bC ≫ a₇ ≫ gt) ⊗≫
            (r ◁ n₅.hom) ▷ (a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ gt) ⊗≫
            εM ▷ (g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇ ≫ gt) ⊗≫
            (g ≫ a₆ ≫ i₂ ≫ bC) ◁ n₆ ⊗≫ ((g ≫ a₆ ≫ i₂) ◁ n₈) ▷ ax ⊗≫
            ((g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax) ⊗≫ 𝟙 (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax))) ▷
            (Qc ≫ g₅ ≫ r₉) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [A, C₃]; bicategory
    _ = _ := by rw [core_interleave]; bicategory

/-- The cells after the braidings moved to the places of the shuffle. -/
theorem core_sideB_tail (RM₂ : ax ≫ Qc ⟶ i₆ ≫ F₄ ≫ a₈) (n₉ : F₅ ≫ a₉ ≅ a₈ ≫ g₅)
    (N : bx ≫ i₆ ⟶ i₇ ≫ F₃) (c₅ : ic ≫ i₇ ⟶ (Pc ≫ ru) ≫ qu)
    (hR : F₃ ≫ F₄ ≫ F₅ ⟶ a₀ ≫ bG ≫ aP) (κ₅ : qu ≫ a₀ ⟶ 𝟙 u₂)
    (hRm : g ≫ a₆ ≫ g' ⟶ A₆ ≫ Bm ≫ J₂) (η₁ : 𝟙 u₁ ≅ J₂ ≫ Pc) (εM : r ≫ a₅' ⟶ 𝟙 s)
    (εL : P ≫ A₆ ⟶ 𝟙 o) (uP : 𝟙 z ≅ aT ≫ jP) (η₉ : 𝟙 w₆ ≅ a₉ ≫ r₉) (d : Bm ⟶ W)
    (d' : (P ≫ g ≫ a₆ ≫ g') ≫ Pc ⟶ W)
    (hd : 𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ (P ◁ hRm) ▷ Pc ⊗≫
        (P ≫ A₆ ≫ Bm) ◁ η₁.inv ⊗≫ εL ▷ Bm ⊗≫ d = d') {X : o ⟶ w₆}
    (Pre : X ⟶ (P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ≫ ax ≫ Qc ≫ g₅ ≫ r₉) :
    Pre ⊗≫ (P ◁ εM) ▷ (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ RM₂) ▷ (g₅ ≫ r₉) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄) ◁ n₉.inv) ▷ r₉ ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅) ◁ η₉.inv ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ hR ⊗≫
        ((P ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        d' ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP) =
      Pre ⊗≫ ((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ RM₂) ▷ (g₅ ≫ r₉) ⊗≫
        ((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄) ◁ n₉.inv) ▷ r₉ ⊗≫
        ((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅ ≫ a₉ ≫ r₉) ⊗≫
        ((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (F₃ ≫ F₄ ≫ F₅ ≫ a₉ ≫ r₉) ⊗≫
        ((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ qu) ◁ hR) ▷ (a₉ ≫ r₉) ⊗≫
        ((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
        ((P ≫ r ≫ a₅') ◁ hRm) ▷ (Pc ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
        ((P ≫ r ≫ a₅' ≫ A₆ ≫ Bm) ◁ η₁.inv) ▷ (ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
        (P ◁ εM) ▷ (A₆ ≫ Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
        εL ▷ (Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫ (Bm ≫ ru ≫ bG ≫ aP) ◁ η₉.inv ⊗≫
        ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP) := by
  let Rt : ax ≫ Qc ≫ g₅ ≫ r₉ ⟶ i₆ ≫ F₄ ≫ F₅ :=
    𝟙 _ ⊗≫ RM₂ ▷ (g₅ ≫ r₉) ⊗≫ ((i₆ ≫ F₄) ◁ n₉.inv) ▷ r₉ ⊗≫
      (i₆ ≫ F₄ ≫ F₅) ◁ η₉.inv ⊗≫ 𝟙 _
  let tail : P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉ ⟶
      W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP :=
    𝟙 _ ⊗≫ (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Rt ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
      (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ hR ⊗≫
      ((P ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (a₀ ≫ bG ≫ aP) ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
      d' ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _
  let Y : ax ≫ Qc ≫ g₅ ≫ r₉ ⟶ (i₆ ≫ F₄ ≫ F₅ ≫ a₉) ≫ r₉ :=
    𝟙 _ ⊗≫ RM₂ ▷ (g₅ ≫ r₉) ⊗≫ ((i₆ ≫ F₄) ◁ n₉.inv) ▷ r₉ ⊗≫ 𝟙 _
  let M : g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅ ⟶ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG ≫ aP :=
    𝟙 _ ⊗≫ ((g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
      ((g ≫ a₆ ≫ g') ◁ c₅) ▷ (F₃ ≫ F₄ ≫ F₅) ⊗≫
      (g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ qu) ◁ hR ⊗≫
      ((g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫ 𝟙 _
  let M' : g ≫ a₆ ≫ g' ≫ Pc ⟶ A₆ ≫ Bm :=
    𝟙 _ ⊗≫ hRm ▷ Pc ⊗≫ (A₆ ≫ Bm) ◁ η₁.inv ⊗≫ 𝟙 _
  let H : P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅ ⟶
      Bm ≫ ru ≫ bG ≫ aP :=
    𝟙 _ ⊗≫ (P ≫ r ≫ a₅') ◁ M ⊗≫ ((P ≫ r ≫ a₅') ◁ M') ▷ (ru ≫ bG ≫ aP) ⊗≫
      ((P ◁ εM) ▷ (A₆ ≫ Bm)) ▷ (ru ≫ bG ≫ aP) ⊗≫ εL ▷ (Bm ≫ ru ≫ bG ≫ aP) ⊗≫ 𝟙 _
  have hx : ((g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ hR) ⊗≫
        ((g ≫ a₆ ≫ g') ◁ c₅) ▷ (a₀ ≫ bG ≫ aP) =
      (g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ (𝟙 (F₃ ≫ F₄ ≫ F₅)) ⊗≫
        ((g ≫ a₆ ≫ g') ◁ c₅) ▷ (F₃ ≫ F₄ ≫ F₅) ⊗≫
        (g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ qu) ◁ hR ⊗≫
        𝟙 (((g ≫ a₆ ≫ g') ≫ (Pc ≫ ru) ≫ qu) ≫ a₀ ≫ bG ≫ aP) := by
    calc
      _ = 𝟙 _ ⊗≫ (g ≫ a₆ ≫ g') ◁ ((ic ≫ i₇) ◁ hR ≫ c₅ ▷ (a₀ ≫ bG ≫ aP)) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  have ht : tail = 𝟙 _ ⊗≫ (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Rt ⊗≫ P ◁ M ⊗≫
      ((P ◁ M') ▷ (ru ≫ bG ≫ aP) ⊗≫ εL ▷ (Bm ≫ ru ≫ bG ≫ aP) ⊗≫
        𝟙 (Bm ≫ ru ≫ bG ≫ aP)) ⊗≫
      ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
      d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Rt ⊗≫ P ◁ M ⊗≫
            (((𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ (P ◁ hRm) ▷ Pc ⊗≫
                (P ≫ A₆ ≫ Bm) ◁ η₁.inv ⊗≫ εL ▷ Bm ⊗≫ 𝟙 Bm) ▷ (ru ≫ bG ≫ 𝟙 z ≫ aP)) ≫
              Bm ◁ (ru ◁ bG ◁ uP.hom ▷ aP)) ⊗≫
            d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
        dsimp only [M']; bicategory
      _ = 𝟙 _ ⊗≫ (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Rt ⊗≫
            ((P ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
            P ◁ ((g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ (𝟙 (F₃ ≫ F₄ ≫ F₅)) ⊗≫
              ((g ≫ a₆ ≫ g') ◁ c₅) ▷ (F₃ ≫ F₄ ≫ F₅) ⊗≫
              (g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ qu) ◁ hR ⊗≫
              𝟙 (((g ≫ a₆ ≫ g') ≫ (Pc ≫ ru) ≫ qu) ≫ a₀ ≫ bG ≫ aP)) ⊗≫
            ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫
            ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
            (𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ (P ◁ hRm) ▷ Pc ⊗≫
              (P ≫ A₆ ≫ Bm) ◁ η₁.inv ⊗≫ εL ▷ Bm ⊗≫ d) ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫
            𝟙 _ := by
        rw [← whisker_exchange]; dsimp only [M]; bicategory
      _ = _ := by
        rw [← hx, hd]; dsimp only [tail]; bicategory
  let eM : P ≫ r ≫ a₅' ⟶ P := 𝟙 _ ⊗≫ P ◁ εM ⊗≫ 𝟙 _
  let V : P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅ ⟶ Bm ≫ ru ≫ bG ≫ aP :=
    𝟙 _ ⊗≫ P ◁ M ⊗≫ (P ◁ M') ▷ (ru ≫ bG ≫ aP) ⊗≫ εL ▷ (Bm ≫ ru ≫ bG ≫ aP) ⊗≫ 𝟙 _
  let fin : Bm ≫ ru ≫ bG ≫ aP ⟶ W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP :=
    𝟙 _ ⊗≫ ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
      d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _
  calc
    _ = Pre ⊗≫ (P ◁ εM) ▷ (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ tail := by
      dsimp only [tail, Rt]; bicategory
    _ = Pre ⊗≫ ((eM ▷ ((g ≫ a₆ ≫ g' ≫ ic ≫ bx) ≫ ax ≫ Qc ≫ g₅ ≫ r₉)) ≫
          P ◁ ((g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Rt)) ⊗≫ V ⊗≫ fin := by
      rw [ht]; dsimp only [eM, V, fin, M, M']; bicategory
    _ = Pre ⊗≫ (P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Rt ⊗≫
          ((eM ▷ (g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅)) ≫
            P ◁ (M ⊗≫ M' ▷ (ru ≫ bG ≫ aP) ⊗≫ 𝟙 (A₆ ≫ Bm ≫ ru ≫ bG ≫ aP))) ⊗≫
          εL ▷ (Bm ≫ ru ≫ bG ≫ aP) ⊗≫ fin := by
      rw [← whisker_exchange]; dsimp only [V]; bicategory
    _ = Pre ⊗≫ (P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ Y ⊗≫
          ((((P ≫ r ≫ a₅' ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅)) ◁ η₉.inv) ≫
            H ▷ 𝟙 w₆) ⊗≫ fin := by
      rw [← whisker_exchange]; dsimp only [Rt, Y, H, eM]; bicategory
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [Y, H, M, M', fin]
      bicategory

/-- **Two braidings are their side of the shuffle between conjugates.** -/
theorem core_sideB (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB) (κ : Gi ≫ Q₁ ≅ 𝟙 n₂)
    (η₃ : 𝟙 p ≅ Qx ≫ Px) (π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇)
    (hX : Px ≫ b₀ ≫ Rx ≅ gt ≫ Qc ≫ g₅) (n₆ : a₇ ≫ gt ⟶ hh ≫ ax) (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC)
    (n₈ : bC ≫ hh ⟶ hh' ≫ bx) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₁₀ : i₂ ≫ hh' ⟶ g' ≫ ic)
    (n₅ : G ≫ a₅ ≅ a₅' ≫ g) (RM₂ : ax ≫ Qc ⟶ i₆ ≫ F₄ ≫ a₈) (n₉ : F₅ ≫ a₉ ≅ a₈ ≫ g₅)
    (N : bx ≫ i₆ ⟶ i₇ ≫ F₃) (c₅ : ic ≫ i₇ ⟶ (Pc ≫ ru) ≫ qu)
    (hR : F₃ ≫ F₄ ≫ F₅ ⟶ a₀ ≫ bG ≫ aP) (κ₅ : qu ≫ a₀ ⟶ 𝟙 u₂)
    (hRm : g ≫ a₆ ≫ g' ⟶ A₆ ≫ Bm ≫ J₂) (η₁ : 𝟙 u₁ ≅ J₂ ≫ Pc)
    (conj : (P ≫ r) ≫ e ≅ i ≫ i₁) (J₀ : j' ≫ jP ≫ aP ≅ Rx ≫ r₉)
    (εM : r ≫ a₅' ⟶ 𝟙 s) (εL : P ≫ A₆ ⟶ 𝟙 o) (uP : 𝟙 z ≅ aT ≫ jP) (η₉ : 𝟙 w₆ ≅ a₉ ≫ r₉)
    (d : Bm ⟶ W) (d' : (P ≫ g ≫ a₆ ≫ g') ≫ Pc ⟶ W)
    (φ : Px ≫ b₀ ⟶ gt ≫ Qc ≫ g₅ ≫ ay) (ηy : 𝟙 p₆ ≅ ay ≫ Rx)
    (hφ : φ ▷ Rx ⊗≫ (gt ≫ Qc ≫ g₅) ◁ ηy.inv ⊗≫ 𝟙 (gt ≫ Qc ≫ g₅) =
      𝟙 ((Px ≫ b₀) ≫ Rx) ⊗≫ hX.hom)
    (hd : 𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ (P ◁ hRm) ▷ Pc ⊗≫
        (P ≫ A₆ ≫ Bm) ◁ η₁.inv ⊗≫ εL ▷ Bm ⊗≫ d = d') :
    𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        evalShuffle conj hS κ η₃ π n₇ LM n₅ εM ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇) ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC) ◁ n₆) ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ i₂) ◁ n₈) ▷ (ax ≫ Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ RM₂) ▷ (g₅ ≫ r₉) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄) ◁ n₉.inv) ▷ r₉ ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅) ◁ η₉.inv ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ hR ⊗≫
        ((P ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        d' ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP) =
      𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        (P ≫ r ≫ e ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
        ((P ≫ r) ◁ shuffleSideB hS κ η₃ π hX n₆ n₇ n₈ LM n₁₀ n₅ RM₂ n₉ N c₅ hR κ₅ hRm η₁) ▷
          r₉ ⊗≫
        (P ◁ εM) ▷ (A₆ ≫ Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
        εL ▷ (Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫ (Bm ≫ ru ≫ bG ≫ aP) ◁ η₉.inv ⊗≫
        ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP) := by
  have h₁ := core_sideB_head hS κ η₃ π hX n₆ n₇ n₈ LM n₁₀ n₅ conj J₀ εM φ ηy hφ
  let T : P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉ ⟶
      W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP :=
    𝟙 _ ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ RM₂) ▷ (g₅ ≫ r₉) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄) ◁ n₉.inv) ▷ r₉ ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ i₆ ≫ F₄ ≫ F₅) ◁ η₉.inv ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
        (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ hR ⊗≫
        ((P ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫
        ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        d' ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP)
  refine Eq.trans ?_ ((congrArg (fun x => x ≫ T) h₁).trans ?_)
  · dsimp only [T]; bicategory
  · refine Eq.trans ?_ ((core_sideB_tail RM₂ n₉ N c₅ hR κ₅ hRm η₁ εM εL uP η₉ d d' hd
      (𝟙 _ ⊗≫ conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          (P ≫ r ≫ e ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
          ((P ≫ r ≫ e ≫ bA) ◁ κ.inv) ▷ (a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r) ◁ hS.hom) ▷ (Q₁ ≫ a ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ Q₁ ≫ a) ◁ η₃.hom) ▷ (b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB) ◁ π.hom) ▷ (Px ≫ b₀ ≫ Rx ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄ ≫ a₇) ◁ hX.hom) ▷ r₉ ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ bB ≫ a₄) ◁ n₆) ▷ (Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂) ◁ n₇.hom) ▷ (hh ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ e₂ ≫ a₃) ◁ n₈) ▷ (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G) ◁ LM) ▷ (hh' ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r ≫ G ≫ a₅ ≫ a₆) ◁ n₁₀) ▷ (bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          ((P ≫ r) ◁ n₅.hom) ▷ (a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫
          𝟙 _)).trans ?_) <;>
      · dsimp only [T, shuffleSideB]; bicategory

end SideB

end Sides

end FarTopology.Fusion
