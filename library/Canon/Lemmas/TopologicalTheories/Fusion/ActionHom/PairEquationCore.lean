/-
The equation of two successive braidings with one, over plain cells.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairShuffle

/-!
# Two successive braidings and one

* `FarTopology.Fusion.core_pairEquation`: if the two sides of a shuffle agree, the comparison of
  two successive braidings pasted with a comparison is the comparison of one braiding, after
  whiskering with an equivalence.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]
  {o o₁ n n₂ p n₃ o₂ t s q s₂ q₂ s₃ o₃ n₄ k k₁ p₆ t₅ p₅ o₅ o₄ s₄ v₄ v₁ w₅ w₆ u₁ u₂ z : B}
  {i : o ⟶ o₁} {i₁ : o₁ ⟶ n} {bA : n ⟶ n₂} {a : n₂ ⟶ p} {b₀ : p ⟶ k} {Rx : k ⟶ p₆}
  {a₁ : n ⟶ o₁} {bb : o₁ ⟶ k₁} {a₂ : k₁ ⟶ k} {j' : k ⟶ k₁} {jP : k₁ ⟶ z} {aP : z ⟶ w₆}
  {aT : z ⟶ k₁} {a₉ : w₆ ⟶ p₆} {r₉ : p₆ ⟶ w₆}
  {P : o ⟶ s} {r : s ⟶ q} {e : q ⟶ n} {A₆ : s ⟶ o} {a₅' : q ⟶ s} {Bm : o ⟶ u₁}
  {ru : u₁ ⟶ u₂} {bG : u₂ ⟶ z} {W : o ⟶ u₁}
  {Gi : n₂ ⟶ n₃} {Q₁ : n₃ ⟶ n₂} {Qx : p ⟶ t} {Px : t ⟶ p} {bB : n₄ ⟶ n₃} {a₄ : n₃ ⟶ o₂}
  {a₇ : o₂ ⟶ t} {a₃ : n₄ ⟶ o₃} {bC : o₃ ⟶ o₂} {g : s ⟶ s₂} {G : q ⟶ q₂} {a₅ : q₂ ⟶ s₂}
  {a₆ : s₂ ⟶ s₃} {e₂ : q₂ ⟶ n₄} {i₂ : s₃ ⟶ o₃} {gt : t ⟶ t₅} {Qc : t₅ ⟶ p₅} {g₅ : p₅ ⟶ p₆}
  {ay : p₆ ⟶ k} {hh : o₂ ⟶ o₅} {ax : o₅ ⟶ t₅} {hh' : o₃ ⟶ o₄} {bx : o₄ ⟶ o₅} {g' : s₃ ⟶ s₄}
  {ic : s₄ ⟶ o₄} {i₆ : o₅ ⟶ v₄} {F₄ : v₄ ⟶ w₅} {a₈ : w₅ ⟶ p₅} {F₅ : w₅ ⟶ w₆} {i₇ : o₄ ⟶ v₁}
  {F₃ : v₁ ⟶ v₄} {Pc : s₄ ⟶ u₁} {qu : u₂ ⟶ v₁} {a₀ : v₁ ⟶ u₂} {J₂ : u₁ ⟶ s₄}
  {jx : t₅ ⟶ o₅} {r₈ : p₅ ⟶ w₅} {Gy : t₅ ⟶ k} {Θ : o ⟶ s₄}

/-- **Two successive braidings are one, after whiskering.** -/
theorem core_pairEquation (R : a₁ ≫ bb ≫ a₂ ≅ bA ≫ a ≫ b₀) (LM₁ : e ≫ a₁ ⟶ a₅' ≫ A₆ ≫ i)
    (RM : a₂ ≫ Rx ⟶ jP ≫ aP ≫ a₉) (hS₁ : i ≫ bb ≫ jP ≅ Bm ≫ ru ≫ bG)
    (hS : e ≫ bA ≫ Gi ≅ G ≫ e₂ ≫ bB) (κ : Gi ≫ Q₁ ≅ 𝟙 n₂)
    (η₃ : 𝟙 p ≅ Qx ≫ Px) (π : Q₁ ≫ a ≫ Qx ≅ a₄ ≫ a₇)
    (hX : Px ≫ b₀ ≫ Rx ≅ gt ≫ Qc ≫ g₅) (n₆ : a₇ ≫ gt ⟶ hh ≫ ax) (n₇ : bB ≫ a₄ ≅ a₃ ≫ bC)
    (n₈ : bC ≫ hh ⟶ hh' ≫ bx) (LM : e₂ ≫ a₃ ⟶ a₅ ≫ a₆ ≫ i₂) (n₁₀ : i₂ ≫ hh' ⟶ g' ≫ ic)
    (n₅ : G ≫ a₅ ≅ a₅' ≫ g) (RM₂ : ax ≫ Qc ⟶ i₆ ≫ F₄ ≫ a₈) (n₉ : F₅ ≫ a₉ ≅ a₈ ≫ g₅)
    (N : bx ≫ i₆ ⟶ i₇ ≫ F₃) (c₅ : ic ≫ i₇ ⟶ (Pc ≫ ru) ≫ qu)
    (hR : F₃ ≫ F₄ ≫ F₅ ⟶ a₀ ≫ bG ≫ aP) (κ₅ : qu ≫ a₀ ⟶ 𝟙 u₂)
    (hRm : g ≫ a₆ ≫ g' ⟶ A₆ ≫ Bm ≫ J₂) (η₁ : 𝟙 u₁ ≅ J₂ ≫ Pc)
    (hshuffle : shuffleSideA R LM₁ RM hS₁ =
      shuffleSideB hS κ η₃ π hX n₆ n₇ n₈ LM n₁₀ n₅ RM₂ n₉ N c₅ hR κ₅ hRm η₁)
    (conj : (P ≫ r) ≫ e ≅ i ≫ i₁) (J₀ : j' ≫ jP ≫ aP ≅ Rx ≫ r₉) (K : i₁ ≫ a₁ ⟶ 𝟙 o₁)
    (εM : r ≫ a₅' ⟶ 𝟙 s) (εL : P ≫ A₆ ⟶ 𝟙 o) (u' : 𝟙 k₁ ≅ a₂ ≫ j') (uP : 𝟙 z ≅ aT ≫ jP)
    (kP : jP ≫ aT ≅ 𝟙 k₁) (η₉ : 𝟙 w₆ ≅ a₉ ≫ r₉) (d : Bm ⟶ W)
    (hLM : 𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ conj.inv ▷ a₁ ⊗≫ (P ≫ r) ◁ LM₁ ⊗≫ (P ◁ εM) ▷ (A₆ ≫ i) ⊗≫
        εL ▷ i ⊗≫ 𝟙 i = 𝟙 ((i ≫ i₁) ≫ a₁) ⊗≫ i ◁ K ⊗≫ 𝟙 i)
    (hZ : 𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ a₂ ◁ J₀.hom ⊗≫ RM ▷ r₉ ⊗≫
        (jP ≫ aP) ◁ η₉.inv ⊗≫ 𝟙 (jP ≫ aP) =
      𝟙 (a₂ ≫ j' ≫ jP ≫ aP) ⊗≫ u'.inv ▷ (jP ≫ aP) ⊗≫ 𝟙 (jP ≫ aP))
    (hk : kP.inv ▷ jP ⊗≫ 𝟙 (jP ≫ aT ≫ jP) =
      𝟙 (𝟙 k₁ ≫ jP) ⊗≫ jP ◁ uP.hom ⊗≫ 𝟙 (jP ≫ aT ≫ jP))
    (φ : Px ≫ b₀ ⟶ gt ≫ Qc ≫ g₅ ≫ ay) (ηy : 𝟙 p₆ ≅ ay ≫ Rx)
    (hφ : φ ▷ Rx ⊗≫ (gt ≫ Qc ≫ g₅) ◁ ηy.inv ⊗≫ 𝟙 (gt ≫ Qc ≫ g₅) =
      𝟙 ((Px ≫ b₀) ≫ Rx) ⊗≫ hX.hom)
    (τ : (P ≫ g ≫ a₆) ≫ g' ⟶ Θ) (mg : Θ ≫ Pc ⟶ W)
    (hd : 𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ (P ◁ hRm) ▷ Pc ⊗≫
        (P ≫ A₆ ≫ Bm) ◁ η₁.inv ⊗≫ εL ▷ Bm ⊗≫ d =
      𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ τ ▷ Pc ⊗≫ mg)
    (Z : g₅ ≫ r₉ ⟶ r₈ ≫ F₅) (Ji : Qc ≫ r₈ ⟶ jx ≫ i₆ ≫ F₄) (εx : ax ≫ jx ⟶ 𝟙 o₅)
    (hjoin : 𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z ⊗≫ ax ◁ Ji ▷ F₅ ⊗≫
        εx ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ F₄ ≫ F₅) =
      𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ RM₂ ▷ (g₅ ≫ r₉) ⊗≫ (i₆ ≫ F₄) ◁ n₉.inv ▷ r₉ ⊗≫
        (i₆ ≫ F₄ ≫ F₅) ◁ η₉.inv ⊗≫ 𝟙 (i₆ ≫ F₄ ≫ F₅))
    (nat : (i₂ ≫ bC ≫ a₇) ≫ gt ⟶ g' ≫ ic ≫ bx ≫ ax)
    (hnat : nat = 𝟙 _ ⊗≫ (i₂ ≫ bC) ◁ n₆ ⊗≫ (i₂ ◁ n₈) ▷ ax ⊗≫ n₁₀ ▷ (bx ≫ ax) ⊗≫
      𝟙 (g' ≫ ic ≫ bx ≫ ax))
    (E : ((i₁ ≫ bA ≫ a) ≫ b₀) ≫ j' ⟶ bb)
    (hE : E = 𝟙 (((i₁ ≫ bA ≫ a) ≫ b₀) ≫ j') ⊗≫ (i₁ ◁ R.inv) ▷ j' ⊗≫
      (i₁ ≫ a₁ ≫ bb) ◁ u'.inv ⊗≫ K ▷ bb ⊗≫ 𝟙 bb)
    (Φc : i ≫ bb ⟶ Bm ≫ ru ≫ bG ≫ aT)
    (hΦ : Φc = 𝟙 (i ≫ bb) ⊗≫ (i ≫ bb) ◁ kP.inv ⊗≫ hS₁.hom ▷ aT ⊗≫ 𝟙 (Bm ≫ ru ≫ bG ≫ aT))
    (splQ : Gy ⟶ Qc ≫ g₅ ≫ ay)
    (θ : (i ≫ i₁ ≫ bA ≫ a) ≫ b₀ ⟶ Θ ≫ (ic ≫ bx ≫ ax) ≫ Gy)
    (hθ : θ ⊗≫ (Θ ≫ ic ≫ bx ≫ ax) ◁ splQ ⊗≫ 𝟙 (Θ ≫ (ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) =
      𝟙 ((i ≫ i₁ ≫ bA ≫ a) ≫ b₀) ⊗≫ evalShuffle conj hS κ η₃ π n₇ LM n₅ εM ▷ b₀ ⊗≫
        ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ◁ φ ⊗≫ (P ≫ g ≫ a₆) ◁ nat ▷ (Qc ≫ g₅ ≫ ay) ⊗≫
        τ ▷ ((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ⊗≫
        𝟙 (Θ ≫ (ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay))
    (cmp : ((ic ≫ bx ≫ ax) ≫ Gy) ≫ j' ⟶ Pc ≫ ru ≫ bG ≫ aT)
    (hcmp : cmp ▷ (jP ≫ aP) =
      𝟙 ((((ic ≫ bx ≫ ax) ≫ Gy) ≫ j') ≫ jP ≫ aP) ⊗≫
        ((ic ≫ bx ≫ ax) ◁ splQ) ▷ (j' ≫ jP ≫ aP) ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
        ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc) ◁ Z ⊗≫ ((ic ≫ bx ≫ ax) ◁ Ji) ▷ F₅ ⊗≫
        ((ic ≫ bx) ◁ εx) ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫ (ic ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
        (ic ≫ i₇) ◁ hR ⊗≫ c₅ ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫ ((Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
        𝟙 ((Pc ≫ ru ≫ bG ≫ aT) ≫ jP ≫ aP)) :
    (i ◁ E ≫ Φc ≫ d ▷ (ru ≫ bG ≫ aT)) ▷ (jP ≫ aP) =
      (𝟙 (i ≫ ((i₁ ≫ bA ≫ a) ≫ b₀) ≫ j') ⊗≫ θ ▷ j' ⊗≫ Θ ◁ cmp ⊗≫ mg ▷ (ru ≫ bG ≫ aT) ⊗≫
        𝟙 (W ≫ ru ≫ bG ≫ aT)) ▷ (jP ≫ aP) := by
  let S := P ≫ g ≫ a₆
  let Q := Qc ≫ g₅ ≫ ay
  let N' := ic ≫ bx ≫ ax
  let mid : (S ≫ g') ≫ N' ≫ Q ≫ j' ≫ jP ≫ aP ⟶ (S ≫ g') ≫ Pc ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP :=
    𝟙 _ ⊗≫ (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
      (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ bx) ◁ (𝟙 (ax ≫ Qc ≫ g₅ ≫ r₉) ⊗≫ (ax ≫ Qc) ◁ Z ⊗≫
        ax ◁ Ji ▷ F₅ ⊗≫ εx ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫ 𝟙 (i₆ ≫ F₄ ≫ F₅)) ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ ic) ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
      (P ≫ g ≫ a₆ ≫ g' ≫ ic ≫ i₇) ◁ hR ⊗≫
      ((P ≫ g ≫ a₆ ≫ g') ◁ c₅) ▷ (a₀ ≫ bG ≫ aP) ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫
      ((P ≫ g ≫ a₆ ≫ g' ≫ Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫ 𝟙 _
  let post : N' ≫ Q ≫ j' ≫ jP ≫ aP ⟶ Pc ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP :=
    𝟙 _ ⊗≫ (ic ≫ bx ≫ ax ≫ Qc ≫ g₅ ≫ ay) ◁ J₀.hom ⊗≫
        ((ic ≫ bx ≫ ax ≫ Qc ≫ g₅) ◁ ηy.inv) ▷ r₉ ⊗≫
        (ic ≫ bx ≫ ax ≫ Qc) ◁ Z ⊗≫ ((ic ≫ bx ≫ ax) ◁ Ji) ▷ F₅ ⊗≫
        ((ic ≫ bx) ◁ εx) ▷ (i₆ ≫ F₄ ≫ F₅) ⊗≫ (ic ◁ N) ▷ (F₄ ≫ F₅) ⊗≫
        (ic ≫ i₇) ◁ hR ⊗≫ c₅ ▷ (a₀ ≫ bG ≫ aP) ⊗≫
        ((Pc ≫ ru) ◁ κ₅) ▷ (bG ≫ aP) ⊗≫ ((Pc ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫ 𝟙 _
  let head := evalShuffle conj hS κ η₃ π n₇ LM n₅ εM
  let d' : (P ≫ g ≫ a₆ ≫ g') ≫ Pc ⟶ W :=
    𝟙 ((P ≫ g ≫ a₆ ≫ g') ≫ Pc) ⊗≫ τ ▷ Pc ⊗≫ mg
  have hA := core_sideA R LM₁ RM hS₁ conj J₀ K εM εL u' uP kP η₉ d hLM hZ hk
  have hB := core_sideB hS κ η₃ π hX n₆ n₇ n₈ LM n₁₀ n₅ RM₂ n₉ N c₅ hR κ₅ hRm η₁ conj J₀ εM εL
    uP η₉ d d' φ ηy hφ hd
  have hAB := hA.trans ((congrArg (fun z => 𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
      conj.inv ▷ (bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫ (P ≫ r ≫ e ≫ bA ≫ a ≫ b₀) ◁ J₀.hom ⊗≫
      ((P ≫ r) ◁ z) ▷ r₉ ⊗≫ (P ◁ εM) ▷ (A₆ ≫ Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫
      εL ▷ (Bm ≫ ru ≫ bG ≫ aP ≫ a₉ ≫ r₉) ⊗≫ (Bm ≫ ru ≫ bG ≫ aP) ◁ η₉.inv ⊗≫
      ((Bm ≫ ru ≫ bG) ◁ uP.hom) ▷ aP ⊗≫
      d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP)) hshuffle).trans hB.symm)
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 (i ≫ i₁ ≫ bA ≫ a ≫ b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
        ((i ≫ i₁) ◁ R.inv) ▷ (j' ≫ jP ≫ aP) ⊗≫
        ((i ≫ i₁ ≫ a₁ ≫ bb) ◁ u'.inv) ▷ (jP ≫ aP) ⊗≫ (i ◁ K) ▷ (bb ≫ jP ≫ aP) ⊗≫
        ((i ≫ bb) ◁ kP.inv) ▷ (jP ≫ aP) ⊗≫ hS₁.hom ▷ (aT ≫ jP ≫ aP) ⊗≫
        d ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 (W ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP)) ⊗≫ 𝟙 _ := by
      rw [hE, hΦ]; bicategory
    _ = 𝟙 _ ⊗≫ head ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇) ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆) ◁ nat) ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
          mid ⊗≫ (τ ▷ Pc ⊗≫ mg) ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [hAB, hnat]
      dsimp only [mid, head, d']
      rw [hjoin]
      bicategory
    _ = 𝟙 _ ⊗≫ head ▷ (b₀ ≫ j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆ ≫ i₂ ≫ bC ≫ a₇) ◁ φ) ▷ (j' ≫ jP ≫ aP) ⊗≫
          ((P ≫ g ≫ a₆) ◁ nat) ▷ (Qc ≫ g₅ ≫ ay ≫ j' ≫ jP ≫ aP) ⊗≫
          ((S ≫ g') ◁ post ≫ τ ▷ (Pc ≫ ru ≫ bG ≫ aT ≫ jP ≫ aP)) ⊗≫
          mg ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      dsimp only [mid, post, S]; bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 ((i ≫ i₁ ≫ bA ≫ a) ≫ b₀) ⊗≫ head ▷ b₀ ⊗≫
          ((P ≫ g ≫ a₆) ≫ i₂ ≫ bC ≫ a₇) ◁ φ ⊗≫ (P ≫ g ≫ a₆) ◁ nat ▷ (Qc ≫ g₅ ≫ ay) ⊗≫
          τ ▷ ((ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay) ⊗≫
          𝟙 (Θ ≫ (ic ≫ bx ≫ ax) ≫ Qc ≫ g₅ ≫ ay)) ▷ (j' ≫ jP ≫ aP) ⊗≫
          Θ ◁ post ⊗≫ mg ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; dsimp only [S, N', Q]; bicategory
    _ = 𝟙 _ ⊗≫ θ ▷ (j' ≫ jP ≫ aP) ⊗≫ Θ ◁ (cmp ▷ (jP ≫ aP)) ⊗≫
          mg ▷ (ru ≫ bG ≫ aT ≫ jP ≫ aP) ⊗≫ 𝟙 _ := by
      rw [← hθ, hcmp]; dsimp only [post, N', Q]; bicategory
    _ = _ := by bicategory

end FarTopology.Fusion
