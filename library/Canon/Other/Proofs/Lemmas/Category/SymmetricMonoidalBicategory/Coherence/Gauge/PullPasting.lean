import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Transport
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# A factor pulled through a pair as a chain of structure cells

A pasting lemma about abstract atoms: a cell characterised behind a bracketing is a chain of
pentagons, naturality squares and cancellations.

## Main results

* `BicatSquare.map₂_regroup`: the image of a regrouping of a composite of four.
* `BicatSquare.pull_reading`: the chain.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

/-- The image of a regrouping of a composite of four. -/
theorem BicatSquare.map₂_regroup {B C : Type u} [Bicategory.{w, v} B] [Bicategory.{w, v} C]
    (F : B ⥤ᵖ C) {p q r s t : B} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) (k : s ⟶ t) :
    F.map₂ ((α_ f (g ≫ h) k).hom ≫ f ◁ (α_ g h k).hom) ≫ (F.mapComp f (g ≫ h ≫ k)).hom ≫
        F.map f ◁ ((F.mapComp g (h ≫ k)).hom ≫ F.map g ◁ (F.mapComp h k).hom) =
      (F.mapComp (f ≫ g ≫ h) k).hom ≫
        ((F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom) ▷ F.map k ≫
          (α_ _ _ _).hom ≫ F.map f ◁ (α_ _ _ _).hom := by
  simp

/-- A square pulled behind a chart, moved in front of it with cancelled faces. -/
theorem BicatSquare.pull_reading {B : Type u} [Bicategory.{w, v} B]
    {n₀ n₁ n₂ o q₀ o₁ o₂ o₃ o₄ x₀ p₁ p₂ p₃ v₁ v₂ : B}
    {e : n₁ ⟶ n₀} {e' : n₀ ⟶ n₁} (η₀ : 𝟙 n₁ ≅ e ≫ e') (ε₀ : e' ≫ e ≅ 𝟙 n₀)
    {t : n₀ ⟶ n₂} {l₂ : n₁ ⟶ o} {k₁ : o ⟶ q₀} {k₁' : q₀ ⟶ o} (ηk₁ : 𝟙 o ≅ k₁ ≫ k₁')
    {g₁ : n₂ ⟶ q₀} (mixed : e' ≫ l₂ ≫ k₁ ≅ t ≫ g₁)
    {r₁ : n₁ ⟶ o₁} {r₂ : o₁ ⟶ o₂} {r₃ : o₂ ⟶ o₃} {r₄ : o₃ ⟶ o₄}
    {l₃ : o ⟶ o₄} {l₄ : o₄ ⟶ v₁} {A : v₁ ⟶ v₂} (Φ : l₂ ≫ l₃ ⟶ r₁ ≫ r₂ ≫ r₃ ≫ r₄)
    {h₂ : o₃ ⟶ p₂} {u₃ : p₂ ⟶ v₂} (π₂ : r₄ ≫ l₄ ≫ A ≅ h₂ ≫ u₃)
    {h₁ : o₂ ⟶ p₁} {u₂ : p₁ ⟶ p₂} (anf : r₃ ≫ h₂ ≅ h₁ ≫ u₂)
    {g : p₁ ⟶ p₃} {g' : p₃ ⟶ p₁} (ηg : 𝟙 p₁ ≅ g ≫ g')
    {f : o₂ ⟶ o₁} (εf : r₂ ≫ f ≅ 𝟙 o₁)
    {k : o₁ ⟶ x₀} {k' : x₀ ⟶ o₁} (ηk : 𝟙 o₁ ≅ k ≫ k') (εk : k' ≫ k ≅ 𝟙 x₀)
    {t₂ : x₀ ⟶ p₃} (π₁ : f ≫ k ≫ t₂ ≅ h₁ ≫ g)
    {P₁ : n₀ ⟶ x₀} (ans : r₁ ≫ k ≅ e ≫ P₁)
    {S : n₂ ⟶ p₃} (J : P₁ ≫ t₂ ≅ t ≫ S)
    (pb : S ≫ g' ≫ u₂ ≫ u₃ ≅ g₁ ≫ (k₁' ≫ l₃ ≫ l₄) ≫ A)
    (h : (e ≫ t) ◁ pb.inv = 𝟙 ((e ≫ t) ≫ g₁ ≫ (k₁' ≫ l₃ ≫ l₄) ≫ A) ⊗≫
      e ◁ mixed.inv ▷ (k₁' ≫ l₃ ≫ l₄ ≫ A) ⊗≫ e ◁ e' ◁ l₂ ◁ ηk₁.inv ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
      η₀.inv ▷ (l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ Φ ▷ (l₄ ≫ A) ⊗≫ r₁ ◁ r₂ ◁ r₃ ◁ π₂.hom ⊗≫
      r₁ ◁ r₂ ◁ anf.hom ▷ u₃ ⊗≫ r₁ ◁ r₂ ◁ h₁ ◁ ηg.hom ▷ (u₂ ≫ u₃) ⊗≫
      r₁ ◁ r₂ ◁ π₁.inv ▷ (g' ≫ u₂ ≫ u₃) ⊗≫ r₁ ◁ εf.hom ▷ ((k ≫ t₂) ≫ g' ≫ u₂ ≫ u₃) ⊗≫
      ans.hom ▷ (t₂ ≫ g' ≫ u₂ ≫ u₃) ⊗≫ e ◁ J.hom ▷ (g' ≫ u₂ ≫ u₃) ⊗≫
      𝟙 ((e ≫ t) ≫ S ≫ g' ≫ u₂ ≫ u₃))
    (hz : ε₀.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η₀.inv = (λ_ e').hom ≫ (ρ_ e').inv)
    (hk : ηk.hom ▷ k ≫ (α_ k k' k).hom ≫ k ◁ εk.hom = (λ_ k).hom ≫ (ρ_ k).inv) :
    𝟙 (e' ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ e' ◁ Φ ▷ (l₄ ≫ A) ⊗≫ e' ◁ r₁ ◁ r₂ ◁ r₃ ◁ π₂.hom ⊗≫
        (𝟙 (e' ≫ r₁) ⊗≫ e' ◁ r₁ ◁ ηk.hom ⊗≫ e' ◁ ans.hom ▷ k' ⊗≫ ε₀.hom ▷ (P₁ ≫ k') ⊗≫
          𝟙 (P₁ ≫ k')) ▷ (r₂ ≫ r₃ ≫ h₂ ≫ u₃) ⊗≫
        P₁ ◁ k' ◁ r₂ ◁ anf.hom ▷ u₃ ⊗≫
        P₁ ◁ (𝟙 (k' ≫ r₂ ≫ h₁) ⊗≫ k' ◁ r₂ ◁ h₁ ◁ ηg.hom ⊗≫ k' ◁ r₂ ◁ π₁.inv ▷ g' ⊗≫
          k' ◁ εf.hom ▷ (k ≫ t₂ ≫ g') ⊗≫ εk.hom ▷ (t₂ ≫ g') ⊗≫ 𝟙 (t₂ ≫ g')) ▷ (u₂ ≫ u₃) ⊗≫
        𝟙 (P₁ ≫ t₂ ≫ g' ≫ u₂ ≫ u₃) =
      𝟙 (e' ≫ l₂ ≫ l₃ ≫ l₄ ≫ A) ⊗≫ e' ◁ l₂ ◁ ηk₁.hom ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
        mixed.hom ▷ (k₁' ≫ l₃ ≫ l₄ ≫ A) ⊗≫ t ◁ pb.inv ⊗≫ J.inv ▷ (g' ≫ u₂ ≫ u₃) ⊗≫
        𝟙 (P₁ ≫ t₂ ≫ g' ≫ u₂ ≫ u₃) := by
  let V := g' ≫ u₂ ≫ u₃
  let Z := g₁ ≫ (k₁' ≫ l₃ ≫ l₄) ≫ A
  let W := l₂ ≫ l₃ ≫ l₄ ≫ A
  let pre := 𝟙 (e' ≫ W) ⊗≫ e' ◁ l₂ ◁ ηk₁.hom ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
    mixed.hom ▷ (k₁' ≫ l₃ ≫ l₄ ≫ A) ⊗≫ 𝟙 (t ≫ Z)
  let head := 𝟙 W ⊗≫ Φ ▷ (l₄ ≫ A) ⊗≫ r₁ ◁ r₂ ◁ r₃ ◁ π₂.hom ⊗≫ 𝟙 ((r₁ ≫ r₂ ≫ r₃ ≫ h₂) ≫ u₃)
  let R := 𝟙 (r₂ ≫ r₃ ≫ h₂ ≫ u₃) ⊗≫ r₂ ◁ anf.hom ▷ u₃ ⊗≫ r₂ ◁ h₁ ◁ ηg.hom ▷ (u₂ ≫ u₃) ⊗≫
      r₂ ◁ π₁.inv ▷ V ⊗≫ εf.hom ▷ (k ≫ t₂ ≫ V) ⊗≫ 𝟙 (k ≫ t₂ ≫ V)
  symm
  calc
    _ = pre ⊗≫ t ◁ pb.inv ⊗≫ (ε₀.inv ≫ ε₀.hom) ▷ (t ≫ S ≫ V) ⊗≫ J.inv ▷ V ⊗≫
          𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [Iso.inv_hom_id]; dsimp only [pre, V, Z, W]; bicategory
    _ = pre ⊗≫ (𝟙 n₀ ◁ (t ◁ pb.inv) ≫ ε₀.inv ▷ (t ≫ S ≫ V)) ⊗≫
          ε₀.hom ▷ (t ≫ S ≫ V) ⊗≫ J.inv ▷ V ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      dsimp only [pre, V, Z, W]; bicategory
    _ = pre ⊗≫ ε₀.inv ▷ (t ≫ Z) ⊗≫ e' ◁ ((e ≫ t) ◁ pb.inv) ⊗≫
          ε₀.hom ▷ (t ≫ S ≫ V) ⊗≫ J.inv ▷ V ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [whisker_exchange]; dsimp only [pre, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫
          (𝟙 n₀ ◁ (𝟙 (e' ≫ W) ⊗≫ e' ◁ l₂ ◁ ηk₁.hom ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
              mixed.hom ▷ (k₁' ≫ l₃ ≫ l₄ ≫ A) ⊗≫ 𝟙 (t ≫ Z)) ≫ ε₀.inv ▷ (t ≫ Z)) ⊗≫
          e' ◁ e ◁ mixed.inv ▷ (k₁' ≫ l₃ ≫ l₄ ≫ A) ⊗≫
          e' ◁ e ◁ e' ◁ l₂ ◁ ηk₁.inv ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
          e' ◁ η₀.inv ▷ W ⊗≫ e' ◁ head ⊗≫ e' ◁ r₁ ◁ R ⊗≫
          e' ◁ ans.hom ▷ (t₂ ≫ V) ⊗≫
          ((e' ≫ e) ◁ (J.hom ▷ V ≫ (α_ t S V).hom) ≫ ε₀.hom ▷ (t ≫ S ≫ V)) ⊗≫
          J.inv ▷ V ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [h]; dsimp only [pre, head, R, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫ ε₀.inv ▷ (e' ≫ W) ⊗≫
          (e' ≫ e ≫ e' ≫ l₂) ◁ ηk₁.hom ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
          (e' ≫ e) ◁ (mixed.hom ≫ mixed.inv) ▷ (k₁' ≫ l₃ ≫ l₄ ≫ A) ⊗≫
          (e' ≫ e ≫ e' ≫ l₂) ◁ ηk₁.inv ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
          e' ◁ η₀.inv ▷ W ⊗≫ e' ◁ head ⊗≫ e' ◁ r₁ ◁ R ⊗≫
          e' ◁ ans.hom ▷ (t₂ ≫ V) ⊗≫
          ε₀.hom ▷ (P₁ ≫ t₂ ≫ V) ⊗≫ (J.hom ≫ J.inv) ▷ V ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [whisker_exchange (f := 𝟙 n₀), whisker_exchange]; dsimp only [head, R, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫ ε₀.inv ▷ (e' ≫ W) ⊗≫
          (e' ≫ e ≫ e' ≫ l₂) ◁ (ηk₁.hom ≫ ηk₁.inv) ▷ (l₃ ≫ l₄ ≫ A) ⊗≫
          e' ◁ η₀.inv ▷ W ⊗≫ e' ◁ head ⊗≫ e' ◁ r₁ ◁ R ⊗≫
          e' ◁ ans.hom ▷ (t₂ ≫ V) ⊗≫ ε₀.hom ▷ (P₁ ≫ t₂ ≫ V) ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id J]; dsimp only [head, R, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫ (ε₀.inv ▷ e' ≫ (α_ e' e e').hom ≫ e' ◁ η₀.inv) ▷ W ⊗≫
          e' ◁ head ⊗≫ e' ◁ r₁ ◁ R ⊗≫
          e' ◁ ans.hom ▷ (t₂ ≫ V) ⊗≫ ε₀.hom ▷ (P₁ ≫ t₂ ≫ V) ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [Iso.hom_inv_id]; dsimp only [head, R, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫ e' ◁ head ⊗≫ e' ◁ r₁ ◁ R ⊗≫
          e' ◁ r₁ ◁ (ηk.hom ▷ k ≫ (α_ k k' k).hom ≫ k ◁ εk.hom) ▷ (t₂ ≫ V) ⊗≫
          e' ◁ ans.hom ▷ (t₂ ≫ V) ⊗≫ ε₀.hom ▷ (P₁ ≫ t₂ ≫ V) ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [hz, hk]; dsimp only [head, R, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫ e' ◁ head ⊗≫ e' ◁ r₁ ◁ R ⊗≫ e' ◁ r₁ ◁ ηk.hom ▷ (k ≫ t₂ ≫ V) ⊗≫
          (((e' ≫ r₁) ≫ k) ◁ (εk.hom ▷ (t₂ ≫ V) ≫ (λ_ (t₂ ≫ V)).hom) ≫
            (𝟙 ((e' ≫ r₁) ≫ k) ⊗≫ e' ◁ ans.hom ⊗≫ ε₀.hom ▷ P₁ ⊗≫ 𝟙 P₁) ▷ (t₂ ≫ V)) := by
      dsimp only [head, R, V, Z, W]; bicategory
    _ = 𝟙 (e' ≫ W) ⊗≫ e' ◁ head ⊗≫
          ((e' ≫ r₁) ◁ R ≫ (𝟙 (e' ≫ r₁) ⊗≫ e' ◁ r₁ ◁ ηk.hom ⊗≫ e' ◁ ans.hom ▷ k' ⊗≫
            ε₀.hom ▷ (P₁ ≫ k') ⊗≫ 𝟙 (P₁ ≫ k')) ▷ (k ≫ t₂ ≫ V)) ⊗≫
          P₁ ◁ εk.hom ▷ (t₂ ≫ V) ⊗≫ 𝟙 (P₁ ≫ t₂ ≫ V) := by
      rw [whisker_exchange]; dsimp only [head, R, V, Z, W]; bicategory
    _ = _ := by
      rw [whisker_exchange]; dsimp only [head, R, V, Z, W]; bicategory

end Canon
