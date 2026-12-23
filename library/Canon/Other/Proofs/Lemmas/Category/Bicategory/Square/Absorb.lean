import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.TransportNatural

/-!
# The braid relation for absorptions

Three insertions absorb two exchanges of neighbouring insertions. When the interchange of the
insertions carries the absorption of the first exchange behind them and an insertion passes the
absorption of the second, the absorptions satisfy the braid relation.

## Main results

* `braid_absorb`: the braid relation from the interchange and the passage.
* `braid_absorb_of_passage`: the same for exchanges changed along invertible 2-cells, with the
  passage given by compatible pastings of squares.
-/

namespace Canon.BicatSquare

open CategoryTheory Bicategory

universe w v u

/-- Absorptions satisfy the braid relation. -/
theorem braid_absorb {B : Type u} [Bicategory.{w, v} B] {X X₀ X₁ X₂ X₃ : B} (P : X ⟶ X₀)
    {e₀ : X₀ ⟶ X₁} {e₁ g₀ : X₁ ⟶ X₂} {e₂ g₁ : X₂ ⟶ X₃} {B₀ : X₂ ⟶ X₂} {B₁ K : X₃ ⟶ X₃}
    (S₀ : e₀ ≫ e₁ ≅ e₀ ≫ g₀) (R₀ : g₀ ≫ B₀ ≅ e₁) (S₁ : e₁ ≫ e₂ ≅ e₁ ≫ g₁)
    (R₁ : g₁ ≫ B₁ ≅ e₂) (N : B₀ ≫ e₂ ≅ e₂ ≫ K) (τ₀ : e₀ ≫ e₁ ≫ B₀ ≅ e₀ ≫ e₁)
    (τ₁ : e₁ ≫ e₂ ≫ B₁ ≅ e₁ ≫ e₂) (U : g₀ ≫ g₁ ≫ K ≅ g₀ ≫ g₁)
    (θ : (B₁ ≫ K) ≫ B₁ ≅ K ≫ B₁ ≫ K)
    (hτ₀ : τ₀.hom = (α_ _ _ _).inv ≫ S₀.hom ▷ B₀ ≫ (α_ _ _ _).hom ≫ e₀ ◁ R₀.hom)
    (hτ₁ : τ₁.hom = (α_ _ _ _).inv ≫ S₁.hom ▷ B₁ ≫ (α_ _ _ _).hom ≫ e₁ ◁ R₁.hom)
    (hnat : 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫ τ₀.hom ▷ e₂ ⊗≫ e₀ ◁ S₁.hom ⊗≫
        S₀.hom ▷ g₁ ⊗≫ 𝟙 (e₀ ≫ g₀ ≫ g₁) =
      𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ S₁.hom ▷ K ⊗≫ S₀.hom ▷ (g₁ ≫ K) ⊗≫ e₀ ◁ U.hom ⊗≫
        𝟙 (e₀ ≫ g₀ ≫ g₁))
    (hpass : 𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ U.hom ▷ (B₁ ≫ K) ⊗≫ g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫
        R₀.hom ▷ e₂ ⊗≫
        𝟙 (e₁ ≫ e₂) =
      𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ g₀ ◁ g₁ ◁ θ.inv ⊗≫ g₀ ◁ R₁.hom ▷ (K ≫ B₁) ⊗≫
        g₀ ◁ N.inv ▷ B₁ ⊗≫ R₀.hom ▷ (e₂ ≫ B₁) ⊗≫ τ₁.hom ⊗≫ 𝟙 (e₁ ≫ e₂)) :
    𝟙 (P ≫ e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K ≫ B₁) ⊗≫ P ◁ e₀ ◁ e₁ ◁ e₂ ◁ ((α_ _ _ _).inv ≫ θ.hom) ⊗≫
        P ◁ e₀ ◁ e₁ ◁ N.inv ▷ (B₁ ≫ K) ⊗≫ P ◁ τ₀.hom ▷ (e₂ ≫ B₁ ≫ K) ⊗≫
        P ◁ e₀ ◁ τ₁.hom ▷ K ⊗≫ P ◁ e₀ ◁ e₁ ◁ N.inv ⊗≫ P ◁ τ₀.hom ▷ e₂ ⊗≫
        𝟙 (P ≫ e₀ ≫ e₁ ≫ e₂) =
      𝟙 _ ⊗≫ P ◁ e₀ ◁ τ₁.hom ▷ (K ≫ B₁) ⊗≫ P ◁ e₀ ◁ e₁ ◁ N.inv ▷ B₁ ⊗≫
        P ◁ τ₀.hom ▷ (e₂ ≫ B₁) ⊗≫ P ◁ e₀ ◁ τ₁.hom ⊗≫ 𝟙 _ := by
  have hC : 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K) ⊗≫ e₀ ◁ τ₁.hom ▷ K ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫
        τ₀.hom ▷ e₂ ⊗≫ 𝟙 (e₀ ≫ e₁ ≫ e₂) =
      𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K) ⊗≫ e₀ ◁ S₁.hom ▷ (B₁ ≫ K) ⊗≫ S₀.hom ▷ (g₁ ≫ B₁ ≫ K) ⊗≫
        e₀ ◁ g₀ ◁ (R₁.hom ▷ K) ⊗≫ e₀ ◁ g₀ ◁ N.inv ⊗≫ e₀ ◁ R₀.hom ▷ e₂ ⊗≫
        𝟙 (e₀ ≫ e₁ ≫ e₂) := by
    rw [hτ₀, hτ₁]
    calc
      _ = 𝟙 _ ⊗≫ e₀ ◁ S₁.hom ▷ (B₁ ≫ K) ⊗≫
            ((e₀ ≫ e₁) ◁ (𝟙 (g₁ ≫ B₁ ≫ K) ⊗≫ R₁.hom ▷ K ⊗≫ N.inv) ≫ S₀.hom ▷ (B₀ ≫ e₂)) ⊗≫
            e₀ ◁ R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ P ◁ e₀ ◁ e₁ ◁ e₂ ◁ ((α_ _ _ _).inv ≫ θ.hom) ⊗≫
          P ◁ (𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫ τ₀.hom ▷ e₂ ⊗≫
            𝟙 (e₀ ≫ e₁ ≫ e₂)) ▷ (B₁ ≫ K) ⊗≫
          P ◁ (𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K) ⊗≫ e₀ ◁ τ₁.hom ▷ K ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫ τ₀.hom ▷ e₂ ⊗≫
            𝟙 (e₀ ≫ e₁ ≫ e₂)) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ e₀ ◁ e₁ ◁ e₂ ◁ ((α_ _ _ _).inv ≫ θ.hom) ⊗≫
          P ◁ (𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫ τ₀.hom ▷ e₂ ⊗≫
            e₀ ◁ S₁.hom ⊗≫ S₀.hom ▷ g₁ ⊗≫
            𝟙 (e₀ ≫ g₀ ≫ g₁)) ▷
            (B₁ ≫ K) ⊗≫
          P ◁ e₀ ◁ g₀ ◁ (R₁.hom ▷ K) ⊗≫ P ◁ e₀ ◁ g₀ ◁ N.inv ⊗≫ P ◁ e₀ ◁ R₀.hom ▷ e₂ ⊗≫
          𝟙 _ := by rw [hC]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ ((e₀ ≫ e₁ ≫ e₂) ◁ ((α_ _ _ _).inv ≫ θ.hom) ≫
            (e₀ ◁ S₁.hom ⊗≫ S₀.hom ▷ g₁) ▷ (K ≫ B₁ ≫ K)) ⊗≫
          P ◁ e₀ ◁ (𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ U.hom ▷ (B₁ ≫ K) ⊗≫ g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫
            R₀.hom ▷ e₂ ⊗≫ 𝟙 (e₁ ≫ e₂)) ⊗≫ 𝟙 _ := by rw [hnat]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (e₀ ◁ S₁.hom ⊗≫ S₀.hom ▷ g₁) ▷ (B₁ ≫ K ≫ B₁) ⊗≫
          P ◁ e₀ ◁ g₀ ◁ g₁ ◁ ((α_ _ _ _).inv ≫ (θ.hom ≫ θ.inv)) ⊗≫
          P ◁ e₀ ◁ (g₀ ◁ R₁.hom ▷ (K ≫ B₁) ⊗≫ g₀ ◁ N.inv ▷ B₁ ⊗≫ R₀.hom ▷ (e₂ ≫ B₁) ⊗≫
            τ₁.hom) ⊗≫ 𝟙 _ := by rw [hpass, whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K) ⊗≫ e₀ ◁ S₁.hom ▷ (B₁ ≫ K) ⊗≫
            S₀.hom ▷ (g₁ ≫ B₁ ≫ K) ⊗≫ e₀ ◁ g₀ ◁ (R₁.hom ▷ K) ⊗≫ e₀ ◁ g₀ ◁ N.inv ⊗≫
            e₀ ◁ R₀.hom ▷ e₂ ⊗≫ 𝟙 (e₀ ≫ e₁ ≫ e₂)) ▷ B₁ ⊗≫
          P ◁ e₀ ◁ τ₁.hom ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← hC]; bicategory

/-- The interchange with an absorption, read behind it. -/
theorem interchange_absorb {B : Type u} [Bicategory.{w, v} B] {X₀ X₁ X₂ X₃ : B}
    {e₀ : X₀ ⟶ X₁} {e₁ g₀ : X₁ ⟶ X₂} {e₂ g₁ : X₂ ⟶ X₃} {B₀ : X₂ ⟶ X₂} {K : X₃ ⟶ X₃}
    {W₁ : X₂ ⟶ X₃} {W W' : X₁ ⟶ X₃} (S₀ : e₀ ≫ e₁ ≅ e₀ ≫ g₀) (S₁ : e₁ ≫ e₂ ≅ e₁ ≫ g₁)
    (N : B₀ ≫ e₂ ≅ e₂ ≫ K) (τ₀ : e₀ ≫ e₁ ≫ B₀ ≅ e₀ ≫ e₁) (q₁ : g₁ ≫ K ≅ W₁)
    (q : g₀ ≫ g₁ ≅ W) (q' : g₀ ≫ W₁ ≅ W') (T : W' ≅ W)
    (S₁' : (e₁ ≫ B₀) ≫ e₂ ≅ e₁ ≫ W₁) (Sh : (e₀ ≫ e₁ ≫ B₀) ≫ e₂ ≅ e₀ ≫ W')
    (Sh' : (e₀ ≫ e₁) ≫ e₂ ≅ e₀ ≫ W)
    (hS₁' : S₁'.hom = (α_ _ _ _).hom ≫ e₁ ◁ N.hom ≫ (α_ _ _ _).inv ≫ S₁.hom ▷ K ≫
      (α_ _ _ _).hom ≫ e₁ ◁ q₁.hom)
    (hSh : Sh.hom = (α_ _ _ _).hom ≫ e₀ ◁ S₁'.hom ≫ (α_ _ _ _).inv ≫ S₀.hom ▷ W₁ ≫
      (α_ _ _ _).hom ≫ e₀ ◁ q'.hom)
    (hSh' : Sh'.hom = (α_ _ _ _).hom ≫ e₀ ◁ S₁.hom ≫ (α_ _ _ _).inv ≫ S₀.hom ▷ g₁ ≫
      (α_ _ _ _).hom ≫ e₀ ◁ q.hom)
    (H : τ₀.hom ▷ e₂ ≫ Sh'.hom = Sh.hom ≫ e₀ ◁ T.hom) :
    𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫ τ₀.hom ▷ e₂ ⊗≫ e₀ ◁ S₁.hom ⊗≫
        S₀.hom ▷ g₁ ⊗≫ 𝟙 (e₀ ≫ g₀ ≫ g₁) =
      𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ S₁.hom ▷ K ⊗≫ S₀.hom ▷ (g₁ ≫ K) ⊗≫
        e₀ ◁ (whiskerLeftIso g₀ q₁ ≪≫ q' ≪≫ T ≪≫ q.symm).hom ⊗≫ 𝟙 (e₀ ≫ g₀ ≫ g₁) := by
  calc
    _ = 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫ τ₀.hom ▷ e₂ ⊗≫ e₀ ◁ S₁.hom ⊗≫
          S₀.hom ▷ g₁ ⊗≫ e₀ ◁ (q.hom ≫ q.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ N.inv ⊗≫
          (τ₀.hom ▷ e₂ ≫ Sh'.hom) ⊗≫ e₀ ◁ q.inv ⊗≫ 𝟙 _ := by rw [hSh']; bicategory
    _ = 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ (N.inv ≫ N.hom) ⊗≫ e₀ ◁ S₁.hom ▷ K ⊗≫
          ((e₀ ≫ e₁) ◁ q₁.hom ≫ S₀.hom ▷ W₁) ⊗≫ e₀ ◁ q'.hom ⊗≫ e₀ ◁ T.hom ⊗≫
          e₀ ◁ q.inv ⊗≫ 𝟙 _ := by rw [H, hSh, hS₁']; bicategory
    _ = _ := by
      rw [whisker_exchange, Iso.inv_hom_id]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
      bicategory

/-- A factor passing an absorption, read behind it. -/
theorem passage_absorb {B : Type u} [Bicategory.{w, v} B] {X₁ X₂ X₃ : B}
    {e₁ g₀ : X₁ ⟶ X₂} {e₂ g₁ : X₂ ⟶ X₃} {B₀ : X₂ ⟶ X₂} {B₁ K : X₃ ⟶ X₃}
    (R₀ : g₀ ≫ B₀ ≅ e₁) (R₁ : g₁ ≫ B₁ ≅ e₂) (N : B₀ ≫ e₂ ≅ e₂ ≫ K)
    (τ₁ : e₁ ≫ e₂ ≫ B₁ ≅ e₁ ≫ e₂) (U : g₀ ≫ g₁ ≫ K ≅ g₀ ≫ g₁)
    (θ : (B₁ ≫ K) ≫ B₁ ≅ K ≫ B₁ ≫ K) (Q₁ : 𝟙 X₁ ≫ e₁ ≅ g₀ ≫ B₀)
    (Q₂ : B₀ ≫ e₂ ≅ g₁ ≫ B₁ ≫ K) (hQ₁ : Q₁.hom = (λ_ e₁).hom ≫ R₀.inv)
    (hQ₂ : Q₂.hom = N.hom ≫ R₁.inv ▷ K ≫ (α_ _ _ _).hom)
    (H : 𝟙 X₁ ◁ τ₁.hom ≫ (α_ _ _ _).inv ≫ Q₁.hom ▷ e₂ ≫ (α_ _ _ _).hom ≫ g₀ ◁ Q₂.hom ≫
        (α_ _ _ _).inv =
      ((α_ _ _ _).inv ≫ Q₁.hom ▷ (e₂ ≫ B₁) ≫ (α_ _ _ _).hom ≫
        g₀ ◁ ((α_ _ _ _).inv ≫ Q₂.hom ▷ B₁ ≫ (α_ _ _ _).hom ≫ g₁ ◁ θ.hom ≫ (α_ _ _ _).inv) ≫
        (α_ _ _ _).inv) ≫ U.hom ▷ (B₁ ≫ K)) :
    𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ U.hom ▷ (B₁ ≫ K) ⊗≫ g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫
        R₀.hom ▷ e₂ ⊗≫ 𝟙 (e₁ ≫ e₂) =
      𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ g₀ ◁ g₁ ◁ θ.inv ⊗≫ g₀ ◁ R₁.hom ▷ (K ≫ B₁) ⊗≫
        g₀ ◁ N.inv ▷ B₁ ⊗≫ R₀.hom ▷ (e₂ ≫ B₁) ⊗≫ τ₁.hom ⊗≫ 𝟙 (e₁ ≫ e₂) := by
  let X := 𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ g₀ ◁ g₁ ◁ θ.inv ⊗≫ g₀ ◁ R₁.hom ▷ (K ≫ B₁) ⊗≫
    g₀ ◁ N.inv ▷ B₁ ⊗≫ R₀.hom ▷ (e₂ ≫ B₁) ⊗≫ 𝟙 (e₁ ≫ e₂ ≫ B₁)
  let Y := 𝟙 (g₀ ≫ g₁ ≫ B₁ ≫ K) ⊗≫ g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫ R₀.hom ▷ e₂ ⊗≫ 𝟙 (e₁ ≫ e₂)
  rw [hQ₁, hQ₂] at H
  calc
    _ = 𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ (g₀ ◁ g₁ ◁ (θ.inv ≫ θ.hom)) ⊗≫ U.hom ▷ (B₁ ≫ K) ⊗≫
          g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫ R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ g₀ ◁ g₁ ◁ θ.inv ⊗≫
          g₀ ◁ (R₁.hom ≫ R₁.inv) ▷ (K ≫ B₁) ⊗≫ g₀ ◁ g₁ ◁ θ.hom ⊗≫ U.hom ▷ (B₁ ≫ K) ⊗≫
          g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫ R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ g₀ ◁ g₁ ◁ θ.inv ⊗≫ g₀ ◁ R₁.hom ▷ (K ≫ B₁) ⊗≫
          g₀ ◁ (N.inv ≫ N.hom) ▷ B₁ ⊗≫ g₀ ◁ R₁.inv ▷ (K ≫ B₁) ⊗≫ g₀ ◁ g₁ ◁ θ.hom ⊗≫
          U.hom ▷ (B₁ ≫ K) ⊗≫
          g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫ R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (g₀ ≫ g₁ ≫ K ≫ B₁ ≫ K) ⊗≫ g₀ ◁ g₁ ◁ θ.inv ⊗≫ g₀ ◁ R₁.hom ▷ (K ≫ B₁) ⊗≫
          g₀ ◁ N.inv ▷ B₁ ⊗≫ (R₀.hom ≫ R₀.inv) ▷ (e₂ ≫ B₁) ⊗≫
          g₀ ◁ N.hom ▷ B₁ ⊗≫ g₀ ◁ R₁.inv ▷ (K ≫ B₁) ⊗≫ g₀ ◁ g₁ ◁ θ.hom ⊗≫
          U.hom ▷ (B₁ ≫ K) ⊗≫
          g₀ ◁ R₁.hom ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫ R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ X ⊗≫ (((α_ (𝟙 X₁) e₁ (e₂ ≫ B₁)).inv ≫
            ((λ_ e₁).hom ≫ R₀.inv) ▷ (e₂ ≫ B₁) ≫ (α_ _ _ _).hom ≫
            g₀ ◁ ((α_ _ _ _).inv ≫ (N.hom ≫ R₁.inv ▷ K ≫ (α_ _ _ _).hom) ▷ B₁ ≫
              (α_ _ _ _).hom ≫ g₁ ◁ θ.hom ≫ (α_ _ _ _).inv) ≫
            (α_ _ _ _).inv) ≫ U.hom ▷ (B₁ ≫ K)) ⊗≫ Y ⊗≫ 𝟙 _ := by
      dsimp only [X, Y]; bicategory
    _ = 𝟙 _ ⊗≫ X ⊗≫ τ₁.hom ⊗≫ R₀.inv ▷ e₂ ⊗≫ g₀ ◁ N.hom ⊗≫
          g₀ ◁ (R₁.inv ≫ R₁.hom) ▷ K ⊗≫ g₀ ◁ N.inv ⊗≫ R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by
      rw [← H]; dsimp only [Y]; bicategory
    _ = 𝟙 _ ⊗≫ X ⊗≫ τ₁.hom ⊗≫ R₀.inv ▷ e₂ ⊗≫ g₀ ◁ (N.hom ≫ N.inv) ⊗≫
          R₀.hom ▷ e₂ ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ X ⊗≫ τ₁.hom ⊗≫ (R₀.inv ≫ R₀.hom) ▷ e₂ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; dsimp only [X]; bicategory

/-- The braid relation for absorptions, along changed exchanges, from compatible passages. -/
theorem braid_absorb_of_passage {B : Type u} [Bicategory.{w, v} B] {X X₀ X₁ X₂ X₃ : B}
    (P₀ : X ⟶ X₀) {e₀ : X₀ ⟶ X₁} {e₁ g₀ : X₁ ⟶ X₂} {e₂ g₁ : X₂ ⟶ X₃} {B₀ s₀ : X₂ ⟶ X₂}
    {B₁ s₁ K k₀ w gA : X₃ ⟶ X₃} {t : X₁ ⟶ X₁} {t₁ : X₂ ⟶ X₂}
    (S₀ : e₀ ≫ e₁ ≅ e₀ ≫ g₀) (R₀' : g₀ ≫ s₀ ≅ e₁) (S₁ : e₁ ≫ e₂ ≅ e₁ ≫ g₁)
    (R₁' : g₁ ≫ s₁ ≅ e₂) (σ₀ : s₀ ≅ B₀) (σ₁ : s₁ ≅ B₁) (κA : w ≅ k₀) (κ₀ : k₀ ≅ K)
    (N₀ : BicatSquare e₂ e₂ s₀ k₀) (N : B₀ ≫ e₂ ≅ e₂ ≫ K)
    (τ₀ : e₀ ≫ e₁ ≫ s₀ ≅ e₀ ≫ e₁) (τ₁ : e₁ ≫ e₂ ≫ s₁ ≅ e₁ ≫ e₂)
    (U : g₀ ≫ g₁ ≫ w ≅ g₀ ≫ g₁) (i : t ≅ 𝟙 X₁) (i₁ : t₁ ≅ 𝟙 X₂) (rg : gA ≅ s₁ ≫ k₀)
    (P : BicatSquare g₀ e₁ t s₀) (P₁ : BicatSquare g₁ e₂ t₁ s₁) (A : BicatSquare g₁ e₂ s₀ gA)
    (W : BicatSquare w s₁ gA gA)
    (hτ₀ : τ₀.hom = (α_ _ _ _).inv ≫ S₀.hom ▷ s₀ ≫ (α_ _ _ _).hom ≫ e₀ ◁ R₀'.hom)
    (hτ₁ : τ₁.hom = (α_ _ _ _).inv ≫ S₁.hom ▷ s₁ ≫ (α_ _ _ _).hom ≫ e₁ ◁ R₁'.hom)
    (hN : IsNatural N₀ (N : BicatSquare e₂ e₂ B₀ K) σ₀.hom κ₀.hom)
    (hP : P.hom = i.hom ▷ e₁ ≫ (λ_ e₁).hom ≫ R₀'.inv)
    (hP₁ : P₁.hom = i₁.hom ▷ e₂ ≫ (λ_ e₂).hom ≫ R₁'.inv)
    (hA : A = changeSides (whiskerRightIso i₁ s₀ ≪≫ λ_ s₀) rg.symm (comp P₁ N₀))
    {W₁ : X₂ ⟶ X₃} {W₂ W₂' : X₁ ⟶ X₃} (q₁ : g₁ ≫ k₀ ≅ W₁) (q : g₀ ≫ g₁ ≅ W₂)
    (q' : g₀ ≫ W₁ ≅ W₂') (T : W₂' ≅ W₂) (S₁' : (e₁ ≫ s₀) ≫ e₂ ≅ e₁ ≫ W₁)
    (Sh : (e₀ ≫ e₁ ≫ s₀) ≫ e₂ ≅ e₀ ≫ W₂') (Sh' : (e₀ ≫ e₁) ≫ e₂ ≅ e₀ ≫ W₂)
    (hS₁' : S₁'.hom = (α_ _ _ _).hom ≫ e₁ ◁ N₀.hom ≫ (α_ _ _ _).inv ≫ S₁.hom ▷ k₀ ≫
      (α_ _ _ _).hom ≫ e₁ ◁ q₁.hom)
    (hSh : Sh.hom = (α_ _ _ _).hom ≫ e₀ ◁ S₁'.hom ≫ (α_ _ _ _).inv ≫ S₀.hom ▷ W₁ ≫
      (α_ _ _ _).hom ≫ e₀ ◁ q'.hom)
    (hSh' : Sh'.hom = (α_ _ _ _).hom ≫ e₀ ◁ S₁.hom ≫ (α_ _ _ _).inv ≫ S₀.hom ▷ g₁ ≫
      (α_ _ _ _).hom ≫ e₀ ◁ q.hom)
    (hT : τ₀.hom ▷ e₂ ≫ Sh'.hom = Sh.hom ≫ e₀ ◁ T.hom)
    (hU : whiskerLeftIso g₀ (whiskerLeftIso g₁ κA.symm) ≪≫ U =
      whiskerLeftIso g₀ q₁ ≪≫ q' ≪≫ T ≪≫ q.symm)
    (H : IsCompatible (paste P (paste A W)) (paste P A) U τ₁) :
    let τ₀' := whiskerLeftIso e₀ (whiskerLeftIso e₁ σ₀.symm) ≪≫ τ₀
    let τ₁' := whiskerLeftIso e₁ (whiskerLeftIso e₂ σ₁.symm) ≪≫ τ₁
    let r := rg ≪≫ whiskerRightIso σ₁ k₀ ≪≫ whiskerLeftIso B₁ κ₀
    let θ : (B₁ ≫ K) ≫ B₁ ≅ K ≫ B₁ ≫ K := changeSides r r
      (whiskerLeftIso gA σ₁.symm ≪≫ W ≪≫ whiskerRightIso (κA ≪≫ κ₀) gA)
    𝟙 (P₀ ≫ e₀ ≫ e₁ ≫ e₂ ≫ B₁ ≫ K ≫ B₁) ⊗≫ P₀ ◁ e₀ ◁ e₁ ◁ e₂ ◁ ((α_ _ _ _).inv ≫ θ.hom) ⊗≫
        P₀ ◁ e₀ ◁ e₁ ◁ N.inv ▷ (B₁ ≫ K) ⊗≫ P₀ ◁ τ₀'.hom ▷ (e₂ ≫ B₁ ≫ K) ⊗≫
        P₀ ◁ e₀ ◁ τ₁'.hom ▷ K ⊗≫ P₀ ◁ e₀ ◁ e₁ ◁ N.inv ⊗≫ P₀ ◁ τ₀'.hom ▷ e₂ ⊗≫
        𝟙 (P₀ ≫ e₀ ≫ e₁ ≫ e₂) =
      𝟙 _ ⊗≫ P₀ ◁ e₀ ◁ τ₁'.hom ▷ (K ≫ B₁) ⊗≫ P₀ ◁ e₀ ◁ e₁ ◁ N.inv ▷ B₁ ⊗≫
        P₀ ◁ τ₀'.hom ▷ (e₂ ≫ B₁) ⊗≫ P₀ ◁ e₀ ◁ τ₁'.hom ⊗≫ 𝟙 _ := by
  intro τ₀' τ₁' r θ
  have hnat := interchange_absorb S₀ S₁ N₀ τ₀ q₁ q q' T S₁' Sh Sh' hS₁' hSh hSh' hT
  rw [← hU] at hnat
  have hN' : N.inv ≫ σ₀.inv ▷ e₂ = e₂ ◁ κ₀.inv ≫ N₀.inv := by
    simp only [IsNatural] at hN
    rw [← cancel_epi N.hom, Iso.hom_inv_id_assoc, ← cancel_epi (σ₀.hom ▷ e₂), reassoc_of% hN]
    simp
  refine braid_absorb P₀ S₀ (whiskerLeftIso g₀ σ₀.symm ≪≫ R₀') S₁
    (whiskerLeftIso g₁ σ₁.symm ≪≫ R₁') N τ₀' τ₁'
    (whiskerLeftIso g₀ (whiskerLeftIso g₁ (κA ≪≫ κ₀).symm) ≪≫ U) θ ?_ ?_ ?_ ?_
  · simp only [τ₀', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, hτ₀]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp
  · simp only [τ₁', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, hτ₁]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp
  · simp only [τ₀', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Iso.trans_inv]
    calc
      _ = 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ (N.inv ≫ σ₀.inv ▷ e₂) ⊗≫ τ₀.hom ▷ e₂ ⊗≫
            e₀ ◁ S₁.hom ⊗≫ S₀.hom ▷ g₁ ⊗≫ 𝟙 (e₀ ≫ g₀ ≫ g₁) := by bicategory
      _ = 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ e₀ ◁ e₁ ◁ e₂ ◁ κ₀.inv ⊗≫
            (𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ k₀) ⊗≫ e₀ ◁ S₁.hom ▷ k₀ ⊗≫ S₀.hom ▷ (g₁ ≫ k₀) ⊗≫
              e₀ ◁ (whiskerLeftIso g₀ (whiskerLeftIso g₁ κA.symm) ≪≫ U).hom ⊗≫
              𝟙 (e₀ ≫ g₀ ≫ g₁)) ⊗≫ 𝟙 _ := by
        rw [← hnat, hN']; bicategory
      _ = 𝟙 (e₀ ≫ e₁ ≫ e₂ ≫ K) ⊗≫ ((e₀ ≫ e₁ ≫ e₂) ◁ κ₀.inv ≫
            (e₀ ◁ S₁.hom ⊗≫ S₀.hom ▷ g₁) ▷ k₀) ⊗≫
              e₀ ◁ g₀ ◁ g₁ ◁ κA.inv ⊗≫ e₀ ◁ U.hom ⊗≫ 𝟙 (e₀ ≫ g₀ ≫ g₁) := by
        simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  · have hW : IsCompatible W
        (whiskerLeftIso gA σ₁.symm ≪≫ W ≪≫ whiskerRightIso (κA ≪≫ κ₀) gA)
        (κA ≪≫ κ₀) σ₁ := by simp [IsCompatible]
    have h := (((hW.pasteLeft A).pasteLeft P).symm.trans H).changeSides i r
    rw [← paste_changeSides i σ₀ r, ← paste_changeSides σ₀ r r,
      ← paste_changeSides i σ₀ r] at h
    refine passage_absorb _ _ N τ₁' _ θ (changeSides i σ₀ P) (changeSides σ₀ r A) ?_ ?_ ?_
    · simp [hP]
    · subst hA
      have hN₀ : σ₀.inv ▷ e₂ ≫ N₀.hom = N.hom ≫ e₂ ◁ κ₀.inv := by
        rw [← cancel_mono (N₀.inv), Category.assoc, Iso.hom_inv_id, Category.comp_id,
          Category.assoc, ← hN', Iso.hom_inv_id_assoc]
      simp only [r, changeSides, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv, hP₁]
      calc
        _ = 𝟙 _ ⊗≫ σ₀.inv ▷ e₂ ⊗≫ (i₁.inv ▷ (s₀ ≫ e₂) ≫ t₁ ◁ N₀.hom) ⊗≫
              i₁.hom ▷ (e₂ ≫ k₀) ⊗≫ R₁'.inv ▷ k₀ ⊗≫ g₁ ◁ (rg.inv ≫ rg.hom) ⊗≫
              g₁ ◁ σ₁.hom ▷ k₀ ⊗≫ g₁ ◁ B₁ ◁ κ₀.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (σ₀.inv ▷ e₂ ≫ N₀.hom) ⊗≫ (i₁.inv ≫ i₁.hom) ▷ (e₂ ≫ k₀) ⊗≫
              R₁'.inv ▷ k₀ ⊗≫
              g₁ ◁ σ₁.hom ▷ k₀ ⊗≫ g₁ ◁ B₁ ◁ κ₀.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, Iso.inv_hom_id]; bicategory
        _ = 𝟙 _ ⊗≫ N.hom ⊗≫ (e₂ ◁ κ₀.inv ≫ (R₁'.inv ≫ g₁ ◁ σ₁.hom) ▷ k₀) ⊗≫
              g₁ ◁ B₁ ◁ κ₀.hom ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id, hN₀]; bicategory
        _ = 𝟙 _ ⊗≫ N.hom ⊗≫ (R₁'.inv ≫ g₁ ◁ σ₁.hom) ▷ K ⊗≫
              g₁ ◁ B₁ ◁ (κ₀.inv ≫ κ₀.hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    · exact h

end Canon.BicatSquare
