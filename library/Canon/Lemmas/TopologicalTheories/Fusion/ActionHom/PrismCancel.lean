/-
Cancelling a prism from a pasting of two prisms.
-/
import Canon.Lemmas.Bicategory.SquareCalculus

/-!
# Cancellation of prisms

If a prism of the associativity equation of module transformations and its pasting with a second
one commute, and whiskering with the first leg is injective, then the second prism commutes.

* `FarTopology.Fusion.core_assocPrism_cancel`: the cancellation.
-/

universe w v u

open CategoryTheory Bicategory

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B]
  {P₁ Q₁ R₁ S₁ T₁ P₂ Q₂ R₂ S₂ T₂ P₃ Q₃ R₃ S₃ T₃ : B}
  {a₁ : P₁ ⟶ Q₁} {c₁ : Q₁ ⟶ R₁} {d₁ : R₁ ⟶ T₁} {e₁ : P₁ ⟶ S₁} {h₁ : S₁ ⟶ T₁}
  {a₂ : P₂ ⟶ Q₂} {c₂ : Q₂ ⟶ R₂} {d₂ : R₂ ⟶ T₂} {e₂ : P₂ ⟶ S₂} {h₂ : S₂ ⟶ T₂}
  {a₃ : P₃ ⟶ Q₃} {c₃ : Q₃ ⟶ R₃} {d₃ : R₃ ⟶ T₃} {e₃ : P₃ ⟶ S₃} {h₃ : S₃ ⟶ T₃}
  {p : P₁ ⟶ P₂} {q : Q₁ ⟶ Q₂} {r : R₁ ⟶ R₂} {s : S₁ ⟶ S₂} {t : T₁ ⟶ T₂}
  {p' : P₂ ⟶ P₃} {q' : Q₂ ⟶ Q₃} {r' : R₂ ⟶ R₃} {s' : S₂ ⟶ S₃} {t' : T₂ ⟶ T₃}
  {p'' : P₁ ⟶ P₃} {q'' : Q₁ ⟶ Q₃} {r'' : R₁ ⟶ R₃}

/-- A commuting prism is cancelled from a commuting pasting of two prisms. -/
theorem core_assocPrism_cancel
    (ω₁ : e₁ ≫ h₁ ≅ a₁ ≫ c₁ ≫ d₁) (ω₂ : e₂ ≫ h₂ ≅ a₂ ≫ c₂ ≫ d₂)
    (ω₃ : e₃ ≫ h₃ ≅ a₃ ≫ c₃ ≫ d₃)
    (N : h₁ ≫ t ≅ s ≫ h₂) (Se : e₁ ≫ s ≅ p ≫ e₂) (Sd : d₁ ≫ t ≅ r ≫ d₂)
    (Sc : c₁ ≫ r ≅ q ≫ c₂) (Sa : p ≫ a₂ ≅ a₁ ≫ q)
    (N' : h₂ ≫ t' ≅ s' ≫ h₃) (Se' : e₂ ≫ s' ≅ p' ≫ e₃) (Sd' : d₂ ≫ t' ≅ r' ≫ d₃)
    (Sc' : c₂ ≫ r' ≅ q' ≫ c₃) (Sa' : p' ≫ a₃ ≅ a₂ ≫ q')
    (hθ : e₁ ◁ N.inv ⊗≫ ω₁.hom ▷ t ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ⊗≫ a₁ ◁ Sc.hom ▷ d₂ =
      𝟙 _ ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫ 𝟙 _)
    (mp : p ≫ p' ≅ p'') (mq : q ≫ q' ≅ q'') (mr : r ≫ r' ≅ r'')
    (hcomp : e₁ ◁ (pasteNat N N').inv ⊗≫ ω₁.hom ▷ (t ≫ t') ⊗≫
        (a₁ ≫ c₁) ◁ ((pasteNat Sd Sd').hom ≫ mr.hom ▷ d₃) ⊗≫
        a₁ ◁ (c₁ ◁ mr.inv ≫ (pasteNat Sc Sc').hom ≫ mq.hom ▷ c₃) ▷ d₃ =
      𝟙 _ ⊗≫ ((pasteNat Se Se').hom ≫ mp.hom ▷ e₃) ▷ h₃ ⊗≫ p'' ◁ ω₃.hom ⊗≫
        (mp.inv ▷ a₃ ≫ (sqVPaste Sa Sa').hom ≫ a₁ ◁ mq.hom) ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _)
    (hinj : ∀ {T : B} {f g : P₂ ⟶ T} {φ ψ : f ⟶ g}, p ◁ φ = p ◁ ψ → φ = ψ) :
    e₂ ◁ N'.inv ⊗≫ ω₂.hom ▷ t' ⊗≫ (a₂ ≫ c₂) ◁ Sd'.hom ⊗≫ a₂ ◁ Sc'.hom ▷ d₃ =
      𝟙 _ ⊗≫ Se'.hom ▷ h₃ ⊗≫ p' ◁ ω₃.hom ⊗≫ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 _ := by
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv] at hcomp
  have key : 𝟙 _ ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫
          p ◁ (e₂ ◁ N'.inv ⊗≫ ω₂.hom ▷ t' ⊗≫ (a₂ ≫ c₂) ◁ Sd'.hom ⊗≫ a₂ ◁ Sc'.hom ▷ d₃) ⊗≫
          Sa.hom ▷ ((q' ≫ c₃) ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) =
      𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫
          p ◁ (𝟙 (e₂ ≫ s' ≫ h₃) ⊗≫ Se'.hom ▷ h₃ ⊗≫ p' ◁ ω₃.hom ⊗≫ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
            𝟙 (a₂ ≫ (q' ≫ c₃) ≫ d₃)) ⊗≫
          Sa.hom ▷ ((q' ≫ c₃) ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
    calc
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ ((e₁ ≫ s) ◁ N'.inv ≫ Se.hom ▷ (h₂ ≫ t')) ⊗≫
            p ◁ ω₂.hom ▷ t' ⊗≫
            (Sa.hom ▷ (c₂ ≫ d₂ ≫ t') ≫
              (a₁ ≫ q) ◁ (c₂ ◁ Sd'.hom ⊗≫ Sc'.hom ▷ d₃)) ⊗≫
            a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫ 𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        rw [whisker_exchange Se.hom N'.inv,
          ← whisker_exchange Sa.hom (c₂ ◁ Sd'.hom ⊗≫ Sc'.hom ▷ d₃)]
        bicategory
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ e₁ ◁ s ◁ N'.inv ⊗≫
            (𝟙 (e₁ ≫ s ≫ h₂) ⊗≫ Se.hom ▷ h₂ ⊗≫ p ◁ ω₂.hom ⊗≫ Sa.hom ▷ (c₂ ≫ d₂) ⊗≫
              𝟙 (a₁ ≫ (q ≫ c₂) ≫ d₂)) ▷ t' ⊗≫
            a₁ ◁ q ◁ c₂ ◁ Sd'.hom ⊗≫
            a₁ ◁ q ◁ Sc'.hom ▷ d₃ ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫
            𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        bicategory
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ e₁ ◁ s ◁ N'.inv ⊗≫ e₁ ◁ N.inv ▷ t' ⊗≫
            ω₁.hom ▷ (t ≫ t') ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ▷ t' ⊗≫
            a₁ ◁ (Sc.hom ▷ (d₂ ≫ t') ≫ (q ≫ c₂) ◁ Sd'.hom) ⊗≫
            a₁ ◁ q ◁ Sc'.hom ▷ d₃ ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫
            𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        rw [← hθ]
        bicategory
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ e₁ ◁ s ◁ N'.inv ⊗≫ e₁ ◁ N.inv ▷ t' ⊗≫
            ω₁.hom ▷ (t ≫ t') ⊗≫ (a₁ ≫ c₁) ◁ Sd.hom ▷ t' ⊗≫ (a₁ ≫ c₁) ◁ r ◁ Sd'.hom ⊗≫
            (a₁ ≫ c₁) ◁ (mr.hom ≫ mr.inv) ▷ d₃ ⊗≫ a₁ ◁ Sc.hom ▷ (r' ≫ d₃) ⊗≫
            a₁ ◁ q ◁ Sc'.hom ▷ d₃ ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫
            𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        rw [← whisker_exchange, Iso.hom_inv_id]
        bicategory
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫
            (e₁ ◁ (((((α_ _ _ _).hom ≫ s ◁ N'.inv) ≫ (α_ _ _ _).inv) ≫ N.inv ▷ t') ≫
              (α_ _ _ _).hom) ⊗≫ ω₁.hom ▷ (t ≫ t') ⊗≫
            (a₁ ≫ c₁) ◁ (((α_ _ _ _).inv ≫ Sd.hom ▷ t' ≫ (α_ _ _ _).hom ≫ r ◁ Sd'.hom ≫
              (α_ _ _ _).inv) ≫ mr.hom ▷ d₃) ⊗≫
            a₁ ◁ (c₁ ◁ mr.inv ≫ ((α_ _ _ _).inv ≫ Sc.hom ▷ r' ≫ (α_ _ _ _).hom ≫ q ◁ Sc'.hom ≫
              (α_ _ _ _).inv) ≫ mq.hom ▷ c₃) ▷ d₃) ⊗≫ 𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        bicategory
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫
            (mp.hom ▷ (e₃ ≫ h₃) ≫ p'' ◁ ω₃.hom) ⊗≫
            mp.inv ▷ (a₃ ≫ c₃ ≫ d₃) ⊗≫ p ◁ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
            Sa.hom ▷ (q' ≫ c₃ ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫
            𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        rw [hcomp]
        bicategory
      _ = 𝟙 ((e₁ ≫ s) ≫ s' ≫ h₃) ⊗≫ Se.hom ▷ (s' ≫ h₃) ⊗≫ p ◁ Se'.hom ▷ h₃ ⊗≫
            (p ≫ p') ◁ ω₃.hom ⊗≫
            (mp.hom ≫ mp.inv) ▷ (a₃ ≫ c₃ ≫ d₃) ⊗≫ p ◁ Sa'.hom ▷ (c₃ ≫ d₃) ⊗≫
            Sa.hom ▷ (q' ≫ c₃ ≫ d₃) ⊗≫ a₁ ◁ mq.hom ▷ (c₃ ≫ d₃) ⊗≫
            𝟙 (a₁ ≫ q'' ≫ c₃ ≫ d₃) := by
        rw [← whisker_exchange]
        bicategory
      _ = _ := by
        rw [Iso.hom_inv_id]
        bicategory
  refine hinj ?_
  simp only [bicategoricalComp, cancel_epi, cancel_mono] at key
  simpa [bicategoricalComp] using key

end FarTopology.Fusion
