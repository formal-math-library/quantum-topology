/-
The two sides of the associahedron between joining cells, abstractly.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaCore

/-!
# The two sides of the associahedron between joining cells

The equation of a free module 2-functor, preceded by two inverse associativities and cancelled
against them, abstractly in the 1-morphisms and cells involved.

* `FarTopology.Fusion.core_joinModulePentagon`: the side of the pentagonator of the module.
* `FarTopology.Fusion.core_joinImage`: the side of the pentagonator of the acting 2-category.
* `FarTopology.Fusion.core_joinMap`: a cancelled cell under a pseudofunctor.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

variable {Q : Type u} [Bicategory.{w, v} Q] {o₀ o₁ o₂ o₂' o₃ o₄ o₅ o₆ o₇ o₈ o₉ o₁₀ o₁₁ o₁₂ : Q}

/-- The side of the pentagonator of the module. -/
theorem core_joinModulePentagon {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂} {A₂ : o₂ ⟶ o₁} {A₁ : o₁ ⟶ o₀}
    {R : o₂ ⟶ o₃} {f₀ : o₃ ⟶ o₄} {f₁ : o₄ ⟶ o₅} {f₂ : o₅ ⟶ o₆} {e : o₂ ⟶ o₂'}
    {R' : o₂' ⟶ o₄} {A' : o₂' ⟶ o₇} {a' : o₇ ⟶ o₀} {u : o₇ ⟶ o₂'} {v : o₀ ⟶ o₇}
    {q : o₇ ⟶ o₈} {r : o₈ ⟶ o₅} {g : o₈ ⟶ o₉} {r' : o₉ ⟶ o₆} {s : o₀ ⟶ o₁₀} {t : o₁₀ ⟶ o₉}
    (X₁ : R ≫ f₀ ⟶ e ≫ R') (ω₂ : R' ≫ f₁ ⟶ A' ≫ q ≫ r) (X₂ : r ≫ f₂ ⟶ g ≫ r')
    (W : q ≫ g ⟶ a' ≫ s ≫ t) (π : e ≫ A' ≫ a' ⟶ A₂ ≫ A₁) (c₂ : p₂ ≫ A₂ ⟶ 𝟙 o₁)
    (c₁ : p₁ ≫ A₁ ⟶ 𝟙 o₀) (J₁ : p₁ ≫ p₂ ≫ e ⟶ v ≫ u) (cu : u ≫ A' ⟶ 𝟙 o₇)
    (cv : v ≫ a' ⟶ 𝟙 o₀)
    (hπ : 𝟙 (p₁ ≫ p₂ ≫ e ≫ A' ≫ a') ⊗≫ (p₁ ≫ p₂) ◁ π ⊗≫ p₁ ◁ c₂ ▷ A₁ ⊗≫ c₁ =
      𝟙 (p₁ ≫ p₂ ≫ e ≫ A' ≫ a') ⊗≫ J₁ ▷ (A' ≫ a') ⊗≫ v ◁ cu ▷ a' ⊗≫ cv) :
    𝟙 (p₁ ≫ p₂ ≫ R ≫ f₀ ≫ f₁ ≫ f₂) ⊗≫
      (p₁ ≫ p₂) ◁ (𝟙 (R ≫ f₀ ≫ f₁ ≫ f₂) ⊗≫ X₁ ▷ (f₁ ≫ f₂) ⊗≫ e ◁ ω₂ ▷ f₂ ⊗≫
        (e ≫ A' ≫ q) ◁ X₂ ⊗≫ (e ≫ A') ◁ W ▷ r' ⊗≫ π ▷ (s ≫ t ≫ r') ⊗≫
        𝟙 (A₂ ≫ A₁ ≫ s ≫ t ≫ r')) ⊗≫
      p₁ ◁ c₂ ▷ (A₁ ≫ s ≫ t ≫ r') ⊗≫ c₁ ▷ (s ≫ t ≫ r') ⊗≫ 𝟙 (s ≫ t ≫ r') =
    𝟙 (p₁ ≫ p₂ ≫ R ≫ f₀ ≫ f₁ ≫ f₂) ⊗≫ (p₁ ≫ p₂) ◁ X₁ ▷ (f₁ ≫ f₂) ⊗≫
      J₁ ▷ (R' ≫ f₁ ≫ f₂) ⊗≫
      v ◁ (𝟙 (u ≫ R' ≫ f₁) ⊗≫ u ◁ ω₂ ⊗≫ cu ▷ (q ≫ r) ⊗≫ 𝟙 (q ≫ r)) ▷ f₂ ⊗≫
      (v ≫ q) ◁ X₂ ⊗≫
      (𝟙 (v ≫ q ≫ g) ⊗≫ v ◁ W ⊗≫ cv ▷ (s ≫ t) ⊗≫ 𝟙 (s ≫ t)) ▷ r' ⊗≫
      𝟙 (s ≫ t ≫ r') := by
  let Z : R' ≫ f₁ ≫ f₂ ⟶ A' ≫ a' ≫ s ≫ t ≫ r' :=
    𝟙 _ ⊗≫ ω₂ ▷ f₂ ⊗≫ (A' ≫ q) ◁ X₂ ⊗≫ A' ◁ W ▷ r' ⊗≫ 𝟙 _
  calc
    _ = 𝟙 _ ⊗≫ (p₁ ≫ p₂) ◁ X₁ ▷ (f₁ ≫ f₂) ⊗≫ (p₁ ≫ p₂ ≫ e) ◁ Z ⊗≫
          (𝟙 (p₁ ≫ p₂ ≫ e ≫ A' ≫ a') ⊗≫ (p₁ ≫ p₂) ◁ π ⊗≫ p₁ ◁ c₂ ▷ A₁ ⊗≫ c₁) ▷
            (s ≫ t ≫ r') ⊗≫ 𝟙 _ := by simp only [Z]; bicategory
    _ = 𝟙 _ ⊗≫ (p₁ ≫ p₂) ◁ X₁ ▷ (f₁ ≫ f₂) ⊗≫
          ((p₁ ≫ p₂ ≫ e) ◁ Z ≫ J₁ ▷ (A' ≫ a' ≫ s ≫ t ≫ r')) ⊗≫
          (v ◁ cu ▷ a') ▷ (s ≫ t ≫ r') ⊗≫ cv ▷ (s ≫ t ≫ r') ⊗≫ 𝟙 _ := by
      rw [hπ]; bicategory
    _ = 𝟙 _ ⊗≫ (p₁ ≫ p₂) ◁ X₁ ▷ (f₁ ≫ f₂) ⊗≫ J₁ ▷ (R' ≫ f₁ ≫ f₂) ⊗≫
          v ◁ (u ◁ ω₂ ▷ f₂ ⊗≫
            ((u ≫ A') ◁ (q ◁ X₂ ⊗≫ W ▷ r') ≫ cu ▷ ((a' ≫ s ≫ t) ≫ r'))) ⊗≫
          cv ▷ (s ≫ t ≫ r') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange J₁ Z]; simp only [Z]; bicategory
    _ = _ := by rw [whisker_exchange cu]; bicategory

/-- The side of the pentagonator of the acting 2-category. -/
theorem core_joinImage {p₁ : o₀ ⟶ o₁} {p₂ : o₁ ⟶ o₂} {A₂ : o₂ ⟶ o₁} {A₁ : o₁ ⟶ o₀}
    {R : o₂ ⟶ o₃} {f₀ : o₃ ⟶ o₄} {f₁ : o₄ ⟶ o₅} {f₂ : o₅ ⟶ o₆} {f₃ : o₃ ⟶ o₁₂}
    {f₄ : o₁₂ ⟶ o₆} {k : o₁ ⟶ o₁₁} {l : o₁₁ ⟶ o₁₂} {A₀ : o₁₁ ⟶ o₁₀} {s : o₀ ⟶ o₁₀}
    {t : o₁₀ ⟶ o₉} {r' : o₉ ⟶ o₆} {w : o₁₀ ⟶ o₁₁}
    (σ : f₀ ≫ f₁ ≫ f₂ ⟶ f₃ ≫ f₄) (ω₄ : R ≫ f₃ ⟶ A₂ ≫ k ≫ l) (ω₅ : l ≫ f₄ ⟶ A₀ ≫ t ≫ r')
    (n : k ≫ A₀ ⟶ A₁ ≫ s) (c₂ : p₂ ≫ A₂ ⟶ 𝟙 o₁) (c₁ : p₁ ≫ A₁ ⟶ 𝟙 o₀)
    (cw : w ≫ A₀ ⟶ 𝟙 o₁₀) (nI : p₁ ≫ k ⟶ s ≫ w)
    (hn : 𝟙 (p₁ ≫ k ≫ A₀) ⊗≫ p₁ ◁ n ⊗≫ c₁ ▷ s ⊗≫ 𝟙 s =
      𝟙 (p₁ ≫ k ≫ A₀) ⊗≫ nI ▷ A₀ ⊗≫ s ◁ cw ⊗≫ 𝟙 s) :
    𝟙 (p₁ ≫ p₂ ≫ R ≫ f₀ ≫ f₁ ≫ f₂) ⊗≫
      (p₁ ≫ p₂) ◁ (𝟙 (R ≫ f₀ ≫ f₁ ≫ f₂) ⊗≫ R ◁ σ ⊗≫ ω₄ ▷ f₄ ⊗≫ (A₂ ≫ k) ◁ ω₅ ⊗≫
        A₂ ◁ n ▷ (t ≫ r') ⊗≫ 𝟙 (A₂ ≫ A₁ ≫ s ≫ t ≫ r')) ⊗≫
      p₁ ◁ c₂ ▷ (A₁ ≫ s ≫ t ≫ r') ⊗≫ c₁ ▷ (s ≫ t ≫ r') ⊗≫ 𝟙 (s ≫ t ≫ r') =
    𝟙 (p₁ ≫ p₂ ≫ R ≫ f₀ ≫ f₁ ≫ f₂) ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ σ ⊗≫
      p₁ ◁ (𝟙 (p₂ ≫ R ≫ f₃) ⊗≫ p₂ ◁ ω₄ ⊗≫ c₂ ▷ (k ≫ l) ⊗≫ 𝟙 (k ≫ l)) ▷ f₄ ⊗≫
      nI ▷ (l ≫ f₄) ⊗≫
      s ◁ (𝟙 (w ≫ l ≫ f₄) ⊗≫ w ◁ ω₅ ⊗≫ cw ▷ (t ≫ r') ⊗≫ 𝟙 (t ≫ r')) ⊗≫
      𝟙 (s ≫ t ≫ r') := by
  let Y : k ≫ l ≫ f₄ ⟶ A₁ ≫ s ≫ t ≫ r' :=
    k ◁ ω₅ ⊗≫ n ▷ (t ≫ r') ⊗≫ 𝟙 (A₁ ≫ s ≫ t ≫ r')
  calc
    _ = 𝟙 _ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ σ ⊗≫ (p₁ ≫ p₂) ◁ ω₄ ▷ f₄ ⊗≫
          p₁ ◁ ((p₂ ≫ A₂) ◁ Y ≫ c₂ ▷ (A₁ ≫ s ≫ t ≫ r')) ⊗≫ c₁ ▷ (s ≫ t ≫ r') ⊗≫ 𝟙 _ := by
      simp only [Y]; bicategory
    _ = 𝟙 _ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ σ ⊗≫ (p₁ ≫ p₂) ◁ ω₄ ▷ f₄ ⊗≫ p₁ ◁ c₂ ▷ (k ≫ l ≫ f₄) ⊗≫
          (p₁ ≫ k) ◁ ω₅ ⊗≫
          (𝟙 (p₁ ≫ k ≫ A₀) ⊗≫ p₁ ◁ n ⊗≫ c₁ ▷ s ⊗≫ 𝟙 s) ▷ (t ≫ r') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange c₂ Y]; simp only [Y]; bicategory
    _ = 𝟙 _ ⊗≫ (p₁ ≫ p₂ ≫ R) ◁ σ ⊗≫ (p₁ ≫ p₂) ◁ ω₄ ▷ f₄ ⊗≫ p₁ ◁ c₂ ▷ (k ≫ l ≫ f₄) ⊗≫
          ((p₁ ≫ k) ◁ ω₅ ≫ nI ▷ (A₀ ≫ t ≫ r')) ⊗≫ s ◁ cw ▷ (t ≫ r') ⊗≫ 𝟙 _ := by
      rw [hn]; bicategory
    _ = _ := by rw [whisker_exchange nI ω₅]; bicategory

/-- A cancelled cell under a pseudofunctor. -/
theorem core_joinMap {P : Type*} [Bicategory P] (F : P ⥤ᵖ Q) {x₀ x₁ x₂ x₃ y₁ : P}
    {v : x₀ ⟶ x₁} {q : x₁ ⟶ x₂} {g : x₂ ⟶ x₃} {a : x₁ ⟶ x₀} {s : x₀ ⟶ y₁} {t : y₁ ⟶ x₃}
    (ω : q ≫ g ⟶ a ≫ s ≫ t) (c : v ≫ a ≅ 𝟙 x₀) :
    (F.mapComp₃ v q g).inv ≫
        F.map₂ (𝟙 (v ≫ q ≫ g) ⊗≫ v ◁ ω ⊗≫ c.hom ▷ (s ≫ t) ⊗≫ 𝟙 (s ≫ t)) ≫
        (F.mapComp s t).hom =
      𝟙 (F.map v ≫ F.map q ≫ F.map g) ⊗≫
        F.map v ◁ ((F.mapComp q g).inv ≫ F.map₂ ω ≫ (F.mapComp a (s ≫ t)).hom ≫
          F.map a ◁ (F.mapComp s t).hom) ⊗≫
        (F.mapCounitIso c).hom ▷ (F.map s ≫ F.map t) ⊗≫ 𝟙 (F.map s ≫ F.map t) := by
  have hJ : 𝟙 (v ≫ q ≫ g) ⊗≫ v ◁ ω ⊗≫ c.hom ▷ (s ≫ t) ⊗≫ 𝟙 (s ≫ t) =
      v ◁ ω ≫ (α_ v a (s ≫ t)).inv ≫ c.hom ▷ (s ≫ t) ≫ (λ_ (s ≫ t)).hom := by bicategory
  have hα : F.map₂ (α_ v a (s ≫ t)).inv = (F.mapComp v (a ≫ s ≫ t)).hom ≫
      F.map v ◁ (F.mapComp a (s ≫ t)).hom ≫ (α_ _ _ _).inv ≫
      (F.mapComp v a).inv ▷ F.map (s ≫ t) ≫ (F.mapComp (v ≫ a) (s ≫ t)).inv := by
    rw [← cancel_epi (F.map₂ (α_ v a (s ≫ t)).hom), ← F.map₂_comp]
    simp [Pseudofunctor.map₂_associator]
  have hr : ∀ {y z : P} {f f' : y ⟶ y} (η : f ⟶ f') (h : y ⟶ z),
      F.map₂ (η ▷ h) = (F.mapComp f h).hom ≫ F.map₂ η ▷ F.map h ≫ (F.mapComp f' h).inv :=
    fun η h => F.map₂_whisker_right η h
  rw [hJ]
  calc
    _ = F.map v ◁ (F.mapComp q g).inv ≫ F.map v ◁ F.map₂ ω ≫
          F.map v ◁ (F.mapComp a (s ≫ t)).hom ≫ (α_ _ _ _).inv ≫
          (F.mapCounitIso c).hom ▷ F.map (s ≫ t) ≫ (λ_ _).hom ≫ (F.mapComp s t).hom := by
      simp only [F.map₂_comp, hα, hr, F.map₂_whisker_left, F.map₂_left_unitor,
        Pseudofunctor.mapComp₃, Pseudofunctor.mapCounitIso, Iso.trans_hom, Iso.trans_inv,
        Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_inv, Category.assoc,
        Iso.inv_hom_id_assoc, comp_whiskerRight]
    _ = 𝟙 _ ⊗≫ F.map v ◁ ((F.mapComp q g).inv ≫ F.map₂ ω ≫ (F.mapComp a (s ≫ t)).hom) ⊗≫
          ((F.mapCounitIso c).hom ▷ F.map (s ≫ t) ≫ 𝟙 _ ◁ (F.mapComp s t).hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end FarTopology.Fusion

end
