import Canon.Lemmas.MainEquivalence.ProjectiveLine.ChartPresentation
import Canon.Lemmas.MainEquivalence.ProjectiveLine.HorizontalGenerator

/-!
# Presentations on the charts of the projective line from sections

Let an object be glued from the charts of the projective line, and let its sections have horizontal
generators on both charts. If horizontal generators on the intersection are unique up to central
units, the object has a presentation by the free generators on the charts.

## Main definition

* `CategoryTheory.Triangulated.lineGenerators`: the free generators on the charts.

## Main result

* `CategoryTheory.Triangulated.exists_presentation`: the presentation.
-/

noncomputable section

namespace CategoryTheory.Triangulated

open Limits IsFreeGenerator

universe w

variable {k D E₀ E₁ E C₀ C₁ C₀₁ : Type*} [Field k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀]
  [Ring E₁] [Algebra k E₁] [Ring E] [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁}
  {ψ₀ : E₀ →ₐ[k] E} {ψ₁ : E₁ →ₐ[k] E} {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} [Category* C₀] [Category* C₁]
  [Category* C₀₁] [Preadditive C₀] [Preadditive C₁] [Preadditive C₀₁] [Linear k C₀] [Linear k C₁]
  [Linear k C₀₁] {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁} [HasShift C₀ ℤ] [HasShift C₁ ℤ] [HasShift C₀₁ ℤ]
  [HasZeroObject C₀₁] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁]
  [S₀.CommShift ℤ] [S₁.CommShift ℤ] {H₀ : C₀ ⥤ ModuleCat.{w} E₀} {H₁ : C₁ ⥤ ModuleCat.{w} E₁}
  {H : C₀₁ ⥤ ModuleCat.{w} E} [H₀.Additive] [H₀.Linear k] [H₁.Additive] [H₁.Linear k] [H.Additive]
  [H.Linear k] [H.IsHomological] {V₀ : C₀} {e₀ : H₀.obj V₀} {V₁ : C₁} {e₁ : H₁.obj V₁} {V : C₀₁}
  {e : H.obj V} (h₀ : IsFreeGenerator H₀ e₀) (h₁ : IsFreeGenerator H₁ e₁) (h : IsFreeGenerator H e)
  (r₀ : LocalizedSections S₀ H₀ H ψ₀ L.t₀) (r₁ : LocalizedSections S₁ H₁ H ψ₁ L.t₁)
  (hE₀ : ∀ Q : E, ∃ (N : ℕ) (P : E₀), ψ₀ P = ψ₀ L.t₀ ^ N * Q)
  (hE₁ : ∀ Q : E, ∃ (N : ℕ) (P : E₁), ψ₁ P = ψ₁ L.t₁ ^ N * Q)

/-- **The free generators** on the charts of the projective line. -/
def lineGenerators : LineGenerators S₀ S₁ L where
  V₀ := V₀
  V₁ := V₁
  V := V
  ρ₀ := h₀.action
  ρ₁ := h₁.action
  ρ := h.action
  e₀ := r₀.iso h h₀ ⟨⟨_, _, L.t₀_t₁, L.t₁_t₀⟩, rfl⟩ hE₀
  e₁ := r₁.iso h h₁ ⟨⟨_, _, L.t₁_t₀, L.t₀_t₁⟩, rfl⟩ hE₁
  ρ_e₀ := r₀.action_comp_iso h h₀ _ hE₀
  ρ_e₁ := r₁.action_comp_iso h h₁ _ hE₁
  localizes₀ := r₀.localizesAt h h₀ ⟨⟨_, _, L.t₀_t₁, L.t₁_t₀⟩, rfl⟩ hE₀
  localizes₁ := r₁.localizesAt h h₁ ⟨⟨_, _, L.t₁_t₀, L.t₀_t₁⟩, rfl⟩ hE₁

variable {C : Type*} [Category* C] [Preadditive C] [Linear k C] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁}
  [R₀.Additive] [R₀.Linear k] [R₁.Additive] [R₁.Linear k] (P : GluedPair R₀ R₁ S₀ S₁) {X : C}
  (σ : D →ₐ[k] (End X)ᵐᵒᵖ) [HasZeroObject C₀] [∀ n : ℤ, (shiftFunctor C₀ n).Additive]
  [Pretriangulated C₀] [HasZeroObject C₁] [∀ n : ℤ, (shiftFunctor C₁ n).Additive]
  [Pretriangulated C₁] [H₀.IsHomological] [H₁.IsHomological]

/-- **Presentations on the charts** from horizontal generators that agree on the intersection. -/
theorem nonempty_presentation (hd₀ : ∀ Q : E₀, Q * L.d₀ = 0 → Q = 0)
    (hd₁ : ∀ Q : E₁, Q * L.d₁ = 0 → Q = 0) {x₀ : H₀.obj (R₀.obj X)} {x₁ : H₁.obj (R₁.obj X)}
    (hx₀ : IsHorizontal φ₀ (R₀.mapRight σ) L.d₀ x₀) (hx₁ : IsHorizontal φ₁ (R₁.mapRight σ) L.d₁ x₁)
    (hx : (H.map (P.iso X).hom).hom (r₀.res _ x₀) = r₁.res _ x₁) :
    Nonempty ((lineGenerators h₀ h₁ h r₀ r₁ hE₀ hE₁).Presentation P σ) := by
  obtain ⟨δ₀, hδ₀⟩ := h₀.exists_isDerivationTriangle hx₀ L.φ_d₀ hd₀
  obtain ⟨δ₁, hδ₁⟩ := h₁.exists_isDerivationTriangle hx₁ L.φ_d₁ hd₁
  have hV : (r₀.iso h h₀ ⟨⟨_, _, L.t₀_t₁, L.t₁_t₀⟩, rfl⟩ hE₀).hom ≫ S₀.map (h₀.lift x₀) ≫
      (P.iso X).hom =
      (r₁.iso h h₁ ⟨⟨_, _, L.t₁_t₀, L.t₀_t₁⟩, rfl⟩ hE₁).hom ≫ S₁.map (h₁.lift x₁) := by
    refine h.hom_ext ?_
    rw [H.map_comp, H.map_comp, H.map_comp]
    change (H.map (P.iso X).hom).hom ((H.map (S₀.map _)).hom ((H.map (r₀.hom e₀ h)).hom e)) =
      (H.map (S₁.map _)).hom ((H.map (r₁.hom e₁ h)).hom e)
    rw [r₀.map_hom, r₁.map_hom, r₀.map_res, r₁.map_res, h₀.map_lift, h₁.map_lift, hx]
  refine ⟨⟨h₀.lift x₀, h₁.lift x₁, δ₀, δ₁, hδ₀, hδ₁, hV, h.eq_zero_of_subsingleton ?_⟩⟩
  have : Subsingleton (H.obj ((shiftFunctor C₀ (-1 : ℤ) ⋙ S₀).obj (R₀.obj X))) :=
    r₀.subsingleton ⟨⟨_, _, L.t₀_t₁, L.t₁_t₀⟩, rfl⟩ (hx₀.subsingleton (-1) (by simp))
  exact (H.mapIso ((S₀.commShiftIso (-1 : ℤ)).app _)).toLinearEquiv.symm.toEquiv.subsingleton

variable [S₀.Additive] [S₀.Linear k] [S₁.Additive] [S₁.Linear k]

include r₁ in
/-- **Presentations on the charts** from horizontal generators, if these are unique up to central
units on the intersection. -/
theorem exists_presentation (hd₀ : ∀ Q : E₀, Q * L.d₀ = 0 → Q = 0)
    (hd₁ : ∀ Q : E₁, Q * L.d₁ = 0 → Q = 0) {x₀ : H₀.obj (R₀.obj X)} {x₁ : H₁.obj (R₁.obj X)}
    (hx₀ : IsHorizontal φ₀ (R₀.mapRight σ) L.d₀ x₀) (hx₁ : IsHorizontal φ₁ (R₁.mapRight σ) L.d₁ x₁)
    (hU : ∀ {t t' : H.obj (S₁.obj (R₁.obj X))},
      IsHorizontal (ψ₁.comp φ₁) (S₁.mapRight (R₁.mapRight σ)) (ψ₁ L.d₁) t →
      IsHorizontal (ψ₁.comp φ₁) (S₁.mapRight (R₁.mapRight σ)) (ψ₁ L.d₁) t' →
      ∃ a : Eˣ, (∀ Q : E, a * Q = Q * a) ∧ t' = (a : E) • t) :
    ∃ r : LocalizedSections S₁ H₁ H ψ₁ L.t₁,
      Nonempty ((lineGenerators h₀ h₁ h r₀ r hE₀ hE₁).Presentation P σ) := by
  have ht₀ : IsUnit (ψ₀ L.t₀) := ⟨⟨_, _, L.t₀_t₁, L.t₁_t₀⟩, rfl⟩
  have ht₁ : IsUnit (ψ₁ L.t₁) := ⟨⟨_, _, L.t₁_t₀, L.t₀_t₁⟩, rfl⟩
  have h₂ := (r₀.isHorizontal hx₀ ht₀ hE₀).map_iso (P.iso X)
    (τ' := S₁.mapRight (R₁.mapRight σ)) fun Q => P.natural (σ Q).unop
  have hφ : ψ₀.comp φ₀ = ψ₁.comp φ₁ := AlgHom.ext L.ψ_φ
  have h₃ := h₂.unit_mul (-(ht₀.unit * ht₀.unit))
  rw [hφ, show ((-(ht₀.unit * ht₀.unit) : Eˣ) : E) * ψ₀ L.d₀ = ψ₁ L.d₁ by
    rw [L.ψ_d₁, Units.val_neg, neg_mul]
    rfl] at h₃
  obtain ⟨a, ha, ha'⟩ := hU (r₁.isHorizontal hx₁ ht₁ hE₁) h₃
  exact ⟨r₁.scale a ha, nonempty_presentation h₀ h₁ h r₀ _ hE₀ hE₁ P σ hd₀ hd₁ hx₀ hx₁ ha'⟩

end CategoryTheory.Triangulated

end
