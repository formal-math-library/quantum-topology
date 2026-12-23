import Canon.Lemmas.MainEquivalence.Families.Proofs.ComposedComparisons

/-!
# Cancelling arrows with which comparisons commute

Let comparisons commute with the first of two arrows and with their composite.  They commute with
the second arrow, too, if comparisons are unique after the first one.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.commutes_ofHom_trans_iff`
* `SatakeTheory.MainEquivalence.Comparison.Commutes.of_comp`
-/

universe u

open CategoryTheory InfinityCat
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.Comparison

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ w₁ z₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂}

/-- An arrow over an identity may be part of the arrow or of the comparison. -/
theorem commutes_ofHom_trans_iff {c : Comparison R₁ R₂ Z x₁ x₂} {e : Comparison R₁ R₂ Z z₁ z₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ z₂} {g : y₁ ⟶ z₁} (h : P₁.obj y₁ = P₁.obj z₁)
    (hg : P₁.map g = eqToHom h) :
    c.Commutes ((ofHom g h hg).trans e) a₁ a₂ ↔ c.Commutes e (a₁ ≫ g) a₂ := by
  have key {ρ : Operation π} {Y Y' : RootTuple ρ} (f : Y ⟶ Y') (h₁ h₁' h₁'')
      (e₁ : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁)
      (e₁' : P₁.IsHomLift ((RootTuple.operator ρ).map f) (a₁ ≫ g))
      (e₁'' : P₁.IsHomLift ((RootTuple.operator ρ).map (𝟙 Y')) g) :
      (R₁.read ρ).map (⟨f, a₁ ≫ g, e₁'⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', z₁, h₁''⟩) =
        (R₁.read ρ).map (⟨f, a₁, e₁⟩ : (⟨Y, x₁, h₁⟩ : BaseChange _ P₁) ⟶ ⟨Y', y₁, h₁'⟩) ≫
          (R₁.read ρ).map (⟨𝟙 Y', g, e₁''⟩ :
            (⟨Y', y₁, h₁'⟩ : BaseChange _ P₁) ⟶ ⟨Y', z₁, h₁''⟩) := by
    rw [← (R₁.read ρ).map_comp]
    exact congrArg (R₁.read ρ).map (BaseChange.Hom.ext (Category.comp_id f).symm rfl)
  refine ⟨fun H => ⟨?_, ?_⟩, fun H => ⟨?_, ?_⟩⟩
  · rw [P₁.map_comp, H.map_eq, hg]
    simp
  · intro ρ hρ Y Y' f h₁ h₂ h₁' h₂' e₁ e₂
    have h₀ : P₁.obj y₁ = (RootTuple.operator ρ).obj Y' := h.trans h₁'
    have e₁' : P₁.IsHomLift ((RootTuple.operator ρ).map f) a₁ := by
      refine IsHomLift.of_fac P₁ _ a₁ h₁ h₀ ?_
      rw [IsHomLift.fac P₁ ((RootTuple.operator ρ).map f) (a₁ ≫ g), P₁.map_comp, hg]
      simp
    have e₁'' : P₁.IsHomLift ((RootTuple.operator ρ).map (𝟙 Y')) g :=
      IsHomLift.of_fac' P₁ _ g h₀ h₁' (by
        rw [hg, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans])
    rw [key f h₁ h₀ h₁' e₁' e₁ e₁'', Category.assoc]
    exact H.map_comp_app hρ f h₁ h₂ h₀ h₂' e₁' e₂
  · have h' := H.map_eq
    rw [P₁.map_comp, hg] at h'
    refine ((comp_eqToHom_iff h _ _).1 h').trans ?_
    simp
  · intro ρ hρ Y Y' f h₁ h₂ h₁' h₂' e₁ e₂
    have h₀ : P₁.obj z₁ = (RootTuple.operator ρ).obj Y' := h.symm.trans h₁'
    have e₁'' : P₁.IsHomLift ((RootTuple.operator ρ).map (𝟙 Y')) g :=
      IsHomLift.of_fac' P₁ _ g h₁' h₀ (by
        rw [hg, CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans])
    have e₁' : P₁.IsHomLift ((RootTuple.operator ρ).map f) (a₁ ≫ g) := by
      have h' : P₁.IsHomLift ((RootTuple.operator ρ).map f ≫ (RootTuple.operator ρ).map (𝟙 Y'))
        (a₁ ≫ g) := inferInstance
      rwa [← Functor.map_comp, Category.comp_id] at h'
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (key f h₁ h₁' h₀ e₁ e₁' e₁'')).symm.trans ?_
    exact H.map_comp_app hρ f h₁ h₂ h₀ h₂' e₁' e₂

/-- **The first arrow can be cancelled**, if there is one comparison after it. -/
theorem Commutes.of_comp {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {e : Comparison R₁ R₂ Z z₁ z₂} {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} {r : y₁ ⟶ w₁} {g : w₁ ⟶ z₁}
    {b₂ : y₂ ⟶ z₂} (h : c.Commutes d a₁ a₂) (h' : c.Commutes e (a₁ ≫ r ≫ g) (a₂ ≫ b₂))
    (hw : P₁.obj w₁ = P₁.obj z₁) (hg : P₁.map g = eqToHom hw)
    (hr : ∃ s : Comparison R₁ R₂ Z w₁ z₂, d.Commutes s r b₂)
    (hu : ∀ s s' : Comparison R₁ R₂ Z w₁ z₂, c.Commutes s (a₁ ≫ r) (a₂ ≫ b₂) →
      c.Commutes s' (a₁ ≫ r) (a₂ ≫ b₂) → s = s') : d.Commutes e (r ≫ g) b₂ := by
  obtain ⟨s, hs⟩ := hr
  rw [← Category.assoc] at h'
  obtain rfl := hu s _ (h.comp hs) ((commutes_ofHom_trans_iff hw hg).2 h')
  exact (commutes_ofHom_trans_iff hw hg).1 hs

end SatakeTheory.MainEquivalence.Comparison

end
