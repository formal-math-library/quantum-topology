import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColoursInTurn

/-!
# Comparisons and maps of colours

Let a comparison commute with arrows.  Then it may be followed by a map over the identity, on one
side, if the arrow there is so, too.

## Main results

* `SatakeTheory.MainEquivalence.Comparison.Commutes.trans_ofHom`
* `SatakeTheory.MainEquivalence.ColourComparison.Commutes.trans_ofHom`,
  `SatakeTheory.MainEquivalence.ColourComparison.Commutes.ofHom_trans`
-/

universe u

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace Comparison

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ y₁ : 𝒴₁} {x₂ y₂ z₂ : 𝒴₂}

/-- Comparisons may be followed by an arrow over an identity. -/
theorem Commutes.trans_ofHom {c : Comparison R₁ R₂ Z x₁ x₂} {d : Comparison R₁ R₂ Z y₁ y₂}
    {a₁ : x₁ ⟶ y₁} {a₂ : x₂ ⟶ y₂} (H : c.Commutes d a₁ a₂) {g : y₂ ⟶ z₂}
    {h : P₂.obj y₂ = P₂.obj z₂} (hg : P₂.map g = eqToHom h) :
    c.Commutes (d.trans (ofHom g h hg)) a₁ (a₂ ≫ g) where
  map_eq := by
    rw [H.map_eq, P₂.map_comp, hg]
    simp
  map_comp_app {ρ} hρ Y Y' f h₁ h₂ h₁' h₂' e₁ e₂ := by
    have e : P₂.IsHomLift ((RootTuple.operator ρ).map f) a₂ := by
      refine IsHomLift.of_fac P₂ _ a₂ h₂ (h.trans h₂') ?_
      rw [IsHomLift.fac P₂ ((RootTuple.operator ρ).map f) (a₂ ≫ g), P₂.map_comp, hg]
      simp
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (H.map_comp_app hρ f h₁ h₂ h₁' (h.trans h₂') e₁ e)).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((R₂.read ρ).map_comp _ _).symm.trans
      (congrArg (R₂.read ρ).map (BaseChange.Hom.ext (Category.comp_id f) rfl))

end Comparison

namespace ColourComparison

variable {k : Type u} [CommRing k] {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒳₁ 𝒳₂ : Type*} [Category* 𝒳₁] [Category* 𝒳₂] {P₁ : 𝒳₁ ⥤ FactorisationOperad.{u + 1}}
  {P₂ : 𝒳₂ ⥤ FactorisationOperad.{u + 1}} {R₁ : ColourReadings hlift hfac P₁}
  {R₂ : ColourReadings hlift hfac P₂} {S₁ T₁ U₁ : 𝒳₁} {S₂ T₂ U₂ : 𝒳₂}
  {C : FactorisationOperad.{u + 1}} {c : ColourComparison R₁ R₂ S₁ S₂} {a₁ : S₁ ⟶ T₁} {a₂ : S₂ ⟶ T₂}

/-- Comparisons may be followed by a map of colours. -/
theorem Commutes.trans_ofHom {d : ColourComparison R₁ R₂ T₁ T₂} (h : c.Commutes d a₁ a₂)
    {f : T₂ ⟶ U₂} (hf : P₂.IsHomLift (𝟙 C) f) :
    c.Commutes (d.trans (ofHom f hf)) a₁ (a₂ ≫ f) := by
  intro X Y g h₁ h₂ h₁' h₂' e₁ e₂
  have h₀ : P₂.obj T₂ = Y.points := (obj_eq_of_isHomLift_id hf).trans h₂'
  let b : (⟨X, S₂, h₂⟩ : BaseChange PlainOperator.colours P₂) ⟶ ⟨Y, T₂, h₀⟩ :=
    ⟨g, a₂, (isHomLift_comp_iff hf h₀).1 e₂⟩
  have e : b ≫ besideHom hf h₀ h₂' = ⟨g, a₂ ≫ f, e₂⟩ :=
    BaseChange.Hom.ext (Category.comp_id g) rfl
  exact e ▸ (h g h₁ h₂ h₁' h₀ e₁ b.isHomLift).trans_ofHom (g := besideHom hf h₀ h₂') (h := rfl)
    (PlainOperator.toHecke.map_id Y)

/-- Comparisons may be preceded by a map of colours. -/
theorem Commutes.ofHom_trans {f : T₁ ⟶ U₁} {d : ColourComparison R₁ R₂ U₁ T₂}
    (h : c.Commutes d (a₁ ≫ f) a₂) (hf : P₁.IsHomLift (𝟙 C) f) :
    c.Commutes ((ofHom f hf).trans d) a₁ a₂ :=
  (commutes_precomp_iff hf).2 h

end ColourComparison

end SatakeTheory.MainEquivalence

end
