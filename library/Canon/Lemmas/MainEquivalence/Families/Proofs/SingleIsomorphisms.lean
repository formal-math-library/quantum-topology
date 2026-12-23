import Canon.Lemmas.MainEquivalence.Families.Proofs.SinglePositions

/-!
# Comparisons that are isomorphisms at single positions

A comparison of readings at the objects with their images is an isomorphism on a part of these if it
is one there at each position.

## Main result

* `SatakeTheory.MainEquivalence.Comparison.isIso_restrict_of_single`: it is one.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {Q : Type (u + 1)} [Category.{u} Q]
  {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {𝒴₁ 𝒴₂ : Type*} [Category* 𝒴₁] [Category* 𝒴₂] {P₁ : 𝒴₁ ⥤ O} {P₂ : 𝒴₂ ⥤ O}
  {R₁ : ImagedReadings hlift hfac P₁} {R₂ : ImagedReadings hlift hfac P₂}
  {Z : ObjectProperty (Operation π)} {x₁ : 𝒴₁} {x₂ : 𝒴₂}

/-- **A comparison is an isomorphism on a part** of the objects with their images if it is one there
at each single position. -/
theorem Comparison.isIso_restrict_of_single (c : Comparison R₁ R₂ Z x₁ x₂)
    (hR₁ : R₁.KeepsSelections) (hR₂ : R₂.KeepsSelections) {ρ : Operation π} (hρ : Z ρ)
    (Y : RootTuple ρ) (h₁ : P₁.obj x₁ = Y.tuple.whole) (h₂ : P₂.obj x₂ = Y.tuple.whole)
    {S : ClassicalPrestack k}
    {j : S.toBasedCategory ⥤ᵇ (imagedPrestack q hlift hfac ρ).toBasedCategory}
    (hj : ∀ l, IsIso ((mapHo (pullValues (deRhamMap j))).map
      (c.app hρ (RootTuple.single (Y.toPosition l)) h₁ h₂))) :
    IsIso ((mapHo (pullValues (deRhamMap j))).map (c.app hρ Y h₁ h₂)) := by
  let m := ofSymMon (isSymmetricMonoidalFunctor_pullValues (deRhamMap j))
  have hO := isOperatorCategory_homotopyIndex (valueTensor S.deRham)
  have e : m.functor ⋙ homotopyIndex (valueTensor S.deRham).proj = imagedIndex hlift hfac ρ :=
    m.over_eq
  have hl : ∀ {R T : FinPtd.{u + 1}} (φ : R ⟶ T) {a b} (f : a ⟶ b),
      (imagedIndex hlift hfac ρ).IsHomLift φ f →
        (homotopyIndex (valueTensor S.deRham).proj).IsHomLift φ (m.functor.map f) :=
    fun {_ _} φ {_ _} f h => have : (m.functor ⋙ _).IsHomLift φ f := e.symm ▸ h
      isHomLift_map_of_comp m.functor _ φ f
  have hπ : IsOperatorTuple (homotopyIndex (valueTensor S.deRham).proj)
      fun l => m.functor.map (R₂.select Y h₂ l) := fun l =>
    have h := ImagedReadings.isOperatorTuple_select hR₂ Y h₂ l
    (m.preservesUniversal _ (isUniversalArrow_of_isStronglyCocartesian h)).isStronglyCocartesian
      (hl _ _ h.toIsHomLift)
  have hu := hπ.isUniversalArrow_of_components hO
    ((Functor.congr_obj e _).trans (Functor.congr_obj (R₂.read_index ρ) ⟨Y, x₂, h₂⟩))
    (m.functor.map (c.app hρ Y h₁ h₂)) fun l => by
      have : IsIso (m.functor.map _) := hj l
      have e' := c.naturality hρ (Y.select l) h₁ h₂ h₁ h₂ (IsHomLift.id h₁) (IsHomLift.id h₂)
      exact ((m.functor.map_comp _ _).symm.trans ((congrArg m.functor.map e'.symm).trans
        (m.functor.map_comp _ _))) ▸ (m.preservesUniversal _
          ((ImagedReadings.isOperatorTuple_select hR₁ Y h₁).isUniversalArrow l)).comp
            (isUniversalArrow_of_isIso _)
  have := hl _ _ (c.isHomLift hρ Y h₁ h₂)
  have hb := IsHomLift.fac' (homotopyIndex (valueTensor S.deRham).proj)
    (𝟙 ((RootTuple.part ρ).obj Y)) (m.functor.map (c.app hρ Y h₁ h₂))
  have : IsIso ((homotopyIndex (valueTensor S.deRham).proj).map
    (m.functor.map (c.app hρ Y h₁ h₂))) := hb ▸ inferInstance
  exact hu.isIso

end SatakeTheory.MainEquivalence

end
