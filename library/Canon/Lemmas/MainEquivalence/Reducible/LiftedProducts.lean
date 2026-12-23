import Canon.Lemmas.MainEquivalence.Reducible.LiftedLabels

/-!
# Lifts of products of labels

If the labels lift to products of labels in two ways, with the same value of the lift, then so do
all products of labels.

## Main result

* `SatakeTheory.MainEquivalence.exists_hasLift_labelProduct`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒲 𝒥 𝒞 𝒞₀ 𝒟₀ 𝒲₀ : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞] [SymmetricCategory 𝒞]
  [Category* 𝒞₀] [MonoidalCategory 𝒞₀] [BraidedCategory 𝒞₀] [Category* 𝒟₀] [Category* 𝒲₀]
  {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟} {j : 𝒥 ⥤ 𝒲}
  {ι : e ⋙ Ψ ⟶ j ⋙ C} {J : 𝒲} {D : 𝒞 ⥤ 𝒞₀} [D.Braided] {γ : D.obj (C.obj J) ⟶ 𝟙_ 𝒞₀}
  {Ψ₀ : 𝒟₀ ⥤ 𝒞₀} {C₀ : 𝒲₀ ⥤ 𝒞₀} {q₁ q₂ : 𝒞₀ ⥤ 𝒞} [q₁.Monoidal] [q₂.Monoidal] {i₁ : q₁ ⋙ D ≅ 𝟭 _}
  [NatTrans.IsMonoidal i₁.hom] {i₂ : q₂ ⋙ D ≅ 𝟭 _} [NatTrans.IsMonoidal i₂.hom]

/-- **Products of labels lift in two ways** if their factors do. -/
theorem exists_hasLift_labelProduct
    (h₀ : ∀ U, ∃ (t : _) (n : D.obj (labelProduct Ψ C t) ≅ Ψ₀.obj U),
      HasLift ι i₁ γ n.hom ∧ HasLift ι i₂ γ n.hom)
    (h₁ : ∀ W, ∃ (t : _) (n : D.obj (labelProduct Ψ C t) ≅ C₀.obj W),
      HasLift ι i₁ γ n.hom ∧ HasLift ι i₂ γ n.hom)
    (s : FreeMonoidalCategory (𝒟₀ ⊕ 𝒲₀)) : ∃ (t : _)
      (n : D.obj (labelProduct Ψ C t) ≅ labelProduct Ψ₀ C₀ s),
      HasLift ι i₁ γ n.hom ∧ HasLift ι i₂ γ n.hom := by
  induction s with
  | of l => exact l.casesOn h₀ h₁
  | unit => exact ⟨.unit, (Functor.Monoidal.εIso D).symm, .unit, .unit⟩
  | tensor s s' hs hs' =>
    obtain ⟨t, n, h, k⟩ := hs
    obtain ⟨t', n', h', k'⟩ := hs'
    exact ⟨.tensor t t', (Functor.Monoidal.μIso D _ _).symm ≪≫ (n ⊗ᵢ n'), h.tensor h', k.tensor k'⟩

end SatakeTheory.MainEquivalence

end
