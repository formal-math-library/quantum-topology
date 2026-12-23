import Canon.Other.Proofs.Category.Center.Rigid
import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Other.Proofs.Lemmas.Category.Rigidity.Cocycle

/-!
# Sections of morphisms of the centre by averaging

If some weighted loop of a splitting family is an automorphism of the unit, a morphism of the
centre that has a section in the category has a section in the centre: the average of the section
is one up to that automorphism.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {ι : Type w} [Fintype ι] {s : ι → C} {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)} {δ : ι → k}

/-- A morphism of the centre with a section in the category has one in the centre, when a
weighted loop of a splitting family is invertible. -/
theorem exists_section_of_weightedLoop (h : IsSplittingFamily k s)
    (τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (hδ : ∀ i, τ (rightQuantumTrace (ψ i).inv) = δ i)
    (hE : IsIso (∑ i, δ i • leftQuantumTrace (ψ i).hom)) {X Y : DrinfeldCenter C} (p : X ⟶ Y)
    (r : Y.1 ⟶ X.1) (hr : r ≫ p.f = 𝟙 Y.1) : ∃ t : Y ⟶ X, t ≫ p = 𝟙 Y := by
  let av : ∀ {A B : DrinfeldCenter C}, (A.1 ⟶ B.1) → (A ⟶ B) := fun {A B} f =>
    { f := average s ψ δ f
      comm := fun U => by
        rw [← conjBraiding_average_of_functional h τ hδ f U, conjBraiding]
        simp }
  have hav : (av (r ≫ p.f) : Y ⟶ Y).f = unitEndAct (∑ i, δ i • leftQuantumTrace (ψ i).hom) Y.1 := by
    rw [hr]
    have h2 := loopAverage_whiskerRight ψ δ (𝟙 Y.1)
    rw [Category.id_comp] at h2
    refine Eq.trans ?_ h2
    change average s ψ δ (𝟙 Y.1) = loopAverage ψ δ fun i => 𝟙 Y.1 ▷ s i
    exact congrArg (loopAverage ψ δ) (funext fun i => conjBraiding_of_hom (𝟙 Y) (s i))
  have : IsIso (av (r ≫ p.f) : Y ⟶ Y).f := by
    rw [hav]
    refine ⟨unitEndAct (inv (∑ i, δ i • leftQuantumTrace (ψ i).hom)) Y.1, ?_, ?_⟩
    all_goals simp [unitEndAct_comp, unitEndAct_id]
  have : IsIso ((forget C).map (av (r ≫ p.f) : Y ⟶ Y)) := this
  have : IsIso (av (r ≫ p.f) : Y ⟶ Y) := isIso_of_reflects_iso _ (forget C)
  refine ⟨inv (av (r ≫ p.f) : Y ⟶ Y) ≫ av r, ?_⟩
  have hc : av r ≫ p = (av (r ≫ p.f) : Y ⟶ Y) := hom_ext (by
    have := average_comp s ψ δ (𝟙 Y) r p
    simp only [id_f, Category.id_comp] at this
    exact this.symm)
  rw [Category.assoc, hc, IsIso.inv_hom_id]

end Canon.DrinfeldCenter
