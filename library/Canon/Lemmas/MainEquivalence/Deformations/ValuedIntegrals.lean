import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Values of functors at integrals, and maps that they kill

Integrals are the values of a left adjoint of a pullback.  Some functors keep them, so the value at
an integral is the integral of a value.

## Main results

* `SatakeTheory.MainEquivalence.exists_universal_value`: values at integrals are integrals.
* `SatakeTheory.MainEquivalence.comp_map_eq_zero_of_adjunction`: maps that are killed after a left
  adjoint.
* `SatakeTheory.MainEquivalence.comp_eq_zero_of_twist`: maps that are killed after a twist.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Limits

namespace SatakeTheory.MainEquivalence

/-- **The values of a functor at integrals are integrals**, in equivalent categories. -/
theorem exists_universal_value {T P S S₁ C C₁ : Type*} [Category* T] [Category* P] [Category* S]
    [Category* S₁] [Category* C] [Category* C₁] {q : T ⥤ P} {J : P ⥤ T} (adj : J ⊣ q) {A : P ⥤ S₁}
    {B : T ⥤ S} {r : S ⥤ S₁} (α : q ⋙ A ≅ B ⋙ r)
    (h : ∀ {N : P} {M : T} {η : N ⟶ q.obj M}, q.IsUniversalArrowTo η →
      r.IsUniversalArrowTo (A.map η ≫ α.hom.app M)) {L : S ⥤ C} [L.IsEquivalence] {L₁ : S₁ ⥤ C₁}
    [L₁.IsEquivalence] {r' : C ⥤ C₁} (ν : L ⋙ r' ≅ r ⋙ L₁) {G G' : P} (g : G ⟶ G') :
    ∃ (ζ : L₁.obj (A.obj G) ⟶ r'.obj (L.obj (B.obj (J.obj G))))
      (ζ' : L₁.obj (A.obj G') ⟶ r'.obj (L.obj (B.obj (J.obj G')))), r'.IsUniversalArrowTo ζ' ∧
        ζ ≫ r'.map (L.map (B.map (J.map g))) = L₁.map (A.map g) ≫ ζ' := by
  let u (G : P) : L₁.obj (A.obj G) ⟶ r'.obj (L.obj (B.obj (J.obj G))) :=
    L₁.map (A.map (adj.unit.app G) ≫ α.hom.app (J.obj G)) ≫ ν.inv.app (B.obj (J.obj G))
  refine ⟨u G, u G', (Functor.IsUniversalArrowTo.map_equivalence_iff ν.symm _).2
    (h (adj.isUniversalArrowTo_unit _)), ?_⟩
  have h₁ := ν.inv.naturality (B.map (J.map g))
  have h₂ := α.hom.naturality (J.map g)
  have h₃ := adj.unit.naturality g
  simp only [Functor.comp_map, Functor.id_map] at h₁ h₂ h₃
  simp only [u, assoc, ← h₁, ← L₁.map_comp_assoc, ← h₂]
  rw [← A.map_comp_assoc, ← A.map_comp_assoc, h₃]

variable {S T : Type*} [Category* S] [HasShift S ℤ] [HasZeroMorphisms S] {O : S} {i : ℤ}

/-- Maps that are killed after a left adjoint. -/
theorem comp_map_eq_zero_of_adjunction [Category* T] [HasShift T ℤ] [HasZeroMorphisms T]
    {e : S ⥤ T} {B : T ⥤ S} [B.CommShift ℤ] [B.PreservesZeroMorphisms] (adj : e ⊣ B) {G G' : T}
    {w : G ⟶ G'} (h : ∀ a : (e.obj O)⟦i⟧ ⟶ G, a ≫ w = 0) (x : O⟦i⟧ ⟶ B.obj G) :
    x ≫ B.map w = 0 := by
  let := adj.leftAdjointCommShift ℤ
  obtain ⟨y, rfl⟩ := (adj.homEquiv _ _).surjective x
  rw [← adj.homEquiv_naturality_right]
  have h₁ : y ≫ w = 0 := by
    rw [← cancel_epi ((e.commShiftIso i).inv.app O), comp_zero, ← assoc]
    exact h _
  rw [h₁]
  simp [Adjunction.homEquiv_unit]

/-- **Maps that are killed after a twist**, from the shifts of an object. -/
theorem comp_eq_zero_of_twist {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {L : S ⥤ C} [L.Full] [L.PreservesZeroMorphisms] {ℓ T : C}
    [(tensorRight ℓ).Faithful] {n : ℤ} (s : shiftFunctor S n ⋙ L ≅ L ⋙ tensorRight ℓ) {G G' : S}
    {φ : G ⟶ G'} (h : ∀ (i : ℤ) (y : O⟦i⟧ ⟶ G), y ≫ φ = 0) {M M' : C} {g : M ⟶ M' ⊗ T}
    {p : M ⊗ ℓ ⟶ L.obj G} {p' : L.obj G' ⟶ M' ⊗ T ⊗ ℓ}
    (hp : p ≫ L.map φ ≫ p' = g ▷ ℓ ≫ (α_ _ _ _).hom) (x : L.obj (O⟦i⟧) ⟶ M) : x ≫ g = 0 := by
  obtain ⟨y, hy⟩ := L.map_surjective (s.hom.app (O⟦i⟧) ≫ x ▷ ℓ ≫ p)
  have h₁ : y ≫ φ = 0 := by
    rw [← cancel_epi ((shiftFunctorAdd S i n).hom.app O), comp_zero, ← assoc]
    exact h _ _
  refine (tensorRight ℓ).map_injective ?_
  have h₂ : (x ≫ g) ▷ ℓ ≫ (α_ _ _ _).hom = 0 := by
    rw [comp_whiskerRight, assoc, ← hp, ← cancel_epi (s.hom.app (O⟦i⟧)), comp_zero]
    have h₃ := congrArg (· ≫ p') (congrArg L.map h₁)
    simpa [hy] using h₃
  rw [Functor.map_zero]
  exact zero_of_comp_mono _ h₂

end SatakeTheory.MainEquivalence
