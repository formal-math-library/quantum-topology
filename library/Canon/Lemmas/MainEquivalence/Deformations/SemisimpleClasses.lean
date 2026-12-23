import Canon.Lemmas.MainEquivalence.Deformations.ClassOperators
import Canon.TensorCat.Basic

/-!
# Operators on semisimple objects that give classes

Operators that are natural in the objects of a semisimple category give the classes of deformations
if they do for the simple objects.

## Main results

* `SatakeTheory.MainEquivalence.givesClass_of_simple`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits LanglandsSpectral.RankOne Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

universe v₁ v₂ u₁ u₂

section

variable {A C : Type*} [Category* A] [MonoidalCategory A] [Preadditive A] [Category* C]
  [MonoidalCategory C] [Preadditive C] (W : A ⥤ C) [W.Monoidal] [W.Additive]

/-- Multiples of a unitor, as maps with coefficients. -/
theorem withCoefficients_zsmul_rightUnitor_inv {U : A} {L : C} (n : ℤ) (a : W.obj (𝟙_ A) ⟶ L) :
    withCoefficients W (n • (ρ_ U).inv) a = n • ((ρ_ _).inv ≫ W.obj U ◁ (ε W ≫ a)) := by
  rw [withCoefficients, W.map_zsmul, Preadditive.zsmul_comp, Functor.Monoidal.map_rightUnitor_inv,
    Category.assoc, Category.assoc, Functor.Monoidal.μ_δ_assoc, ← MonoidalCategory.whiskerLeft_comp]

end

section

variable {A B K : Type*} [Category* A] [Category* B] [Preadditive B] [Category* K]
  [MonoidalCategory K] [Preadditive K] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {I : D ⥤ C} {S : C ⥤ D} [I.Monoidal] [I.Additive] {adj : I ⊣ S} {T : UnitTriangle adj}
  {R : A ⥤ D} [(R ⋙ I).Full] [(R ⋙ I).EssSurj]
  [∀ a, IsIso (adj.projectionMap (R.obj a) (𝟙_ C))] {J : K ⥤ D} [J.Monoidal] [J.Additive] {t : K}
  {κ : (J ⋙ I).obj t ⟶ T.degree} {W : B ⥤ K} [W.Additive]

/-- **Classes are seen on simple objects.** -/
theorem givesClass_of_simple [TensorCat.IsSemisimple B] {θ : ∀ U, W.obj U ⟶ W.obj U ⊗ t}
    (hθ : ∀ {U U' : B} (f : U ⟶ U'), W.map f ≫ θ U' = θ U ≫ W.map f ▷ t)
    (h : ∀ U, Simple U → GivesClass T R J κ (θ U)) (U : B) : GivesClass T R J κ (θ U) := by
  obtain ⟨x, hx⟩ := exists_isDeformationClass (T := T) (R := R) (J.obj (W.obj U))
  obtain ⟨n, s, b, hs, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject U
  suffices withCoefficients (J ⋙ I) (θ U) κ = x by
    unfold GivesClass
    rwa [this]
  have h₁ (i : Fin n) : (W ⋙ J ⋙ I).map (b.ι i ≫ e.inv) ≫ withCoefficients (J ⋙ I) (θ U) κ =
      (W ⋙ J ⋙ I).map (b.ι i ≫ e.inv) ≫ x := by
    have h₂ := IsDeformationClass.naturality (h (s i) (hs i)) hx (J.map (W.map (b.ι i ≫ e.inv)))
    have h₃ := map_comp_withCoefficients (J ⋙ I) (W.map (b.ι i ≫ e.inv)) (θ U) κ
    have h₄ := withCoefficients_comp_whiskerRight (J ⋙ I) (θ (s i)) κ (W.map (b.ι i ≫ e.inv))
    rw [hθ, ← h₄] at h₃
    exact h₃.trans h₂
  have h₅ : ∑ i, (W ⋙ J ⋙ I).map (e.hom ≫ b.π i) ≫ (W ⋙ J ⋙ I).map (b.ι i ≫ e.inv) = 𝟙 _ := by
    have h : ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv = 𝟙 U := by
      rw [← cancel_epi e.inv, ← cancel_mono e.hom, Preadditive.comp_sum, Preadditive.sum_comp]
      simpa using IsBilimit.total hb
    rw [← (W ⋙ J ⋙ I).map_id, ← h, Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ => ((W ⋙ J ⋙ I).map_comp _ _).symm
  rw [← Category.id_comp (withCoefficients (J ⋙ I) (θ U) κ), ← Category.id_comp x]
  change (𝟙 ((W ⋙ J ⋙ I).obj U)) ≫ _ = (𝟙 ((W ⋙ J ⋙ I).obj U)) ≫ _
  rw [← h₅, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, h₁]

end

end SatakeTheory.MainEquivalence

end
