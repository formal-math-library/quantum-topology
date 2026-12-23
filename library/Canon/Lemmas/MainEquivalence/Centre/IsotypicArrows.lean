import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.MainEquivalence.FixedPart

/-!
# Universal arrows for the objects with a character of a finite group

Let a finite group act on all objects of a category `C`, and let `w : C ⥤ A`, `s : A ⥤ B` be
functors. Suppose that `w` has couniversal arrows `w M ⟶ Z` and that the maps to `s (w M)` are the
families of maps to `s Z`, indexed by the group. Then an arrow from `V` to the value of `y` that is
universal among the objects of `C` with a character `χ` is universal among all objects of `A`.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_of_isotypic`
-/

noncomputable section

open CategoryTheory
open scoped IsMulCommutative

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] [CharZero k] {C A B : Type*} [Category* C] [Category* A]
  [Category* B] [Preadditive C] [Linear k C] [IsIdempotentComplete C] [Preadditive B] [Linear k B]
  {Γ : Type*} [Group Γ] [Finite Γ] {ρ : Γ →* CatCenter C} {χ : Γ →* kˣ}

/-- Maps to the value of an object on which the group acts by a character factor through the value
of the summand of this character. -/
theorem comp_map_isotypicPart (v : C ⥤ B) [v.Additive] [v.Linear k] {V : B} {M : C}
    {g : V ⟶ v.obj M} (hg : ∀ γ, g ≫ v.map ((ρ γ).app M) = (χ γ : k) • g) :
    g ≫ v.map ((fixedPartπ k (twistAction ρ χ)).app M ≫
      (fixedPartι k (twistAction ρ χ)).app M) = g := by
  have := Fintype.ofFinite Γ
  have hg' (γ : Γ) : g ≫ v.map ((twistAction ρ χ γ).app M) = g := by
    rw [twistAction_app, v.map_smul, Linear.comp_smul, hg, inv_smul_smul₀ (χ γ).ne_zero]
  have h : g ≫ v.map ((∑ γ, twistAction ρ χ γ).app M) = (Nat.card Γ : k) • g := by
    rw [show (∑ γ, twistAction ρ χ γ).app M = ∑ γ, (twistAction ρ χ γ).app M from
      NatTrans.app_sum _ _ _, v.map_sum, Preadditive.comp_sum,
      Finset.sum_congr rfl fun γ _ => hg' γ]
    simp [Nat.cast_smul_eq_nsmul]
  rw [← NatTrans.comp_app, fixedPartπ_ι, centreAverage, finsum_eq_sum_of_fintype]
  simp [h, smul_smul]

/-- **Universal arrows to the objects with a character** are universal if the functor to the larger
category has couniversal arrows that the group splits. -/
theorem isUniversalArrowTo_of_isotypic {w : C ⥤ A} {s : A ⥤ B} [(w ⋙ s).Additive]
    [(w ⋙ s).Linear k]
    (hZ : ∀ Z : A, ∃ (M : C) (ε : w.obj M ⟶ Z),
      (∀ N, Function.Bijective fun f : N ⟶ M => w.map f ≫ ε) ∧
      ∀ V, Function.Bijective fun (g : V ⟶ s.obj (w.obj M)) (γ : Γ) =>
        g ≫ s.map (w.map ((ρ γ).app M) ≫ ε))
    {y : C} (hy : ∀ γ, (ρ γ).app y = (χ γ : k) • 𝟙 y) {V : B} {u : V ⟶ s.obj (w.obj y)}
    (hu : ∀ F, (∀ γ, (ρ γ).app F = (χ γ : k) • 𝟙 F) →
      Function.Bijective fun f : y ⟶ F => u ≫ (w ⋙ s).map f) : s.IsUniversalArrowTo u := by
  intro Z
  obtain ⟨M, ε, h₁, h₂⟩ := hZ Z
  have hf (f : y ⟶ M) (γ : Γ) : f ≫ (ρ γ).app M = (χ γ : k) • f := by
    rw [CatCenter.naturality, hy, Linear.smul_comp, Category.id_comp]
  have hv (f : y ⟶ M) (γ : Γ) : (u ≫ (w ⋙ s).map f) ≫ (w ⋙ s).map ((ρ γ).app M) =
      (χ γ : k) • (u ≫ (w ⋙ s).map f) := by
    rw [Category.assoc, ← Functor.map_comp, hf, Functor.map_smul, Linear.comp_smul]
  have hM (g : V ⟶ s.obj (w.obj M)) (γ : Γ) : g ≫ s.map (w.map ((ρ γ).app M) ≫ ε) =
      (g ≫ (w ⋙ s).map ((ρ γ).app M)) ≫ s.map ε := by
    rw [Functor.map_comp, Functor.comp_map, Category.assoc]
  have he (f : y ⟶ M) : u ≫ s.map (w.map f ≫ ε) = (u ≫ (w ⋙ s).map f) ≫ s.map ε := by
    rw [Functor.map_comp, Functor.comp_map, Category.assoc]
  let i := (fixedPartι k (twistAction ρ χ)).app M
  let r := (fixedPartπ k (twistAction ρ χ)).app M
  refine (Function.Bijective.of_comp_iff _ (h₁ y)).1 ⟨fun f f' hff' => ?_, fun ψ => ?_⟩
  · have hg : u ≫ (w ⋙ s).map f = u ≫ (w ⋙ s).map f' := (h₂ V).1 (funext fun γ => by
      change _ ≫ s.map _ = _ ≫ s.map _
      rw [hM, hM, hv, hv, Linear.smul_comp, Linear.smul_comp, ← he, ← he]
      exact congrArg _ hff')
    have hr : f ≫ r = f' ≫ r := (hu _ (app_isotypicPart ρ χ M)).1 (by
      change u ≫ (w ⋙ s).map _ = u ≫ (w ⋙ s).map _
      rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, hg])
    have h₀ (f : y ⟶ M) : f ≫ r ≫ i = f := comp_map_isotypicPart (𝟭 C) (hf f)
    rw [← h₀ f, ← h₀ f', ← Category.assoc, ← Category.assoc, hr]
  · obtain ⟨g, hg⟩ := (h₂ V).2 fun γ => (χ γ : k) • ψ
    have h := congrFun hg
    change ∀ γ, g ≫ s.map (w.map ((ρ γ).app M) ≫ ε) = (χ γ : k) • ψ at h
    have hg' (γ : Γ) : g ≫ (w ⋙ s).map ((ρ γ).app M) = (χ γ : k) • g := by
      refine (h₂ V).1 (funext fun γ' => ?_)
      change _ ≫ s.map _ = _ ≫ s.map _
      rw [Linear.smul_comp, h, hM, Category.assoc g, ← Functor.map_comp, ← CatCenter.mul_app,
        ← map_mul, ← hM, h, map_mul, Units.val_mul, mul_smul]
    obtain ⟨f, hf⟩ := (hu _ (app_isotypicPart ρ χ M)).2 (g ≫ (w ⋙ s).map r)
    refine ⟨f ≫ i, (he _).trans ?_⟩
    rw [Functor.map_comp, ← Category.assoc, show u ≫ (w ⋙ s).map f = _ from hf, Category.assoc g,
      ← Functor.map_comp, comp_map_isotypicPart (w ⋙ s) hg']
    simpa using h 1

end SatakeTheory.MainEquivalence

end
