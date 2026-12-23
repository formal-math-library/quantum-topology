import Canon.Lemmas.MainEquivalence.Centre.IsotypicArrows

/-!
# Values of the summands on which a finite group acts by a character

Let a finite group act on all objects of a category `C`, and let `w : C ⥤ A`, `s : A ⥤ B` be
functors.  If the maps to `s (w M)` are the families of maps to `s Z`, indexed by the group, the
summand of `M` on which the group acts by a character has the value `s Z`.

## Main results

* `SatakeTheory.MainEquivalence.isIso_map_isotypicPart`
-/

open CategoryTheory
open scoped IsMulCommutative

namespace SatakeTheory.MainEquivalence

variable {k : Type*} [Field k] [CharZero k] {C A B : Type*} [Category* C] [Category* A]
  [Category* B] [Preadditive C] [Linear k C] [IsIdempotentComplete C] [Preadditive B] [Linear k B]
  {Γ : Type*} [Group Γ] [Finite Γ] {ρ : Γ →* CatCenter C} {χ : Γ →* kˣ}

/-- **The value of the summand of a character.** If maps to the value of an object are families of
maps to `s Z` that the group permutes, the summand of a character has the value `s Z`. -/
theorem isIso_map_isotypicPart {w : C ⥤ A} {s : A ⥤ B} [(w ⋙ s).Additive] [(w ⋙ s).Linear k]
    {Z : A} {M : C} {ε : w.obj M ⟶ Z}
    (h : ∀ V, Function.Bijective fun (g : V ⟶ s.obj (w.obj M)) (γ : Γ) =>
      g ≫ s.map (w.map ((ρ γ).app M) ≫ ε)) :
    IsIso (s.map (w.map ((fixedPartι k (twistAction ρ χ)).app M) ≫ ε)) := by
  let i : (isotypicPart ρ χ).obj M ⟶ M := (fixedPartι k (twistAction ρ χ)).app M
  let r : M ⟶ (isotypicPart ρ χ).obj M := (fixedPartπ k (twistAction ρ χ)).app M
  have hi : i ≫ r = 𝟙 _ := fixedPartι_π_app k (twistAction ρ χ) M
  have hM {V : B} (g : V ⟶ s.obj (w.obj M)) (γ : Γ) : g ≫ s.map (w.map ((ρ γ).app M) ≫ ε) =
      (g ≫ (w ⋙ s).map ((ρ γ).app M)) ≫ s.map ε := by
    rw [Functor.map_comp, Functor.comp_map, Category.assoc]
  have hγ (γ : Γ) : i ≫ (ρ γ).app M = (χ γ : k) • i := by
    rw [CatCenter.naturality, app_isotypicPart, Linear.smul_comp, Category.id_comp]
  have hχ {V : B} (g : V ⟶ s.obj (w.obj ((isotypicPart ρ χ).obj M))) (γ : Γ) :
      (g ≫ (w ⋙ s).map i) ≫ s.map (w.map ((ρ γ).app M) ≫ ε) =
        (χ γ : k) • (g ≫ s.map (w.map i ≫ ε)) := by
    rw [hM, Category.assoc g, ← Functor.map_comp, hγ, Functor.map_smul, Linear.comp_smul,
      Linear.smul_comp, Functor.map_comp, Category.assoc]
    rfl
  refine isIso_of_yoneda_map_bijective _ fun V => ⟨fun g g' hg => ?_, fun ψ => ?_⟩
  · have hg' : g ≫ (w ⋙ s).map i = g' ≫ (w ⋙ s).map i := (h V).1 (funext fun γ =>
      (hχ g γ).trans ((congrArg ((χ γ : k) • ·) hg).trans (hχ g' γ).symm))
    have h₁ := hg' =≫ (w ⋙ s).map r
    simp only [Category.assoc, ← Functor.map_comp, hi] at h₁
    simpa using h₁
  · obtain ⟨g, hg⟩ := (h V).2 fun γ => (χ γ : k) • ψ
    replace hg := congrFun hg
    change ∀ γ, g ≫ s.map (w.map ((ρ γ).app M) ≫ ε) = (χ γ : k) • ψ at hg
    have hg' (γ : Γ) : g ≫ (w ⋙ s).map ((ρ γ).app M) = (χ γ : k) • g := by
      refine (h V).1 (funext fun γ' => ?_)
      change _ ≫ s.map _ = _ ≫ s.map _
      rw [Linear.smul_comp, hg, hM, Category.assoc g, ← Functor.map_comp, ← CatCenter.mul_app,
        ← map_mul, ← hM, hg, map_mul, Units.val_mul, mul_smul]
    refine ⟨g ≫ (w ⋙ s).map r, ?_⟩
    have h₁ : g ≫ (w ⋙ s).map (r ≫ i) = g := comp_map_isotypicPart (w ⋙ s) hg'
    have h₂ : g ≫ s.map ε = ψ := by simpa using hg 1
    refine Eq.trans ?_ ((congrArg (· ≫ s.map ε) h₁).trans h₂)
    simp [i]

end SatakeTheory.MainEquivalence
