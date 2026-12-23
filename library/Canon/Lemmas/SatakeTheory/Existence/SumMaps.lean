import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedValues
import Canon.Lemmas.SatakeTheory.Existence.Joins.Words
import Canon.Lemmas.SatakeTheory.Existence.TupleSums

/-!
# Maps out of tuples of sums

A map out of a tuple of sums over an operator that forgets some members is a map out of the tuple of
the others.  So it is determined by its restrictions to the tuples of summands, if there are any.

## Main results

* `SatakeTheory.KeepsSums.eq_of_tuple`
-/

universe w v u

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

variable {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {Λ : Type*} [Nonempty Λ]
  {E : Λ → 𝒳} {K : 𝒳} {κ : ∀ l, E l ⟶ K}

/-- **Maps out of a tuple of sums** over any operator are determined by their restrictions to the
tuples of summands. -/
theorem KeepsSums.eq_of_tuple (h : KeepsSums P κ) (hP : HasTuples P) (hK : P.obj K = steps 1)
    (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) {p : ℕ} {S : 𝒳} {F : (Fin p → Λ) → 𝒳}
    (hS : P.obj S = steps p) (m : Fin p → (S ⟶ K))
    (hm : ∀ a, P.IsStronglyCocartesian (singleStep a) (m a)) (e : ∀ x a, F x ⟶ E (x a))
    (he : ∀ x a, P.IsStronglyCocartesian (singleStep a) (e x a)) (t : ∀ x, F x ⟶ S)
    (ht : ∀ x, P.IsHomLift (𝟙 (steps p)) (t x)) (htm : ∀ x a, t x ≫ m a = e x a ≫ κ (x a))
    {c : FactorisationColour.{w}} {D : 𝒳} {f : steps p ⟶ single c} {ψ ψ' : S ⟶ D}
    (hψ : P.IsHomLift f ψ) (hψ' : P.IsHomLift f ψ') (hx : ∀ x, t x ≫ ψ = t x ≫ ψ') : ψ = ψ' := by
  obtain ⟨q, g, φ, hφ, o, rfl⟩ := exists_select_word f
  have hP' := hP.hasStepTuples
  have hg := selectSteps_singleStep.{w} g
  -- the members that are kept
  obtain ⟨S', ρ, hρ⟩ := hP'.exists_lift (selectSteps g) hS
  have hS' := IsHomLift.codomain_eq P (selectSteps g) ρ
  choose m' hm' hρm using fun b => exists_fac hρ (hm (g b)).toIsHomLift (hg b).symm
  have hms := fun b => isStronglyCocartesian_of_fac hρ (hm' b) (hρm b ▸ hm (g b)) (hg b).symm
  choose F' e' hF' he' using fun y : Fin q → Λ => hP'.exists_tuple (fun b => E (y b)) fun b =>
    IsHomLift.domain_eq P (𝟙 (steps 1)) (κ (y b))
  choose t' ht' _ using fun y => hP'.existsUnique_lift m' hS' hms (𝟙 (steps q)) (hF' y)
    (fun b => e' y b ≫ κ (y b)) fun b => by
      have := he' y b
      infer_instance
  obtain ⟨ψ, h₁, rfl⟩ := exists_fac hρ hψ rfl
  obtain ⟨ψ', h₂, rfl⟩ := exists_fac hρ hψ' rfl
  refine congrArg (ρ ≫ ·) ((h.isSumOver_tuple hP' hK hκ hS' m' hms e' he' t' (fun y => (ht' y).1)
    (fun y => (ht' y).2) (word φ hφ o) (fun _ => Option.some_ne_none _)
    (IsHomLift.codomain_eq P (word φ hφ o) ψ) (fun y => t' y ≫ ψ') fun y =>
      isHomLift_comp (ht' y).1 h₂ (Category.id_comp _).symm).unique ⟨h₁, fun y => ?_⟩
        ⟨h₂, fun _ => rfl⟩)
  obtain ⟨x, rfl⟩ := g.injective.surjective_comp_right y
  have hF := IsHomLift.domain_eq P (𝟙 (steps p)) (t x)
  obtain ⟨σ, ⟨hσ, hσe⟩, -⟩ := hP'.existsUnique_lift (e' (x ∘ g)) (hF' _) (he' _) (selectSteps g) hF
    (fun b => e x (g b)) fun b => hg b ▸ (he x (g b)).toIsHomLift
  have hs : ∀ b : Fin q, singleStep.{w} b = positionMap (steps q) b := fun b =>
    selectSteps_eq_positionMap _
  have hσs : P.IsStronglyCocartesian (selectSteps g) σ :=
    hP.isStronglyCocartesian_of_members (Y := steps q) (π := e' (x ∘ g))
      (fun b => hs b ▸ he' _ b) hσ fun b => by
        have hb := he x (g b)
        rw [← hσe b, ← hg b] at hb
        exact hs b ▸ hb
  have key : σ ≫ t' (x ∘ g) = t x ≫ ρ := (hP'.existsUnique_lift m' hS' hms (selectSteps g) hF
    (fun b => e x (g b) ≫ κ (x (g b))) fun b => by
      rw [hg b]
      have := he x (g b)
      infer_instance).unique
    ⟨isHomLift_comp hσ (ht' _).1 (Category.comp_id _).symm, fun b => by
      rw [Category.assoc, (ht' _).2, ← Category.assoc, hσe]
      rfl⟩
    ⟨isHomLift_comp (ht x) hρ.toIsHomLift (Category.id_comp _).symm, fun b => by
      rw [Category.assoc, hρm, htm]⟩
  refine eq_of_fac hσs (isHomLift_comp (ht' _).1 h₁ (Category.id_comp _).symm)
    (isHomLift_comp (ht' _).1 h₂ (Category.id_comp _).symm) ?_
  rw [← Category.assoc, key, Category.assoc, hx, ← Category.assoc, ← key, Category.assoc]

end SatakeTheory
