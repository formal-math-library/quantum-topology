import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionPrimes
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ObjectCovectors

/-!
# Covectors of direct images along the projective line in all degrees

Let a triangulated category be glued from two parts, as crystals on the product of a space with the
projective line are glued from those on the two charts. A covector of the base belongs to the direct
image of an object in some degree if and only if it belongs to the object in some degree at some
point of the line, provided that there are points on both charts where it never does.

## Main results

* `CategoryTheory.ActionHom.primes_translate`: translates of translates.
* `CategoryTheory.Triangulated.LineGenerators.Presentation.exists_mem_primes_iff`: the covectors.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

open Limits DifferentialFrame

namespace ActionHom

variable {k A D C C' T : Type*} [Field k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  [Category* C] [Preadditive C] [Linear k C] [Category* C'] [Preadditive C'] [Linear k C']
  [CommRing T] [IsNoetherianRing T] {n : ℕ} (Φ : DifferentialFrame T (A ⊗[k] D) n) [HasShift C ℤ]
  [∀ d : ℤ, (shiftFunctor C d).Additive] [∀ d : ℤ, (shiftFunctor C d).Linear k] {F : C}
  (α : A →ₐ[k] End F)

/-- Maps to translates of translates. -/
theorem primes_translate {X : C} (ρ : D →ₐ[k] (End X)ᵐᵒᵖ) (d d' : ℤ) :
    primes Φ ρ (translateAction (translateAction α d) d') =
      primes Φ ρ (translateAction α (d + d')) :=
  primes_eq_of_iso Φ ρ ((shiftFunctorAdd C d d').symm.app F) fun a =>
    (shiftFunctorAdd C d d').inv.naturality (α a)

/-- Maps to images of translates of translates. -/
theorem primes_map_translate {X : C'} (ρ : D →ₐ[k] (End X)ᵐᵒᵖ) (R : C ⥤ C') [R.Additive]
    [R.Linear k] (d d' : ℤ) :
    primes Φ ρ ((R.mapEndAlgHom _).comp (translateAction (translateAction α d) d')) =
      primes Φ ρ ((R.mapEndAlgHom _).comp (translateAction α (d + d'))) :=
  primes_eq_of_iso Φ ρ (R.mapIso ((shiftFunctorAdd C d d').symm.app F)) fun a =>
    (R.map_comp _ _).symm.trans ((congrArg R.map
      ((shiftFunctorAdd C d d').inv.naturality (α a))).trans (R.map_comp _ _))

end ActionHom

universe u v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {P : Triangulated.GluedPair R₀ R₁ S₀ S₁} [S₀.Additive] [S₁.Additive] [Preadditive C]
  {k D E₀ E₁ E : Type*} [Field k] [Ring D] [Algebra k D] [Ring E₀] [Algebra k E₀] [Ring E₁]
  [Algebra k E₁] [Ring E] [Algebra k E] {φ₀ : D →ₐ[k] E₀} {φ₁ : D →ₐ[k] E₁} {ψ₀ : E₀ →ₐ[k] E}
  {ψ₁ : E₁ →ₐ[k] E} {L : LineOperators φ₀ φ₁ ψ₀ ψ₁} [Linear k C] [Linear k C₀] [Linear k C₁]
  [Linear k C₀₁] [R₀.Additive] [R₁.Additive] [R₀.Linear k] [R₁.Linear k] [S₀.Linear k]
  [S₁.Linear k] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive]
  [Pretriangulated C₀] [HasZeroObject C₁] [HasShift C₁ ℤ]
  [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [HasZeroObject C₀₁]
  [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁]
  [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₀.IsTriangulated] [S₁.IsTriangulated]
  [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- **Covectors of the direct image of an object along the projective line, in all degrees**: they
come from the covectors of the object that vanish along the line. -/
theorem Triangulated.LineGenerators.Presentation.exists_mem_primes_iff [R₀.IsLeftAdjoint]
    [R₁.IsLeftAdjoint] {V : LineGenerators S₀ S₁ L} {X : C} {σ : D →ₐ[k] (End X)ᵐᵒᵖ}
    (p : V.Presentation P σ) (hP : P.CommutesWithShift) {A : Type*} [Ring A] [Algebra k A] {G : C}
    (α : A →ₐ[k] End G) {T K : Type u} [CommRing T] [IsNoetherianRing T] [Algebra ℚ T] [Field K]
    [IsAlgClosed K] {n : ℕ} {Φ : DifferentialFrame T (A ⊗[k] D) n}
    {Ψ₀ : DifferentialFrame (Polynomial T) (A ⊗[k] E₀) (n + 1)}
    {Ψ₁ : DifferentialFrame (Polynomial T) (A ⊗[k] E₁) (n + 1)}
    (h₀ : IsLineFrame Φ Ψ₀ φ₀ L.t₀ L.d₀) (h₁ : IsLineFrame Φ Ψ₁ φ₁ L.t₁ L.d₁) {q : T →+* K}
    {ζ : Fin n → K} {u v : K}
    (hu : ¬ ∃ d : ℤ, lineCovector q ζ u ∈
      ActionHom.primes Ψ₀ V.ρ₀ ((R₀.mapEndAlgHom _).comp (translateAction α d)))
    (hv : ¬ ∃ d : ℤ, lineCovector q ζ v ∈
      ActionHom.primes Ψ₁ V.ρ₁ ((R₁.mapEndAlgHom _).comp (translateAction α d))) :
    (∃ d : ℤ, Φ.IsCharacteristic (ActionHom σ (translateAction α d)) q ζ) ↔
      (∃ (w : K) (d : ℤ), lineCovector q ζ w ∈
        ActionHom.primes Ψ₀ V.ρ₀ ((R₀.mapEndAlgHom _).comp (translateAction α d))) ∨
      ∃ (w : K) (d : ℤ), lineCovector q ζ w ∈
        ActionHom.primes Ψ₁ V.ρ₁ ((R₁.mapEndAlgHom _).comp (translateAction α d)) := by
  have h₂ (d : ℤ) := ActionHom.primes_map_translate Ψ₀ α V.ρ₀ R₀ d 1
  have h₃ (d : ℤ) := ActionHom.primes_map_translate Ψ₁ α V.ρ₁ R₁ d 1
  have h₄ (d : ℤ) := (ActionHom.primes_map_translate Ψ₀ (translateAction α d) V.ρ₀ R₀ 1 1).trans
    (ActionHom.primes_map_translate Ψ₀ α V.ρ₀ R₀ d (1 + 1))
  have h₅ (d : ℤ) := (ActionHom.primes_translate Φ (translateAction α d) σ 1 1).trans
    (ActionHom.primes_translate Φ α σ d (1 + 1))
  have key (d : ℤ) := p.isCharacteristic_iff hP (translateAction α d) h₀ h₁ (q := q) (ζ := ζ)
    (u := u) (u₀ := u) (u₁ := v) (v := u) (fun h => hu ⟨d, h⟩) (fun h => hu ⟨_, (h₂ d).subset h⟩)
    (fun h => hv ⟨_, (h₃ d).subset h⟩) (fun h => hu ⟨_, (h₄ d).subset h⟩)
  refine ⟨fun ⟨d, hd⟩ => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ e, d = e + (1 + 1) := ⟨d - 2, by ring⟩
    refine ((key d).1 ((h₅ d).superset hd)).imp ?_ ?_
    · exact fun ⟨w, hw⟩ => ⟨w, _, (h₂ d).subset hw⟩
    · exact fun ⟨w, hw⟩ => ⟨w, _, (h₃ d).subset hw⟩
  · rintro (⟨w, d, hw⟩ | ⟨w, d, hw⟩)
    · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by ring⟩
      exact ⟨_, (h₅ d).subset ((key d).2 (.inl ⟨w, (h₂ d).superset hw⟩))⟩
    · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by ring⟩
      exact ⟨_, (h₅ d).subset ((key d).2 (.inr ⟨w, (h₃ d).superset hw⟩))⟩

end CategoryTheory

end
