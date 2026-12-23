import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.WeilModules
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.ScaledSystem

/-!
# Resolutions of Weil sheaves of modules

The category of Weil sheaves of modules has enough injective objects. Every Weil sheaf of modules is
the quotient of one without torsion.

## Main result

* `WebsterWilliamson.WeilModule.exists_epi_mono_smul_id`
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson.WeilModule

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

instance : EnoughInjectives (WeilModule S F R) := by
  have : HasLimitsOfShape ℕᵒᵖ (WeilModule S F R) := hasLimitsOfShape_of_reflective (const S F R)
  have : EnoughInjectives (ℕᵒᵖ ⥤ WeilModule S F R) :=
    .of_equivalence (systemEquivalence S F R).inverse
  have : (Functor.const ℕᵒᵖ : WeilModule S F R ⥤ _).PreservesMonomorphisms :=
    ⟨fun f _ ↦ have (m : ℕᵒᵖ) : Mono (((Functor.const ℕᵒᵖ).map f).app m) := ‹Mono f›
      NatTrans.mono_of_mono_app _⟩
  exact .of_adjunction (constLimAdj (J := ℕᵒᵖ))

/-- A Weil sheaf of modules is the quotient of one on which `c` is injective. -/
theorem exists_epi_mono_smul_id {c : ℕ} (hc : ∀ x : R, c • x = 0 → x = 0) (V : WeilModule S F R) :
    ∃ (P : WeilModule S F R) (p : P ⟶ V), Epi p ∧ Mono (c • 𝟙 P) := by
  obtain ⟨P, p, _, _⟩ :=
    FurtherNotions.WebsterWilliamson.exists_epi_mono_smul_id hc ((const S F R).obj V)
  have := (firstAdjunction S F R).isLeftAdjoint
  refine ⟨(first S F R).obj P, (first S F R).map p ≫ (firstAdjunction S F R).counit.app V,
    inferInstance, ?_⟩
  rw [← (first S F R).map_id, ← Functor.map_nsmul]
  infer_instance

end WebsterWilliamson.WeilModule
