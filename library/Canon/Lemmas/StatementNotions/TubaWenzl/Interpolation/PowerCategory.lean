/-
Generic parameters have a semisimple tensor category.
-/
import Canon.Lemmas.StatementNotions.TubaWenzl.Completion
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Existence
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Generator
import Canon.Lemmas.StatementNotions.TubaWenzl.Interpolation.Span
import Canon.Lemmas.StatementNotions.TubaWenzl.ParameterTower

/-!
# The category of generic parameters

* `StatementNotions.IsGeneric.hasPowerCategory`: generic parameters are those of an object of a
  semisimple braided tensor category.
-/

namespace StatementNotions

open CategoryTheory MonoidalCategory TubaWenzl

universe v u

attribute [local instance] Interpolation.modelPairing in
/-- **The category of generic parameters.** Generic parameters are those of a self-dual object that
generates a semisimple braided tensor category. -/
theorem IsGeneric.hasPowerCategory {P : Param ℂ} (h : IsGeneric P) : HasPowerCategory.{v, u} P := by
  obtain ⟨D, rfl⟩ := Interpolation.exists_par_none h
  have hspan := Interpolation.span_isTangleValue D.modelPairing_coev D.modelPairing_ev
    fun hc _ => Interpolation.map_eq_smul hc fun _ => rfl
  obtain ⟨T, hT, hcond⟩ := exists_tower_of_crossingData D.crossingData
  exact h.hasPowerCategory_of_span hT
    (isNondegenerate_of_comp hcond (hT.genHom_surjective_of_span one_ne_zero fun n => hspan n n)
      Interpolation.bijective_algebraMap_unit Interpolation.exists_comp_ne_zero')
    hspan (Interpolation.exists_iso_lpow _) Interpolation.exists_comp_ne_zero

end StatementNotions
