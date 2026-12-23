import Canon.NumberTheory.PAdicHodge.AInfCohomology.ProEtale
import Mathlib.NumberTheory.Padics.Complex

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.AInfCohomology.ProEtale

variable (p : ℕ) [Fact p.Prime]

/-- The ring of integers `𝓞_ℂ_p = {x ∈ ℂ_p | v(x) ≤ 1}`. -/
abbrev OCp : Subring ℂ_[p] := (PadicComplex.valued p).v.integer

/-- `p` is not a unit of `𝓞_ℂ_p` (`v(p) = 1/p < 1`). -/
instance factNotIsUnitOCp : Fact ¬IsUnit ((p : ℕ) : OCp p) := ⟨fun h => by
  have hv := (Valuation.integer.integers (PadicComplex.valued p).v).isUnit_iff_valuation_eq_one.1 h
  rw [map_natCast, PadicComplex.valuation_p] at hv
  have : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [one_div, inv_eq_one] at hv
  exact this.ne' hv⟩

end NT.Witnesses.NumberTheory.PAdicHodge.AInfCohomology.ProEtale
