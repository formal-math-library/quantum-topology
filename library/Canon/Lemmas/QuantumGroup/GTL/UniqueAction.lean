/-
The action of the quantum loop algebra on a non-congruent module over the Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.LoopModule

/-!
# The action of Gautam and Toledano Laredo exists and is unique

On the space of every non-congruent module over the Yangian the formulas of Gautam and Toledano
Laredo define exactly one action of the quantum loop algebra.

## Main results

* `QuantumGroup.GTL.existsUnique_isGTLAction`
-/

open scoped Real ModuleCat

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] {c : Bool → I → ℂ}

/-- **The formulas define an action.**  On a non-congruent module over the Yangian exactly one
action of the quantum loop algebra is given by the formulas of Gautam and Toledano Laredo. -/
theorem existsUnique_isGTLAction (hV : IsNonCongruentModule C ħ V)
    (hq : (q : ℂ) = Complex.exp (π * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    ∃! f : QuantumAffine C q →ₐ[ℂ] Module.End ℂ V,
      @IsGTLAction I C ħ V _ _ _ _ (twist f) _ _ q _ c (twistEquiv f) := by
  have := hV.1
  have hħ0 : ħ ≠ 0 := by simpa using hħ 0
  obtain ⟨f, hf, h⟩ := exists_gtlHom (isNonCongruent_xiPoles hħ0 hV) hq hħ hc
    (hasBoundIn_xiPoles (C := C) hħ0 V)
  exact ⟨f, hf, fun g hg => AlgHom.ext fun a => LinearMap.ext fun v => h _ _ hg a v⟩

end QuantumGroup.GTL
