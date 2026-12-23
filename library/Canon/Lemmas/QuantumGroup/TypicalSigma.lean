/-
The module `V_0` of the unrolled quantum group of `sl(2)` is none of the modules `σ^k`, `k ≠ 0`.
-/
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledSimplicity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The module `V_0` and the modules `σ^k`

* `QuantumGroup.UnrolledSl2.typicalModule_zero_ne_sigmaModule`: for `k ≠ 0` the module `V_0` is
  not the module `σ^k`: for `r ≥ 2` their dimensions differ, and for `r = 1` their weights.
-/

open CategoryTheory

namespace QuantumGroup

namespace UnrolledSl2

/-- For `k ≠ 0` the module `V_0`, of dimension `r` and highest weight `r - 1`, is not the
one-dimensional module `σ^k`, of weight `2 k r'`. -/
theorem typicalModule_zero_ne_sigmaModule {r : ℕ} [NeZero r] {k : ℤ} (hk : k ≠ 0) :
    typicalModule r 0 ≠ sigmaModule r k := by
  intro h
  have e : typicalModule r 0 ≅ sigmaModule r k := eqToIso h
  have hf := finrank_eq_of_fdRep_iso ((ObjectProperty.ι _).mapIso e)
  simp only [ObjectProperty.ι_obj] at hf
  have h1 : Module.finrank ℂ (typicalModule r 0).obj.V = r := Module.finrank_fin_fun ℂ
  have h2 : Module.finrank ℂ (sigmaModule r k).obj.V = 1 := Module.finrank_fin_fun ℂ
  rw [h1, h2] at hf
  subst hf
  have hw := eq_of_highestWeightRep_iso one_ne_zero _ _ ((ObjectProperty.ι _).mapIso e)
  have hw' : ((if Even 1 then k else 2 * k : ℤ) : ℂ) = 0 := by
    have h3 : ((if Even 1 then k else 2 * k : ℤ) : ℂ) * ((1 : ℕ) : ℂ) = 0 + ((1 : ℕ) : ℂ) - 1 :=
      hw.symm
    simpa using h3
  have hz : (if Even 1 then k else 2 * k : ℤ) = 0 := by exact_mod_cast hw'
  rw [if_neg (by decide)] at hz
  omega

end UnrolledSl2

end QuantumGroup
