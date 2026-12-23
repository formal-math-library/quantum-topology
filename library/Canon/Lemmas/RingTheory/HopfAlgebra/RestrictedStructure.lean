import Canon.Lemmas.RingTheory.HopfSubalgebraRestrict
import Canon.RingTheory.HopfAlgebra.RestrictedStructure

/-!
# Restricted structures and Hopf subalgebras

A subalgebra of a Hopf algebra over a field has a restricted Hopf algebra structure exactly when it
is a Hopf subalgebra.

## Main results

* `Checks.HopfAlgebra.exists_isRestrictedStructure_iff`: the equivalence of the two.
-/

open HopfAlgebra

namespace Checks.HopfAlgebra

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {K : Subalgebra k H}

/-- A subalgebra with a restricted structure is closed under the comultiplication and the
antipode. -/
theorem isHopfSubalgebra {i : HopfAlgebra k K} (h : IsRestrictedStructure K i) :
    IsHopfSubalgebra K := by
  have ha : i.toAlgebra = K.algebra := by
    obtain ⟨f, hf⟩ := h
    refine Algebra.algebra_ext _ _ fun r => Subtype.ext ?_
    let _ := i.toAlgebra
    let _ := i
    exact (hf _).1.symm.trans ((f : K →ₐ[k] H).commutes r)
  obtain @⟨@⟨@⟨a, _, _, _, _, _⟩, _⟩, _, _⟩ := i
  change a = K.algebra at ha
  subst ha
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hv : f.toCoalgHom.toLinearMap = K.val.toLinearMap := LinearMap.ext fun y => (hf y).1
    have h₁ := LinearMap.congr_fun f.toCoalgHom.map_comp_comul ⟨x, hx⟩
    rw [hv] at h₁
    exact ⟨_, h₁⟩
  · rw [← (hf ⟨x, hx⟩).2]
    exact Subtype.prop _

/-- A subalgebra has a restricted structure exactly when it is a Hopf subalgebra. -/
theorem exists_isRestrictedStructure_iff :
    (∃ i : HopfAlgebra k K, IsRestrictedStructure K i) ↔ IsHopfSubalgebra K :=
  ⟨fun ⟨_, h⟩ => isHopfSubalgebra h, fun h => h.exists_hopfAlgebra_bialgHom⟩

end Checks.HopfAlgebra
