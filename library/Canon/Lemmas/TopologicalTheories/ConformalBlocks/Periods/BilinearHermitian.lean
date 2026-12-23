/-
The Hermitian product of the holomorphic forms of a compact curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.BilinearTheta
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The Hermitian product of holomorphic forms

The product of two holomorphic forms `f`, `g` is the integral of `conj f * g`; it is Hermitian,
its diagonal is the energy, and only the zero form has energy zero.

## Main definitions

* `FarTopology.ConformalBlocks.holomorphicCore`: the inner product.
-/

open Set StableMappingClass.Moduli MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- The pairing with a conjugate is Hermitian. -/
theorem conj_formPairing_conj (f g : atlas ℂ X → ℂ → ℂ) :
    conj (formPairing (fun e z => conj (g e z)) f) = formPairing (fun e z => conj (f e z)) g := by
  obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
  simp only [formPairing, hC, Cutoffs.integral, map_sum, ← integral_conj]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext z
  obtain ⟨t, -, ht⟩ := C.nonneg j ((C.chart j).1.symm z)
  simp [ht, mul_comm]

/-- The product of a form with itself is its energy. -/
theorem re_formPairing_conj_self (f : atlas ℂ X → ℂ → ℂ) :
    (formPairing (fun e z => conj (f e z)) f).re = formEnergy f := by
  simp only [formPairing, formEnergy, Complex.normSq_eq_conj_mul_self]

/-- **The Hermitian product of holomorphic forms.** -/
@[instance_reducible]
def holomorphicCore : InnerProductSpace.Core ℂ (RiemannSurface.holomorphicOneForms X) where
  inner f g := formPairing (fun e z => conj (f.1 e z)) g.1
  conj_inner_symm f g := conj_formPairing_conj f.1 g.1
  re_inner_nonneg f := by
    have h : IsDensity fun e z => (Complex.normSq (conj (f.1 e z)) : ℂ) :=
      isDensity_normSq_of_mem (conjForm_mem f.2)
    have h0 : IsDensity fun (_ : atlas ℂ X) (_ : ℂ) => ((0 : ℝ) : ℂ) := fun e e' =>
      ⟨locallyIntegrableOn_const _, fun z _ => by simp⟩
    have h2 := integralForm_re_mono h0 h fun e z _ => Complex.normSq_nonneg _
    rw [RCLike.re_to_complex, re_formPairing_conj_self]
    simpa [formEnergy, integralForm, Cutoffs.integral, Complex.normSq_conj] using h2
  add_left f g h := by
    rw [Submodule.coe_add]
    exact formPairing_conj_add (holomorphicOneForms_le_realClosedForms f.2)
      (holomorphicOneForms_le_realClosedForms g.2) h.2
  smul_left f g r := by
    rw [formPairing, formPairing, ← integralForm_smul]
    congr 1
    funext e z
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  definite f h := Subtype.ext (eq_zero_of_formPairing_conj_eq_zero f.2 h)

end FarTopology.ConformalBlocks

end
