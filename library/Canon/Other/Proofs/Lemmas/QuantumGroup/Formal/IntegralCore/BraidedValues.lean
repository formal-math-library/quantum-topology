import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.SlotValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistValues

/-!
# Integral tables of twist forms

The twist form is given by a table of values at the rescaled monomials. If its values at a scaled
family are in the ring of the integral core and, up to a non-zero multiple, the scalars times
Laurent polynomials in `v`, that table is integral.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Lemma 7.2 and the proof of Theorem 7.3.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.isIntegralTable_twistFormValue`: the table is integral.
-/

open PowerSeries
open scoped LaurentPolynomial

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  (h : IsStandardData D d w) {ι : Type*} {e : ι → FormalQuantumGroup D.a d}
  {s : ι → PowerSeries ℂ}

/-- A value of a twist form is the sum of the table of its values against the expansion of the
element. -/
theorem exists_expansion_of_isTwistFormValue {ε : ℤˣ} {t : PBWIndex w → PowerSeries ℂ}
    (ht : ∀ K, IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (t K))
    {y : RootPower D.a d 1} {z : PowerSeries ℂ} (hy : IsTwistFormValue D d w ε y z) :
    ∃ c : PBWIndex w → PowerSeries ℂ, IsAdicNull (X : PowerSeries ℂ) c ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K • coreTensorBasis D d w h fun _ : Fin 1 ↦ K) y ∧
      HasAdicSum (X : PowerSeries ℂ) (fun K ↦ c K * t K) z := by
  classical
  obtain ⟨r, x, hr, hx, _, f, c, hf, hc, hsum, hz⟩ := hy
  have hv : ∀ K, IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (f K) :=
    fun K ↦ ⟨r, x, hr, hx, h, f, Pi.single K 1, hf, isAdicNull_single K 1,
      by
        convert hasAdicSum_single (t := (X : PowerSeries ℂ)) K
          (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) using 1
        funext L
        rcases eq_or_ne L K with rfl | hL <;> simp [*],
      by
        convert hasAdicSum_single (t := (X : PowerSeries ℂ)) K (f K) using 1
        funext L
        rcases eq_or_ne L K with rfl | hL <;> simp [*]⟩
  obtain rfl : t = f := funext fun K ↦ (ht K).unique h.isTopologicalBasis h.isUnit_det (hv K)
  exact ⟨c, hc, hsum, by simpa [mul_comm] using hz⟩

/-- A twist form with integral values at the scaled family is an integral table. -/
theorem isIntegralTable_twistFormValue {ε : ℤˣ} {t : PBWIndex w → PowerSeries ℂ}
    (ht : ∀ K, IsTwistFormValue D d w ε (coreTensorBasis D d w h fun _ : Fin 1 ↦ K) (t K))
    (hval : ∀ J, ∃ z ∈ rootCyclotomicRing,
      IsTwistFormValue D d w ε (s J • rootLeg D.a d 0 (e J)) z ∧
        ∃ a g : ℤ[T;T⁻¹], a ≠ 0 ∧ parameterHom a * z = s J * parameterHom g) :
    IsIntegralTable h e s t := fun J ↦
  let ⟨z, hzR, hJ, ha⟩ := hval J
  let ⟨c, hc, hsum, hz⟩ := h.exists_expansion_of_isTwistFormValue ht hJ
  ⟨c, z, hc, hsum, hz, hzR, ha⟩

end Canon.FormalQuantumGroup.IsStandardData

end
