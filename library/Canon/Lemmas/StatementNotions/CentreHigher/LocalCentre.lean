/-
The centre of an algebra near a prime at which it is an Azumaya algebra.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Central.End
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange

/-!
# The centre near an Azumaya prime

## Main results

* `StatementNotions.CentreHigher.mem_range_of_isAzumaya`: the centre of an Azumaya algebra.
* `StatementNotions.CentreHigher.exists_notMem_algebraMap_mul_eq`: central elements are fractions.
-/

open TensorProduct

namespace StatementNotions.CentreHigher

/-- **The centre of an Azumaya algebra** over a local ring consists of the scalars. -/
theorem mem_range_of_isAzumaya {R A : Type*} [CommRing R] [IsLocalRing R] [Ring A] [Algebra R A]
    [IsAzumaya R A] {z : A} (hz : ∀ a, Commute z a) : ∃ r, algebraMap R A r = z := by
  have : Module.Free R A := Module.free_of_flat_of_isLocalRing
  have h : Algebra.lmul R A z ∈ Subalgebra.center R (Module.End R A) := by
    refine Subalgebra.mem_center_iff.2 fun f => ?_
    obtain ⟨t, rfl⟩ := (IsAzumaya.bij (R := R) (A := A)).2 f
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, add_mul, mul_add, hs, ht]
    | tmul a b =>
      refine LinearMap.ext fun x => ?_
      simp [← mul_assoc, (hz a).eq]
  rw [Algebra.IsCentral.center_eq_bot] at h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h
  refine ⟨r, ?_⟩
  have := LinearMap.congr_fun hr 1
  simpa [Algebra.algebraMap_eq_smul_one] using this

/-- Near a prime at which an algebra is Azumaya, its central elements are fractions of scalars. -/
theorem exists_notMem_algebraMap_mul_eq {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    {p : Ideal S} [p.IsPrime] [IsAzumaya (Localization.AtPrime p) (Localization.AtPrime p ⊗[S] R)]
    {z : R} (hz : ∀ a, Commute z a) :
    ∃ s ∉ p, ∃ r, algebraMap S R s * z = algebraMap S R r := by
  obtain ⟨c, hc⟩ := mem_range_of_isAzumaya (R := Localization.AtPrime p)
    (z := (1 ⊗ₜ z : Localization.AtPrime p ⊗[S] R)) fun a => by
      induction a using TensorProduct.induction_on with
      | zero => exact .zero_right _
      | add a b ha hb => exact ha.add_right hb
      | tmul s a => simp [Commute, SemiconjBy, (hz a).eq]
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl c
  let f : R →ₗ[S] Localization.AtPrime p ⊗[S] R := TensorProduct.mk S _ R 1
  have : IsLocalizedModule p.primeCompl f := (isLocalizedModule_iff_isBaseChange p.primeCompl
    (Localization.AtPrime p) f).2 (TensorProduct.isBaseChange S R _)
  have h : f (algebraMap S R s * z) = f (algebraMap S R r) := by
    have h1 (x : S) : f (algebraMap S R x) = algebraMap S _ x := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      exact (Algebra.algebraMap_eq_smul_one x).symm
    have h2 (x y : R) : f (x * y) = f x * f y := by simp [f]
    rw [h2, h1, h1, show f z = _ from hc.symm,
      IsScalarTower.algebraMap_apply S (Localization.AtPrime p), ← map_mul,
      IsLocalization.mk'_spec', ← IsScalarTower.algebraMap_apply]
  obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists p.primeCompl f).1 h
  refine ⟨t * s, fun h => ?_, t * r, ?_⟩
  · exact (p.primeCompl.mul_mem t.2 s.2) h
  · rw [map_mul, mul_assoc, map_mul, ← Algebra.smul_def, ← Algebra.smul_def (t : S)]
    exact ht

end StatementNotions.CentreHigher
