/-
Lemmas only: values of the coefficients of Hahn series.
-/
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Values of the coefficients of Hahn series

An additive map of the coefficients that is linear along a homomorphism of rings gives such a map of
the Hahn series.
-/

noncomputable section

namespace HahnModule

variable {Γ : Type*} [PartialOrder Γ] {R S V : Type*} [CommRing R] [CommRing S] [AddCommGroup V]
  [Module R V]

/-- The series of the values of the coefficients. -/
def value (φ : V →+ S) : HahnModule Γ R V →+ HahnSeries Γ S where
  toFun f := ((of R).symm f).map φ
  map_zero' := HahnSeries.map_zero _
  map_add' _ _ := HahnSeries.map_add _

/-- The coefficients of the values. -/
theorem coeff_value (φ : V →+ S) (f : HahnModule Γ R V) (n : Γ) :
    (value φ f).coeff n = φ (((of R).symm f).coeff n) :=
  rfl

/-- A value which is linear along a homomorphism of rings is linear on series. -/
theorem value_smul [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ] {φ : V →+ S} {ev : R →+* S}
    (h : ∀ p y, φ (p • y) = ev p * φ y)
    (r : HahnSeries Γ R) (f : HahnModule Γ R V) :
    value φ (r • f) = HahnSeries.map r ev * value φ f := by
  classical
  ext n
  rw [coeff_value, coeff_smul, map_sum,
    HahnSeries.coeff_mul_right' ((of R).symm f).isPWO_support fun k hk hk' => hk (by
      rw [coeff_value, hk', map_zero])]
  refine (Finset.sum_subset_zero_on_sdiff (fun ij hij => ?_) (fun ij hij => ?_)
    fun ij hij => ?_).symm
  · obtain ⟨hi, hj, hij⟩ := Finset.mem_antidiagonal.1 hij
    exact (Finset.mem_vaddAntidiagonal _ _).2 ⟨fun h0 => hi (by
      change ev (r.coeff _) = 0
      rw [h0, map_zero]), hj, hij⟩
  · obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hij
    obtain ⟨-, hj, hs⟩ := (Finset.mem_vaddAntidiagonal _ _).1 h2
    have h4 : ev (r.coeff ij.1) = 0 := by
      by_contra h5
      exact h3 (Finset.mem_antidiagonal.2 ⟨h5, hj, hs⟩)
    exact (h _ _).trans (by rw [h4, zero_mul])
  · exact (h _ _).symm

end HahnModule

end
