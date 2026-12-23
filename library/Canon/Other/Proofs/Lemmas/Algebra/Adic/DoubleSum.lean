import Canon.Other.Proofs.Algebra.AdicSum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Expansions of sums of expansions

If every member of a family is expanded along `b` with coefficients `e i` tending to zero, and the
scalars `c i` tend to zero, then the sum of the `c i` multiples is expanded along `b` with
coefficients that depend on `c` and `e` alone and tend to zero.

## Main definitions

* `Canon.combinedCoefficient`: the coefficients.

## Main results

* `Canon.hasAdicSum_combinedCoefficient`: the expansion of the sum.
-/

open PowerSeries

namespace Canon

variable {k ι κ : Type*} [CommRing k] {c : ι → PowerSeries k}
  (hc : IsAdicNull (X : PowerSeries k) c) {e : ι → κ → PowerSeries k}

/-- The combined coefficients `∑ c i * e i J`. -/
noncomputable def combinedCoefficient (e : ι → κ → PowerSeries k) (J : κ) : PowerSeries k :=
  PowerSeries.mk fun p ↦ ∑ i ∈ (hc (p + 1)).toFinset, coeff p (c i * e i J)

theorem dvd_combinedCoefficient_sub (N : ℕ) (s : Finset ι) (hs : (hc N).toFinset ⊆ s) (J : κ) :
    (X : PowerSeries k) ^ N ∣ combinedCoefficient hc e J - ∑ i ∈ s, c i * e i J := by
  classical
  refine X_pow_dvd_iff.2 fun p hp ↦ ?_
  have h0 : ∀ (M : ℕ) i, i ∉ (hc M).toFinset → p < M → coeff p (c i * e i J) = 0 := by
    intro M i hi hpM
    obtain ⟨y, hy⟩ : ∃ y, c i = (X : PowerSeries k) ^ M • y := by simpa using hi
    rw [hy, smul_eq_mul, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  rw [combinedCoefficient, map_sub, coeff_mk, map_sum, sub_eq_zero]
  calc ∑ i ∈ (hc (p + 1)).toFinset, coeff p (c i * e i J)
      = ∑ i ∈ s ∪ (hc (p + 1)).toFinset, coeff p (c i * e i J) :=
        Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ h0 _ i hi (by omega)
    _ = ∑ i ∈ s, coeff p (c i * e i J) :=
        (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦
          h0 N i (fun h' ↦ hi (hs h')) hp).symm

/-- The combined coefficients tend to zero. -/
theorem isAdicNull_combinedCoefficient (he : ∀ i, IsAdicNull (X : PowerSeries k) (e i)) :
    IsAdicNull (X : PowerSeries k) (combinedCoefficient hc e) := fun N ↦ by
  classical
  refine Set.Finite.subset (((hc N).toFinset).finite_toSet.biUnion fun i _ ↦ he i N)
    fun J hJ ↦ ?_
  by_contra hne
  refine hJ ?_
  have hd := dvd_add (dvd_combinedCoefficient_sub (e := e) hc N _ subset_rfl J)
    (Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_right (show (X : PowerSeries k) ^ N ∣ e i J by
      by_contra h'
      exact hne (Set.mem_biUnion (Finset.mem_coe.2 hi) fun ⟨y, hy⟩ ↦ h' ⟨y, hy⟩)) (c i))
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, (sub_add_cancel (combinedCoefficient hc e J) _).symm.trans hy⟩

/-- A sum of expansions is expanded with the combined coefficients. -/
theorem hasAdicSum_combinedCoefficient {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
    {b : κ → M} {g : ι → M} {x : M}
    (hsum : ∀ i, HasAdicSum (X : PowerSeries k) (fun J ↦ e i J • b J) (g i))
    (hx : HasAdicSum (X : PowerSeries k) (fun i ↦ c i • g i) x) :
    HasAdicSum (X : PowerSeries k) (fun J ↦ combinedCoefficient hc e J • b J) x := fun N ↦ by
  classical
  obtain ⟨s₀, hs₀⟩ := hx N
  choose t ht using fun i ↦ hsum i N
  set s := s₀ ∪ (hc N).toFinset
  refine ⟨s.biUnion t, fun s' hs' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs₀ s Finset.subset_union_left
  choose v hv using fun J ↦ dvd_combinedCoefficient_sub (e := e) hc N s Finset.subset_union_right J
  have hts : ∀ i, ∃ z, i ∈ s → g i - ∑ J ∈ s', e i J • b J =
      (X : PowerSeries k) ^ N • z := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨z, hz⟩ := ht i s' ((Finset.subset_biUnion_of_mem t hi).trans hs')
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h' ↦ absurd h' hi⟩
  choose z hz using hts
  refine ⟨y + ∑ i ∈ s, c i • z i - ∑ J ∈ s', v J • b J, ?_⟩
  have key : x - ∑ J ∈ s', combinedCoefficient hc e J • b J = (x - ∑ i ∈ s, c i • g i) +
      ∑ i ∈ s, c i • (g i - ∑ J ∈ s', e i J • b J) -
        ∑ J ∈ s', (combinedCoefficient hc e J - ∑ i ∈ s, c i * e i J) • b J := by
    simp only [smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib, sub_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm (s := s)]
    abel
  rw [key, hy, Finset.sum_congr rfl fun i hi ↦ by rw [hz i hi, smul_comm]]
  simp only [hv, mul_smul, smul_sub, smul_add, Finset.smul_sum]

include hc in
/-- Multiples of series by scalars tending to zero have a sum. -/
theorem exists_hasAdicSum_series (z : ι → PowerSeries k) :
    ∃ x, HasAdicSum (X : PowerSeries k) (fun i ↦ c i • z i) x := by
  refine ⟨combinedCoefficient hc (fun i (_ : Unit) ↦ z i) (),
    fun N ↦ ⟨(hc N).toFinset, fun s hs ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := dvd_combinedCoefficient_sub (e := fun i (_ : Unit) ↦ z i) hc N s hs ()
  exact ⟨y, by simpa using hy⟩

end Canon
