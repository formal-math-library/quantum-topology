import Canon.Lemmas.MainEquivalence.DeepCoweights.CartanMatrix
import Canon.Lemmas.MainEquivalence.DeepCoweights.LeastVector

/-!
# Coweights that are orthogonal to all simple roots but one

A Cartan matrix is invertible over the rational numbers. So for each simple root there is a sum of
coroots on which it is positive and the other simple roots vanish.

## Main results

* `MainEquivalence.exists_coweight`: one simple root.
* `MainEquivalence.exists_leviCoweight`: a set of simple roots.
-/

open Matrix

namespace MainEquivalence

/-- **A central coweight**: a sum of coroots on which one simple root is positive and the others
vanish. -/
theorem exists_coweight {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) {l : ι} (hl : l ∈ b.support) :
    ∃ ν ∈ AddSubgroup.closure (Set.range P.coroot), 0 < P.root' l ν ∧
      ∀ i ∈ b.support, i ≠ l → P.root' i ν = 0 := by
  classical
  obtain ⟨v, -, hv⟩ := exists_eq_mulVec_eq (nonneg_of_cartanMatrix_mulVec b) ∅
    (Pi.single ⟨l, hl⟩ 1)
  obtain ⟨⟨m, hm⟩, hz⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose z hz using hz
  have hz' i : (z i : ℚ) = m * v i := by simpa using hz i
  have h (j : b.support) : P.root' j (∑ i, (m * z i) • P.coroot i) =
      m * m * (Pi.single ⟨l, hl⟩ 1 : b.support → ℤ) j := by
    have h1 : (P.root' j (∑ i, (m * z i) • P.coroot i) : ℚ) =
        m * m * (b.cartanMatrix.map (Int.cast : ℤ → ℚ) *ᵥ v) j := by
      simp only [map_sum, map_smul, mulVec, dotProduct, map_apply, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [P.root'_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ]
      simp only [smul_eq_mul, Int.cast_mul, hz', RootPairing.Base.cartanMatrix]
      ring!
    rw [hv j (Set.notMem_empty j)] at h1
    rcases eq_or_ne j ⟨l, hl⟩ with rfl | hj
    · simp only [Pi.single_eq_same] at h1 ⊢
      exact_mod_cast h1
    · simp only [Pi.single_eq_of_ne hj, mul_zero] at h1 ⊢
      exact_mod_cast h1
  refine ⟨∑ i : b.support, (m * z i) • P.coroot i, sum_mem fun i _ ↦
    zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _, ?_, fun i hi hil ↦ ?_⟩
  · rw [h ⟨l, hl⟩]
    simpa using nonZeroDivisors.ne_zero hm
  · rw [h ⟨i, hi⟩]
    simp [hil]

/-- **A coweight of a set of simple roots**: it is negative on them and zero on the others. -/
theorem exists_leviCoweight {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (b : P.Base) (J : Set b.support) :
    ∃ l : X →+ ℤ, (∀ j ∈ J, l (P.root j) < 0) ∧ ∀ j ∉ J, l (P.root j) = 0 := by
  classical
  choose ν _ hν hν' using fun l : b.support ↦ exists_coweight b l.2
  have h (i j : b.support) (hij : j ≠ i) : P.toLinearMap (P.root i) (ν j) = 0 :=
    hν' j i i.2 (Subtype.coe_injective.ne hij.symm)
  refine ⟨(-∑ j ∈ J.toFinset, P.toLinearMap.flip (ν j)).toAddMonoidHom, fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · simpa [Finset.sum_eq_single_of_mem i (Set.mem_toFinset.2 hi) fun j _ hj ↦ h i j hj] using hν i
  · simpa using Finset.sum_eq_zero fun j hj ↦ h i j fun h' ↦ hi (h' ▸ Set.mem_toFinset.1 hj)

end MainEquivalence
