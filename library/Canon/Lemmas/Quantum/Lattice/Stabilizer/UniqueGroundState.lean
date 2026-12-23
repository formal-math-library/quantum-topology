/-
The unique gapped ground state of stabilizers that can be violated one at a time.
-/
import Canon.Lemmas.Quantum.Lattice.Stabilizer.GroundStates

/-!
# Stabilizers that can be violated one at a time

When for every word of a stabilizer family some Pauli word anticommutes with it and commutes with
the others, every ground state of the interaction has the value one at all the words. If moreover
only the products of stabilizers commute with all of them, there is one such state, and it has the
gap one.

## Main results

* `Quantum.Lattice.apply_pauliWord_eq_one`: the value of a ground state at a stabilizer.
* `Quantum.Lattice.IsStabilizerFamily.exists_isGappedGroundState`: the unique gapped ground state.
-/

open Filter Topology
open scoped ComplexOrder
open CStarAlgebra (IsState)

namespace Quantum.Lattice

variable {V : Type*} {I : Type*} {s : I → V →₀ ZMod 2 × ZMod 2}

/-- Words that can be violated one at a time are independent. -/
theorem linearIndependent_of_flip
    (hflip : ∀ j, ∃ r, ∀ i, wordPairing (s i) r ≠ 0 ↔ i = j) : LinearIndependent (ZMod 2) s := by
  classical
  refine linearIndependent_iff'.2 fun t g hg j hj => ?_
  obtain ⟨r, hr⟩ := hflip j
  have h := congrArg (wordPairingMap r) hg
  rw [map_sum, map_zero, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd hj h,
    map_smul, smul_eq_mul] at h
  · rwa [wordPairingMap_apply, (bit_eq_zero_or_one _).resolve_left ((hr j).2 rfl), mul_one] at h
  · rw [map_smul, smul_eq_mul, wordPairingMap_apply, not_not.1 fun h => hi ((hr i).1 h), mul_zero]

variable [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- A ground state has the value one at a stabilizer that some word violates alone. -/
theorem apply_pauliWord_eq_one {φ : A →ₗ[ℂ] ℂ} (hs : IsStabilizerFamily s)
    (hsupp : Function.Injective fun i => (s i).support)
    (hφ : IsGroundState ι (stabilizerInteraction s) φ) {j : I} {r : V →₀ ZMod 2 × ZMod 2}
    (hr : ∀ i, wordPairing (s i) r ≠ 0 ↔ i = j) : φ (pauliWord ι (s j)) = 1 := by
  classical
  have hι := hφ.isQuasiLocalAlgebra
  set S := pauliWord ι (s j) with hS
  set W := pauliWord ι r with hW
  set P : A := (1 / 2 : ℂ) • (1 - S) with hP
  have hSS : S * S = 1 := hs.pauliWord_mul_self hι j
  have hSs : star S = S := hs.star_pauliWord j
  -- the element `W * P` is local
  set X := r.support ∪ (s j).support
  set a : VolumeOp (fun _ => 2) X := (productOp fun x => wordMatrix (r x)) *
    ((1 / 2 : ℂ) • (1 - productOp fun x => wordMatrix (s j x)))
  have ha : ι X a = W * P := by
    rw [map_mul, map_smul, map_sub, map_one, hW, hι.pauliWord_eq Finset.subset_union_left, hP, hS,
      hι.pauliWord_eq (p := s j) Finset.subset_union_right]
  obtain ⟨b, hb, hb0⟩ := hφ.nonneg X a
  -- it lowers the energy by one
  have hfin : {i | wordPairing (s i) r ≠ 0}.Finite := (Set.finite_singleton j).subset
    fun i hi => (hr i).1 hi
  have hbe : b = -(W * P) := by
    have h1 := (tendsto_commutator_pauliWord hι hsupp r hfin).mul_const P
    have h2 : hfin.toFinset = {j} := by ext i; simp [hr i]
    rw [h2, Finset.sum_singleton] at h1
    have h3 : W * S * P = -(W * P) := by
      rw [mul_assoc, ← mul_neg, hP, mul_smul_comm, mul_sub, mul_one, hSS, ← smul_neg, neg_sub]
    rw [← h3]
    refine tendsto_nhds_unique hb (h1.congr fun Λ => ?_)
    have hc : Commute P (ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ)) := by
      rw [apply_volumeHamiltonian_stabilizerInteraction hι hsupp]
      exact Commute.sum_right _ _ _ fun i _ => (((Commute.one_right _).sub_right
        (((Commute.one_left _).sub_left (hs.commute hι j i)).smul_left _)).smul_right _)
    rw [ha, sub_mul, mul_assoc, mul_assoc W, ← hc.eq, mul_assoc W]
  have haa : star (ι X a) * ι X a = P := by
    rw [ha, star_mul, mul_assoc, ← mul_assoc (star W), hι.star_pauliWord_mul_self, one_mul, hP]
    simp only [star_smul, star_sub, star_one, hSs, smul_mul_smul_comm, mul_sub, sub_mul, one_mul,
      mul_one, hSS]
    simp
    module
  have hP0 : φ P = 0 := by
    rw [hbe, ← ha, mul_neg, haa, map_neg] at hb0
    have h1 := hφ.isState.apply_star_mul_self_nonneg (ι X a)
    rw [haa] at h1
    exact le_antisymm (neg_nonneg.1 hb0) h1
  rw [hP, map_smul, map_sub, hφ.isState.apply_one, smul_eq_mul] at hP0
  linear_combination -2 * hP0

/-- **The unique gapped ground state.** Stabilizers that can be violated one at a time, when only
their products commute with all of them, have exactly one ground state, with the gap one. It has
the value one at every stabilizer. -/
theorem IsStabilizerFamily.exists_isGappedGroundState [Countable V] (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hsupp : Function.Injective fun i => (s i).support)
    (hfin : ∀ q, {i | wordPairing (s i) q ≠ 0}.Finite)
    (hflip : ∀ j, ∃ r, ∀ i, wordPairing (s i) r ≠ 0 ↔ i = j)
    (hmax : ∀ q, (∀ i, wordPairing (s i) q = 0) → q ∈ Submodule.span (ZMod 2) (Set.range s)) :
    ∃ φ : A →ₗ[ℂ] ℂ, (∀ i, φ (pauliWord ι (s i)) = 1) ∧
      IsGappedGroundState ι (stabilizerInteraction s) φ 1 := by
  have hσ : ∀ _ : I, (1 : ℝ) * 1 = 1 := fun _ => mul_one 1
  obtain ⟨φ, hφ⟩ := hs.exists_isSignState hι (linearIndependent_of_flip hflip) hσ
  have hE : ∀ q, ∑ _i ∈ (hfin q).toFinset, (1 : ℝ) = (hfin q).toFinset.card := fun q => by simp
  refine ⟨φ, fun i => by simpa using hφ.apply_word i,
    hφ.isGroundState hs hι hσ hsupp hfin fun q => by rw [hE]; positivity, one_pos,
    fun ψ hψ => ?_, fun X a b hb => hφ.gap_le hs hι hσ hsupp hfin hmax (fun q i hi => ?_) hb⟩
  · refine IsSignState.ext (σ := fun _ => 1) ⟨hψ.isState, fun i => ?_⟩ hs hι hσ hmax hφ
    obtain ⟨r, hr⟩ := hflip i
    rw [apply_pauliWord_eq_one hs hsupp hψ hr, Complex.ofReal_one]
  · rw [hE]
    exact_mod_cast Finset.card_pos.2 ⟨i, by simpa using hi⟩

end Quantum.Lattice
