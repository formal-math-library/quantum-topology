/-
Ground states of stabilizers that are always violated in pairs.
-/
import Canon.Lemmas.Quantum.Lattice.Stabilizer.GroundStates

/-!
# Stabilizers that are violated in pairs

A state with signs at the words of a stabilizer family has a bulk gap when the energies of the Pauli
words in it are zero or at least the gap. If the stabilizers are independent and every Pauli word
violates an even number of them, then the state that satisfies them all and the states that violate
exactly one of them are ground states with the bulk gap two: no local operator removes a single
violation. So there is no unique ground state.

## Main results

* `Quantum.Lattice.IsSignState.hasBulkGap`: the bulk gap of a state with given signs.
* `Quantum.Lattice.IsStabilizerFamily.exists_hasBulkGap`: a ground state without violations and
  ground states with one.
* `Quantum.Lattice.IsStabilizerFamily.not_isGappedGroundState`: none of them is unique.
-/

open Filter Topology
open scoped ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} {I : Type*} {s : I → V →₀ ZMod 2 × ZMod 2}

/-- When the factors of all words together cancel at every site, every word violates an even number
of them. -/
theorem even_card_wordPairing_ne_zero (hloc : ∀ x, {i | s i x ≠ 0}.Finite)
    (hsum : ∀ (x : V) (U : Finset I), (∀ i, s i x ≠ 0 → i ∈ U) → ∑ i ∈ U, s i x = 0)
    (q : V →₀ ZMod 2 × ZMod 2) : Even (finite_wordPairing_ne_zero hloc q).toFinset.card := by
  classical
  set T := (finite_wordPairing_ne_zero hloc q).toFinset
  set U := T ∪ q.support.biUnion fun x => (hloc x).toFinset with hU
  have h1 : wordPairing (∑ i ∈ U, s i) q = 0 := wordPairing_eq_zero_of_disjoint fun x hx => by
    rw [Finsupp.finsetSum_apply]
    refine hsum x U fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, ?_, ?_⟩)
    · simpa using hx
    · simpa using hi
  have h2 : ∀ i ∈ T, wordPairingMap q (s i) = 1 := fun i hi =>
    (bit_eq_zero_or_one _).resolve_left (by simpa [T] using hi)
  rw [← wordPairingMap_apply, map_sum, ← Finset.sum_subset (s₁ := T) Finset.subset_union_left
    fun i _ hi => by simpa [T] using hi, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_one,
    ZMod.natCast_eq_zero_iff_even] at h1
  exact h1

variable [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {σ : I → ℝ}

/-- **The bulk gap.** A state with signs at the stabilizers has the bulk gap `γ` when every Pauli
word costs no energy or at least `γ`. -/
theorem IsSignState.hasBulkGap {φ : A →ₗ[ℂ] ℂ} (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    (hsupp : Function.Injective fun i => (s i).support)
    (hfin : ∀ q, {i | wordPairing (s i) q ≠ 0}.Finite) {γ : ℝ} (hγ : 0 < γ)
    (hE : ∀ q, ∑ i ∈ (hfin q).toFinset, σ i = 0 ∨ γ ≤ ∑ i ∈ (hfin q).toFinset, σ i) :
    HasBulkGap ι (stabilizerInteraction s) φ γ := by
  set E : (V →₀ ZMod 2 × ZMod 2) → ℝ := fun q => ∑ i ∈ (hfin q).toFinset, σ i with hEdef
  have hE' : ∀ p q, (∀ i, wordPairing (s i) p = wordPairing (s i) q) → E p = E q :=
    fun p q hpq => Finset.sum_congr (by ext i; simp [hpq i]) fun _ _ => rfl
  refine ⟨h.isGroundState hs hι hσ hsupp hfin fun q => ?_, hγ, fun X a b hb => ?_⟩
  · rcases hE q with hq | hq
    · exact hq.ge
    · exact hγ.le.trans hq
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_commutator hι hsupp hfin a
  have hpos := h.sum_nonneg hs hι hσ (w := fun q => E q ^ 2 - γ * E q) (fun q => by
    rcases hE q with hq | hq
    · simp [hEdef, hq]
    · nlinarith [mul_nonneg (hγ.le.trans hq) (sub_nonneg.2 hq)]) (fun p q hpq => by
    simp only [hE' p q hpq]) c
  have h1 : φ (star b * b) = ∑ p ∈ c.support, ∑ q ∈ c.support, star (c p) * c q *
      ((E q ^ 2 : ℝ) * φ (star (pauliWord ι p) * pauliWord ι q)) := by
    rw [tendsto_nhds_unique hb hlim, star_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h2 : φ (star (∑ i ∈ (hfin p).toFinset, pauliWord ι p * pauliWord ι (s i)) *
        ∑ i ∈ (hfin q).toFinset, pauliWord ι q * pauliWord ι (s i)) =
        E p * (E q * φ (star (pauliWord ι p) * pauliWord ι q)) := by
      rw [star_sum, Finset.sum_mul, map_sum, hEdef]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul, hs.star_pauliWord, mul_assoc, (h.apply_mul_word hs hι hσ i _).1, Finset.mul_sum,
        map_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, (h.apply_mul_word hs hι hσ j _).2]
    rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, h2]
    congr 1
    by_cases hpq : ∀ i, wordPairing (s i) p = wordPairing (s i) q
    · rw [hE' p q hpq]
      push_cast
      ring
    · push Not at hpq
      obtain ⟨i, hi⟩ := hpq
      rw [h.apply_star_mul_eq_zero hs hι hσ hi]
      ring
  have h2 : φ (star b * b) - γ * φ (star (ι X a) * b) = ∑ p ∈ c.support, ∑ q ∈ c.support,
      star (c p) * c q * ((E q ^ 2 - γ * E q : ℝ) *
        φ (star (pauliWord ι p) * pauliWord ι q)) := by
    rw [h1, tendsto_nhds_unique hb hlim, hc, h.apply_star_mul_commutator hs hι hσ hfin,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    push_cast [hEdef]
    ring
  have h3 := (Complex.nonneg_iff.1 (h2 ▸ hpos)).1
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h3
  exact sub_nonneg.1 h3

namespace IsStabilizerFamily

variable [Countable V]

/-- **States with at most one violation.** Independent stabilizers of which every Pauli word
violates an even number have, for every stabilizer and both signs, a ground state with this sign at
it and with the value one at the others. It has the bulk gap two. -/
theorem exists_hasBulkGap [DecidableEq I] (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hind : LinearIndependent (ZMod 2) s)
    (hsupp : Function.Injective fun i => (s i).support) (hloc : ∀ x, {i | s i x ≠ 0}.Finite)
    (hsum : ∀ (x : V) (U : Finset I), (∀ i, s i x ≠ 0 → i ∈ U) → ∑ i ∈ U, s i x = 0)
    (j : I) {c : ℝ} (hc : c * c = 1) :
    ∃ φ : A →ₗ[ℂ] ℂ, IsSignState ι s (Function.update 1 j c) φ ∧
      HasBulkGap ι (stabilizerInteraction s) φ 2 := by
  have hσ : ∀ i, Function.update (1 : I → ℝ) j c i * Function.update (1 : I → ℝ) j c i = 1 :=
    fun i => by
      by_cases h : i = j
      · rw [h, Function.update_self, hc]
      · rw [Function.update_of_ne h, Pi.one_apply, mul_one]
  obtain ⟨φ, hφ⟩ := hs.exists_isSignState hι hind hσ
  have hfin := finite_wordPairing_ne_zero hloc
  refine ⟨φ, hφ, hφ.hasBulkGap hs hι hσ hsupp hfin two_pos fun q => ?_⟩
  obtain ⟨n, hn⟩ := even_card_wordPairing_ne_zero hloc hsum q
  have h1 : ∑ i ∈ (hfin q).toFinset, Function.update (1 : I → ℝ) j c i =
      2 * n + if j ∈ (hfin q).toFinset then c - 1 else 0 := by
    have h2 : ∀ i, Function.update (1 : I → ℝ) j c i = 1 + if i = j then c - 1 else 0 := fun i => by
      by_cases h : i = j
      · simp [h]
      · simp [h]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, hn, nsmul_one]
    push_cast
    ring
  rw [h1]
  rcases n with _ | _ | n
  · rw [add_zero, Finset.card_eq_zero] at hn
    simp [hn]
  · rcases mul_self_eq_one_iff.1 hc with rfl | rfl <;> split_ifs <;> norm_num
  · have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    right
    rcases mul_self_eq_one_iff.1 hc with rfl | rfl <;> split_ifs <;> push_cast <;> linarith

/-- **No unique ground state.** Independent stabilizers of which every Pauli word violates an even
number have more than one ground state. -/
theorem not_isGappedGroundState [Nonempty I] (hs : IsStabilizerFamily s)
    (hind : LinearIndependent (ZMod 2) s) (hsupp : Function.Injective fun i => (s i).support)
    (hloc : ∀ x, {i | s i x ≠ 0}.Finite)
    (hsum : ∀ (x : V) (U : Finset I), (∀ i, s i x ≠ 0 → i ∈ U) → ∑ i ∈ U, s i x = 0)
    (φ : A →ₗ[ℂ] ℂ) (γ : ℝ) :
    ¬ IsGappedGroundState ι (stabilizerInteraction s) φ γ := fun h => by
  classical
  have hι := h.isGroundState.isQuasiLocalAlgebra
  obtain ⟨j⟩ := ‹Nonempty I›
  obtain ⟨φ₁, h1, hφ₁⟩ := hs.exists_hasBulkGap hι hind hsupp hloc hsum j (one_mul 1)
  obtain ⟨φ₂, h2, hφ₂⟩ := hs.exists_hasBulkGap hι hind hsupp hloc hsum j (c := -1) (by norm_num)
  have h3 := h1.apply_word j
  rw [h.unique φ₁ hφ₁.isGroundState, ← h.unique φ₂ hφ₂.isGroundState, h2.apply_word,
    Function.update_self, Function.update_self] at h3
  norm_num at h3

end IsStabilizerFamily

end Quantum.Lattice
