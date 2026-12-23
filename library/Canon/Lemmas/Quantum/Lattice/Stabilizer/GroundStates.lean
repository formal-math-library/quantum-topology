/-
Interactions of stabilizer projections and their ground states.
-/
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.Stabilizer.SignStates
import Canon.Quantum.Lattice.KuboHall
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Interactions of stabilizer projections

A stabilizer family `s` of Pauli words with different supports has the interaction with the
projection `(1 - W) / 2` at the support of each word `W`. A state with signs at the words is a
ground state as soon as no Pauli word lowers the energy. Its energy gap is the least energy of a
word that does not commute with all the stabilizers, if only the products of stabilizers do.

## Main definitions

* `Quantum.Lattice.stabilizerInteraction`: the interaction.

## Main results

* `Quantum.Lattice.IsSignState.isGroundState`: the ground state property.
* `Quantum.Lattice.IsSignState.gap_le`: the inequality of a gap.
-/

open Filter Topology
open scoped ComplexOrder
open CStarAlgebra (IsState)

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {I : Type*} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {s : I → V →₀ ZMod 2 × ZMod 2}
  {σ : I → ℝ}

/-- The interaction of a stabilizer family: the projection `(1 - W) / 2` at the support of each of
its words `W`, and nothing elsewhere. The supports are meant to be different. The formula makes sense
for all words, but gives a projection only for self-adjoint ones, such as those of a stabilizer
family: see `isStarProjection_stabilizerInteraction`. -/
noncomputable def stabilizerInteraction (s : I → V →₀ ZMod 2 × ZMod 2) (Z : Finset V) :
    VolumeOp (fun _ => 2) Z :=
  ∑ᶠ (i : I) (_ : (s i).support = Z),
    (1 / 2 : ℂ) • (1 - productOp fun x : Z => wordMatrix (s i x))

/-- Away from the supports of the words there is no term. -/
theorem stabilizerInteraction_eq_zero {Z : Finset V} (h : ∀ i, (s i).support ≠ Z) :
    stabilizerInteraction s Z = 0 := by
  classical
  exact (finsum_congr fun i => (finsum_eq_if (p := (s i).support = Z)).trans (if_neg (h i))).trans
    finsum_zero

/-- The term at the support of a word, in the quasi-local algebra. -/
theorem apply_stabilizerInteraction (hsupp : Function.Injective fun i => (s i).support) (i : I) :
    ι (s i).support (stabilizerInteraction s (s i).support) =
      (1 / 2 : ℂ) • (1 - pauliWord ι (s i)) := by
  classical
  have h : stabilizerInteraction s (s i).support =
      (1 / 2 : ℂ) • (1 - productOp fun x : (s i).support => wordMatrix (s i x)) := by
    rw [stabilizerInteraction, finsum_eq_single _ i fun j hj => by
      rw [finsum_eq_if, if_neg fun h => hj (hsupp h)], finsum_eq_if, if_pos rfl]
  rw [h, map_smul, map_sub, map_one]
  rfl

/-- The terms of a stabilizer family are projections. -/
theorem isStarProjection_stabilizerInteraction (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hsupp : Function.Injective fun i => (s i).support)
    (Z : Finset V) : IsStarProjection (stabilizerInteraction s Z) := by
  by_cases h : ∃ i, (s i).support = Z
  · obtain ⟨i, rfl⟩ := h
    have hp : IsStarProjection (ι _ (stabilizerInteraction s (s i).support)) := by
      have h := isStarProjection_sign (hs.star_pauliWord (ι := ι) i) (hs.pauliWord_mul_self hι i)
        (c := -1) (by norm_num)
      rw [apply_stabilizerInteraction hsupp]
      simpa [sub_eq_add_neg] using h
    exact ⟨hι.injective _ ((map_mul _ _ _).trans hp.isIdempotentElem),
      hι.injective _ ((map_star _ _).trans hp.isSelfAdjoint)⟩
  · rw [stabilizerInteraction_eq_zero fun i hi => h ⟨i, hi⟩]
    exact IsStarProjection.zero (VolumeOp (fun _ => 2) Z)

/-- The Hamiltonian of a volume is the sum of the projections of the words in it. -/
theorem apply_volumeHamiltonian_stabilizerInteraction (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hsupp : Function.Injective fun i => (s i).support) (Λ : Finset V) :
    ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ) =
      ∑ i ∈ Λ.powerset.preimage (fun i => (s i).support) hsupp.injOn,
        (1 / 2 : ℂ) • (1 - pauliWord ι (s i)) := by
  rw [hι.apply_volumeHamiltonian, ← Finset.sum_preimage _ _ hsupp.injOn
    (fun Z => ι Z (stabilizerInteraction s Z)) fun Z _ hZ => by
      rw [stabilizerInteraction_eq_zero fun i hi => hZ ⟨i, hi⟩, map_zero]]
  exact Finset.sum_congr rfl fun i _ => apply_stabilizerInteraction hsupp i

/-- The commutator of the Hamiltonian with a word `W` settles at the sum of the products `W * S`
over the stabilizers `S` that anticommute with it. -/
theorem tendsto_commutator_pauliWord (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hsupp : Function.Injective fun i => (s i).support) (q : V →₀ ZMod 2 × ZMod 2)
    (hfin : {i | wordPairing (s i) q ≠ 0}.Finite) :
    Tendsto (fun Λ => ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ) * pauliWord ι q -
      pauliWord ι q * ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ)) atTop
      (𝓝 (∑ i ∈ hfin.toFinset, pauliWord ι q * pauliWord ι (s i))) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop
    (hfin.toFinset.biUnion fun i => (s i).support)).mono fun Λ hΛ => ?_)
  beta_reduce
  rw [apply_volumeHamiltonian_stabilizerInteraction hι hsupp, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr_of_eq_on_inter (fun i hi hn => ?_) (fun i hi hn => ?_) fun i hi _ => ?_
  · refine absurd ?_ hn
    rw [Finset.mem_preimage, Finset.mem_powerset]
    exact (Finset.subset_biUnion_of_mem (fun i => (s i).support) hi).trans hΛ
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hι.pauliWord_comm (s i),
      hn, bitSign_zero, one_smul, sub_self]
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hι.pauliWord_comm (s i),
      (bit_eq_zero_or_one _).resolve_left hi, bitSign_one]
    module

/-- A local element is a finite combination of words, and its commutator with the Hamiltonian
settles. -/
theorem exists_tendsto_commutator (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (hsupp : Function.Injective fun i => (s i).support)
    (hfin : ∀ q, {i | wordPairing (s i) q ≠ 0}.Finite) {X : Finset V}
    (a : VolumeOp (fun _ => 2) X) :
    ∃ c : (V →₀ ZMod 2 × ZMod 2) →₀ ℂ, ι X a = ∑ q ∈ c.support, c q • pauliWord ι q ∧
      Tendsto (fun Λ => ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ) * ι X a -
        ι X a * ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ)) atTop
        (𝓝 (∑ q ∈ c.support, c q •
          ∑ i ∈ (hfin q).toFinset, pauliWord ι q * pauliWord ι (s i))) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hι.mem_span_pauliWord a)
  refine ⟨c, hc.symm, (tendsto_finsetSum _ fun q _ =>
    (tendsto_commutator_pauliWord hι hsupp q (hfin q)).const_smul (c q)).congr fun Λ => ?_⟩
  rw [← hc, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [smul_sub, mul_smul_comm, smul_mul_assoc]

namespace IsSignState

variable {φ : A →ₗ[ℂ] ℂ}

/-- Words with different commutation signs are orthogonal in the state. -/
theorem apply_star_mul_eq_zero (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    {p q : V →₀ ZMod 2 × ZMod 2} {i : I} (hpq : wordPairing (s i) p ≠ wordPairing (s i) q) :
    φ (star (pauliWord ι p) * pauliWord ι q) = 0 := by
  have h1 : wordPairing (s i) (p + q) = 1 := by
    rw [wordPairing_add_right]
    revert hpq
    generalize wordPairing (s i) p = x
    generalize wordPairing (s i) q = y
    revert x y
    decide
  rw [IsQuasiLocalAlgebra.star_pauliWord, smul_mul_assoc, hι.pauliWord_mul, map_smul, map_smul,
    h.apply_eq_zero hs hι hσ (i := i) (x := pauliWord ι (p + q)) (by
      rw [hι.pauliWord_comm, h1, bitSign_one, neg_smul, one_smul]), smul_zero, smul_zero]

/-- The weighted sums of products of words are nonnegative, for nonnegative weights that depend on
the commutation signs only. -/
theorem sum_nonneg (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    {w : (V →₀ ZMod 2 × ZMod 2) → ℝ} (hw : ∀ q, 0 ≤ w q)
    (hw' : ∀ p q, (∀ i, wordPairing (s i) p = wordPairing (s i) q) → w p = w q)
    (c : (V →₀ ZMod 2 × ZMod 2) →₀ ℂ) :
    0 ≤ ∑ p ∈ c.support, ∑ q ∈ c.support,
      star (c p) * c q * (w q * φ (star (pauliWord ι p) * pauliWord ι q)) := by
  have h1 := h.isState.apply_star_mul_self_nonneg
    (∑ q ∈ c.support, ((Real.sqrt (w q) : ℂ) * c q) • pauliWord ι q)
  rw [star_sum, Finset.sum_mul, map_sum] at h1
  refine h1.trans_eq (Finset.sum_congr rfl fun p _ => ?_)
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  by_cases hpq : ∀ i, wordPairing (s i) p = wordPairing (s i) q
  · have h2 : (Real.sqrt (w p) : ℂ) * Real.sqrt (w q) = w q := by
      rw [hw' p q hpq, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw q)]
    linear_combination (starRingEnd ℂ (c p) * c q *
      φ (star (pauliWord ι p) * pauliWord ι q)) * h2
  · push Not at hpq
    obtain ⟨i, hi⟩ := hpq
    rw [h.apply_star_mul_eq_zero hs hι hσ hi]
    ring

/-- The energy of a local element in the state, through the energies of its words. -/
theorem apply_star_mul_commutator (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    (hfin : ∀ q, {i | wordPairing (s i) q ≠ 0}.Finite) (c : (V →₀ ZMod 2 × ZMod 2) →₀ ℂ) :
    φ (star (∑ q ∈ c.support, c q • pauliWord ι q) * ∑ q ∈ c.support, c q •
        ∑ i ∈ (hfin q).toFinset, pauliWord ι q * pauliWord ι (s i)) =
      ∑ p ∈ c.support, ∑ q ∈ c.support, star (c p) * c q *
        ((∑ i ∈ (hfin q).toFinset, σ i : ℝ) * φ (star (pauliWord ι p) * pauliWord ι q)) := by
  rw [star_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum,
    Complex.ofReal_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, (h.apply_mul_word hs hι hσ i _).2]

/-- **Ground states.** A state with signs at the stabilizers is a ground state when no word lowers
the energy. -/
theorem isGroundState (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    (hsupp : Function.Injective fun i => (s i).support)
    (hfin : ∀ q, {i | wordPairing (s i) q ≠ 0}.Finite)
    (hE : ∀ q, 0 ≤ ∑ i ∈ (hfin q).toFinset, σ i) :
    IsGroundState ι (stabilizerInteraction s) φ := by
  refine ⟨hι, h.isState,
    fun Z => (isStarProjection_stabilizerInteraction hs hι hsupp Z).isSelfAdjoint, fun X a => ?_⟩
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_commutator hι hsupp hfin a
  refine ⟨_, hlim, ?_⟩
  rw [hc, h.apply_star_mul_commutator hs hι hσ hfin]
  refine h.sum_nonneg hs hι hσ hE (fun p q hpq => ?_) c
  congr 1
  ext i
  simp [hpq i]

/-- **The gap.** When only the products of stabilizers commute with all of them, and every other
word costs at least the energy `γ`, the energy above the state is at least `γ` times the
variance. -/
theorem gap_le (h : IsSignState ι s σ φ) (hs : IsStabilizerFamily s)
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (hσ : ∀ i, σ i * σ i = 1)
    (hsupp : Function.Injective fun i => (s i).support)
    (hfin : ∀ q, {i | wordPairing (s i) q ≠ 0}.Finite)
    (hmax : ∀ q, (∀ i, wordPairing (s i) q = 0) → q ∈ Submodule.span (ZMod 2) (Set.range s))
    {γ : ℝ} (hγ : ∀ q i, wordPairing (s i) q ≠ 0 → γ ≤ ∑ i ∈ (hfin q).toFinset, σ i)
    {X : Finset V} {a : VolumeOp (fun _ => 2) X} {b : A}
    (hb : Tendsto (fun Λ => ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ) * ι X a -
      ι X a * ι Λ (volumeHamiltonian (stabilizerInteraction s) Λ)) atTop (𝓝 b)) :
    γ * ((φ (star (ι X a) * ι X a)).re - ‖φ (ι X a)‖ ^ 2) ≤ (φ (star (ι X a) * b)).re := by
  classical
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_commutator hι hsupp hfin a
  rw [tendsto_nhds_unique hb hlim, hc, h.apply_star_mul_commutator hs hι hσ hfin]
  set E : (V →₀ ZMod 2 × ZMod 2) → ℝ := fun q => ∑ i ∈ (hfin q).toFinset, σ i with hE
  set w : (V →₀ ZMod 2 × ZMod 2) → ℝ :=
    fun q => if ∀ i, wordPairing (s i) q = 0 then 0 else E q - γ with hw
  have hE' : ∀ p q, (∀ i, wordPairing (s i) p = wordPairing (s i) q) → E p = E q :=
    fun p q hpq => Finset.sum_congr (by ext i; simp [hpq i]) fun _ _ => rfl
  have hpos := h.sum_nonneg hs hι hσ (w := w) (fun q => by
    rw [hw]
    beta_reduce
    split_ifs with hq
    · exact le_rfl
    · push Not at hq
      obtain ⟨i, hi⟩ := hq
      exact sub_nonneg.2 (hγ q i hi)) (fun p q hpq => by
    rw [hw]
    simp only [hpq, hE' p q hpq]) c
  have key : ∀ p q, (w q : ℂ) * φ (star (pauliWord ι p) * pauliWord ι q) =
      E q * φ (star (pauliWord ι p) * pauliWord ι q) - γ *
        (φ (star (pauliWord ι p) * pauliWord ι q) -
          star (φ (pauliWord ι p)) * φ (pauliWord ι q)) := fun p q => by
    rw [hw]
    beta_reduce
    split_ifs with hq
    · obtain ⟨z, hz⟩ := exists_apply_mul_word (ι := ι) hs hι hσ (hmax q hq)
      have h0 : E q = 0 := Finset.sum_eq_zero fun i hi => absurd (hq i) (by simpa using hi)
      have h1 := hz φ h 1
      rw [one_mul, h.isState.apply_one, mul_one] at h1
      rw [hz φ h, h1, h0, FurtherTheory.apply_star h.isState]
      push_cast
      ring
    · push Not at hq
      obtain ⟨i, hi⟩ := hq
      rw [h.apply_eq_zero hs hι hσ (i := i) (x := pauliWord ι q) (by
        rw [hι.pauliWord_comm, (bit_eq_zero_or_one _).resolve_left hi, bitSign_one, neg_smul,
          one_smul])]
      push_cast
      ring
  have h1 : φ (star (∑ q ∈ c.support, c q • pauliWord ι q) * ∑ q ∈ c.support, c q • pauliWord ι q) =
      ∑ p ∈ c.support, ∑ q ∈ c.support,
        star (c p) * c q * φ (star (pauliWord ι p) * pauliWord ι q) := by
    rw [star_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul]
  have h2 : ((‖φ (∑ q ∈ c.support, c q • pauliWord ι q)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ c.support, ∑ q ∈ c.support,
        star (c p) * c q * (star (φ (pauliWord ι p)) * φ (pauliWord ι q)) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum φ, map_sum (starRingEnd ℂ),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul φ, map_smul φ, smul_eq_mul, smul_eq_mul, map_mul, Complex.star_def]
    ring
  have h3 := (Complex.nonneg_iff.1 hpos).1
  have h4 : ∑ p ∈ c.support, ∑ q ∈ c.support,
      star (c p) * c q * ((w q : ℂ) * φ (star (pauliWord ι p) * pauliWord ι q)) =
      (∑ p ∈ c.support, ∑ q ∈ c.support,
        star (c p) * c q * (E q * φ (star (pauliWord ι p) * pauliWord ι q))) - γ *
        (φ (star (∑ q ∈ c.support, c q • pauliWord ι q) * ∑ q ∈ c.support, c q • pauliWord ι q) -
          ((‖φ (∑ q ∈ c.support, c q • pauliWord ι q)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [key]
    ring
  rw [h4, Complex.sub_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re] at h3
  exact sub_nonneg.1 h3

end IsSignState

end Quantum.Lattice
