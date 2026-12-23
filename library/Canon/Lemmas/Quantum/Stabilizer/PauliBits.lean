import Canon.Lemmas.Quantum.PauliProduct
import Canon.Lemmas.Quantum.SiteString
import Canon.Quantum.SiteOperator
import Mathlib.Data.Set.Card

/-!
# The bit patterns of Pauli operators

A nonzero multiple of a Pauli string determines the flips and the signs of the string. The
function `pauliBits` reads them off, qubit by qubit. The support of such an operator is the set
of the qubits where one of the two bits is set, and two such operators commute exactly when the
mod 2 dot products of the signs of each with the flips of the other have sum `0`.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign of a bit is not zero. -/
theorem bitSign_ne_zero (t : ZMod 2) : bitSign t ≠ 0 := fun h => by
  have h1 := bitSign_mul_self t
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The sign of a bit is `1` only for the bit `0`. -/
theorem eq_zero_of_bitSign_eq_one {t : ZMod 2} (h : bitSign t = 1) : t = 0 := by
  rcases bit_eq_zero_or_one t with rfl | rfl
  · rfl
  · rw [bitSign_one] at h
    norm_num at h

/-- A nonzero multiple of a Pauli string sends the basis vector of a bit string to a nonzero
multiple of that of the flipped bit string. -/
theorem smul_pauliString_single (c : ℂ) (x z s : ι → ZMod 2) :
    (c • pauliString x z) (EuclideanSpace.single s (1 : ℂ)) =
      EuclideanSpace.single (s + x) (c * bitSign (z ⬝ᵥ s)) := by
  rw [smul_apply, pauliString_single, smul_single, mul_one]

/-- A nonzero multiple of a Pauli string determines its flips, its signs and the factor. -/
theorem smul_pauliString_inj {c c' : ℂ} (hc : c ≠ 0) {x z x' z' : ι → ZMod 2}
    (h : c • pauliString x z = c' • pauliString x' z') : x = x' ∧ z = z' ∧ c = c' := by
  have key : ∀ s : ι → ZMod 2, s + x = s + x' ∧
      c * bitSign (z ⬝ᵥ s) = c' * bitSign (z' ⬝ᵥ s) := by
    intro s
    have h1 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ι → ZMod 2) =>
      (O (EuclideanSpace.single s (1 : ℂ))).ofLp (s + x)) h
    simp only [smul_pauliString_single, PiLp.single_apply, if_true] at h1
    by_cases h2 : s + x = s + x'
    · rw [if_pos h2] at h1
      exact ⟨h2, h1⟩
    · rw [if_neg h2] at h1
      exact absurd h1 (mul_ne_zero hc (bitSign_ne_zero _))
  have hcc : c = c' := by simpa using (key 0).2
  refine ⟨add_left_cancel (key 0).1, ?_, hcc⟩
  funext i
  have h2 : bitSign (z ⬝ᵥ Pi.single i 1) = bitSign (z' ⬝ᵥ Pi.single i 1) :=
    mul_left_cancel₀ hc (by rw [(key (Pi.single i 1)).2, hcc])
  rw [dotProduct_single_one, dotProduct_single_one] at h2
  rcases bit_eq_zero_or_one (z i) with h3 | h3 <;>
    rcases bit_eq_zero_or_one (z' i) with h4 | h4 <;> rw [h3, h4] at h2 ⊢
  · exact absurd (eq_zero_of_bitSign_eq_one (h2.symm.trans bitSign_zero)) one_ne_zero
  · exact absurd (eq_zero_of_bitSign_eq_one (h2.trans bitSign_zero)) one_ne_zero

open Classical in
/-- The flips and the signs of an operator that is a nonzero multiple of a Pauli string, and `0`
for every other operator. -/
noncomputable def pauliBits
    (O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)) :
    ι → ZMod 2 × ZMod 2 :=
  if h : ∃ v : ι → ZMod 2 × ZMod 2, ∃ c : ℂ,
      c ≠ 0 ∧ O = c • pauliString (fun i => (v i).1) (fun i => (v i).2) then
    h.choose
  else 0

/-- The bits of a nonzero multiple of a Pauli string are those of the string. -/
theorem pauliBits_smul {c : ℂ} (hc : c ≠ 0) (x z : ι → ZMod 2) :
    pauliBits (c • pauliString x z) = fun i => (x i, z i) := by
  have h : ∃ v : ι → ZMod 2 × ZMod 2, ∃ c' : ℂ, c' ≠ 0 ∧ c • pauliString x z =
      c' • pauliString (fun i => (v i).1) (fun i => (v i).2) :=
    ⟨fun i => (x i, z i), c, hc, rfl⟩
  rw [pauliBits, dif_pos h]
  obtain ⟨c', -, h'⟩ := h.choose_spec
  obtain ⟨h1, h2, -⟩ := smul_pauliString_inj hc h'
  funext i
  exact Prod.ext (congrFun h1 i).symm (congrFun h2 i).symm

/-- The bits of a Pauli string. -/
theorem pauliBits_pauliString (x z : ι → ZMod 2) :
    pauliBits (pauliString x z) = fun i => (x i, z i) := by
  simpa using pauliBits_smul one_ne_zero x z

/-- Two nonzero multiples of Pauli strings commute exactly when the dot products of the signs of
each with the flips of the other have sum `0`. -/
theorem commute_smul_pauliString_iff {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (x z x' z' : ι → ZMod 2) :
    Commute (c • pauliString x z) (c' • pauliString x' z') ↔ z ⬝ᵥ x' + z' ⬝ᵥ x = 0 := by
  rw [Commute, SemiconjBy, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c' c,
    pauliString_mul_comm, smul_smul]
  refine ⟨fun h => ?_, fun h => by rw [h, bitSign_zero, mul_one]⟩
  rw [pauliString_mul, smul_smul, smul_smul] at h
  have h1 := (smul_pauliString_inj (mul_ne_zero (mul_ne_zero (mul_ne_zero hc hc')
    (bitSign_ne_zero _)) (bitSign_ne_zero _)) h).2.2
  have h2 : bitSign (z ⬝ᵥ x' + z' ⬝ᵥ x) = 1 := by
    have h3 : c * c' * bitSign (z' ⬝ᵥ x) * bitSign (z ⬝ᵥ x' + z' ⬝ᵥ x) =
        c * c' * bitSign (z' ⬝ᵥ x) * 1 := by
      rw [mul_one]
      linear_combination h1
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hc hc') (bitSign_ne_zero _)) h3
  exact eq_zero_of_bitSign_eq_one h2

/-- A multiple of a Pauli string acts only on a set of qubits that contains all its set bits. -/
theorem exists_smul_pauliString_eq_localOpOn (c : ℂ) (x z : ι → ZMod 2) (S : Finset ι)
    (hx : ∀ i, i ∉ S → x i = 0) (hz : ∀ i, i ∉ S → z i = 0) :
    ∃ A, c • pauliString x z = localOpOn (L := fun _ : ι => ZMod 2) S A := by
  refine ⟨c • Matrix.of fun u v : S → ZMod 2 =>
    if u = v + (fun i : S => x i) then bitSign ((fun i : S => z i) ⬝ᵥ v) else 0, ?_⟩
  refine ext_single fun s => ?_
  rw [smul_pauliString_single, localOpOn]
  ext y
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [PiLp.single_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [ht])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.of_apply, if_true, mul_one, Matrix.smul_apply, smul_eq_mul]
  have hdot : (∑ i : S, z i * s i) = ∑ i, z i * s i := by
    rw [Finset.sum_coe_sort S fun i => z i * s i]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    rw [hz i hi, zero_mul]
  by_cases hy : y = s + x
  · rw [if_pos hy, if_pos (fun i hi => by rw [hy, Pi.add_apply, hx i hi, add_zero]),
      if_pos (by funext i; rw [hy]; rfl), hdot]
  · rw [if_neg hy]
    by_cases h1 : ∀ i, i ∉ S → y i = s i
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      refine hy (funext fun i => ?_)
      by_cases hi : i ∈ S
      · exact congrFun h2 ⟨i, hi⟩
      · rw [Pi.add_apply, hx i hi, add_zero]
        exact h1 i hi
    · rw [if_neg h1]

/-- The support of a nonzero multiple of a Pauli string: the qubits with one of the bits set. -/
theorem support_smul_pauliString {c : ℂ} (hc : c ≠ 0) (x z : ι → ZMod 2) :
    support (L := fun _ : ι => ZMod 2) (c • pauliString x z) = {i | x i ≠ 0 ∨ z i ≠ 0} := by
  refine Set.Subset.antisymm (fun j hj => ?_) (fun j hj S hS => ?_)
  · have h := hj (Finset.univ.filter fun i => x i ≠ 0 ∨ z i ≠ 0)
      (exists_smul_pauliString_eq_localOpOn c x z _
        (fun i hi => by_contra fun h => hi (by simp [h]))
        (fun i hi => by_contra fun h => hi (by simp [h])))
    simpa using h
  by_contra hjS
  obtain ⟨A, hA⟩ := hS
  have entry : ∀ s t : ι → ZMod 2, (∀ i, i ∉ S → t i = s i + x i) →
      (if ∀ i, i ∉ S → t i = s i then A (fun i => t i) (fun i => s i) else 0) =
        if t = s + x then c * bitSign (z ⬝ᵥ s) else 0 := by
    intro s t _
    have h1 := congrArg (fun O : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ]
        EuclideanSpace ℂ (ι → ZMod 2) =>
      (O (EuclideanSpace.single s (1 : ℂ))).ofLp t) hA
    simp only [smul_pauliString_single, PiLp.single_apply, localOpOn, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Matrix.of_apply] at h1
    rw [Finset.sum_eq_single s (fun u _ hu => by simp [hu])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one] at h1
    exact h1.symm
  have h0 := entry 0 x (fun i _ => by simp)
  rw [zero_add, if_pos rfl, dotProduct_zero, bitSign_zero, mul_one] at h0
  by_cases hxj : x j = 0
  · have hzj : z j = 1 := (bit_eq_zero_or_one _).resolve_left (hj.resolve_left (not_not.mpr hxj))
    have h1 := entry (Pi.single j 1) (Pi.single j 1 + x) (fun i _ => by simp)
    rw [if_pos rfl, dotProduct_single_one, hzj, bitSign_one] at h1
    by_cases hfix : ∀ i, i ∉ S → x i = (0 : ι → ZMod 2) i
    · rw [if_pos hfix] at h0
      have hfix' : ∀ i, i ∉ S → (Pi.single j 1 + x : ι → ZMod 2) i =
          (Pi.single j 1 : ι → ZMod 2) i :=
        fun i hi => by
        rw [Pi.add_apply, hfix i hi, Pi.zero_apply, add_zero]
      rw [if_pos hfix'] at h1
      have e1 : (fun i : S => (Pi.single j 1 + x : ι → ZMod 2) i) = fun i : S => x i := by
        funext i
        rw [Pi.add_apply, Pi.single_eq_of_ne (fun h : (i : ι) = j => hjS (h ▸ i.2)), zero_add]
      have e2 : (fun i : S => (Pi.single j 1 : ι → ZMod 2) i) =
          fun i : S => (0 : ι → ZMod 2) i := by
        funext i
        rw [Pi.single_eq_of_ne (fun h : (i : ι) = j => hjS (h ▸ i.2)), Pi.zero_apply]
      rw [e1, e2, h0] at h1
      exact hc (by linear_combination h1 / 2)
    · rw [if_neg hfix] at h0
      exact hc h0.symm
  · have hne : ¬∀ i, i ∉ S → x i = (0 : ι → ZMod 2) i := fun h => hxj (h j hjS)
    rw [if_neg hne] at h0
    exact hc h0.symm

end Quantum
