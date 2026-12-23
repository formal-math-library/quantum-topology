import Canon.LinearAlgebra.RootSystem.GoodPrime

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- The pairing condition for a short root and the comparison of lengths in a root-positive
form: if `α_i` is no longer than `α_j` for the form, then `|⟨α_i, α_j^∨⟩| ≤ |⟨α_j, α_i^∨⟩|`.
This direction holds for every root pairing. -/
theorem abs_pairingIn_le_of_rootLength_le (B : P.RootPositiveForm ℤ) {i j : ι}
    (h : B.rootLength i ≤ B.rootLength j) :
    |P.pairingIn ℤ i j| ≤ |P.pairingIn ℤ j i| := by
  have hs := B.pairingIn_mul_eq_pairingIn_mul_swap i j
  have hi := B.rootLength_pos i
  have hj := B.rootLength_pos j
  have habs : |P.pairingIn ℤ j i| * B.rootLength i = |P.pairingIn ℤ i j| * B.rootLength j := by
    rw [← abs_of_pos hi, ← abs_of_pos hj, ← abs_mul, ← abs_mul, hs]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : |P.pairingIn ℤ j i| * B.rootLength i < |P.pairingIn ℤ i j| * B.rootLength i :=
    mul_lt_mul_of_pos_right hlt hi
  have h2 : |P.pairingIn ℤ i j| * B.rootLength i ≤ |P.pairingIn ℤ i j| * B.rootLength j :=
    mul_le_mul_of_nonneg_left h (abs_nonneg _)
  linarith

/-- The pairing condition for a short root says that the root has minimal length: in an
irreducible crystallographic root pairing over a ring of characteristic zero, and for any
root-positive invariant form `B` with integer values on the roots,
`|⟨α_i, α_j^∨⟩| ≤ |⟨α_j, α_i^∨⟩|` holds for every root `α_j` exactly when `(α_i, α_i) ≤ (α_j, α_j)`
for every root `α_j`. -/
theorem forall_abs_pairingIn_le_iff_forall_rootLength_le [P.IsIrreducible]
    (B : P.RootPositiveForm ℤ) (i : ι) :
    (∀ j, |P.pairingIn ℤ i j| ≤ |P.pairingIn ℤ j i|) ↔ ∀ j, B.rootLength i ≤ B.rootLength j := by
  refine ⟨fun h j ↦ ?_, fun h j ↦ abs_pairingIn_le_of_rootLength_le B (h j)⟩
  obtain ⟨k, hk, hik⟩ := P.exists_form_eq_form_and_form_ne_zero B.toInvariantForm i j
  simp only [RootPositiveForm.toInvariantForm_form] at hk hik
  have hlen : B.rootLength k = B.rootLength j := by
    apply FaithfulSMul.algebraMap_injective ℤ R
    simpa only [RootPositiveForm.algebraMap_rootLength] using hk
  have hik' : P.pairingIn ℤ i k ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := B.exists_eq i k
    have h2 := B.two_mul_apply_root_root i k
    rw [← P.algebraMap_pairingIn ℤ, h0, map_zero, zero_mul, ← hs] at h2
    have hs0 : (2 * s : ℤ) = 0 := by
      apply FaithfulSMul.algebraMap_injective ℤ R
      simpa using h2
    have : s = 0 := by omega
    exact hik (by rw [← hs, this, map_zero])
  have hs := B.pairingIn_mul_eq_pairingIn_mul_swap i k
  have hi := B.rootLength_pos i
  have hkpos := B.rootLength_pos k
  have hki' : P.pairingIn ℤ k i ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hs
    rcases mul_eq_zero.mp hs.symm with h' | h'
    · exact hik' h'
    · exact hkpos.ne' h'
  have habs : |P.pairingIn ℤ k i| * B.rootLength i = |P.pairingIn ℤ i k| * B.rootLength k := by
    rw [← abs_of_pos hi, ← abs_of_pos hkpos, ← abs_mul, ← abs_mul, hs]
  have hle := h k
  have hpos : 0 < |P.pairingIn ℤ k i| := abs_pos.mpr hki'
  rw [← hlen]
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : |P.pairingIn ℤ k i| * B.rootLength k < |P.pairingIn ℤ k i| * B.rootLength i :=
    mul_lt_mul_of_pos_left hlt hpos
  have h2 : |P.pairingIn ℤ i k| * B.rootLength k ≤ |P.pairingIn ℤ k i| * B.rootLength k :=
    mul_le_mul_of_nonneg_right hle hkpos.le
  linarith

/-- The pairing condition for a short root says minimal length for the canonical form of a finite
irreducible crystallographic root pairing: `|⟨α_i, α_j^∨⟩| ≤ |⟨α_j, α_i^∨⟩|` for every root
`α_j` exactly when the root length of `α_i` in `P.posRootForm ℤ` is at most that of every root. -/
theorem forall_abs_pairingIn_le_iff_forall_posRootForm_rootLength_le [Fintype ι]
    [P.IsIrreducible] (i : ι) :
    (∀ j, |P.pairingIn ℤ i j| ≤ |P.pairingIn ℤ j i|) ↔
      ∀ j, (P.posRootForm ℤ).rootLength i ≤ (P.posRootForm ℤ).rootLength j :=
  forall_abs_pairingIn_le_iff_forall_rootLength_le (P.posRootForm ℤ) i

/-- The highest short root in terms of lengths: in an irreducible crystallographic root
pairing, for any root-positive invariant form `B` with integer values on the roots,
`b.IsHighestShortRoot i` holds exactly when `α_i` has minimal length and `α_i - α_j` lies in
`ℕ·{simple roots}` for every root `α_j` of minimal length. -/
theorem isHighestShortRoot_iff_rootLength [P.IsIrreducible] (b : P.Base)
    (B : P.RootPositiveForm ℤ) (i : ι) :
    b.IsHighestShortRoot i ↔
      (∀ j, B.rootLength i ≤ B.rootLength j) ∧
        ∀ j, (∀ k, B.rootLength j ≤ B.rootLength k) →
          P.root i - P.root j ∈ AddSubmonoid.closure (P.root '' b.support) := by
  simp only [IsHighestShortRoot, forall_abs_pairingIn_le_iff_forall_rootLength_le B]

omit [P.IsCrystallographic] in
/-- A helper lemma for uniqueness: an element `x` with `x` and `-x` both in
`ℕ·{simple roots}` is zero, since the simple roots are linearly independent. -/
theorem eq_zero_of_mem_closure_of_neg_mem_closure (b : P.Base) {x : M}
    (hx : x ∈ AddSubmonoid.closure (P.root '' b.support))
    (hx' : -x ∈ AddSubmonoid.closure (P.root '' b.support)) : x = 0 := by
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Fintype.mem_span_image_iff_exists_fun] at hx hx'
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hx'
  have hli := b.linearIndepOn_root.restrict_scalars' ℤ
  have hsum : ∑ k : b.support, ((c k + d k : ℕ) : ℤ) • P.root (k : ι) = 0 := by
    simp only [Nat.cast_add, add_smul, Finset.sum_add_distrib, natCast_zsmul]
    exact (congrArg₂ (· + ·) hc hd).trans (add_neg_cancel x)
  have hzero := Fintype.linearIndependent_iff.mp hli _ hsum
  rw [← hc]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk := hzero k
  have : c k = 0 := by omega
  simp [this]

/-- Uniqueness of the highest short root: two roots `α_i`, `α_{i'}` that are both highest short
roots for the base `b` are the same root, `i = i'`. -/
theorem IsHighestShortRoot.eq (b : P.Base) {i i' : ι} (hi : b.IsHighestShortRoot i)
    (hi' : b.IsHighestShortRoot i') : i = i' := by
  have h1 := hi.2 i' hi'.1
  have h2 := hi'.2 i hi.1
  rw [← neg_sub] at h2
  exact P.root.injective (sub_eq_zero.mp (eq_zero_of_mem_closure_of_neg_mem_closure b h1 h2))

end RootPairing.Base
