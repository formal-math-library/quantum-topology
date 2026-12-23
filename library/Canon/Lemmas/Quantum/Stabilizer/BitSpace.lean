import Canon.Lemmas.Quantum.Stabilizer.PauliBits
import Canon.Lemmas.Quantum.SymplecticCode.Cleaning
import Canon.Quantum.Stabilizer
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The subspace of bit patterns of a stabilizer group

Reading off bit patterns turns the product of Pauli operators into the sum in
`ι → ZMod 2 × ZMod 2`. A stabilizer group is mapped one to one onto a subspace, the span
of the patterns of any generators, and a Pauli operator is a nontrivial logical operator exactly
when its pattern is orthogonal to this subspace for the symplectic form and lies outside it.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
  {P P' : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}

/-- An element of the Pauli group is a nonzero multiple of the Pauli string of its bits, with a
fourth root of unity as factor. -/
theorem exists_eq_I_pow_smul_pauliBits (hP : P ∈ pauliGroup ι) :
    ∃ a : ℕ, P.1 = Complex.I ^ a •
      pauliString (fun i => (pauliBits P.1 i).1) (fun i => (pauliBits P.1 i).2) := by
  obtain ⟨a, x, z, h⟩ := hP
  refine ⟨a, ?_⟩
  rw [h]
  change _ = Complex.I ^ a • pauliString
    (fun i => (pauliBits (Complex.I ^ a • pauliString x z) i).1)
    (fun i => (pauliBits (Complex.I ^ a • pauliString x z) i).2)
  rw [pauliBits_smul (pow_ne_zero a Complex.I_ne_zero)]
  rfl

/-- The bits of the identity vanish. -/
theorem pauliBits_one : pauliBits (1 : QubitSpace ι →L[ℂ] QubitSpace ι) = 0 := by
  rw [← pauliString_zero, pauliBits_pauliString]
  rfl

/-- The bits of a product of Pauli operators are the sums of their bits. -/
theorem pauliBits_mul (hP : P ∈ pauliGroup ι) (hP' : P' ∈ pauliGroup ι) :
    pauliBits (P * P').1 = pauliBits P.1 + pauliBits P'.1 := by
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits hP
  obtain ⟨b, hb⟩ := exists_eq_I_pow_smul_pauliBits hP'
  have h : (P * P').1 = (Complex.I ^ a * Complex.I ^ b *
      bitSign ((fun i => (pauliBits P.1 i).2) ⬝ᵥ fun i => (pauliBits P'.1 i).1)) •
      pauliString ((fun i => (pauliBits P.1 i).1) + fun i => (pauliBits P'.1 i).1)
        ((fun i => (pauliBits P.1 i).2) + fun i => (pauliBits P'.1 i).2) := by
    conv_lhs => rw [Submonoid.coe_mul, ha, hb, smul_mul_smul_comm, pauliString_mul, smul_smul]
  rw [h, pauliBits_smul (mul_ne_zero (mul_ne_zero (pow_ne_zero a Complex.I_ne_zero)
    (pow_ne_zero b Complex.I_ne_zero)) (bitSign_ne_zero _))]
  rfl

/-- A Pauli operator and its inverse have the same bits. -/
theorem pauliBits_inv (hP : P ∈ pauliGroup ι) :
    pauliBits P⁻¹.1 = pauliBits P.1 := by
  have h := pauliBits_mul hP (inv_mem hP)
  rw [mul_inv_cancel, Submonoid.coe_one, pauliBits_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm.trans (by simp [ZModModule.neg_eq_self])

/-- Two Pauli operators commute exactly when the symplectic form of their bits vanishes. -/
theorem commute_iff_pauliBits (hP : P ∈ pauliGroup ι)
    (hP' : P' ∈ pauliGroup ι) :
    Commute P P' ↔
      SymplecticCode.pairing ι (pauliBits P.1) (pauliBits P'.1) = 0 := by
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits hP
  obtain ⟨b, hb⟩ := exists_eq_I_pow_smul_pauliBits hP'
  have h : Commute P P' ↔ Commute P.1 P'.1 := by
    rw [Commute, Commute, SemiconjBy, SemiconjBy, ← Submonoid.coe_mul, ← Submonoid.coe_mul,
      Subtype.coe_inj]
  rw [h]
  conv_lhs => rw [ha, hb, commute_smul_pauliString_iff (pow_ne_zero a Complex.I_ne_zero)
    (pow_ne_zero b Complex.I_ne_zero)]
  simp only [SymplecticCode.pairing_apply, dotProduct, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => show
    (pauliBits P.1 i).2 * (pauliBits P'.1 i).1 +
      (pauliBits P'.1 i).2 * (pauliBits P.1 i).1 =
    (pauliBits P.1 i).1 * (pauliBits P'.1 i).2 +
      (pauliBits P.1 i).2 * (pauliBits P'.1 i).1 by ring]

/-- The support of a Pauli operator: the qubits with one of its bits set. -/
theorem support_eq_pauliBits (hP : P ∈ pauliGroup ι) :
    support P.1 = {i | pauliBits P.1 i ≠ 0} := by
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits hP
  conv_lhs => rw [ha, support_smul_pauliString (pow_ne_zero a Complex.I_ne_zero)]
  ext i
  simp only [Set.mem_ofPred_eq, Ne, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, not_and_or]

/-- The Pauli operator `X(x) Z(z)` of a pair of bit patterns. -/
noncomputable def pauliOfBits (v : ι → ZMod 2 × ZMod 2) :
    unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  ⟨pauliString (fun i => (v i).1) (fun i => (v i).2),
    pauliXString_mul_pauliZString_mem_unitary _ _⟩

/-- The operator of a pattern is a Pauli operator. -/
theorem pauliOfBits_mem (v : ι → ZMod 2 × ZMod 2) : pauliOfBits v ∈ pauliGroup ι :=
  ⟨0, fun i => (v i).1, fun i => (v i).2, by rw [pow_zero, one_smul]; rfl⟩

/-- The bits of the operator of a pattern are the pattern. -/
theorem pauliBits_pauliOfBits (v : ι → ZMod 2 × ZMod 2) :
    pauliBits (pauliOfBits v).1 = v :=
  pauliBits_pauliString _ _

/-- Two Pauli operators with the same bits differ by a fourth root of unity. -/
theorem exists_eq_I_pow_smul_of_pauliBits_eq (hP : P ∈ pauliGroup ι)
    (hP' : P' ∈ pauliGroup ι) (h : pauliBits P.1 = pauliBits P'.1) :
    ∃ a : ℕ, P.1 = Complex.I ^ a • P'.1 := by
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits hP
  obtain ⟨b, hb⟩ := exists_eq_I_pow_smul_pauliBits hP'
  refine ⟨a + 3 * b, ?_⟩
  conv_rhs => rw [hb, smul_smul]
  conv_lhs => rw [ha]
  have h4 : Complex.I ^ (a + 3 * b) * Complex.I ^ b = Complex.I ^ a := by
    rw [← pow_add, add_assoc, show 3 * b + b = 4 * b by ring, pow_add, pow_mul, Complex.I_pow_four,
      one_pow, mul_one]
  rw [h4, h]

/-- A multiple by a fourth root of unity of a Pauli operator has the same bits. -/
theorem pauliBits_I_pow_smul (hP : P ∈ pauliGroup ι) (a : ℕ) :
    pauliBits (Complex.I ^ a • P.1) = pauliBits P.1 := by
  obtain ⟨b, hb⟩ := exists_eq_I_pow_smul_pauliBits hP
  conv_lhs => rw [hb, smul_smul, pauliBits_smul (mul_ne_zero (pow_ne_zero a Complex.I_ne_zero)
    (pow_ne_zero b Complex.I_ne_zero))]

/-- The bit patterns of the elements of a group of Pauli operators, as a subspace. -/
noncomputable def bitsSubmodule (S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))
    (hS : S ≤ pauliGroup ι) :
    Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
  AddSubgroup.toZModSubmodule 2
    { carrier := (fun s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) => pauliBits s.1) '' S
      zero_mem' := ⟨1, one_mem S, pauliBits_one⟩
      add_mem' := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
        exact ⟨s * t, mul_mem hs ht, pauliBits_mul (hS hs) (hS ht)⟩
      neg_mem' := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, hs, (ZModModule.neg_eq_self _).symm⟩ }

/-- The members of the subspace of bit patterns of a group of Pauli operators. -/
theorem mem_bitsSubmodule (hS : S ≤ pauliGroup ι)
    {v : ι → ZMod 2 × ZMod 2} :
    v ∈ bitsSubmodule S hS ↔ ∃ s ∈ S, pauliBits s.1 = v :=
  Iff.rfl

/-- The subspace of bit patterns of a generated group is spanned by those of the generators. -/
theorem bitsSubmodule_closure_eq_span {α : Type*}
    (g : α → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
    (hS : Subgroup.closure (Set.range g) ≤ pauliGroup ι) :
    bitsSubmodule (Subgroup.closure (Set.range g)) hS =
      Submodule.span (ZMod 2) (Set.range fun i => pauliBits (g i).1) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro v ⟨s, hs, rfl⟩
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | one =>
      show pauliBits (1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)).1 ∈ _
      rw [Submonoid.coe_one, pauliBits_one]
      exact zero_mem _
    | mul x y hx hy ihx ihy =>
      show pauliBits (x * y).1 ∈ _
      rw [pauliBits_mul (hS hx) (hS hy)]
      exact add_mem ihx ihy
    | inv x hx ihx =>
      show pauliBits x⁻¹.1 ∈ _
      rw [pauliBits_inv (hS hx)]
      exact ihx
  · rintro _ ⟨i, rfl⟩
    exact ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩

/-- Only the identity of a stabilizer group has vanishing bits. -/
theorem IsStabilizerGroup.eq_one_of_pauliBits_eq_zero
    (hS : IsStabilizerGroup S) {s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hs : s ∈ S)
    (h : pauliBits s.1 = 0) :
    s = 1 := by
  obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_pauliBits (hS.le_pauliGroup hs)
  simp only [h, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] at ha
  change _ = Complex.I ^ a • pauliString (0 : ι → ZMod 2) 0 at ha
  rw [pauliString_zero] at ha
  have hcoe : (-1 : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)).1 = -1 := rfl
  have key : ∀ b : ℕ, (s ^ b : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) ≠ -1 := fun b hb =>
    hS.neg_one_notMem (hb ▸ pow_mem hs b)
  have hmod : Complex.I ^ a = Complex.I ^ (a % 4) := by
    conv_lhs => rw [← Nat.mod_add_div a 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [hmod] at ha
  have hlt : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rcases (show a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 by omega) with h4 | h4 | h4 | h4 <;>
    rw [h4] at ha
  · exact Subtype.ext (by rw [ha, pow_zero, one_smul, Submonoid.coe_one])
  · refine absurd (Subtype.ext ?_) (key 2)
    rw [SubmonoidClass.coe_pow, ha, smul_pow, one_pow, pow_one, Complex.I_sq, hcoe]
    exact neg_one_smul ℂ (1 : QubitSpace ι →L[ℂ] QubitSpace ι)
  · refine absurd (Subtype.ext ?_) (key 1)
    rw [SubmonoidClass.coe_pow, ha, pow_one, Complex.I_sq, hcoe]
    exact neg_one_smul ℂ (1 : QubitSpace ι →L[ℂ] QubitSpace ι)
  · refine absurd (Subtype.ext ?_) (key 2)
    rw [SubmonoidClass.coe_pow, ha, smul_pow, one_pow, ← pow_mul, show 3 * 2 = 4 + 2 from rfl,
      pow_add, Complex.I_pow_four, one_mul, Complex.I_sq, hcoe]
    exact neg_one_smul ℂ (1 : QubitSpace ι →L[ℂ] QubitSpace ι)

/-- Reading off bits is one to one on a stabilizer group. -/
theorem IsStabilizerGroup.injOn_pauliBits (hS : IsStabilizerGroup S) :
    Set.InjOn (fun s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) => pauliBits s.1) S :=
  fun s hs t ht h => by
  refine inv_mul_eq_one.mp (hS.eq_one_of_pauliBits_eq_zero (mul_mem (inv_mem hs) ht) ?_)
  rw [pauliBits_mul (inv_mem (hS.le_pauliGroup hs)) (hS.le_pauliGroup ht),
    pauliBits_inv (hS.le_pauliGroup hs)]
  exact (congrArg (pauliBits s.1 + ·) h.symm).trans (ZModModule.add_self _)

/-- A Pauli operator is a nontrivial logical operator exactly when its bits are orthogonal to
those of the group and lie outside their subspace. -/
theorem isNontrivialLogical_iff_pauliBits (hS : S ≤ pauliGroup ι)
    (hP : P ∈ pauliGroup ι) :
    IsNontrivialLogical S P ↔
      pauliBits P.1 ∈ (SymplecticCode.pairing ι).orthogonal (bitsSubmodule S hS) ∧
      pauliBits P.1 ∉ bitsSubmodule S hS := by
  constructor
  · rintro ⟨-, hc, hn⟩
    refine ⟨?_, fun hmem => hn ?_⟩
    · rintro w ⟨s, hs, rfl⟩
      exact (commute_iff_pauliBits (hS hs) hP).mp (hc s hs).symm
    · obtain ⟨s, hs, hsv⟩ := (mem_bitsSubmodule hS).mp hmem
      obtain ⟨a, ha⟩ := exists_eq_I_pow_smul_of_pauliBits_eq hP (hS hs) hsv.symm
      exact ⟨a, s, hs, ha⟩
  · rintro ⟨hc, hn⟩
    refine ⟨hP, fun s hs =>
      ((commute_iff_pauliBits (hS hs) hP).mpr (hc _ ⟨s, hs, rfl⟩)).symm, ?_⟩
    rintro ⟨a, s, hs, ha⟩
    exact hn ⟨s, hs, by rw [ha, pauliBits_I_pow_smul (hS hs) a]⟩

end Quantum
