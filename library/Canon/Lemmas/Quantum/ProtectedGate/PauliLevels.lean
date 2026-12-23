import Canon.Lemmas.Quantum.ProtectedGate.Hierarchy
import Canon.Quantum.Stabilizer
import Mathlib.Data.Fintype.Pi

/-!
# The first two levels of the Clifford hierarchy

The Pauli operators up to arbitrary phases form a group, the first level of the Clifford hierarchy.
A unitary whose commutators with all Pauli operators are scalars belongs to it. A unitary that
conjugates Pauli operators to Pauli operators up to phases normalises the Pauli group, because the
fourth power of every Pauli operator is the identity.
-/

namespace Quantum.ProtectedGate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Pauli string of given flips and signs as an element of the Pauli group. -/
theorem exists_mem_pauliGroup_coe_eq (e z : ι → ZMod 2) :
    ∃ P ∈ pauliGroup ι, (P : QubitSpace ι →L[ℂ] QubitSpace ι) = pauliString e z :=
  ⟨⟨_, pauliXString_mul_pauliZString_mem_unitary e z⟩, ⟨0, e, z, by simp⟩, rfl⟩

/-- The group of the Pauli operators up to arbitrary phases. -/
def phasePauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] : Subgroup (unitary
    (QubitSpace ι →L[ℂ] QubitSpace ι)) where
  carrier := {W | ∃ z : ℂ, ∃ P ∈ pauliGroup ι,
    (W : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (P : QubitSpace ι →L[ℂ] QubitSpace ι)}
  one_mem' := ⟨1, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro W W' ⟨z, P, hP, h⟩ ⟨z', P', hP', h'⟩
    exact ⟨z * z', P * P', mul_mem hP hP', by
      rw [Submonoid.coe_mul, h, h', smul_mul_smul_comm, Submonoid.coe_mul]⟩
  inv_mem' := by
    rintro W ⟨z, P, hP, h⟩
    exact ⟨star z, P⁻¹, inv_mem hP, by
      rw [← Unitary.star_eq_inv, Unitary.coe_star, h, star_smul, ← Unitary.star_eq_inv,
        Unitary.coe_star]⟩

/-- A unitary operator is not zero. -/
theorem coe_unitary_ne_zero (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : (W :
    QubitSpace ι →L[ℂ] QubitSpace ι) ≠ 0 := by
  intro h
  have h1 := Unitary.coe_mul_star_self W
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Only the scalar `1` gives the identity operator. -/
theorem eq_one_of_smul_one {c : ℂ} (h : c • (1 : QubitSpace ι →L[ℂ] QubitSpace ι) = 1) :
    c = 1 := by
  have h1 := congrArg
    (fun A : QubitSpace ι →L[ℂ] QubitSpace ι => (A (EuclideanSpace.single 0 1)).ofLp 0) h
  simpa using h1

/-- The commutator with a Pauli operator does not see its phase. -/
theorem exists_commutator_eq {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hQ :
    Q ∈ phasePauliGroup ι) (K : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    ∃ P ∈ pauliGroup ι, Q⁻¹ * K * Q * K⁻¹ = P⁻¹ * K * P * K⁻¹ := by
  obtain ⟨z, P, hP, h⟩ := hQ
  refine ⟨P, hP, Subtype.ext ?_⟩
  have hz : star z * z = 1 := by
    have h1 := Unitary.coe_star_mul_self Q
    rw [h, star_smul, smul_mul_smul_comm, Unitary.coe_star_mul_self] at h1
    exact eq_one_of_smul_one h1
  simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, h, star_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm z, hz, one_smul]

/-- A unitary whose commutators with all Pauli operators are scalars is a Pauli operator up to a
phase. -/
theorem mem_phasePauliGroup_of_commutator {K : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (h : ∀ P ∈ pauliGroup ι, ∃ c : ℂ,
      (↑(P⁻¹ * K * P * K⁻¹) : QubitSpace ι →L[ℂ] QubitSpace ι) = c • 1) :
    K ∈ phasePauliGroup ι := by
  have key : ∀ P ∈ pauliGroup ι, ∃ c : ℂ, (P : QubitSpace ι →L[ℂ] QubitSpace ι) * K =
      c • ((K : QubitSpace ι →L[ℂ] QubitSpace ι) * P) := by
    intro P hP
    obtain ⟨c, hc⟩ := h P hP
    refine ⟨c⁻¹, ?_⟩
    have h1 : ((K * P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        QubitSpace ι →L[ℂ] QubitSpace ι) =
        c • ((P * K : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : QubitSpace ι →L[ℂ] QubitSpace ι)
            := by
      calc _ = ((P * (P⁻¹ * K * P * K⁻¹) * K : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
          QubitSpace ι →L[ℂ] QubitSpace ι) := by
            rw [show P * (P⁻¹ * K * P * K⁻¹) * K = K * P by group]
        _ = _ := by
            simp only [Submonoid.coe_mul] at hc ⊢
            rw [hc, mul_smul_comm, mul_one, smul_mul_assoc]
    have hc0 : c ≠ 0 := fun h0 => coe_unitary_ne_zero (K * P) 
      (by rw [h1, h0]; exact zero_smul ℂ (_ : QubitSpace ι →L[ℂ] QubitSpace ι))
    rw [Submonoid.coe_mul, Submonoid.coe_mul] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  obtain ⟨c, e, z, hK⟩ := exists_eq_smul_pauliString (coe_unitary_ne_zero K)
    (fun i => by
      obtain ⟨P, hP, hPX⟩ := exists_mem_pauliGroup_coe_eq (Pi.single i 1) (0 : ι → ZMod 2)
      obtain ⟨c, hc⟩ := key P hP
      exact ⟨c, by rwa [pauliX_eq_pauliString, ← hPX]⟩)
    (fun i => by
      obtain ⟨P, hP, hPZ⟩ := exists_mem_pauliGroup_coe_eq (0 : ι → ZMod 2) (Pi.single i 1)
      obtain ⟨c, hc⟩ := key P hP
      exact ⟨c, by rwa [pauliZ_eq_pauliString, ← hPZ]⟩)
  obtain ⟨P, hP, hPK⟩ := exists_mem_pauliGroup_coe_eq e z
  exact ⟨c, P, hP, by rw [hK, hPK]⟩

/-- The fourth power of a Pauli operator is the identity. -/
theorem coe_pow_four_of_mem_pauliGroup {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP :
    P ∈ pauliGroup ι) :
    (P : QubitSpace ι →L[ℂ] QubitSpace ι) ^ 4 = 1 := by
  obtain ⟨a, x, z, h⟩ := hP
  rw [h, smul_pow, ← pow_mul, mul_comm a 4, pow_mul, Complex.I_pow_four, one_pow, one_smul,
    show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq, ← pauliString, pauliString_mul_self,
    smul_mul_smul_comm, mul_one, bitSign_mul_self, one_smul]

/-- A complex fourth root of unity is a power of `i`. -/
theorem exists_eq_I_pow {z : ℂ} (h : z ^ 4 = 1) : ∃ b : ℕ, z = Complex.I ^ b := by
  have h2 : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h3) with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  · have h4 : (z - Complex.I) * (z + Complex.I) = 0 := by
      linear_combination h3 - Complex.I_sq
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact ⟨1, by rw [pow_one, sub_eq_zero.mp h5]⟩
    · exact ⟨3, by rw [eq_neg_of_add_eq_zero_left h5, Complex.I_pow_three]⟩

/-- A unitary that conjugates every Pauli operator to a Pauli operator up to a phase conjugates
it to a Pauli operator. -/
theorem conj_mem_pauliGroup {W P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : ∀ Q ∈ phasePauliGroup ι, W * Q * W⁻¹ ∈ phasePauliGroup ι) (hP : P ∈ pauliGroup ι) :
    W * P * W⁻¹ ∈ pauliGroup ι := by
  obtain ⟨z, P', hP', h⟩ := hW P ⟨1, P, hP, (one_smul ℂ _).symm⟩
  have h4 : z ^ 4 = 1 := by
    have e : ((W * P * W⁻¹ : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
        QubitSpace ι →L[ℂ] QubitSpace ι) ^ 4 = 1 := by
      rw [← SubmonoidClass.coe_pow, conj_pow, show P ^ 4 = 1 from
        Subtype.ext (by rw [SubmonoidClass.coe_pow, coe_pow_four_of_mem_pauliGroup hP]; rfl),
        mul_one, mul_inv_cancel, OneMemClass.coe_one]
    rw [h, smul_pow, coe_pow_four_of_mem_pauliGroup hP'] at e
    exact eq_one_of_smul_one e
  obtain ⟨b, rfl⟩ := exists_eq_I_pow h4
  obtain ⟨a, x, y, ha⟩ := hP'
  exact ⟨b + a, x, y, by rw [h, ha, smul_smul, pow_add]⟩

/-- The Pauli group is finite. -/
theorem finite_pauliGroup : (pauliGroup ι : Set (unitary
    (QubitSpace ι →L[ℂ] QubitSpace ι))).Finite := by
  refine Set.Finite.of_finite_image (Set.Finite.subset (Set.finite_range
    fun p : Fin 4 × (ι → ZMod 2) × (ι → ZMod 2) =>
      Complex.I ^ (p.1 : ℕ) • (pauliXString p.2.1 * pauliZString p.2.2)) ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨P, ⟨a, x, z, hP⟩, rfl⟩
  exact ⟨(⟨a % 4, Nat.mod_lt a (by norm_num)⟩, x, z), by
    rw [hP, Complex.I_pow_eq_pow_mod]⟩

/-- A unitary that conjugates Pauli operators to Pauli operators up to phases normalises the Pauli
group. -/
theorem mem_normalizer_pauliGroup {W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hW : ∀ Q ∈ phasePauliGroup ι, W * Q * W⁻¹ ∈ phasePauliGroup ι) :
    W ∈ Subgroup.normalizer (pauliGroup ι : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) := by
  have := finite_pauliGroup (ι := ι).to_subtype
  exact Subgroup.mem_normalizer_fintype fun P hP => conj_mem_pauliGroup hW hP

end Quantum.ProtectedGate
