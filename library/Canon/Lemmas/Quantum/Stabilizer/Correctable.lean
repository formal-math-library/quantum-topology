import Canon.Lemmas.Quantum.Stabilizer.BitSpace
import Canon.Lemmas.Quantum.Support.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Correctable sets of qubits of a stabilizer code

A set of qubits is correctable for a stabilizer group when no nontrivial logical operator is
supported on it. A logical operator can be moved off a correctable set by a stabilizer (cleaning
lemma), correctable sets that no generator connects have a correctable union (union lemma), and
an operator supported on a correctable set acts on the code space as a scalar between code vectors.

## Main results

* `Quantum.exists_mul_supportedOn_compl`: cleaning.
* `Quantum.not_supportedOn_of_separated`: union.
* `Quantum.exists_inner_eq_mul_of_supportedOn`: operators on correctable sets are scalars.
-/

namespace Quantum

open SymplecticCode
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))} {M : Finset ι}

/-- A Pauli operator is supported on a set exactly when its bits vanish outside the set. -/
theorem supportedOn_iff_pauliBits {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hP : P ∈ pauliGroup ι) (M : Finset ι) :
    SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι) ↔
      ∀ i ∉ M, pauliBits (P : QubitSpace ι →L[ℂ] QubitSpace ι) i = 0 := by
  rw [supportedOn_iff_support_subset, support_eq_pauliBits hP]
  simp only [Set.subset_def, Set.mem_ofPred_eq, Finset.mem_coe, ne_eq, not_imp_comm]

/-- A set carries no nontrivial logical operator exactly when it is correctable for the subspace
of bit patterns of the stabilizer group. -/
theorem correctable_iff_forall_not_supportedOn (hS : S ≤ pauliGroup ι) :
    Correctable (bitsSubmodule S hS) (M : Set ι) ↔
      ∀ P, IsNontrivialLogical S P → ¬SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι) := by
  refine ⟨fun h P hP hPM => ?_, fun h v hv hvM => ?_⟩
  · obtain ⟨h1, h2⟩ := (isNontrivialLogical_iff_pauliBits hS hP.1).mp hP
    exact h2 (h _ h1 fun i hi => (supportedOn_iff_pauliBits hP.1 M).mp hPM i (by simpa using hi))
  · by_contra hvW
    refine h _ ((isNontrivialLogical_iff_pauliBits hS (pauliOfBits_mem v)).mpr
      (by rw [pauliBits_pauliOfBits]; exact ⟨hv, hvW⟩))
      ((supportedOn_iff_pauliBits (pauliOfBits_mem v) M).mpr fun i hi => ?_)
    rw [pauliBits_pauliOfBits]
    exact hvM i (by simpa using hi)

/-- Cleaning lemma: a Pauli operator that commutes with the stabilizer group becomes, after
multiplication by a stabilizer, supported on the complement of any correctable set. -/
theorem exists_mul_supportedOn_compl (hS : S ≤ pauliGroup ι)
    (hM : ∀ P, IsNontrivialLogical S P → ¬SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι)
    (hPS : ∀ s ∈ S, Commute P s) :
    ∃ s ∈ S, SupportedOn Mᶜ
      ((P * s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) : QubitSpace ι →L[ℂ] QubitSpace ι) := by
  set W := bitsSubmodule S hS
  have hW : Submodule.span (ZMod 2) (Set.range ((↑) : W → ι → ZMod 2 × ZMod 2)) = W := by simp
  have hcomm : pauliBits (P : QubitSpace ι →L[ℂ] QubitSpace ι) ∈ (pairing ι).orthogonal W := by
    rintro _ ⟨s, hs, rfl⟩
    exact (commute_iff_pauliBits (hS hs) hP).mp (hPS s hs).symm
  obtain ⟨w, hw, hwM⟩ := exists_eqOn_of_correctable ((↑) : W → ι → ZMod 2 × ZMod 2)
    (M := (M : Set ι)) (by rw [hW]; exact (correctable_iff_forall_not_supportedOn hS).mpr hM)
    (by rw [hW]; exact hcomm)
  obtain ⟨s, hs, rfl⟩ := (hW.le (Submodule.span_mono (Set.image_subset_range _ _) hw) : w ∈ W)
  refine ⟨s, hs, (supportedOn_iff_pauliBits ((pauliGroup ι).mul_mem hP (hS hs)) _).mpr
    fun i hi => ?_⟩
  have hi' : pauliBits (s : QubitSpace ι →L[ℂ] QubitSpace ι) i = pauliBits _ i :=
    hwM i (by simpa using hi)
  rw [pauliBits_mul hP (hS hs), Pi.add_apply, hi', ZModModule.add_self]

/-- Union lemma: when the generators are supported on sets that each meet `M` inside one fibre
of `f` and each fibre in `M` carries no nontrivial logical operator, neither does `M`. -/
theorem not_supportedOn_of_separated {G : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    (hG : Subgroup.closure G ≤ pauliGroup ι) {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (hsep : ∀ g ∈ G, ∃ A : Finset ι, SupportedOn A (g : QubitSpace ι →L[ℂ] QubitSpace ι) ∧
      ∀ i ∈ A, i ∈ M → ∀ j ∈ A, j ∈ M → f i = f j)
    (hpart : ∀ x P, IsNontrivialLogical (Subgroup.closure G) P →
      ¬SupportedOn (M.filter fun i => f i = x) (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    {P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hP : IsNontrivialLogical (Subgroup.closure G) P) :
    ¬SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι) := by
  obtain ⟨α, g, rfl⟩ : ∃ (α : Type _) (g : α → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)),
      G = Set.range g := ⟨G, (↑), Subtype.range_coe.symm⟩
  refine (correctable_iff_forall_not_supportedOn hG).mp ?_ P hP
  rw [bitsSubmodule_closure_eq_span g hG]
  refine correctable_of_separated _ f (fun a i hi j hj hai haj => ?_) fun x => ?_
  · obtain ⟨A, hA, hAf⟩ := hsep (g a) ⟨a, rfl⟩
    have h := (supportedOn_iff_pauliBits (hG (Subgroup.subset_closure ⟨a, rfl⟩)) A).mp hA
    exact hAf i (not_imp_comm.mp (h i) hai) hi j (not_imp_comm.mp (h j) haj) hj
  · have h := (correctable_iff_forall_not_supportedOn hG).mpr (hpart x)
    rwa [bitsSubmodule_closure_eq_span g hG, Finset.coe_filter] at h

/-- Membership of the code space. -/
theorem mem_stabilizerCodeSpace_iff (ψ : QubitSpace ι) :
    ψ ∈ stabilizerCodeSpace S ↔
      ∀ s ∈ S, (s : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = ψ := by
  simp [stabilizerCodeSpace, Submodule.mem_iInf]

/-- A stabilizer moves through inner products of a code vector with any vector. -/
theorem inner_apply_of_mem_stabilizerCodeSpace {φ : QubitSpace ι}
    (hφ : φ ∈ stabilizerCodeSpace S) {s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hs : s ∈ S)
    (χ : QubitSpace ι) :
    ⟪φ, (s : QubitSpace ι →L[ℂ] QubitSpace ι) χ⟫_ℂ = ⟪φ, χ⟫_ℂ := by
  conv_lhs => rw [← (mem_stabilizerCodeSpace_iff φ).mp hφ s hs]
  exact ContinuousLinearMap.inner_map_map_of_mem_unitary s.2 φ χ

/-- Two Pauli operators that do not commute anticommute. -/
theorem mul_eq_neg_one_smul_mul_of_not_commute
    {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hP : P ∈ pauliGroup ι)
    (hQ : Q ∈ pauliGroup ι) (h : ¬Commute P Q) :
    (P : QubitSpace ι →L[ℂ] QubitSpace ι) * (Q : QubitSpace ι →L[ℂ] QubitSpace ι) =
      (-1 : ℂ) • ((Q : QubitSpace ι →L[ℂ] QubitSpace ι) *
        (P : QubitSpace ι →L[ℂ] QubitSpace ι)) := by
  obtain ⟨a, x, z, hP'⟩ := hP
  obtain ⟨b, x', z', hQ'⟩ := hQ
  rw [← pauliString] at hP' hQ'
  rcases bit_eq_zero_or_one (z ⬝ᵥ x' + z' ⬝ᵥ x) with h' | h'
  · refine absurd (Subtype.ext ?_) h
    rw [Submonoid.coe_mul, Submonoid.coe_mul, hP', hQ', smul_mul_smul_comm, smul_mul_smul_comm,
      pauliString_mul_comm, h', bitSign_zero, one_smul, mul_comm (Complex.I ^ a)]
  · rw [hP', hQ', smul_mul_smul_comm, smul_mul_smul_comm, pauliString_mul_comm, h', bitSign_one,
      mul_comm (Complex.I ^ a), smul_comm]

/-- A Pauli operator that preserves a nonzero code space commutes with the stabilizer group. -/
theorem commute_of_mapsTo (hS : S ≤ pauliGroup ι) (hne : stabilizerCodeSpace S ≠ ⊥)
    {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hQ : Q ∈ pauliGroup ι)
    (h : ∀ ψ ∈ stabilizerCodeSpace S,
      (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S) :
    ∀ s ∈ S, Commute Q s := by
  intro s hs
  by_contra hns
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h1 := congrArg (fun A : QubitSpace ι →L[ℂ] QubitSpace ι => A ψ)
    (mul_eq_neg_one_smul_mul_of_not_commute hQ (hS hs) hns)
  simp only [mul_apply_eq_comp, smul_apply, (mem_stabilizerCodeSpace_iff ψ).mp hψ s hs,
    (mem_stabilizerCodeSpace_iff _).mp (h ψ hψ) s hs] at h1
  have h2 : (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = 0 :=
    (smul_eq_zero.mp (by linear_combination (norm := module) h1 :
      (2 : ℂ) • (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = 0)).resolve_left two_ne_zero
  exact hψ0 (norm_eq_zero.mp (by
    rw [← ContinuousLinearMap.norm_map_of_mem_unitary Q.2 ψ, h2, norm_zero]))

/-- An operator supported on a set without nontrivial logical operators has, between code
vectors, the matrix elements of a scalar. -/
theorem exists_inner_eq_mul_of_supportedOn (hS : S ≤ pauliGroup ι)
    (hM : ∀ P, IsNontrivialLogical S P → ¬SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    {O : QubitSpace ι →L[ℂ] QubitSpace ι} (hO : SupportedOn M O) :
    ∃ c : ℂ, ∀ φ ∈ stabilizerCodeSpace S, ∀ ψ ∈ stabilizerCodeSpace S,
      ⟪φ, O ψ⟫_ℂ = c * ⟪φ, ψ⟫_ℂ := by
  refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hO.mem_span_pauliString
  · rintro E ⟨x, z, hxz, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : unitary (QubitSpace ι →L[ℂ] QubitSpace ι),
        (P : QubitSpace ι →L[ℂ] QubitSpace ι) = pauliString x z :=
      ⟨⟨_, pauliXString_mul_pauliZString_mem_unitary x z⟩, rfl⟩
    have hPg : P ∈ pauliGroup ι := ⟨0, x, z, by rw [pow_zero, one_smul]; exact hP⟩
    have hPM : SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι) := by
      rw [hP]
      exact (supportedOn_pauliString_iff M x z).mpr hxz
    by_cases hc : ∀ s ∈ S, Commute P s
    · obtain ⟨a, s, hs, he⟩ : ∃ (a : ℕ), ∃ s ∈ S, (P : QubitSpace ι →L[ℂ] QubitSpace ι) =
          Complex.I ^ a • (s : QubitSpace ι →L[ℂ] QubitSpace ι) := by
        by_contra h
        exact hM P ⟨hPg, hc, h⟩ hPM
      refine ⟨Complex.I ^ a, fun φ _ ψ hψ => ?_⟩
      rw [← hP, he, smul_apply, (mem_stabilizerCodeSpace_iff ψ).mp hψ s hs, inner_smul_right]
    · push Not at hc
      obtain ⟨s, hs, hne⟩ := hc
      have hanti := mul_eq_neg_one_smul_mul_of_not_commute hPg (hS hs) hne
      refine ⟨0, fun φ hφ ψ hψ => ?_⟩
      have h1 := congrArg (fun A : QubitSpace ι →L[ℂ] QubitSpace ι => ⟪φ, A ψ⟫_ℂ) hanti
      simp only [mul_apply_eq_comp, smul_apply, inner_smul_right,
        (mem_stabilizerCodeSpace_iff ψ).mp hψ s hs,
        inner_apply_of_mem_stabilizerCodeSpace hφ hs] at h1
      rw [zero_mul, ← hP]
      linear_combination h1 / 2
  · rintro A B - - ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun φ hφ ψ hψ => by
      rw [add_apply, inner_add_right, hc φ hφ ψ hψ, hd φ hφ ψ hψ, add_mul]⟩
  · rintro k A - ⟨c, hc⟩
    exact ⟨k * c, fun φ hφ ψ hψ => by
      rw [smul_apply, inner_smul_right, hc φ hφ ψ hψ, mul_assoc]⟩

/-- An operator supported on a set without nontrivial logical operators that preserves the code
space is a scalar there. -/
theorem exists_apply_eq_smul_of_supportedOn (hS : S ≤ pauliGroup ι)
    (hM : ∀ P, IsNontrivialLogical S P → ¬SupportedOn M (P : QubitSpace ι →L[ℂ] QubitSpace ι))
    {O : QubitSpace ι →L[ℂ] QubitSpace ι} (hO : SupportedOn M O)
    (hC : ∀ ψ ∈ stabilizerCodeSpace S, O ψ ∈ stabilizerCodeSpace S) :
    ∃ c : ℂ, ∀ ψ ∈ stabilizerCodeSpace S, O ψ = c • ψ := by
  obtain ⟨c, hc⟩ := exists_inner_eq_mul_of_supportedOn hS hM hO
  refine ⟨c, fun ψ hψ => ?_⟩
  set C := stabilizerCodeSpace S
  have h : O ψ - c • ψ ∈ C := C.sub_mem (hC ψ hψ) (C.smul_mem c hψ)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_right, inner_smul_right,
    hc _ h ψ hψ, sub_self]

end Quantum
