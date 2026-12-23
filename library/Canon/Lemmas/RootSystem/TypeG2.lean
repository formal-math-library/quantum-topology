import Canon.RootSystem.TypeG2
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-!
# The root system of type `G₂`

A root system with a symmetric Cartan matrix has symmetric pairings.  Two roots of the root system
`𝔤₂` have the pairings `-3` and `-1`, so its Cartan matrix is not symmetric and is that of `G₂`.

## Main results

* `RootPairing.pairingIn_comm_of_base`: root systems with symmetric Cartan matrix.
* `QuantumGroup.CartanDatum.isTypeG2_iff_rootPairing_isG2`: the Cartan data of type `G₂` are those
  of the root system `𝔤₂`.
-/

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]

/-- The pairing of a reflected root. -/
theorem pairingIn_reflectionPerm_left (j k l : ι) : P.pairingIn ℤ (P.reflectionPerm j k) l =
    P.pairingIn ℤ k l - P.pairingIn ℤ k j * P.pairingIn ℤ j l := by
  refine FaithfulSMul.algebraMap_injective ℤ R ?_
  rw [map_sub, map_mul]
  simp only [algebraMap_pairingIn]
  rw [← P.root_coroot_eq_pairing, P.root_reflectionPerm, P.reflection_apply_root, map_sub, map_smul]
  simp

/-- When the pairings of the elements of a base are symmetric, all pairings of roots are. -/
theorem pairingIn_comm_of_base [Finite ι] [IsDomain R] [P.IsReduced] (b : P.Base)
    (h : ∀ i ∈ b.support, ∀ j ∈ b.support, P.pairingIn ℤ i j = P.pairingIn ℤ j i) (k l : ι) :
    P.pairingIn ℤ k l = P.pairingIn ℤ l k := by
  have hneg {i j : ι} (hij : P.pairingIn ℤ i j = P.pairingIn ℤ j i) :
      P.pairingIn ℤ (P.reflectionPerm i i) j = P.pairingIn ℤ j (P.reflectionPerm i i) := by
    rw [pairingIn_reflectionPerm_self_left, pairingIn_reflectionPerm_self_right, hij]
  have h1 (l : ι) : ∀ i ∈ b.support, P.pairingIn ℤ l i = P.pairingIn ℤ i l := by
    refine b.induction_reflect l (fun l hl i hi => hneg (hl i hi)) h fun l j hl hj i hi => ?_
    rw [pairingIn_reflectionPerm, pairingIn_reflectionPerm_left, pairingIn_reflectionPerm_left,
      hl i hi, hl j hj, h i hi j hj]
    ring
  refine b.induction_reflect k (p := fun k => ∀ l, P.pairingIn ℤ k l = P.pairingIn ℤ l k)
    (fun k hk l => hneg (hk l)) (fun i hi l => (h1 l i hi).symm) (fun k j hk hj l => ?_) l
  rw [pairingIn_reflectionPerm, pairingIn_reflectionPerm_left, pairingIn_reflectionPerm_left,
    hk l, hk j, h1 l j hj]
  ring

end RootPairing

namespace QuantumGroup.CartanDatum

open RootPairing

variable {ι R M N : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}

/-- **The Cartan data of type `G₂` are those of the root system `𝔤₂`.**  A reduced irreducible
crystallographic root system is the root system `𝔤₂` exactly when the Cartan datum of a base of it
is of type `G₂`. -/
theorem isTypeG2_iff_rootPairing_isG2 [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (b : P.Base) {C : CartanDatum b.support} (h : C.cartan = b.cartanMatrix.transpose) :
    C.IsTypeG2 ↔ P.IsG2 := by
  have hC (i j : b.support) : C.cartan i j = P.pairingIn ℤ j i := by rw [h]; rfl
  constructor
  · rintro ⟨e, he⟩
    have h1 := congrFun (congrFun he 0) 1
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hC] at h1
    exact P.isG2_iff.2 ⟨_, _, h1⟩
  · intro hP
    obtain ⟨i, j, hij⟩ : ∃ i j : b.support, P.pairingIn ℤ i j < P.pairingIn ℤ j i := by
      by_contra! hne
      obtain ⟨k, l, hkl⟩ := IsG2.exists_pairingIn_neg_three (P := P)
      have h1 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed k l
      rw [← pairingIn_comm_of_base b (fun i hi j hj => (hne ⟨j, hj⟩ ⟨i, hi⟩).antisymm
        (hne ⟨i, hi⟩ ⟨j, hj⟩)) k l, hkl] at h1
      simp at h1
    have hne : i ≠ j := fun h => hij.ne (by rw [h])
    have h1 := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
    have h2 := IsG2.pairingIn_mem_zero_one_three P i j
      (fun h => hne (Subtype.ext (P.root.injective h))) (b.root_ne_neg_of_ne i.2 j.2
        (Subtype.coe_injective.ne hne))
    have h3 : P.pairingIn ℤ j i ≤ 0 := b.cartanMatrix_le_zero_of_ne j i hne.symm
    have h4 : P.pairingIn ℤ i j = -3 ∧ P.pairingIn ℤ j i = -1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
      omega
    have hinj : Function.Injective ![j, i] := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [hne, hne.symm]
    let e : Fin 2 ≃ b.support := Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, IsG2.card_base_support_eq_two]⟩)
    refine ⟨e.symm, ?_⟩
    ext x y
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    fin_cases x <;> fin_cases y
    · exact C.cartan_diag j
    · exact (hC j i).trans h4.1
    · exact (hC i j).trans h4.2
    · exact C.cartan_diag i

end QuantumGroup.CartanDatum
