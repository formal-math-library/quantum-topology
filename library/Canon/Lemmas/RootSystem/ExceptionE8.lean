/-
The exception of the wall weights: all marks at least `2` forces type `E₈`.
-/
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.MarkChase
import Canon.Lemmas.RootSystem.MarkExclusion
import Canon.Lemmas.RootSystem.MarkTwoThree

/-!
# The exception is `E₈`

Let `C` be an indecomposable Cartan datum of finite type.

* `exists_equiv_cartan_eq_E₈_of_forall_two_le_comark`: if all comarks (the marks of the coroot
  of the highest root) are at least `2`, the Cartan matrix is that of `E₈`.
* `exists_equiv_cartan_eq_E₈_of_forall_two_le_corootPairing_highestShortRoot`: if all marks of
  the coroot of the highest short root are at least `2` and the Coxeter number is prime to the
  lacing number, the Cartan matrix is that of `E₈`.

In both cases the marks `m` solve the equations `∑ i, m i * a i l = δ_lj` of the Cartan matrix
at a node `j` with `m j = 2` (`Canon/Lemmas/RootSystem/MarkTwoThree.lean`), and the chase of
the marks along the diagram (`Matrix.exists_equiv_E₈_or_F₄_or_G₂_of_marks`) leaves `E₈`, and
`F₄` and `G₂` with `j` the short end.  For the highest root the last two do not occur, since
the simple root at `j` has the length of the highest root, a long root
(`Canon/Lemmas/RootSystem/HighestLong.lean`); for the highest short root they have Coxeter
numbers `12` and `6` and lacing numbers `2` and `3`
(`Canon/Lemmas/RootSystem/MarkExclusion.lean`).
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- (W2) An indecomposable datum of finite type all of whose comarks are at least `2` is of
type `E₈`. -/
theorem exists_equiv_cartan_eq_E₈_of_forall_two_le_comark (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (h : ∀ i, 2 ≤ C.comark i) :
    ∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j) := by
  obtain ⟨j, -, -, hj, -, -, -, hnorm, heq⟩ := hC.exists_sum_comark_mul_cartan_eq C hI h
  rcases Matrix.exists_equiv_E₈_or_F₄_or_G₂_of_marks C.cartan C.cartan_diag C.cartan_nonpos
    (fun i l => (C.cartan_eq_zero_iff i l).1) hI.2 (fun i => (C.comark i : ℤ))
    (fun i => by exact_mod_cast h i) j (by exact_mod_cast hj) heq with
    ⟨e, -, he⟩ | ⟨e, hej, he⟩ | ⟨e, hej, he⟩
  · exact ⟨e, he⟩
  · exact absurd hnorm (hC.rootNorm_highestRoot_ne_of_cartan_eq_F₄ C hI e hej he)
  · exact absurd hnorm (hC.rootNorm_highestRoot_ne_of_cartan_eq_G₂ C hI e hej he)

/-- (W2) An indecomposable datum of finite type in which all marks of the coroot of the highest
short root are at least `2` and the Coxeter number is prime to the lacing number is of type
`E₈`. -/
theorem exists_equiv_cartan_eq_E₈_of_forall_two_le_corootPairing_highestShortRoot
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (h : ∀ i, 2 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1))
    (hd : C.coxeterNumber.Coprime C.lacingNumber) :
    ∃ e : I ≃ Fin 8, ∀ i j, C.cartan i j = CartanMatrix.E₈ (e i) (e j) := by
  obtain ⟨j, -, -, hj, -, -, -, -, heq⟩ :=
    hC.exists_sum_corootPairing_highestShortRoot_mul_cartan_eq C hI h
  rcases Matrix.exists_equiv_E₈_or_F₄_or_G₂_of_marks C.cartan C.cartan_diag C.cartan_nonpos
    (fun i l => (C.cartan_eq_zero_iff i l).1) hI.2 _ h j hj heq with
    ⟨e, -, he⟩ | ⟨e, hej, he⟩ | ⟨e, hej, he⟩
  · exact ⟨e, he⟩
  · exact absurd hd
      (hC.not_coprime_coxeterNumber_lacingNumber_of_cartan_eq_F₄ C hI e hej he heq)
  · exact absurd hd
      (hC.not_coprime_coxeterNumber_lacingNumber_of_cartan_eq_G₂ C hI e hej he heq)

end CartanDatum

end QuantumGroup
