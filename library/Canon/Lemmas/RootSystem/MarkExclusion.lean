/-
The types `F₄` and `G₂` have a Coxeter number that is not prime to the lacing number.
-/
import Canon.Lemmas.RootSystem.CorootMarks
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# The exclusion of `F₄` and `G₂` for the highest short root

Let `C` be an indecomposable Cartan datum of finite type whose Cartan matrix is that of `F₄` or
of `G₂` (the matrices `CartanMatrix.F₄` and `CartanMatrix.G₂` of Mathlib, along a bijection of
the index type), and in which the marks of the coroot of the highest short root are
`(2, 3, 4, 2)`, respectively `(2, 3)`.  The Coxeter number is one more than the sum of these
marks, `12` respectively `6`, and the lacing number is the quotient of the greatest by the least
symmetrizer, `2` respectively `3`.  So the Coxeter number is not prime to the lacing number.

The marks are determined by the equations `∑ i, m_i a_il = δ_lj` of the Cartan matrix, `j` the
first node; the statements are given in both forms.

## Main results

* `CartanDatum.IsFiniteType.not_coprime_coxeterNumber_lacingNumber_of_cartan_eq_F₄`,
  `CartanDatum.IsFiniteType.not_coprime_coxeterNumber_lacingNumber_of_cartan_eq_G₂`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-! ### Type `F₄` -/

section F4

variable (e : I ≃ Fin 4)

omit [DecidableEq I] in
/-- The lacing number of a datum of type `F₄` is `2`. -/
theorem IsIndecomposable.lacingNumber_eq_of_cartan_eq_F₄ (hI : C.IsIndecomposable)
    (he : ∀ i l, C.cartan i l = CartanMatrix.F₄ (e i) (e l)) : C.lacingNumber = 2 := by
  have hpos : ∀ a : Fin 4, 0 < (![1, 1, 2, 2] : Fin 4 → ℕ) a := by decide
  have hsymm : ∀ a b : Fin 4, (((![1, 1, 2, 2] : Fin 4 → ℕ) a : ℕ) : ℤ) * CartanMatrix.F₄ a b =
      (((![1, 1, 2, 2] : Fin 4 → ℕ) b : ℕ) : ℤ) * CartanMatrix.F₄ b a := by decide
  have hle : ∀ a : Fin 4, (![1, 1, 2, 2] : Fin 4 → ℕ) a ≤ 2 := by decide
  have hge : ∀ a : Fin 4, 1 ≤ (![1, 1, 2, 2] : Fin 4 → ℕ) a := by decide
  rw [hI.lacingNumber_eq_div_of_symmetrizer (fun i => (![1, 1, 2, 2] : Fin 4 → ℕ) (e i))
    (fun i => hpos (e i)) (fun i j => by rw [he, he]; exact hsymm (e i) (e j))
    (i₀ := e.symm 2) (j₀ := e.symm 0) (fun i => by simpa using hle (e i))
    (fun i => by simpa using hge (e i))]
  simp

/-- The Coxeter number of a datum of type `F₄`, from the marks `(2, 3, 4, 2)` of the coroot of
the highest short root, is `12`. -/
theorem IsFiniteType.coxeterNumber_eq_of_corootPairing_eq_F₄ (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable)
    (hm : ∀ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = ![2, 3, 4, 2] (e i)) :
    C.coxeterNumber = 12 := by
  have h := hC.coxeterNumber_eq_sum C hI
  simp only [hm] at h
  rw [Equiv.sum_comp e fun a => (![2, 3, 4, 2] : Fin 4 → ℤ) a] at h
  have hsum : ∑ a : Fin 4, (![2, 3, 4, 2] : Fin 4 → ℤ) a = 11 := by decide
  rw [hsum] at h
  omega

/-- In a datum of type `F₄` in which the marks of the coroot of the highest short root are
`(2, 3, 4, 2)`, the Coxeter number `12` is not prime to the lacing number `2`. -/
theorem IsFiniteType.not_coprime_coxeterNumber_lacingNumber_of_corootPairing_eq_F₄
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (he : ∀ i l, C.cartan i l = CartanMatrix.F₄ (e i) (e l))
    (hm : ∀ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = ![2, 3, 4, 2] (e i)) :
    ¬ C.coxeterNumber.Coprime C.lacingNumber := by
  rw [hC.coxeterNumber_eq_of_corootPairing_eq_F₄ C e hI hm,
    hI.lacingNumber_eq_of_cartan_eq_F₄ C e he]
  decide

/-- The equations `∑ i, m_i a_il = δ_lj` of the Cartan matrix of `F₄`, with `j` the first node,
have the only solution `m = (2, 3, 4, 2)`. -/
theorem eq_of_sum_mul_cartan_eq_F₄ {m : I → ℤ} {j : I} (hej : e j = 0)
    (he : ∀ i l, C.cartan i l = CartanMatrix.F₄ (e i) (e l))
    (heq : ∀ l, ∑ i, m i * C.cartan i l = if l = j then 1 else 0) (i : I) :
    m i = ![2, 3, 4, 2] (e i) := by
  have key : ∀ b : Fin 4, ∑ a : Fin 4, m (e.symm a) * CartanMatrix.F₄ a b =
      if b = 0 then 1 else 0 := by
    intro b
    have h := heq (e.symm b)
    simp only [he, Equiv.apply_symm_apply] at h
    rw [← Equiv.sum_comp e fun a => m (e.symm a) * CartanMatrix.F₄ a b]
    simp only [Equiv.symm_apply_apply]
    rw [h]
    have hiff : e.symm b = j ↔ b = 0 := by
      rw [Equiv.symm_apply_eq, hej]
    simp only [hiff]
  have h0 := key 0
  have h1 := key 1
  have h2 := key 2
  have h3 := key 3
  simp [Fin.sum_univ_four, CartanMatrix.F₄] at h0 h1 h2 h3
  have hx : ∀ a : Fin 4, m (e.symm a) = ![2, 3, 4, 2] a := by
    intro a
    fin_cases a <;> simp <;> omega
  have := hx (e i)
  rwa [Equiv.symm_apply_apply] at this

/-- (c1) In a datum of type `F₄` in which the marks `m_i` of the coroot of the highest short
root solve `∑ i, m_i a_il = δ_lj`, with `j` the first node, the Coxeter number `12` is not prime
to the lacing number `2`. -/
theorem IsFiniteType.not_coprime_coxeterNumber_lacingNumber_of_cartan_eq_F₄
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (e : I ≃ Fin 4) {j : I} (hej : e j = 0)
    (he : ∀ i l, C.cartan i l = CartanMatrix.F₄ (e i) (e l))
    (heq : ∀ l, ∑ i, C.corootPairing C.highestShortRoot (Pi.single i 1) * C.cartan i l =
      if l = j then 1 else 0) :
    ¬ C.coxeterNumber.Coprime C.lacingNumber :=
  hC.not_coprime_coxeterNumber_lacingNumber_of_corootPairing_eq_F₄ C e hI he
    (C.eq_of_sum_mul_cartan_eq_F₄ e hej he heq)

end F4

/-! ### Type `G₂` -/

section G2

variable (e : I ≃ Fin 2)

omit [DecidableEq I] in
/-- The lacing number of a datum of type `G₂` is `3`. -/
theorem IsIndecomposable.lacingNumber_eq_of_cartan_eq_G₂ (hI : C.IsIndecomposable)
    (he : ∀ i l, C.cartan i l = CartanMatrix.G₂ (e i) (e l)) : C.lacingNumber = 3 := by
  have hpos : ∀ a : Fin 2, 0 < (![1, 3] : Fin 2 → ℕ) a := by decide
  have hsymm : ∀ a b : Fin 2, (((![1, 3] : Fin 2 → ℕ) a : ℕ) : ℤ) * CartanMatrix.G₂ a b =
      (((![1, 3] : Fin 2 → ℕ) b : ℕ) : ℤ) * CartanMatrix.G₂ b a := by decide
  have hle : ∀ a : Fin 2, (![1, 3] : Fin 2 → ℕ) a ≤ 3 := by decide
  have hge : ∀ a : Fin 2, 1 ≤ (![1, 3] : Fin 2 → ℕ) a := by decide
  rw [hI.lacingNumber_eq_div_of_symmetrizer (fun i => (![1, 3] : Fin 2 → ℕ) (e i))
    (fun i => hpos (e i)) (fun i j => by rw [he, he]; exact hsymm (e i) (e j))
    (i₀ := e.symm 1) (j₀ := e.symm 0) (fun i => by simpa using hle (e i))
    (fun i => by simpa using hge (e i))]
  simp

/-- The Coxeter number of a datum of type `G₂`, from the marks `(2, 3)` of the coroot of the
highest short root, is `6`. -/
theorem IsFiniteType.coxeterNumber_eq_of_corootPairing_eq_G₂ (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable)
    (hm : ∀ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = ![2, 3] (e i)) :
    C.coxeterNumber = 6 := by
  have h := hC.coxeterNumber_eq_sum C hI
  simp only [hm] at h
  rw [Equiv.sum_comp e fun a => (![2, 3] : Fin 2 → ℤ) a] at h
  have hsum : ∑ a : Fin 2, (![2, 3] : Fin 2 → ℤ) a = 5 := by decide
  rw [hsum] at h
  omega

/-- In a datum of type `G₂` in which the marks of the coroot of the highest short root are
`(2, 3)`, the Coxeter number `6` is not prime to the lacing number `3`. -/
theorem IsFiniteType.not_coprime_coxeterNumber_lacingNumber_of_corootPairing_eq_G₂
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (he : ∀ i l, C.cartan i l = CartanMatrix.G₂ (e i) (e l))
    (hm : ∀ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = ![2, 3] (e i)) :
    ¬ C.coxeterNumber.Coprime C.lacingNumber := by
  rw [hC.coxeterNumber_eq_of_corootPairing_eq_G₂ C e hI hm,
    hI.lacingNumber_eq_of_cartan_eq_G₂ C e he]
  decide

/-- The equations `∑ i, m_i a_il = δ_lj` of the Cartan matrix of `G₂`, with `j` the first node,
have the only solution `m = (2, 3)`. -/
theorem eq_of_sum_mul_cartan_eq_G₂ {m : I → ℤ} {j : I} (hej : e j = 0)
    (he : ∀ i l, C.cartan i l = CartanMatrix.G₂ (e i) (e l))
    (heq : ∀ l, ∑ i, m i * C.cartan i l = if l = j then 1 else 0) (i : I) :
    m i = ![2, 3] (e i) := by
  have key : ∀ b : Fin 2, ∑ a : Fin 2, m (e.symm a) * CartanMatrix.G₂ a b =
      if b = 0 then 1 else 0 := by
    intro b
    have h := heq (e.symm b)
    simp only [he, Equiv.apply_symm_apply] at h
    rw [← Equiv.sum_comp e fun a => m (e.symm a) * CartanMatrix.G₂ a b]
    simp only [Equiv.symm_apply_apply]
    rw [h]
    have hiff : e.symm b = j ↔ b = 0 := by
      rw [Equiv.symm_apply_eq, hej]
    simp only [hiff]
  have h0 := key 0
  have h1 := key 1
  simp [Fin.sum_univ_two, CartanMatrix.G₂] at h0 h1
  have hx : ∀ a : Fin 2, m (e.symm a) = ![2, 3] a := by
    intro a
    fin_cases a <;> simp <;> omega
  have := hx (e i)
  rwa [Equiv.symm_apply_apply] at this

/-- (c2) In a datum of type `G₂` in which the marks `m_i` of the coroot of the highest short
root solve `∑ i, m_i a_il = δ_lj`, with `j` the first node, the Coxeter number `6` is not prime
to the lacing number `3`. -/
theorem IsFiniteType.not_coprime_coxeterNumber_lacingNumber_of_cartan_eq_G₂
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (e : I ≃ Fin 2) {j : I} (hej : e j = 0)
    (he : ∀ i l, C.cartan i l = CartanMatrix.G₂ (e i) (e l))
    (heq : ∀ l, ∑ i, C.corootPairing C.highestShortRoot (Pi.single i 1) * C.cartan i l =
      if l = j then 1 else 0) :
    ¬ C.coxeterNumber.Coprime C.lacingNumber :=
  hC.not_coprime_coxeterNumber_lacingNumber_of_corootPairing_eq_G₂ C e hI he
    (C.eq_of_sum_mul_cartan_eq_G₂ e hej he heq)

end G2

end CartanDatum

end QuantumGroup
