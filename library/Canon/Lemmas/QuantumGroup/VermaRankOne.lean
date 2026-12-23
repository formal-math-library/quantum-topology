/-
Cartan data of rank one with an arbitrary symmetrizer: the longest word, the determinant of the
Cartan matrix and the form on weights.
-/
import Canon.Lemmas.QuantumGroup.VermaTypeAOne
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# Cartan data of rank one

A Cartan datum `C` on an index type with one element has the Cartan matrix `(2)` and one
symmetrizer `d`, which may be any positive integer: it is the datum of `𝔰𝔩₂` with the form for
which the simple root has the square length `2 d`.  The quantum group of `C` at `q` is that of
type `A₁` at `q ^ d`.

## Main results

* `QuantumGroup.CartanDatum.isLongestWord_of_unique`: the one-letter word is the longest reduced
  word.
* `QuantumGroup.CartanDatum.index_of_unique`: the determinant of the Cartan matrix is `2`.
* `QuantumGroup.CartanDatum.scaledWeightForm_of_unique`: twice the form of the weights with
  coordinates `y`, `z` is `d y z`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Unique I] (C : CartanDatum I)

/-- For a Cartan datum of rank one the one-letter word is the longest reduced word. -/
theorem isLongestWord_of_unique : C.IsLongestWord [default] := by
  refine (isReducedWord_singleton _ default).isLongestWord _ fun u => ?_
  induction u with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons i u ih =>
    obtain ⟨u', hlen, hprod⟩ := ih
    have hi : i = default := Subsingleton.elim _ _
    subst hi
    rcases u' with _ | ⟨j, u'⟩
    · exact ⟨[default], by simp, by rw [wordProd_cons, wordProd_cons, hprod]⟩
    · have hj : j = default := Subsingleton.elim _ _
      subst hj
      have hu' : u' = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hu'
      exact ⟨[], by simp, by
        rw [wordProd_cons, ← hprod, ← wordProd_cons, wordProd_cons_cons_self]⟩

variable [Fintype I] [DecidableEq I]

/-- The Cartan matrix of a datum of rank one has the determinant `2`. -/
theorem index_of_unique : C.index = 2 := by
  rw [index, Matrix.det_unique, C.cartan_diag]

/-- For a datum of rank one with the symmetrizer `d`, twice the form of the weights with
coordinates `y`, `z` is `d y z`. -/
theorem scaledWeightForm_of_unique (y z : I → ℤ) :
    C.scaledWeightForm y z = C.d default * (y default * z default) := by
  simp [scaledWeightForm, Matrix.adjugate_subsingleton, dotProduct, Matrix.mulVec]
  ring

omit [Fintype I] [DecidableEq I] in
/-- The least symmetrizer of a datum of rank one is its symmetrizer. -/
theorem iInf_d_of_unique : ⨅ i, C.d i = C.d default :=
  ciInf_unique

end CartanDatum

namespace VermaModuleB

/-- For a datum of rank one the parameter `q = s ^ 2` is not a root of unity for `s = 2` in
`ℚ`. -/
theorem unitTwo_zpow_index_pow_ne_one_of_unique {I : Type*} [Unique I] [Fintype I]
    [DecidableEq I] (C : CartanDatum I) (n : ℕ) (hn : n ≠ 0) :
    (Sl2Weyl.unitTwo ^ C.index) ^ n ≠ 1 := by
  intro h
  rw [C.index_of_unique, ← zpow_natCast, ← zpow_mul] at h
  have h1 : ((Sl2Weyl.unitTwo ^ ((2 : ℤ) * n) : ℚˣ) : ℚ) =
      ((Sl2Weyl.unitTwo ^ (0 : ℤ) : ℚˣ) : ℚ) := by
    rw [h, zpow_zero]
  have h2 := Sl2Weyl.unitTwo_zpow_injective h1
  omega

end VermaModuleB

end QuantumGroup
