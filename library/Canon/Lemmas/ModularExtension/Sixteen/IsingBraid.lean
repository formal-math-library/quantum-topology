/-
The R-symbols of the Ising type: support, symmetry, absolute value one, the fermion label,
non-degeneracy of the double braiding.
-/
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.ModularExtension.Sixteen.StandardUnitary

/-!
# The R-symbols of the Ising type

For a complex number `ξ` with `ξ ^ 8 = -1`, the R-symbols `TensorCat.Sixteen.isingR ξ` on the
Tambara–Yamagami fusion rules of the group with two elements

* vanish outside the admissible labels (`isingR_eq_zero`) and are symmetric in the two fused
  labels (`isingR_symm`);
* have absolute value one on the admissible labels (`isingR_mul_conj` of
  `Canon.Lemmas.ModularExtension.Sixteen.StandardUnitary`), so that the conjugate R-symbols
  with the two labels exchanged are the R-symbols of the inverse braiding
  (`isingR_isInverseBraiding`);
* give the fermion label the braiding `-1` with itself (`isingR_fermion`) and the double
  braiding `-1` with the label `σ` (`isingR_fermion_sigma`); hence the double braiding is
  non-degenerate (`isingR_nondegenerate`) and only the unit label and the fermion label
  centralize the fermion label (`isingR_centralizer`).
-/

namespace TensorCat.Sixteen

open TambaraYamagami

/-- The two elements of the group with two elements, written multiplicatively. -/
theorem isingLabel_cases (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = Multiplicative.ofAdd 1 := by
  revert a
  decide

/-- The Tambara–Yamagami fusion rules of a commutative group are symmetric. -/
theorem tyFusion_symm {A : Type*} [CommMagma A] : FusionMat.SymmFusion (fusion (A := A)) := by
  intro s t u h
  rcases s with _ | a <;> rcases t with _ | b
  · exact h
  · exact h
  · exact h
  · change u = some (b * a)
    rw [mul_comm]
    exact h

variable {ξ : ℂ}

/-- The R-symbols of the Ising type vanish outside the admissible labels. -/
theorem isingR_eq_zero {s t u : IsingLabel} (h : ¬fusion s t u) : isingR ξ s t u = 0 := by
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c
  · rfl
  · exact absurd (by simp [fusion]) h
  · exact absurd rfl h
  · rfl
  · exact absurd rfl h
  · rfl
  · rfl
  · have hc : ¬c = a * b := fun hc => h (by rw [hc]; rfl)
    simp [isingR, hc]

/-- The R-symbols of the Ising type are symmetric in the two fused labels. -/
theorem isingR_symm (s t u : IsingLabel) : isingR ξ s t u = isingR ξ t s u := by
  rcases s with _ | a <;> rcases t with _ | b <;> rcases u with _ | c <;>
    simp [isingR, mul_comm, or_comm]

/-- The conjugate R-symbols of the Ising type, with the two fused labels exchanged, are the
R-symbols of the inverse braiding. -/
theorem isingR_isInverseBraiding (hξ : ξ ^ 8 = -1) :
    FSymbol.IsInverseBraiding fusion (isingR ξ) fun s t u => starRingEnd ℂ (isingR ξ t s u) := by
  intro s t u
  by_cases h : fusion s t u
  · rw [if_pos h]
    exact isingR_mul_conj hξ h
  · rw [if_neg h, isingR_eq_zero h, zero_mul]

/-- The fermion label of the Ising type is not the unit label. -/
theorem isingFermion_ne : isingFermion ≠ some 1 := by
  decide

/-- In the Ising type the tensor square of the fermion label is the unit label. -/
theorem fusion_isingFermion (x : IsingLabel) :
    fusion isingFermion isingFermion x ↔ x = some 1 :=
  Iff.rfl

/-- In the Ising type the fermion label braids with itself by `-1`. -/
theorem isingR_fermion : isingR ξ isingFermion isingFermion (some 1) = -1 := by
  have h : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
    decide
  have h' : ¬Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
  change (if (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 then
    (if Multiplicative.ofAdd (1 : ZMod 2) = 1 ∨ Multiplicative.ofAdd (1 : ZMod 2) = 1 then
      (1 : ℂ) else -1) else 0) = -1
  rw [if_pos h, if_neg (by rw [or_self]; exact h')]

/-- In the Ising type the double braiding of the fermion label and the label `σ` is `-1`. -/
theorem isingR_fermion_sigma (hξ : ξ ^ 8 = -1) :
    isingR ξ isingFermion none none * isingR ξ none isingFermion none = -1 := by
  have e1 : isingR ξ isingFermion none none = -ξ ^ 4 := by simp [isingR]
  have e2 : isingR ξ none isingFermion none = -ξ ^ 4 := by simp [isingR]
  rw [e1, e2]
  linear_combination hξ

/-- The double braiding of the Ising type is non-degenerate: the fermion label and the label
`σ` have double braiding `-1` with each other. -/
theorem isingR_nondegenerate (hξ : ξ ^ 8 = -1) (s : IsingLabel) (hs : s ≠ some 1) :
    ∃ t u, fusion s t u ∧ isingR ξ s t u * isingR ξ t s u ≠ 1 := by
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  rcases s with _ | a
  · refine ⟨isingFermion, none, rfl, ?_⟩
    rw [mul_comm, isingR_fermion_sigma hξ]
    exact hne
  · rcases isingLabel_cases a with rfl | rfl
    · exact absurd rfl hs
    · refine ⟨none, none, rfl, ?_⟩
      rw [isingR_fermion_sigma hξ]
      exact hne

/-- In the Ising type the label `σ`, the only one other than the unit and the fermion, has
double braiding `-1` with the fermion label. -/
theorem isingR_centralizer (hξ : ξ ^ 8 = -1) (s : IsingLabel) (hs : s ≠ some 1)
    (hs' : s ≠ isingFermion) :
    ∃ u, fusion s isingFermion u ∧ isingR ξ s isingFermion u * isingR ξ isingFermion s u ≠ 1 := by
  rcases s with _ | a
  · refine ⟨none, rfl, ?_⟩
    rw [mul_comm, isingR_fermion_sigma hξ]
    norm_num
  · rcases isingLabel_cases a with rfl | rfl
    · exact absurd rfl hs
    · exact absurd rfl hs'

end TensorCat.Sixteen
