import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Hopf
import Canon.Skein.Module.Reductive

/-!
# Symmetrised Cartan matrices

`Canon.FormalQuantumGroup.IsSymmetrisedCartan a d` asks that the scalings `d i`, invertible in a
`ℚ`-algebra `k`, symmetrise the Cartan matrix `a`. `QuantumGroup.IsCartanSymmetriser A d` has whole
numbers `d i` and asks also that `A` be of finite type. The second is the first together with finite
type, and over a matrix of finite type the scalings of the first are those of the second up to a
factor on each component of the Dynkin diagram.

## Main statements

* `Published3.Links.SymmetrisedCartan.isCartanSymmetriser_iff`: the conditions agree on matrices of
  finite type.
* `Published3.Links.SymmetrisedCartan.isSymmetrisedCartan_iff`: the other scalings.
* `Published3.Links.SymmetrisedCartan.isSymmetrisedCartan_affine`: a matrix that is symmetrised and
  not of finite type.
-/

noncomputable section

namespace Published3.Links.SymmetrisedCartan

open Canon.FormalQuantumGroup QuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k]

/-- A non-zero whole number is invertible in a `ℚ`-algebra. -/
theorem isUnit_intCast {n : ℤ} (hn : n ≠ 0) : IsUnit (n : k) := by
  have h := (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hn : (n : ℚ) ≠ 0)).map (algebraMap ℚ k)
  rwa [map_intCast] at h

/-- For whole numbers `d i` the matrix `A` is of finite type with symmetriser `d` exactly when it is
symmetrised by the `d i` in `k` and of finite type. -/
theorem isCartanSymmetriser_iff [Nontrivial k] {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}
    {w : I → kˣ} (hw : ∀ i, (w i : k) = d i) :
    IsCartanSymmetriser A d ↔ IsSymmetrisedCartan A w ∧ Finite I ∧ ∀ v : I →₀ ℤ, v ≠ 0 →
      0 < v.sum fun i a ↦ v.sum fun j b ↦ a * ((d i : ℤ) * A i j) * b := by
  have : CharZero k := algebraRat.charZero k
  have hs (i j : I) :
      (w i : k) * (A i j : k) = (w j : k) * (A j i : k) ↔ (d i : ℤ) * A i j = d j * A j i := by
    rw [hw, hw]
    exact_mod_cast Iff.rfl
  refine ⟨fun h ↦ ⟨⟨fun i j ↦ (hs i j).2 (h.symm i j), h.diag, h.offDiag⟩, h.finite, h.posDef⟩,
    fun ⟨h, hI, hp⟩ ↦ ⟨h.diag, h.nonpos, fun i ↦ ?_, fun i j ↦ (hs i j).1 (h.symm i j), hI, hp⟩⟩
  refine Nat.pos_of_ne_zero fun h0 ↦ (w i).ne_zero ?_
  rw [hw, h0, Nat.cast_zero]

/-- Over a matrix of finite type with symmetriser `d` the scalings `w` symmetrise exactly when
`w i / d i` is constant along the edges of the Dynkin diagram. -/
theorem isSymmetrisedCartan_iff {I : Type} {A : Matrix I I ℤ} {d : I → ℕ}
    (h : IsCartanSymmetriser A d) (w : I → kˣ) :
    IsSymmetrisedCartan A w ↔ ∀ i j, A i j ≠ 0 → (w i : k) * d j = w j * d i := by
  have hd (i j : I) : (d i : k) * (A i j : k) = d j * (A j i : k) := by
    exact_mod_cast congrArg (Int.cast (R := k)) (h.symm i j)
  refine ⟨fun hs i j hij ↦ ?_, fun hs ↦ ⟨fun i j ↦ ?_, h.diag, h.offDiag⟩⟩
  · refine (isUnit_intCast (k := k) hij).mul_right_cancel ?_
    linear_combination (d j : k) * hs.symm i j - (w j : k) * hd i j
  · have hj : IsUnit (d j : k) := by
      exact_mod_cast isUnit_intCast (k := k) (Int.natCast_ne_zero.2 (h.pos j).ne')
    refine hj.mul_right_cancel ?_
    by_cases hij : A i j = 0
    · have hji : A j i = 0 := by
        have := h.symm i j
        rw [hij, mul_zero, eq_comm, mul_eq_zero] at this
        exact this.resolve_left (Int.natCast_ne_zero.2 (h.pos j).ne')
      rw [hij, hji]
      ring
    · linear_combination (A i j : k) * hs i j hij + (w j : k) * hd i j

omit [Algebra ℚ k] in
/-- The affine matrix with rows `(2, -2)` and `(-2, 2)` is symmetrised by the scalings `1`, and it
has no symmetriser in the sense of finite type. -/
theorem isSymmetrisedCartan_affine :
    IsSymmetrisedCartan (k := k) (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) 1 ∧
      ∀ d, ¬ IsCartanSymmetriser (!![2, -2; -2, 2] : Matrix (Fin 2) (Fin 2) ℤ) d := by
  refine ⟨⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j h ↦ ?_⟩, fun d h ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> simp_all
  · have hs := h.symm 0 1
    have hp := h.posDef (Finsupp.equivFunOnFinite.symm 1) fun h0 ↦ by
      simpa using DFunLike.congr_fun h0 0
    simp [Finsupp.sum_fintype, Fin.sum_univ_two] at hs hp

end Published3.Links.SymmetrisedCartan
