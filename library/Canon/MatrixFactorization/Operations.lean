import Canon.MatrixFactorization.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Operations on graded matrix factorizations

The two shifts, direct sums, factorizations with zero differential, and the change of the
potential along an equality.
-/

open CategoryTheory

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The same factorization, with its potential `w` rewritten along an equality `w = w'`. -/
noncomputable def ofEq (M : GradedFactorization ι n w) {w' : MvPolynomial ι ℚ} (h : w = w') :
    GradedFactorization ι n w' where
  carrier := M.carrier
  Gen := M.Gen
  basis := M.basis
  parity := M.parity
  deg := M.deg
  d := M.d
  d_graded := M.d_graded
  d_sq m := h ▸ M.d_sq m

/-- The shift `M⟨1⟩` of a factorization: `M⟨1⟩⁰ = M¹`, `M⟨1⟩¹ = M⁰`, and the differential
changes sign. Degrees are unchanged. The variables may have any degrees.

See more: khovanov-rozansky-matrix-factorizations-i p.19
See more: khovanov-rozansky-matrix-factorizations-i p.45 -/
noncomputable def shift {wt : ι → ℤ} (M : GradedFactorization ι n w wt) :
    GradedFactorization ι n w wt where
  carrier := M.carrier
  Gen := M.Gen
  basis := M.basis
  parity g := M.parity g + 1
  deg := M.deg
  d := -M.d
  d_graded := by
    intro g h
    refine ⟨fun hne => ?_, ?_⟩
    · have := (M.d_graded g h).1 (fun e => hne (by
        show M.parity h + 1 = M.parity g + 1 + 1
        rw [e]))
      simp [this]
    · simpa using (M.d_graded g h).2.neg
  d_sq m := by simp [M.d_sq]

/-- The grading shift `M{k}`: the same factorization with all degrees raised by `k`.

See more: khovanov-rozansky-matrix-factorizations-i p.45 -/
noncomputable def gradingShift (M : GradedFactorization ι n w) (k : ℤ) : GradedFactorization ι n w where
  carrier := M.carrier
  Gen := M.Gen
  basis := M.basis
  parity := M.parity
  deg g := M.deg g + k
  d := M.d
  d_graded := by
    intro g h
    refine ⟨(M.d_graded g h).1, ?_⟩
    have := (M.d_graded g h).2
    have e : M.deg g + k + (n + 1) - (M.deg h + k) = M.deg g + (n + 1) - M.deg h := by ring
    rw [e]
    exact this
  d_sq := M.d_sq

/-- The factorization of the zero potential on the free module with basis `G`, the basis elements
having the given parities and degrees, with zero differential. -/
noncomputable def zeroDifferential (ι : Type) (n : ℕ) (G : Type) (parity : G → ZMod 2)
    (deg : G → ℤ) : GradedFactorization ι n 0 where
  carrier := G →₀ MvPolynomial ι ℚ
  Gen := G
  basis := Finsupp.basisSingleOne
  parity := parity
  deg := deg
  d := 0
  d_graded := IsGradedMap.zero _ _
  d_sq m := by simp

/-- A basis element of a direct sum is a basis element of one summand, placed in that summand. -/
theorem directSum_basis_apply {J : Type} [DecidableEq J] (F : J → GradedFactorization ι n w) (j : J)
    (g : (F j).Gen) :
    (DFinsupp.basis fun j => (F j).basis) ⟨j, g⟩ = DFinsupp.single j ((F j).basis g) := by
  apply (DFinsupp.basis fun j => (F j).basis).repr.injective
  refine Eq.trans (Module.Basis.repr_self _ _) ?_
  refine Finsupp.ext ?_
  rintro ⟨i, x⟩
  symm
  show ((F i).basis.repr ((DFinsupp.single j ((F j).basis g) : Π₀ j, (F j).carrier) i)) x = _
  by_cases hij : j = i
  · subst hij
    by_cases hgx : g = x
    · subst hgx
      simp
    · have : (⟨j, g⟩ : Σ j, (F j).Gen) ≠ ⟨j, x⟩ := fun e => hgx (by cases e; rfl)
      simp [hgx, this]
  · have : (⟨j, g⟩ : Σ j, (F j).Gen) ≠ ⟨i, x⟩ := fun e => hij (by cases e; rfl)
    simp [hij, this]

/-- The direct sum of a family of graded factorizations of the same potential: the modules,
bases and differentials are the direct sums.

See more: khovanov-rozansky-matrix-factorizations-i p.19 -/
noncomputable def directSum {J : Type} (F : J → GradedFactorization ι n w) :
    GradedFactorization ι n w where
  carrier := Π₀ j, (F j).carrier
  Gen := Σ j, (F j).Gen
  basis := DFinsupp.basis fun j => (F j).basis
  parity x := (F x.1).parity x.2
  deg x := (F x.1).deg x.2
  d := DFinsupp.mapRange.linearMap fun j => (F j).d
  d_graded := by
    classical
    rintro ⟨j, g⟩ ⟨j', h⟩
    have hb := directSum_basis_apply F j g
    have hr : (DFinsupp.basis fun j => (F j).basis).repr
        (DFinsupp.mapRange.linearMap (fun j => (F j).d)
          ((DFinsupp.basis fun j => (F j).basis) ⟨j, g⟩)) ⟨j', h⟩
        = (F j').basis.repr ((DFinsupp.single j ((F j).d ((F j).basis g)) :
            Π₀ j, (F j).carrier) j') h := by
      rw [hb]
      simp only [DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_single]
      rfl
    rw [hr]
    by_cases hjj : j = j'
    · subst hjj
      simpa using (F j).d_graded g h
    · simp [hjj, HasDegree.zero]
  d_sq m := by
    ext j
    simp [(F j).d_sq]

/-- The inclusion of a summand into a direct sum is graded: it preserves parity and degree. -/
theorem isGradedMap_lsingle {J : Type} [DecidableEq J] (F : J → GradedFactorization ι n w) (j : J) :
    IsGradedMap (F j).basis (F j).parity (F j).deg (DFinsupp.basis fun j => (F j).basis)
      (fun x : Σ j, (F j).Gen => (F x.1).parity x.2) (fun x : Σ j, (F j).Gen => (F x.1).deg x.2)
      (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j) 0 0 := by
  classical
  intro g h
  have e : (DFinsupp.basis fun j => (F j).basis).repr
      (DFinsupp.lsingle (R := MvPolynomial ι ℚ) (M := fun j => (F j).carrier) j
        ((F j).basis g)) = Finsupp.single (⟨j, g⟩ : Σ j, (F j).Gen) 1 := by
    rw [DFinsupp.lsingle_apply, ← directSum_basis_apply, Module.Basis.repr_self]
  rw [e, Finsupp.single_apply]
  refine ⟨fun hne => ?_, ?_⟩
  · have : (⟨j, g⟩ : Σ j, (F j).Gen) ≠ h := by
      rintro rfl
      simp at hne
    simp [this]
  · split_ifs with hgh
    · subst hgh
      simpa using HasDegree.one (ι := ι)
    · exact HasDegree.zero _

/-- The map out of a direct sum whose components are graded maps is graded. -/
theorem isGradedMap_lsum {J : Type} [DecidableEq J] (F : J → GradedFactorization ι n w) {N : Type}
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {H : Type}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    (φ : ∀ j, (F j).carrier →ₗ[MvPolynomial ι ℚ] N) {ε : ZMod 2} {k : ℤ}
    (hφ : ∀ j, IsGradedMap (F j).basis (F j).parity (F j).deg c pc dc (φ j) ε k) :
    IsGradedMap (DFinsupp.basis fun j => (F j).basis)
      (fun x : Σ j, (F j).Gen => (F x.1).parity x.2) (fun x : Σ j, (F j).Gen => (F x.1).deg x.2)
      c pc dc (DFinsupp.lsum ℕ φ) ε k := by
  rintro ⟨j, g⟩ h
  have e : DFinsupp.lsum ℕ φ ((DFinsupp.basis fun j => (F j).basis) ⟨j, g⟩)
      = φ j ((F j).basis g) := by
    rw [directSum_basis_apply, DFinsupp.lsum_single]
  rw [e]
  exact hφ j g h

end GradedFactorization

end MatrixFactorization
