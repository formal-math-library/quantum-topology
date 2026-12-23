import Canon.MatrixFactorization.Restrict
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Linear forms are irreducible, and coprimality by substitution

Two Koszul rows with the same potential and coprime second entries differ by a row operation; this
file supplies the coprimality.  A nonzero polynomial with rational coefficients that is
homogeneous of degree `2`, the variables having degree `2`, is a nonzero linear form, hence
irreducible.  A polynomial `p` is therefore coprime to a linear form `l` as soon as a ring
homomorphism kills `l` and not `p`: for instance the substitution that solves `l = 0` for one of
the variables.

## Main results

* `MatrixFactorization.irreducible_of_hasDegree_two`: a nonzero linear form is irreducible.
* `MatrixFactorization.isRelPrime_of_map_eq_zero`: `p` and `l` are coprime when `l` is a nonzero
  linear form and a ring homomorphism kills `l` and not `p`.
-/

namespace MatrixFactorization

variable {ι : Type}

/-- A nonzero polynomial that is homogeneous of degree `2`, every variable having degree `2`, has
total degree `1`. -/
theorem totalDegree_eq_one_of_hasDegree_two {l : MvPolynomial ι ℚ} (h : HasDegree l 2)
    (h0 : l ≠ 0) : l.totalDegree = 1 := by
  rw [hasDegree_iff] at h
  have hdeg : ∀ d ∈ l.support, (d.sum fun _ e => e) = 1 := by
    intro d hd
    have h1 := h d (MvPolynomial.mem_support_iff.mp hd)
    have h2 : (Finsupp.degree d : ℕ) = d.sum fun _ e => e := by
      rw [Finsupp.degree_apply, Finsupp.sum]
    omega
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hd' : d ∈ l.support := MvPolynomial.mem_support_iff.mpr hd
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun s hs => (hdeg s hs).le
  · have := MvPolynomial.le_totalDegree hd'
    rwa [hdeg d hd'] at this

/-- A nonzero linear form, that is, a nonzero polynomial that is homogeneous of degree `2` with
every variable of degree `2`, is irreducible. -/
theorem irreducible_of_hasDegree_two {l : MvPolynomial ι ℚ} (h : HasDegree l 2) (h0 : l ≠ 0) :
    Irreducible l := by
  refine MvPolynomial.irreducible_of_totalDegree_eq_one
    (totalDegree_eq_one_of_hasDegree_two h h0) fun x hx => ?_
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h0
  exact isUnit_iff_ne_zero.mpr (ne_zero_of_dvd_ne_zero hd (hx d))

/-- A polynomial `p` is coprime to a nonzero linear form `l` when some ring homomorphism kills `l`
and does not kill `p`. -/
theorem isRelPrime_of_map_eq_zero {R : Type*} [Semiring R] {p l : MvPolynomial ι ℚ}
    (hl : HasDegree l 2) (hl0 : l ≠ 0) (φ : MvPolynomial ι ℚ →+* R) (hφ : φ l = 0)
    (hp : φ p ≠ 0) : IsRelPrime p l :=
  ((irreducible_of_hasDegree_two hl hl0).isRelPrime_iff_not_dvd.mpr fun ⟨c, hc⟩ =>
    hp (by rw [hc, map_mul, hφ, zero_mul])).symm

end MatrixFactorization
