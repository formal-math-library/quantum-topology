import Canon.MatrixFactorization.Homogeneous

/-!
# Shifts of graded factorizations

The grading shift `M{m}` of a graded factorization `M` raises the gradings of its two modules
by `m` and keeps its two maps.  The cohomological shift `M⟨1⟩` exchanges the two modules, each
with its grading as it is, and changes the sign of the two maps.  The two shifts commute.

## Main definitions

* `MatrixFactorization.HomogeneousFactorization.gradingShift`: the grading shift `M{m}`.
* `MatrixFactorization.HomogeneousFactorization.parityShift`: the cohomological shift `M⟨1⟩`.
-/

namespace MatrixFactorization

namespace HomogeneousFactorization

variable {k ι : Type} [Field k] {wt : ι → ℤ} {n : ℤ} {w : MvPolynomial ι k}

/-- The grading shift `M{m}` of the graded factorization `M` with potential `w`, for an integer
`m`: the graded factorization `M⁰{m} --d⁰--> M¹{m} --d¹--> M⁰{m}` with the two modules and the
two maps of `M`, in which the grading of each module is raised by `m`.

A free graded module `N` is given with a basis whose elements carry degrees, and `N{m}` has the
same basis with `m` added to the degree of each basis element: an element of degree `j` of `N`
has degree `j + m` in `N{m}`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: the graded factorizations are those of `HomogeneousFactorization`, over a polynomial ring whose variables have any integer degrees; raising the grading of a free graded module by `m` adds `m` to the degrees of the elements of its basis. -/
def gradingShift (M : HomogeneousFactorization k ι wt n w) (m : ℤ) :
    HomogeneousFactorization k ι wt n w where
  potential_homogeneous := M.potential_homogeneous
  M₀ := M.M₀
  M₁ := M.M₁
  addCommGroup₀ := M.addCommGroup₀
  module₀ := M.module₀
  addCommGroup₁ := M.addCommGroup₁
  module₁ := M.module₁
  G₀ := M.G₀
  G₁ := M.G₁
  basis₀ := M.basis₀
  basis₁ := M.basis₁
  deg₀ g := M.deg₀ g + m
  deg₁ g := M.deg₁ g + m
  d₀ := M.d₀
  d₁ := M.d₁
  d₀_homogeneous g h := by
    have e : M.deg₀ g + m + (n + 1) - (M.deg₁ h + m) = M.deg₀ g + (n + 1) - M.deg₁ h := by ring
    rw [e]
    exact M.d₀_homogeneous g h
  d₁_homogeneous g h := by
    have e : M.deg₁ g + m + (n + 1) - (M.deg₀ h + m) = M.deg₁ g + (n + 1) - M.deg₀ h := by ring
    rw [e]
    exact M.d₁_homogeneous g h
  d₁_d₀ := M.d₁_d₀
  d₀_d₁ := M.d₀_d₁

/-- The cohomological shift `M⟨1⟩` of the graded factorization `M` with potential `w`: the
graded factorization `M¹ --(-d¹)--> M⁰ --(-d⁰)--> M¹`. The two modules of `M` are exchanged,
each with its grading as it is, and the two maps change sign.

See more: khovanov-rozansky-matrix-factorizations-i p.19
See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: the graded form, of page 45, of the shift `M⟨1⟩ⁱ = Mⁱ⁺¹` with the maps `-dⁱ⁺¹` of page 19: the gradings of the two modules are kept; the graded factorizations are those of `HomogeneousFactorization`, over a polynomial ring whose variables have any integer degrees. -/
noncomputable def parityShift (M : HomogeneousFactorization k ι wt n w) :
    HomogeneousFactorization k ι wt n w where
  potential_homogeneous := M.potential_homogeneous
  M₀ := M.M₁
  M₁ := M.M₀
  addCommGroup₀ := M.addCommGroup₁
  module₀ := M.module₁
  addCommGroup₁ := M.addCommGroup₀
  module₁ := M.module₀
  G₀ := M.G₁
  G₁ := M.G₀
  basis₀ := M.basis₁
  basis₁ := M.basis₀
  deg₀ := M.deg₁
  deg₁ := M.deg₀
  d₀ := -M.d₁
  d₁ := -M.d₀
  d₀_homogeneous g h := by
    rw [LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
    exact (M.d₁_homogeneous g h).neg
  d₁_homogeneous g h := by
    rw [LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
    exact (M.d₀_homogeneous g h).neg
  d₁_d₀ x := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]
    exact M.d₀_d₁ x
  d₀_d₁ x := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]
    exact M.d₁_d₀ x

end HomogeneousFactorization

end MatrixFactorization
