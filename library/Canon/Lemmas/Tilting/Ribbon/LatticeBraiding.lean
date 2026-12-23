/-
On base changes of lattice modules of the restricted quantum group the R-matrix and the
braiding do not depend on the reduced word of the longest element.
-/
import Canon.Lemmas.QuantumGroup.RestrictedWord
import Canon.Lemmas.Tilting.Ribbon.LatticeClass

/-!
# The braiding of base changes of lattice modules

The R-matrix of two modules of the restricted quantum group at `q = s ^ D` is given by a product
formula along a reduced word of the longest element of the Weyl group.  On modules that are base
changes of lattice modules (`QuantumGroup.RestrictedUq.IsLatticeBaseChange`) the formula is the
image of the formula over `ℚ[T, T⁻¹]`, where `T ^ D` is not a root of unity, so it does not
depend on the word.

* `IsLatticeBaseChange.rMatrixAlong_eq_of_isLongestWord`,
  `IsLatticeBaseChange.rMatrix_eq_of_isLongestWord`: the product formula and the R-matrix.
* `IsLatticeBaseChange.braiding_eq_of_isLongestWord`: the braiding.
-/

universe u

namespace QuantumGroup.RestrictedUq

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ}
  {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- `2 ≠ 0` in the ring `ℚ[T, T⁻¹]`. -/
theorem two_ne_zero_laurentPolynomial : (2 : LaurentPolynomial ℚ) ≠ 0 := fun h =>
  two_ne_zero ((algebraMap ℚ (LaurentPolynomial ℚ)).injective
    (by rw [map_ofNat, map_zero]; exact h) : (2 : ℚ) = 0)

/-- On lattice base changes the product formula of the R-matrix does not depend on the reduced
word of the longest element. -/
theorem IsLatticeBaseChange.rMatrixAlong_eq_of_isLongestWord (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrixAlong C s ρ σ w = rMatrixAlong C s ρ σ w' := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  exact rMatrixAlong_eq_of_isLongestWord_of_baseChange (B₀ := LaurentPolynomial ℚ)
    two_ne_zero_laurentPolynomial (laurentT_index_pow_ne_one C hC) hρ₀ hσ₀
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n)) (Pi.basisFun (LaurentPolynomial ℚ) (Fin m))
    (laurentEvalAt s) (map_laurentT s) b c hb hc hw hw'

/-- On lattice base changes the R-matrix does not depend on the reduced word of the longest
element. -/
theorem IsLatticeBaseChange.rMatrix_eq_of_isLongestWord (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    rMatrix C s ρ σ w = rMatrix C s ρ σ w' := by
  rw [rMatrix_eq_rMatrixAlong s ρ σ hw, rMatrix_eq_rMatrixAlong s ρ σ hw',
    hρ.rMatrixAlong_eq_of_isLongestWord hC hσ hw hw']

/-- On lattice base changes the braiding does not depend on the reduced word of the longest
element. -/
theorem IsLatticeBaseChange.braiding_eq_of_isLongestWord (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ σ w = braiding C s ρ σ w' := by
  rw [braiding, braiding, hρ.rMatrix_eq_of_isLongestWord hC hσ hw hw']

end QuantumGroup.RestrictedUq
