/-
On base changes of lattice modules of the restricted quantum group the R-matrix is invertible
and the braiding is bijective.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBraidingBijective
import Canon.Lemmas.Tilting.Ribbon.LatticeClass

/-!
# The braiding of base changes of lattice modules is bijective

The R-matrix of two modules of the restricted quantum group at `q = s ^ D` is given by a product
formula along a reduced word of the longest element of the Weyl group.  On modules that are base
changes of lattice modules (`QuantumGroup.RestrictedUq.IsLatticeBaseChange`) the formula is the
image of the formula over `ℚ[T, T⁻¹]`, where `T ^ D` is not a root of unity and the formula has
an inverse with coefficients in `ℚ[T, T⁻¹]`
(`QuantumGroup.RestrictedUq.isUnit_rMatrixAlong_of_isDomain`).  So it is invertible at every
unit `s`, roots of unity included.

* `IsLatticeBaseChange.isUnit_rMatrixAlong`: the product formula, along every word, is a unit
  of `End U ⊗ End V`.
* `IsLatticeBaseChange.bijective_braiding`: the braiding along a reduced word of the longest
  element is bijective.
-/

universe u

namespace QuantumGroup.RestrictedUq

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {s : kˣ}
  {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- On lattice base changes the product formula of the R-matrix, along every word, is a unit of
`End U ⊗ End V`. -/
theorem IsLatticeBaseChange.isUnit_rMatrixAlong (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ) (w : List I) :
    IsUnit (rMatrixAlong C s ρ σ w) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  exact isUnit_rMatrixAlong_of_baseChange (B₀ := LaurentPolynomial ℚ)
    (laurentT_index_pow_ne_one C hC) hρ₀ hσ₀
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n)) (Pi.basisFun (LaurentPolynomial ℚ) (Fin m))
    (laurentEvalAt s) (map_laurentT s) b c hb hc w

/-- On lattice base changes the braiding of the R-matrix, along a reduced word of the longest
element of the Weyl group, is bijective. -/
theorem IsLatticeBaseChange.bijective_braiding (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ) {w : List I}
    (hw : C.IsLongestWord w) : Function.Bijective (braiding C s ρ σ w) :=
  bijective_braiding_of_isUnit_rMatrixAlong hw (hρ.isUnit_rMatrixAlong hC hσ w)

end QuantumGroup.RestrictedUq
