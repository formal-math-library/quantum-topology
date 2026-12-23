import Canon.Lemmas.Knot.IntersectionMatrixBasis
import Canon.Lemmas.Links3.Proofs.Cohomology.LocalCoefficients

/-!
# Twisted cocycles

The proofs about twisted intersection forms use the module of the twisted relative cocycles of
degree two, for a singular cocycle `a` with values in `ℤ/m × ℤ`.  These are the official relative
cocycles with coefficients in a system of rank one over `ℂ[t, t⁻¹]`: an edge `e` carries the values
back from its end to its start by the monomial of `a e`.

## Main results

* `Published3.Links.existsUnique_inv_edgeUnit`: there is exactly one such system.
* `Published3.Links.map_cocyclesModule`: the cocycles are those with coefficients in it.
-/

open CategoryTheory AlgebraicTopology Knot.IsTwistedIntersectionMatrix
open Published2.LocalCoefficients (ofUnits coboundary)
open scoped LaurentPolynomial

namespace Published3.Links

open LocalCoefficients

variable {X : Type} [TopologicalSpace X] {m : ℕ} {a : singularCochain X (ZMod m × ℤ) 1}

/-- **The system of a cocycle.**  For a singular cocycle `a` there is exactly one system of rank one
in which the unit of an edge `e` is the inverse of the monomial of `a e`. -/
theorem existsUnique_inv_edgeUnit (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) :
    ∃! χ : FundamentalGroupoid X ⥤ SingleObj ℂ[T;T⁻¹]ˣ,
      ∀ e, (((edgeUnit χ e)⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = monomial (a e) := by
  let v : singularCochain X ℂ[T;T⁻¹]ˣ 1 := fun e =>
    ⟨monomial (-a e), monomial (a e), monomial_neg_mul _, by rw [mul_comm, monomial_neg_mul]⟩
  have hv (χ : FundamentalGroupoid X ⥤ SingleObj ℂ[T;T⁻¹]ˣ) :
      (∀ e, (((edgeUnit χ e)⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = monomial (a e)) ↔ edgeUnit χ = v :=
    ⟨fun h => funext fun e => inv_injective (Units.ext (h e)), fun h e => by rw [h]; rfl⟩
  rw [existsUnique_congr hv, existsUnique_edgeUnit_iff]
  intro σ
  have h := congrFun (mem_singularCocycles_iff.1 ha) σ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at h
  refine Units.ext ((congrArg monomial ?_).trans (monomial_add _ _))
  rw [← neg_add, neg_inj, ← sub_eq_zero, ← neg_eq_zero]
  refine Eq.trans ?_ h
  simp
  abel

/-- **Twisted cocycles.**  The module of the twisted relative cocycles of degree two is that of the
official relative cocycles with coefficients in the system of `a`. -/
theorem map_cocyclesModule (S : Set X) {χ : FundamentalGroupoid X ⥤ SingleObj ℂ[T;T⁻¹]ˣ}
    (hχ : ∀ e, (((edgeUnit χ e)⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = monomial (a e)) :
    (cocyclesModule S a).map (toCochain χ 2).toLinearMap =
      Published2.LocalCoefficients.relativeCochains (ofUnits χ) S 2 ⊓
        LinearMap.ker (coboundary (ofUnits χ) 2) := by
  rw [← map_relativeTwistedCocycles, funext hχ]
  refine congrArg _ (SetLike.ext fun φ => and_congr_left' ?_)
  exact Knot.CassonGordon.restrictCochain_eq_zero_iff.symm

end Published3.Links
