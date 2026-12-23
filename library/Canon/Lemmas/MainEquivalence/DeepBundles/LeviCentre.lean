import Canon.Lemmas.MainEquivalence.DeepBundles.CentralTwist
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# The cocharacter of a Levi subgroup is central

Let `M` be the centraliser of a cocharacter `l` of a torus in an affine group. The points of `l`
are central in `M`.

## Main results

* `SatakeTheory.Parabolic.isCentralPoint_torusPoint`
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra LanglandsSpectral

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X) (l : X →+ ℤ)

/-- The points of the torus that are trivial on the characters orthogonal to a cocharacter are
central in its centraliser. -/
theorem isCentralPoint_torusPoint_of_forall {R : Type u} [CommRing R] [Algebra k R]
    {χ : Multiplicative X →* R} (hχ : ∀ x, l x = 0 → χ (Multiplicative.ofAdd x) = 1) :
    IsCentralPoint (torusPoint
      (leviTorus φ l : H ⧸ fixedIdeal (innerAction φ) l →ₐ[k] AddMonoidAlgebra k X) χ) := by
  intro B _ _ ψ t
  rw [pointsMap_torusPoint]
  set χ' := (ψ : R →* B).comp χ
  have h : (innerAction φ).act χ' (subgroupPoints _ t) = subgroupPoints _ t := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun a ↦ ?_))
    refine ((innerAction φ).pointHom_act_apply χ' _ a).trans ?_
    refine Eq.trans (Finsupp.sum_congr fun x _ ↦ ?_) ((map_finsuppSum
      (pointHom (subgroupPoints _ t)) _ _).symm.trans (congrArg (pointHom (subgroupPoints _ t))
        ((innerAction φ).sum_coaction a)))
    by_cases hx : l x = 0
    · have : χ' (Multiplicative.ofAdd x) = 1 := (congrArg ψ (hχ x hx)).trans (map_one ψ)
      rw [this, mul_one]
    · have : pointHom (subgroupPoints _ t) (((innerAction φ).coaction a).coeff x) = 0 :=
        subgroupPoints_vanish _ t
          (Ideal.subset_span ⟨x, hx, (innerAction φ).coeff_coaction_mem a x⟩)
      rw [this, zero_mul]
  have e : subgroupPoints _ (torusPoint (leviTorus φ l : H ⧸ fixedIdeal (innerAction φ) l →ₐ[k] _)
      χ') = torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) χ' := rfl
  refine subgroupPoints_injective _ ?_
  rw [map_mul, map_mul, e]
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- **The cocharacter is central in its centraliser.** -/
theorem isCentralPoint_torusPoint (R : Type u) [CommRing R] [Algebra k R] :
    IsCentralPoint (torusPoint (leviTorus φ l : H ⧸ fixedIdeal (innerAction φ) l →ₐ[k] _)
      (cocharacterPoint l R)) :=
  isCentralPoint_torusPoint_of_forall φ l fun x hx ↦ by
    change LaurentPolynomial.T (l x) = 1
    rw [hx, LaurentPolynomial.T_zero]

end SatakeTheory.Parabolic
