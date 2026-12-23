import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Loops with polynomial coordinates

The translates of `t^l` by arcs whose coordinates are polynomials in the coordinate of the disc come
from Laurent polynomials. So they are loops in every algebra with a unit in the place of the
coordinate.

## Main results

* `HopfAlgebra.BorelTorus.exists_polynomialLoop`
-/

noncomputable section

universe u

open PositiveGradedBialgebra
open scoped LaurentPolynomial

namespace HopfAlgebra.BorelTorus

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  [P.radical.IsHopfIdeal k] [DecidableEq Λ] {deg : Λ →+ ℤ} {I : Type u} [CharZero k]
  (G : Generators (k := k) P.radicalGrading I) (hA : IsPositiveGrading deg P.radicalGrading)
  {A : CommAlgCat.{u} k} {l : Λ →+ ℤ} (v : (Σ i, Fin (l (G.degree i)).toNat) → A)

/-- **Loops with polynomial coordinates.** The translate of `t^l` by the arc with the coefficients
`v` is the image of a point over Laurent polynomials. Its images in other algebras, moved by `t`,
are the points with the coordinates `t (α) Σ s ^ j v_j`, where `s` is the image of the coordinate,
times a point of the torus. -/
theorem exists_polynomialLoop : ∃ h : Points k H A[T;T⁻¹],
    (∀ ψ : A[T;T⁻¹] →ₐ[k] LaurentSeries A, (∀ a, ψ (.C a) = HahnSeries.C a) →
      ψ (.T 1) = HahnSeries.single 1 1 → pointsMap k H ψ h =
        P.arcLoop l ((G.pointsEquiv hA).symm fun i ↦ ∑ s, PowerSeries.monomial s.1 (v ⟨i, s⟩))) ∧
    ∀ {R : Type u} [CommRing R] [Algebra k R] (φ : A[T;T⁻¹] →ₐ[k] R) (t c : Multiplicative Λ →* R)
      (s : R), φ (.T 1) = s → (∀ χ, c χ = t χ * φ (.T (l χ.toAdd))) →
      HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) t * pointsMap k H φ h =
        subgroupPoints P.radical ((G.pointsEquiv hA).symm fun i ↦ ∑ j : Fin (l (G.degree i)).toNat,
          t (Multiplicative.ofAdd (G.degree i)) * s ^ j.1 * φ (.C (v ⟨i, j⟩))) *
            HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) c := by
  let θ : Multiplicative Λ →* A[T;T⁻¹] :=
    { toFun := fun χ ↦ LaurentPolynomial.T (l χ.toAdd)
      map_one' := (congrArg _ (map_zero l)).trans LaurentPolynomial.T_zero
      map_mul' := fun χ χ' ↦ (congrArg _ (map_add l _ _)).trans (LaurentPolynomial.T_add _ _) }
  let u : Points k (H ⧸ P.radical) A[T;T⁻¹] := (G.pointsEquiv hA).symm fun i ↦
    ∑ s, LaurentPolynomial.C (v ⟨i, s⟩) * LaurentPolynomial.T 1 ^ s.1
  refine ⟨subgroupPoints P.radical u *
    HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) θ,
    fun ψ hψ₀ hψ₁ ↦ ?_, fun {R} _ _ φ t c s hs hc ↦ ?_⟩
  · have h₁ : (ψ : A[T;T⁻¹] →* LaurentSeries A).comp θ = loopCharacter A l := by
      let f : Multiplicative ℤ →* A[T;T⁻¹] :=
        { toFun := fun n ↦ LaurentPolynomial.T n.toAdd
          map_one' := LaurentPolynomial.T_zero
          map_mul' := fun n m ↦ LaurentPolynomial.T_add _ _ }
      let f' : Multiplicative ℤ →* LaurentSeries A :=
        { toFun := fun n ↦ HahnSeries.single n.toAdd 1
          map_one' := rfl
          map_mul' := fun n m ↦ by rw [HahnSeries.single_mul_single, one_mul]; rfl }
      have h : (ψ : A[T;T⁻¹] →* LaurentSeries A).comp f = f' := MonoidHom.ext_mint hψ₁
      exact MonoidHom.ext fun χ ↦ DFunLike.congr_fun h (Multiplicative.ofAdd (l χ.toAdd))
    have h₂ : pointsMap k (H ⧸ P.radical) ψ u = pointsMap k (H ⧸ P.radical)
        (LaurentSeries.ofPowerSeriesAlgHom k A) ((G.pointsEquiv hA).symm fun i ↦
          ∑ s, PowerSeries.monomial s.1 (v ⟨i, s⟩)) := by
      refine G.ext_coord hA fun i ↦ ?_
      rw [G.coord_pointsMap, G.coord_pointsMap, G.coord_pointsEquiv_symm, G.coord_pointsEquiv_symm,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h : PowerSeries.monomial s.1 (v ⟨i, s⟩) =
          PowerSeries.C (v ⟨i, s⟩) * PowerSeries.X ^ s.1 :=
        PowerSeries.ext fun n ↦ by rw [PowerSeries.coeff_monomial, PowerSeries.coeff_C_mul_X_pow]
      rw [map_mul, map_pow, hψ₀, hψ₁, h, map_mul, map_pow]
      exact congrArg₂ (· * · ^ s.1) (HahnSeries.ofPowerSeries_C _).symm
        HahnSeries.ofPowerSeries_X.symm
    rw [map_mul, pointsMap_subgroupPoints, pointsMap_torusPoint, h₁, h₂, arcLoop, map_loopPoint]
    rfl
  · have h₁ : (G.pointsEquiv hA).symm (fun i ↦ ∑ j : Fin (l (G.degree i)).toNat,
        t (Multiplicative.ofAdd (G.degree i)) * s ^ j.1 * φ (LaurentPolynomial.C (v ⟨i, j⟩))) =
          (CharacterAction.conjugation P.isNormalised_radical).act t
            (pointsMap k (H ⧸ P.radical) φ u) := by
      refine G.ext_coord hA fun i ↦ ?_
      have h : G.coord ((CharacterAction.conjugation P.isNormalised_radical).act t
          (pointsMap k (H ⧸ P.radical) φ u)) i = _ :=
        CharacterAction.pointHom_act_apply _ t (pointsMap k (H ⧸ P.radical) φ u) (G.elem i)
      rw [h, CharacterAction.mem_grading _ |>.1 (G.elem_mem i), AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index (by rw [map_zero, zero_mul]), G.coord_pointsEquiv_symm]
      have h' : pointHom (pointsMap k (H ⧸ P.radical) φ u) (G.elem i) = _ :=
        (G.coord_pointsMap φ u i).trans (congrArg φ (congrFun (G.coord_pointsEquiv_symm hA _) i))
      rw [h', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, hs]
      ring
    have h₂ : c = t * (φ : A[T;T⁻¹] →* R).comp θ := MonoidHom.ext hc
    rw [map_mul, pointsMap_subgroupPoints, pointsMap_torusPoint, h₁, h₂, HopfAlgebra.torusPoint_mul,
      CharacterAction.subgroupPoints_act]
    simp only [mul_assoc, inv_mul_cancel_left]

end HopfAlgebra.BorelTorus
