/-
The quantum trace with a generic parameter and its specialisations: continuity in the parameter.
-/
import Canon.Lemmas.QuantumTrace.BaseChange.Family
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Teichmuller.ClassicalTrace
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The quantum trace depends continuously on its parameter

The ring of Laurent polynomials `R[T;T⁻¹]` carries the generic parameter, the unit `T`, and the
evaluation at a unit `w` of `R` is a ring homomorphism which sends `T` to `w`.  By the change of
coefficients of quantum traces (`Skein.IsQuantumTrace.apply_mk_eq_balancedBaseChange`), the
quantum trace at `w` of a stated tangle is therefore obtained from the quantum trace at `T` by
evaluating its coefficients at `w`: there are finitely many exponents and Laurent polynomials,
not depending on `w`, such that the quantum trace at `w` is the sum of the values of the
polynomials at `w` times the Weyl ordered monomials.  Over the complex numbers the value of a
Laurent polynomial at `w` is continuous in `w`, which gives the continuity clause of Theorem 1
of Bonahon and Wong, *Quantum traces*; its Laurent clause holds because quantum traces take
their values in the balanced Chekhov–Fock algebra.

## Main statements

* `Skein.continuous_laurentPolynomial_eval₂`: the value of a complex Laurent polynomial at a
  nonzero complex number is continuous in that number.
* `Skein.IsQuantumTrace.exists_laurentPolynomial_coeff`: the quantum trace of a stated tangle
  is a combination of Weyl ordered monomials whose coefficients are Laurent polynomials in the
  parameter.
* `Skein.exists_algHom_balancedFraction_continuous`: a family of algebra maps to the square
  root fraction algebras, indexed by the nonzero complex numbers, which depends continuously on
  the parameter and whose members are members of quantum trace families.
* `Skein.exists_algHom_balancedFraction_of_isClassicalTrace`: Theorem 1 of Bonahon and Wong
  for a triangulated surface on which the quantum trace at `1` is a classical trace.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

noncomputable section

namespace Skein

/-- The value of a Laurent polynomial with complex coefficients at a nonzero complex number `w`
is a continuous function of `w`. -/
theorem continuous_laurentPolynomial_eval₂ (p : LaurentPolynomial ℂ) :
    Continuous fun w : ℂˣ => LaurentPolynomial.eval₂ (RingHom.id ℂ) w p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n a =>
    simp only [LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
    exact continuous_const.mul (Units.continuous_val.comp (continuous_zpow n))

namespace IsQuantumTrace

variable {R : Type*} [CommRing R]

/-- **The quantum trace of a stated tangle is a Laurent polynomial in the parameter.**  For a
stated tangle `K` of a smooth triangulated surface there are finitely many exponents `k` and
Laurent polynomials `p k` over `R`, the same for all units `w` of `R`, such that every quantum
trace family at `w` sends the class of `K` to the sum of the values of the `p k` at `w` times
the Weyl ordered monomials with exponents `k`. -/
theorem exists_laurentPolynomial_coeff {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {F : Type v} {E : Type t} [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    (K : StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ (s : Finset (E → ℤ)) (p : (E → ℤ) → LaurentPolynomial R),
      ∀ (w : Rˣ)
        (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
          [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
          (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
          lam.IsSmooth (𝓡∂ 2) o →
            ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))),
        IsQuantumTrace w Tr →
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
            ∑ k ∈ s, LaurentPolynomial.eval₂ (RingHom.id R) w (p k) •
              ChekhovFock.monomial w lam.side k := by
  classical
  -- the generic parameter and a quantum trace family at it
  let tU : (LaurentPolynomial R)ˣ := (LaurentPolynomial.isUnit_T 1).unit
  obtain ⟨TrU, hTrU⟩ := exists_isQuantumTrace.{u, v, t} tU
  let x : ChekhovFock (LaurentPolynomial R) tU lam.side :=
    (TrU S o F E lam h (op (CoarseStatedSkein.mk o (LaurentPolynomial R) _ K)) :
      ChekhovFock (LaurentPolynomial R) tU lam.side)
  refine ⟨(QuantumTorus.coeff tU (Surface.edgeForm lam.side) x).support,
    fun k => QuantumTorus.coeff tU (Surface.edgeForm lam.side) x k, fun w Tr hTr => ?_⟩
  have hw : LaurentPolynomial.eval₂ (RingHom.id R) w
      ((tU : (LaurentPolynomial R)ˣ) : LaurentPolynomial R) = (w : R) := by
    rw [IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]
  rw [apply_mk_eq_balancedBaseChange (LaurentPolynomial.eval₂ (RingHom.id R) w) hw hTrU hTr o
    lam h K, ChekhovFock.coe_balancedBaseChange]
  refine (QuantumTorus.baseChange_eq_sum _ hw x).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [ChekhovFock.monomial_eq_e]

end IsQuantumTrace

/-- **Continuity of the quantum trace in its parameter.**  For a smooth triangulated surface
there is a family, indexed by the nonzero complex numbers `w`, of algebra homomorphisms from the
skein algebra of stated tangles at `A = w⁻²` to the square root fraction algebra of the
triangulation at `w` such that

* for every stated tangle `K` there are finitely many exponents `k`, not depending on `w`, and
  continuous functions `c k` of `w` such that the image of the class of `K` is the sum of the
  `c k w` times the Weyl ordered monomials with exponents `k`;
* for every `w` the homomorphism is the member, for this surface, of a quantum trace family at
  `w`, followed by the inclusion of the balanced Chekhov–Fock algebra in the fractions. -/
theorem exists_algHom_balancedFraction_continuous {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {F : Type v} {E : Type t} [Fintype F]
    (lam : Surface.IdealTriangulation S F E) (hlam : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : ∀ w : ℂˣ, (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side),
      (∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        ∃ (s : Finset (E → ℤ)) (c : (E → ℤ) → ℂˣ → ℂ), (∀ k ∈ s, Continuous (c k)) ∧
          ∀ w : ℂˣ, (Tr w (op (CoarseStatedSkein.mk o ℂ _ K)) :
              QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            ∑ k ∈ s, c k w •
              OreLocalization.numeratorRingHom (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                (ChekhovFock.monomial w lam.side k)) ∧
      ∀ w : ℂˣ,
        ∃ T : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
            [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
            (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
            lam.IsSmooth (𝓡∂ 2) o →
              ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side)),
          IsQuantumTrace w T ∧
            ∀ x, (Tr w x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
              OreLocalization.numeratorRingHom
                (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                (T S o F E lam hlam x : ChekhovFock ℂ w lam.side) := by
  classical
  -- a quantum trace family for every parameter
  have hex := fun w : ℂˣ => IsQuantumTrace.exists_isQuantumTrace.{u, v, t} w
  choose T hT using hex
  -- the inclusion of the balanced algebra in the square root fraction algebra
  let incl : ∀ w : ℂˣ, ↥(ChekhovFock.balanced w lam.side) →ₐ[ℂ]
      ↥(ChekhovFock.balancedFraction w lam.side) := fun w =>
    ((QuantumTorus.toFractionField w (Surface.edgeForm lam.side)).comp
      (ChekhovFock.balanced w lam.side).val).codRestrict
        (ChekhovFock.balancedFraction w lam.side)
        (fun P => ChekhovFock.toFractionField_mem_balancedFraction w lam.side P.2)
  refine ⟨fun w => (incl w).comp (T w S o F E lam hlam), fun K => ?_,
    fun w => ⟨T w, hT w, fun x => rfl⟩⟩
  obtain ⟨s, p, hp⟩ := IsQuantumTrace.exists_laurentPolynomial_coeff (R := ℂ) o lam hlam K
  refine ⟨s, fun k w => LaurentPolynomial.eval₂ (RingHom.id ℂ) w (p k),
    fun k _ => continuous_laurentPolynomial_eval₂ (p k), fun w => ?_⟩
  change QuantumTorus.toFractionField w (Surface.edgeForm lam.side)
    (T w S o F E lam hlam (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ w lam.side) = _
  rw [hp w (T w) (hT w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rfl

/-- **Theorem 1 of Bonahon and Wong from the classical limit.**  Let `(S, lam)` be a smooth
triangulated surface without boundary such that the member for `(S, lam)` of every quantum trace
family at the parameter `1` is a classical trace homomorphism, in the sense of
`Teichmuller.IsClassicalTrace`.  Then there is a family, indexed by the nonzero complex numbers
`w`, of algebra homomorphisms from the skein algebra of `S` at `A = w⁻²` to the square root
fraction algebra of `lam` at `w`, which depends continuously on `w`, is the classical trace
homomorphism for `w = 1`, and takes its values in the Laurent polynomials, the fractions with
denominator `1` of the elements of the balanced Chekhov–Fock algebra. -/
theorem exists_algHom_balancedFraction_of_isClassicalTrace {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {F : Type v} {E : Type t} [Fintype F] [Fintype E]
    (lam : Surface.IdealTriangulation S F E) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hcl : ∀ T : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          ((CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
            ↥(ChekhovFock.balanced (1 : ℂˣ) lam.side)),
      IsQuantumTrace (1 : ℂˣ) T → Teichmuller.IsClassicalTrace o lam (T S o F E lam hlam)) :
    ∃ Tr : ∀ w : ℂˣ, (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
        ↥(ChekhovFock.balancedFraction w lam.side),
      (∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        ∃ (s : Finset (E → ℤ)) (c : (E → ℤ) → ℂˣ → ℂ), (∀ k ∈ s, Continuous (c k)) ∧
          ∀ w : ℂˣ, (Tr w (op (CoarseStatedSkein.mk o ℂ _ K)) :
              QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            ∑ k ∈ s, c k w •
              OreLocalization.numeratorRingHom (R := QuantumTorus ℂ w (Surface.edgeForm lam.side))
                (ChekhovFock.monomial w lam.side k)) ∧
      (∃ τ, Teichmuller.IsClassicalTrace o lam τ ∧
        ∀ x, (Tr 1 x : QuantumTorus.FractionField ℂ 1 (Surface.edgeForm lam.side)) =
          OreLocalization.numeratorRingHom (R := QuantumTorus ℂ 1 (Surface.edgeForm lam.side))
            (τ x : ChekhovFock ℂ 1 lam.side)) ∧
      ∀ (w : ℂˣ) (x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ),
        ∃ P ∈ ChekhovFock.balanced w lam.side,
          (Tr w x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            OreLocalization.numeratorRingHom
              (R := QuantumTorus ℂ w (Surface.edgeForm lam.side)) P := by
  obtain ⟨Tr, h1, h2⟩ := exists_algHom_balancedFraction_continuous o lam hlam
  refine ⟨Tr, h1, ?_, fun w x => ?_⟩
  · obtain ⟨T, hT, hTx⟩ := h2 1
    exact ⟨T S o F E lam hlam, hcl T hT, hTx⟩
  · obtain ⟨T, hT, hTx⟩ := h2 w
    exact ⟨_, (T S o F E lam hlam x).2, hTx x⟩

end Skein
