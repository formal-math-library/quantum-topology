import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.HighestCharacter
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.RValue

/-!
# The values of the R-matrix at pairs of highest weights

Under an isomorphism of `U_ℏ` with `U(g)[[ℏ]]` that preserves weights, the universal R-matrix
takes at the highest weights `a`, `b` the value `exp (ℏ ∑ C i j a i b j / 2)`, for `C` inverse to
the Gram matrix of the coroots.

## Main statements

* `Canon.FiniteType.HighestPair.value_coeff_transport_rMatrix`
-/

open scoped TensorProduct
open CartanMatrix Canon.FormalQuantumGroup Canon.FormalQuantumGroup.Classical

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.HighestPair

open EnvelopingPower Canon.SerreAlgebra

universe u

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {k : Type u} [CommRing k]
  [Algebra ℚ k] (hD : D.IsFiniteType) {d : I → kˣ}
  {e : FormalQuantumGroup D.a d ≃ₐ[k]
    PowerSeries (UniversalEnvelopingAlgebra k (D.lieAlgebra k))}
  (he : ∀ u, e (FormalQuantumGroup.mk D.a d u) = HAdic.extend (symbolMap e) u)
  (hE : ∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
      PowerSeries.coeff n (symbolMap e (freeE j)) -
    PowerSeries.coeff n (symbolMap e (freeE j)) *
      UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
      (D.a i j : k) • PowerSeries.coeff n (symbolMap e (freeE j)))
  (hF : ∀ i j n, UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) *
      PowerSeries.coeff n (symbolMap e (freeF j)) -
    PowerSeries.coeff n (symbolMap e (freeF j)) *
      UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i)) =
      -(D.a i j : k) • PowerSeries.coeff n (symbolMap e (freeF j)))
  (hH : ∀ i, symbolMap e (freeH i) =
    PowerSeries.C (UniversalEnvelopingAlgebra.ι k (serreGen D k (.H i))))
  {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)} (hR : IsStandardRMatrix D.a d R)
  {C : Matrix I I k} (hC : gramMatrix D.a d * C = 1)

omit [Fintype I] [Algebra ℚ k] in
/-- The `e i` kill the highest weight vector. -/
theorem rep_genE_vac (b : I → k) (i : I) :
    rep D k b (genE k (Matrix.of D.a) i) (vac D k) = 0 := by
  rw [rep, (lift_gen (FreeVerma.isSerreFamily D k b) i).2.1, vac, FreeVerma.quotE,
    Submodule.mapQ_apply, (FreeVerma.op_one D k b i).2, Submodule.Quotient.mk_zero]

include hD he hE hF hH hR hC in
/-- The values of the transported R-matrix at a pair of highest weights. -/
theorem value_coeff_transport_rMatrix (N : ℕ) (a b : I → k) :
    value D k a b (PowerSeries.coeff N (HAdic.extend (powerMap (symbolMap e) 2) R)) =
      algebraMap ℚ k ((N.factorial : ℚ)⁻¹) *
        (algebraMap ℚ k (1 / 2) * ∑ i, ∑ j, C i j * (a i * b j)) ^ N := by
  let _ : LieRingModule (D.lieAlgebra k) (Carrier D k) :=
    LieRingModule.compLieHom _ (rep D k b)
  have : LieModule k (D.lieAlgebra k) (Carrier D k) :=
    LieModule.compLieHom _ (rep D k b)
  have hσ : LieModule.toEnd k (D.lieAlgebra k) (Carrier D k) = rep D k b :=
    LieHom.ext fun x ↦ LinearMap.ext fun v ↦ rfl
  have key := tensorAction_coeff_transport_rMatrix (V := Carrier D k) (ρ := rep D k a)
    (lam := b) (v := vac D k) hD (fun i ↦ rep_genE_vac b i) (fun i ↦ rep_genH_vac D k b i)
    hE hF hH he hR hC (u := vac D k) (ν := a) (fun i ↦ rep_genH_vac D k a i) N
  rw [hσ] at key
  rw [value_apply, key, map_smul, evPair_tmul, ev_vac, mul_one, smul_eq_mul, mul_one]

end Canon.FiniteType.HighestPair

end
