import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Existence
import Canon.Other.Proofs.FiniteType.StandardCasimir
import Canon.Other.Proofs.QuantumGroup.FormalParameter

/-!
# A trivialisation of `U_ℏ` with its twist

In finite type, for a non-degenerate invariant symmetric form whose values at the pairs
`(e i, f i)` are the inverses of `d i` and a Drinfeld series, there is a trivialisation of `U_ℏ`
which carries the coproduct to the twist of `Δ₀` by an `F` that gauges the value of the series to
`1` and `exp (ℏt/2)` to the universal R-matrix.

## Main results

* `Canon.FormalQuantumGroup.EnvelopingTrivialisation.exists_twistData`: the data.
* `Canon.FiniteType.IsStandardCasimir.exists_twistData`: those of the standard Casimir tensor.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FormalQuantumGroup.EnvelopingTrivialisation

open FiniteType EnvelopingPower CartanMatrix SerreAlgebra Canon.FormalQuantumGroup.Classical

universe u

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {k : Type u} [Field k]
  [Algebra ℚ k] {d : I → kˣ}

/-- There is a trivialisation with twist data: comultiplication, counit, the weights and
normalisation of the twist, the constant terms, the gauged associator and R-matrix. -/
theorem exists_twistData (hD : D.IsFiniteType)
    (hd : ∀ i j, (d i : k) * D.a i j = d j * D.a j i)
    {B : D.lieAlgebra k →ₗ[k] D.lieAlgebra k →ₗ[k] k} (hsymm : ∀ x y, B x y = B y x)
    (hinv : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hnd : Function.Bijective B)
    (hdB : ∀ i, (d i : k) * B (genE k (Matrix.of D.a) i) (genF k (Matrix.of D.a) i) = 1)
    {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k} (ht : IsCasimirTensor B t)
    {Φ : FreeSeries k (Fin 2)} (hΦ : IsDrinfeldSeries Φ) :
    ∃ (τ : EnvelopingTrivialisation D d)
      (F R E : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ),
      IsTrivialisedHopf F R ∧
      PreservesComul d τ.series (HAdic.twistComul (envelopingComul k (D.lieAlgebra k)) F) ∧
      PreservesCounit τ.series
        ((Algebra.ofId k (PowerSeries k)).comp (envelopingCounit k (D.lieAlgebra k))) ∧
      (∃ R', IsStandardRMatrix D.a d R' ∧ HAdic.extend (powerMap τ.series 2) R' = R.val) ∧
      (∀ n, PowerSeries.coeff n F.val ∈ HighestPair.weightZero D k) ∧
      (∀ x, PowerSeries.constantCoeff (τ.series x) =
        envelopingEquiv D k (Classical.mk D.a k x)) ∧
      E.val = halfExp t ∧ (gaugedAssociator F).val = associatorAt t Φ ∧
      gaugedRMatrix F R = E := by
  obtain ⟨e, F, R, E, h, hiso, hFw, hH, he₀, hE, hΦt, hR⟩ :=
    exists_gauged_trivialised_hopf hD hsymm hinv hnd ht hΦ hdB hd
  exact ⟨⟨symbolMap e, e, hiso.map_series, hH⟩, F, R, E, h, hiso.map_comul, hiso.map_counit,
    hiso.map_rMatrix, hFw, he₀, hE, hΦt, hR⟩

end Canon.FormalQuantumGroup.EnvelopingTrivialisation

namespace Canon.FiniteType

open CartanMatrix SerreAlgebra FormalQuantumGroup EnvelopingPower

/-- For the standard Casimir tensor there is a trivialisation at `q i = exp (d i ℏ / 2)` with
twist data. -/
theorem IsStandardCasimir.exists_twistData {I : Type} [DecidableEq I] [Fintype I]
    {D : CartanDatum I} (hD : D.IsFiniteType) {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : IsStandardCasimir D t) {Φ : FreeSeries ℂ (Fin 2)} (hΦ : IsDrinfeldSeries Φ) :
    ∃ (d : I → ℂˣ) (τ : EnvelopingTrivialisation D d)
      (F R E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ),
      (∀ i, (d i : ℂ) = D.d i) ∧
      (∀ i, QuantumGroup.formalExp (1 / 2 : ℂ) ^ D.d i = FormalQuantumGroup.q d i) ∧
      IsTrivialisedHopf F R ∧
      PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ (D.lieAlgebra ℂ)) F) ∧
      PreservesCounit τ.series
        ((Algebra.ofId ℂ (PowerSeries ℂ)).comp (envelopingCounit ℂ (D.lieAlgebra ℂ))) ∧
      (∃ R', IsStandardRMatrix D.a d R' ∧ HAdic.extend (powerMap τ.series 2) R' = R.val) ∧
      (∀ n, PowerSeries.coeff n F.val ∈ HighestPair.weightZero D ℂ) ∧
      (∀ x, PowerSeries.constantCoeff (τ.series x) =
        Classical.envelopingEquiv D ℂ (FormalQuantumGroup.Classical.mk D.a ℂ x)) ∧
      E.val = halfExp t ∧ (gaugedAssociator F).val = associatorAt t Φ ∧
      gaugedRMatrix F R = E := by
  obtain ⟨B, hsymm, hinv, hB, ht⟩ := ht
  have : FiniteDimensional ℂ (D.lieAlgebra ℂ) := Canon.SerreAlgebra.finiteDimensional hD
  have hinj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun y hy => by
    have h0 : B.flip y = 0 := LinearMap.ext fun x => by
      rw [LinearMap.flip_apply, hsymm, hy]
    have h := ht y
    rw [h0] at h
    simpa using h.symm
  let d : I → ℂˣ := fun i => Units.mk0 (D.d i : ℂ) (Nat.cast_ne_zero.2 (D.d_pos i).ne')
  have hd : ∀ i j, (d i : ℂ) * D.a i j = d j * D.a j i := fun i j => by
    simpa [d] using congrArg (Int.cast : ℤ → ℂ) (D.symmetrizable i j)
  have hq : ∀ i, QuantumGroup.formalExp (1 / 2 : ℂ) ^ D.d i = FormalQuantumGroup.q d i :=
    fun i => by
      rw [← formalExp_pow_eq_q (D := D) (c := 1) (d := d) (fun i => by simp [d]) i]
      simp
  obtain ⟨τ, F, R, E, h⟩ := EnvelopingTrivialisation.exists_twistData hD hd hsymm hinv
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (V := D.lieAlgebra ℂ)).symm).1 hinj⟩ hB ht hΦ
  exact ⟨d, τ, F, R, E, fun i => rfl, hq, h⟩

end Canon.FiniteType

end
