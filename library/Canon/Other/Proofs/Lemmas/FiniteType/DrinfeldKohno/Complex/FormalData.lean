import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalAssembly
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.StandardTensor
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorBraiding
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TensorComparison
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.TwistData
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.DrinfeldValue
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.DrinfeldSeries

/-!
# The formal data of the complex comparison

The standard Casimir tensor has a trivialisation at `exp (d i ℏ/2)` whose twist gauges the KZ
associator to `1` and `exp (ℏt/2)` to the universal R-matrix. From these data the exchanged twist
satisfies the cocycle identity against the associator and the exchange identity against the
exponential, and the braiding by the R-matrix on the square of a formal deformation is conjugated
by it to the exchange after the exponential.

## Main definitions

* `Canon.FiniteType.KZ.IsFormalData`: the properties of the data.

## Main results

* `Canon.FiniteType.IsStandardCasimir.exists_isFormalData`
* `Canon.FiniteType.KZ.IsFormalData.comp_squareAction`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FiniteType

open SerreAlgebra EnvelopingPower FormalQuantumGroup WeightRepresentation QuantumGroup

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I}

/-- A trivialisation at `exp (d i ℏ/2)`, a twist, an R-matrix, the exponential of half the tensor
and its KZ associator, with the identities between them. -/
structure KZ.IsFormalData (t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ) {d : I → ℂˣ}
    (τ : EnvelopingTrivialisation D d)
    (F R E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ)
    (Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ) : Prop where
  coe_d : ∀ i, (d i : ℂ) = D.d i
  parameter : ∀ i, formalExp (1 / 2 : ℂ) ^ D.d i = FormalQuantumGroup.q d i
  preservesComul : PreservesComul d τ.series (HAdic.twistComul (envelopingComul ℂ
    (D.lieAlgebra ℂ)) F)
  weightZero : ∀ (i : I) m, Commute
    (leg (0 : Fin 2) (FormalQuantumGroup.Classical.serreGen D ℂ (.H i)) +
      leg 1 (FormalQuantumGroup.Classical.serreGen D ℂ (.H i)))
    (PowerSeries.coeff m F.val)
  constantCoeff_E : ∀ i, PowerSeries.constantCoeff (τ.series (freeE i)) =
    UniversalEnvelopingAlgebra.ι ℂ (FormalQuantumGroup.Classical.serreGen D ℂ (.E i))
  universal : ∃ R', IsStandardRMatrix D.a d R' ∧ HAdic.extend (powerMap τ.series 2) R' = R.val
  val_E : E.val = halfExp t
  val_Φ : Φ.val = associatorAt t kzSeries
  isHexagonPair : IsHexagonPair E Φ
  gauge : gaugedRMatrix F R = E
  swap_E : legUnit ![some 1, some 0] E = E
  cocycle : legUnit ![some 0, some 1, none] (legUnit ![some 1, some 0] F) *
      legUnit ![some 0, some 0, some 1] (legUnit ![some 1, some 0] F) =
    legUnit ![none, some 0, some 1] (legUnit ![some 1, some 0] F) *
      legUnit ![some 0, some 1, some 1] (legUnit ![some 1, some 0] F) * Φ
  exchange : legUnit ![some 1, some 0] R * legUnit ![some 1, some 0] F =
    legUnit ![some 1, some 0] (legUnit ![some 1, some 0] F) * E

/-- The standard Casimir tensor has formal data. -/
theorem IsStandardCasimir.exists_isFormalData (hD : D.IsFiniteType)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} (ht : IsStandardCasimir D t) :
    ∃ (d : I → ℂˣ) (τ : EnvelopingTrivialisation D d)
      (F R E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ)
      (Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ),
      KZ.IsFormalData t τ F R E Φ := by
  obtain ⟨d, τ, F, R, E, hd, hq, hT, hs, -, hR', hFw, he₀, hE, hΦ, hR⟩ :=
    ht.exists_twistData hD isDrinfeldSeries_kzSeries
  have htq := ht.isQuasitriangularTensor hD
  obtain ⟨E', Φ', -, hΦ', -, hskew⟩ := isDrinfeldSeries_kzSeries.exists_isHexagonPair htq
  have hgauge : gaugedAssociator F = Φ' := Units.ext (hΦ.trans hΦ'.symm)
  have hswap : legUnit ![some 1, some 0] E = E :=
    Units.ext (by rw [coe_legUnit, hE, legMapSeries_swap_halfExp htq])
  refine ⟨d, τ, F, R, E, gaugedAssociator F, hd, hq, hs, fun i m => ?_, fun i => ?_, hR', hE, hΦ,
    hR ▸ hT.isHexagonPair, hR, hswap, cocycle_swap (by rw [hgauge]; exact Units.ext hskew),
    swap_rMatrix_mul hR hswap⟩
  · exact (Fin.sum_univ_two
      (fun a : Fin 2 => leg (k := ℂ) a (FormalQuantumGroup.Classical.serreGen D ℂ (.H i)))) ▸
      ((HighestPair.mem_weightZero D ℂ).1 (hFw m) i)
  · exact (he₀ _).trans (FormalQuantumGroup.Classical.envelopingEquiv_E D ℂ i)

namespace KZ.IsFormalData

variable {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ} {d : I → ℂˣ} {τ : EnvelopingTrivialisation D d}
  {F R E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
  {Φ : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 3))ˣ}
  {V : Type} [AddCommGroup V] [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V]

/-- The exponential is invariant. -/
theorem invariant_E (h : IsFormalData t τ F R E Φ) : IsInvariantSeries E.val :=
  h.isHexagonPair.invariant_rMatrix

/-- The associator is invariant. -/
theorem invariant_Φ (h : IsFormalData t τ F R E Φ) : IsInvariantSeries Φ.val :=
  h.isHexagonPair.invariant

/-- The parameter of the deformations, wherever it is written as `exp (ℏ/2)`. -/
theorem parameter_of_eq (h : IsFormalData t τ F R E Φ) {q : (PowerSeries ℂ)ˣ}
    (hq : q = formalExp (1 / 2 : ℂ)) (i : I) : q ^ D.d i = FormalQuantumGroup.q d i :=
  hq ▸ h.parameter i

/-- The exchanged twist conjugates a braiding by the R-matrix of a formal deformation to the
exchange after the exponential. -/
theorem comp_squareAction (h : IsFormalData t τ F R E Φ) (hD : D.IsFiniteType)
    (hg : Finset.univ.gcd D.d = 1) (ht : IsQuasitriangularTensor t) {q : (PowerSeries ℂ)ˣ}
    (hq : q = formalExp (1 / 2 : ℂ))
    {κ : (I → ℤ) → (I → ℤ) → (PowerSeries ℂ)ˣ}
    (hκ : ∀ μ ν, κ μ ν = formalExp ((D.weightForm μ ν : ℂ) / 2))
    {c : tensor (formalDeformation V τ hD (h.parameter_of_eq hq))
        (formalDeformation V τ hD (h.parameter_of_eq hq)) ⟶
      tensor (formalDeformation V τ hD (h.parameter_of_eq hq))
        (formalDeformation V τ hD (h.parameter_of_eq hq))}
    (hc : IsRMatrixBraiding κ c) :
    c.toLinearMap ∘ₗ squareAction V (legUnit ![some 1, some 0] F).val =
      squareAction V (legUnit ![some 1, some 0] F).val ∘ₗ
        (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
          (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val := by
  obtain ⟨R', hR', hRm⟩ := h.universal
  have hd : ∀ i j, (d i : ℂ) * (D.a i j : ℂ) = d j * (D.a j i : ℂ) := fun i j => by
    simpa [h.coe_d] using congrArg (Int.cast : ℤ → ℂ) (D.symmetrizable i j)
  refine rMatrixBraiding_comp_squareAction hD ht τ (h.parameter_of_eq hq)
    (fun _ m hm => hq ▸ formalExp_pow_ne_one (by norm_num) m hm) h.val_E (fun X =>
      ⟨τ.tensorComparison hD (h.parameter_of_eq hq) h.preservesComul X X h.weightZero, rfl,
        fun μ u hu hu0 ν y hy => WeightRepresentation.braiding_value τ hD hd hR' hRm.symm h.val_E
          h.gauge h.swap_E (h.parameter_of_eq hq) X X (isAdicSum_expTerm_pairAction X X t) hu hu0
          hy⟩) (fun μ ν => ?_) hc
  have e := CartanDatum.weightForm_eq_sum_rootCoefficient hD μ ν
  rw [CartanDatum.symmetriserGcd, hg, Nat.cast_one, one_mul] at e
  rw [hκ, e]
  simp only [h.coe_d, map_div₀, map_one, map_ofNat]
  congr 2
  ring

end KZ.IsFormalData

end Canon.FiniteType

end
