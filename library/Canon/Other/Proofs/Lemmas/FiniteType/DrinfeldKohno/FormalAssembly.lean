import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Casimir
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalClause
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingUnique
import Canon.Other.Proofs.QuantumGroup.WeightForm

/-!
# The braiding from a comparison of tensor squares

At the parameter one the exchange after `exp (ℏt/2)` is an endomorphism of the square of `V⟦ℏ⟧`.
If the exchanged twist compares that square with the square of the deformation and carries this
endomorphism to a map with the value of the Cartan part on the vectors killed by every `E i`, this
map is the braiding by the R-matrix, so that twist conjugates the braiding to the exchange.

## Main results

* `Canon.CartanDatum.weightForm_eq_sum_rootCoefficient`
* `Canon.FiniteType.KZ.rMatrixBraiding_comp_squareAction`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace Canon

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CartanDatum

/-- The form on weights through the coefficients of a weight in the simple roots. -/
theorem weightForm_eq_sum_rootCoefficient {I : Type} [Fintype I]
    {D : CartanDatum I} (hD : D.IsFiniteType) (μ ν : I → ℤ) :
    (D.symmetriserGcd : ℂ) * (D.weightForm μ ν : ℂ) =
      ∑ j, WeightRepresentation.rootCoefficient D.weightLattice (k := ℂ) hD μ j *
        (D.weightLattice.coroot j ν : ℂ) * (D.d j : ℂ) := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [weightForm, dotProduct]
  obtain ⟨c, hc⟩ := exists_cartan_mulVec hD μ
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
  have hdc : (fun i => (D.d i * μ i : ℚ)) = D.dotMatrix.mulVec c := funext fun i => by
    rw [← hc i, Finset.mul_sum, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [dotMatrix, dot, mul_assoc]
  have h : (D.symmetriserGcd : ℚ) * D.weightForm μ ν = ∑ j, c j * ν j * D.d j := by
    rw [weightForm_comm, weightForm, mul_div_cancel₀ _ hg, hdc, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit_dotMatrix),
      Matrix.one_mulVec]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [WeightRepresentation.rootCoefficient_unique hD (c := fun j => (c j : ℂ)) fun i => by
    have e := congrArg (Rat.cast : ℚ → ℂ) (hc i)
    push_cast at e
    exact e]
  have e := congrArg (Rat.cast : ℚ → ℂ) h
  push_cast at e
  exact e

end CartanDatum

namespace WeightRepresentation

open FiniteType EnvelopingPower SerreAlgebra

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] {D : CartanDatum I}
  (V : WeightRepresentation D.weightLattice (1 : (PowerSeries ℂ)ˣ))

/-- At the parameter one the exchange after `exp (ℏt/2)` of an invariant tensor commutes with the
operators and keeps the weights. -/
theorem exists_expExchange {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : IsQuasitriangularTensor t) :
    ∃ γ : tensor V V ⟶ tensor V V, γ.toLinearMap =
      (TensorProduct.comm (PowerSeries ℂ) V.space V.space).toLinearMap ∘ₗ
        adicEval (pairEnvAction V V) (halfExp t) := by
  set P := adicEval (pairEnvAction V V) (halfExp t)
  set c := (TensorProduct.comm (PowerSeries ℂ) V.space V.space).toLinearMap
  have hx : ∀ x, (c ∘ₗ P) ∘ₗ lieAction (tensor V V) x = lieAction (tensor V V) x ∘ₗ (c ∘ₗ P) := by
    intro x
    have hs : lieAction (tensor V V) x = pairEnvAction V V (leg 0 x + leg 1 x) := by
      rw [map_add, (pairEnvAction_leg V V x).1, (pairEnvAction_leg V V x).2]
      exact lieAction_tensor V V x
    have hcomm : Commute P (pairEnvAction V V (leg 0 x + leg 1 x)) := by
      rw [← adicEval_C]
      refine Commute.map ?_ (adicEval (pairEnvAction V V))
      refine PowerSeries.ext fun m => ?_
      rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul]
      have h := (KZ.isInvariantSeries_halfExp ht m x).eq.symm
      rwa [← Fin.sum_univ_two fun i : Fin 2 => leg (k := ℂ) i x]
    have hcs : c ∘ₗ lieAction (tensor V V) x = lieAction (tensor V V) x ∘ₗ c :=
      TensorProduct.ext' fun v w => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, c]
        rw [lieAction_tensor V V x]
        simp [add_comm]
    change c ∘ₗ (P * lieAction (tensor V V) x) = _
    rw [hs, hcomm.eq, ← hs, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hcs,
      LinearMap.comp_assoc]
  classical
  set U := tensor V V
  refine ⟨⟨c ∘ₗ P, fun μ v hv => ?_, fun i v => ?_, fun i v => ?_⟩, rfl⟩
  · obtain ⟨s, hs⟩ := U.exists_weights
    have hne : ∀ ν, ν ≠ μ → U.weightProj ν ((c ∘ₗ P) v) = 0 := by
      intro ν hν
      obtain ⟨i, hi⟩ : ∃ i, ν i ≠ μ i := by
        by_contra! hc
        exact hν (funext hc)
      have e := LinearMap.congr_fun (hx (genH ℂ (Matrix.of D.a) i)) v
      rw [LinearMap.comp_apply, (lieAction_gen U i).1, U.weightScalar_apply _ hv, map_smul,
        LinearMap.comp_apply] at e
      have e' := congrArg (U.weightProj ν) e
      have hP : U.weightProj ν * U.weightScalar (fun γ =>
          (D.weightLattice.coroot i γ : PowerSeries ℂ))
          = (ν i : PowerSeries ℂ) • U.weightProj ν := U.ext_weight fun γ w hw => by
        rw [Module.End.mul_apply, LinearMap.smul_apply, U.weightScalar_apply _ hw, map_smul]
        rcases eq_or_ne γ ν with rfl | hγ
        · rfl
        · rw [U.weightProj_ne hγ hw, smul_zero, smul_zero]
      rw [map_smul] at e'
      have e'' := e'.trans (LinearMap.congr_fun hP ((c ∘ₗ P) v))
      rw [LinearMap.smul_apply, ← sub_eq_zero] at e''
      simp only [LinearMap.comp_apply] at e'' ⊢
      rw [← sub_smul] at e''
      refine IsUnit.smul_eq_zero ?_ |>.1 e''
      have hu : ((μ i - ν i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 (Ne.symm hi))
      have := hu.isUnit.map (PowerSeries.C (R := ℂ))
      simpa [CartanDatum.weightLattice, map_sub] using this
    have hs' : ∀ γ ∉ insert μ s, U.weightSpace γ = ⊥ := fun γ hγ =>
      hs γ fun hc => hγ (Finset.mem_insert_of_mem hc)
    have hsum := LinearMap.congr_fun (U.sum_weightProj hs') ((c ∘ₗ P) v)
    rw [LinearMap.sum_apply, Module.End.one_apply,
      Finset.sum_eq_single μ (fun γ _ hγ => hne γ hγ) (by simp)] at hsum
    exact hsum ▸ U.weightProj_mem μ _
  · have e := LinearMap.congr_fun (hx (genE ℂ (Matrix.of D.a) i)) v
    rwa [(lieAction_gen U i).2.1] at e
  · have e := LinearMap.congr_fun (hx (genF ℂ (Matrix.of D.a) i)) v
    rwa [(lieAction_gen U i).2.2] at e

end WeightRepresentation

namespace FiniteType.KZ

open EnvelopingPower WeightRepresentation QuantumGroup

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] [Fintype I] {D : CartanDatum I} {V : Type} [AddCommGroup V]
  [Module ℂ V] [LieRingModule (D.lieAlgebra ℂ) V]
  [LieModule ℂ (D.lieAlgebra ℂ) V] [FiniteDimensional ℂ V] {n : ℕ}

/-- If the exchanged twist compares the square of `V⟦ℏ⟧` with that of its deformation and has the
value of the Cartan part on the vectors killed by every `E i`, then at any parameter it conjugates
a braiding of the deformation by the R-matrix to the exchange after `exp (ℏt/2)`. -/
theorem rMatrixBraiding_comp_squareAction (hD : D.IsFiniteType)
    {t : D.lieAlgebra ℂ ⊗[ℂ] D.lieAlgebra ℂ}
    (ht : IsQuasitriangularTensor t) {d : I → ℂˣ}
    (τ : FormalQuantumGroup.EnvelopingTrivialisation D d) {q : (PowerSeries ℂ)ˣ}
    (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
    (hq₁ : Nonempty I → ∀ m : ℕ, 0 < m → q ^ m ≠ 1)
    {F E : (PowerSeries (EnvelopingPower ℂ (D.lieAlgebra ℂ) 2))ˣ}
    (hE : E.val = halfExp t)
    (hJ : ∀ X : WeightRepresentation D.weightLattice (1 : (PowerSeries ℂ)ˣ),
      ∃ J : tensor (τ.deform X hD hq) (τ.deform X hD hq) ≅ τ.deform (tensor X X) hD hq,
        J.inv.toLinearMap = adicEval (pairEnvAction X X) (legUnit ![some 1, some 0] F).val ∧
        ∀ μ, ∀ u ∈ X.weightSpace μ, (∀ i, (τ.deform X hD hq).E i u = 0) →
          ∀ ν, ∀ y ∈ X.weightSpace ν,
            J.inv.toLinearMap (TensorProduct.comm _ X.space X.space
              (adicEval (pairEnvAction X X) (halfExp t) (J.hom.toLinearMap (u ⊗ₜ y)))) =
              (formalExp (algebraMap ℚ ℂ (1 / 2) *
                ∑ j, rootCoefficient D.weightLattice hD μ j *
                  (D.weightLattice.coroot j ν : ℂ) * d j) : PowerSeries ℂ) •
                (y ⊗ₜ[PowerSeries ℂ] u))
    {κ : (I → ℤ) → (I → ℤ) → (PowerSeries ℂ)ˣ}
    (hκ : ∀ μ ν, (κ μ ν : PowerSeries ℂ) = formalExp (algebraMap ℚ ℂ (1 / 2) *
      ∑ j, rootCoefficient D.weightLattice hD μ j * (D.weightLattice.coroot j ν : ℂ) * d j))
    {c : tensor (formalDeformation V τ hD hq) (formalDeformation V τ hD hq) ⟶
      tensor (formalDeformation V τ hD hq) (formalDeformation V τ hD hq)}
    (hc : IsRMatrixBraiding κ c) :
    c.toLinearMap ∘ₗ squareAction V (legUnit ![some 1, some 0] F).val =
      squareAction V (legUnit ![some 1, some 0] F).val ∘ₗ
        (TensorProduct.comm (PowerSeries ℂ) (PowerSeries ℂ ⊗[ℂ] V)
          (PowerSeries ℂ ⊗[ℂ] V)).toLinearMap ∘ₗ squareAction V E.val := by
  let X := (ofLieModule V hD).baseChangeOne (PowerSeries ℂ)
  obtain ⟨J, hJinv, hval⟩ := hJ X
  obtain ⟨γ, hγ⟩ := X.exists_expExchange ht
  have hsq : ∀ u, squareAction V u = adicEval (pairEnvAction X X) u :=
    squareAction_eq_adicEval hD
  have key : c = J.hom ≫ (τ.deformFunctor hD hq).map γ ≫ J.inv := by
    refine hc.eq_of_apply_singular hD hq₁ fun μ u hu hu0 ν y hy => ?_
    change J.inv.toLinearMap (γ.toLinearMap (J.hom.toLinearMap (u ⊗ₜ y))) = _
    rw [hγ, hκ]
    exact hval μ u hu hu0 ν y hy
  have hJJ : J.hom.toLinearMap ∘ₗ J.inv.toLinearMap = LinearMap.id :=
    congrArg (·.toLinearMap) J.inv_hom_id
  rw [hsq, hsq, hE, ← hJinv, key]
  refine LinearMap.ext fun v => ?_
  change J.inv.toLinearMap (γ.toLinearMap (J.hom.toLinearMap (J.inv.toLinearMap v))) = _
  rw [show J.hom.toLinearMap (J.inv.toLinearMap v) = v from LinearMap.congr_fun hJJ v, hγ]
  rfl

end FiniteType.KZ

end Canon
