import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalTwist
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.HighestDeformed
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.PairEnveloping
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.SeriesOperators
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Deformation.RValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Other.Proofs.QuantumGroup.FormalParameter

/-!
# The braiding carried by the comparison of tensor products

A twist `F` that gauges the universal R-matrix `R` of `U_ℏ` to `E = exp (ℏ t / 2)` compares tensor
products of deformed weight representations by the inverse of `G = F₂₁`. The comparison carries
`E` followed by the exchange to `R` acting after the exchange, so on `u ⊗ y`, with `u` killed by
every deformed `E i`, to the scalar given by the Cartan part.

## Main results

* `Canon.WeightRepresentation.adicEval_transport_rMatrix_tmul`
* `Canon.WeightRepresentation.braiding_value`
-/

noncomputable section

open scoped TensorProduct
open PowerSeries (C)
open CartanMatrix (Generators)
open Canon.QuantumGroup (formalExp)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxSynthPendingDepth 3

namespace Canon.WeightRepresentation

open FiniteType EnvelopingPower FormalQuantumGroup FormalQuantumGroup.Classical

attribute [local instance] endAlgebra endAlgebra_isScalarTower

universe u v

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] {D : CartanDatum I}
  {X : Type v} [AddCommGroup X] {R : RootDatum D X} {d : I → kˣ}
  (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType)
  {R₀ : PowerSeries (⨂[k] _ : Fin 2, Free I k)}

/-- The Cartan part at the coefficients in the roots of a weight. -/
theorem sum_gramInverse_coroot [Fintype I]
    (hd : ∀ i j, (d i : k) * (D.a i j : k) = d j * (D.a j i : k))
    {Q : Matrix I I k} (hQ : gramMatrix D.a d * Q = 1) (μ ν : X) :
    ∑ i, ∑ j, Q i j * ((R.coroot i ν : k) * (R.coroot j μ : k)) =
      ∑ j, rootCoefficient R hD μ j * (R.coroot j ν : k) * d j := by
  have h : (fun i => (R.coroot i μ : k)) =
      (gramMatrix D.a d).mulVec fun l => (d l : k) * rootCoefficient R hD μ l := funext fun j => by
    rw [← rootCoefficient_spec hD μ j]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [gramMatrix, Matrix.of_apply]
    calc (D.a j l : k) * rootCoefficient R hD μ l
        = ((d j : k) * (D.a j l : k)) * (((d j)⁻¹ : kˣ) : k) * rootCoefficient R hD μ l := by
          rw [mul_comm (d j : k), mul_assoc (D.a j l : k), Units.mul_inv, mul_one]
      _ = _ := by rw [hd j l]; ring
  have h' : Q.mulVec (fun i => (R.coroot i μ : k)) =
      fun l => (d l : k) * rootCoefficient R hD μ l := by
    rw [h, Matrix.mulVec_mulVec, mul_eq_one_comm.1 hQ, Matrix.one_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j, Q i j * ((R.coroot i ν : k) * (R.coroot j μ : k))
      = (R.coroot i ν : k) * Q.mulVec (fun i => (R.coroot i μ : k)) i := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h']; ring

variable (hd : ∀ i j, (d i : k) * (D.a i j : k) = d j * (D.a j i : k))

include hD hd in
/-- On `y ⊗ u`, with `u` killed by every `E i`, the image of the universal R-matrix acts by the
exponential of the Cartan part. -/
theorem adicEval_transport_rMatrix_tmul [Fintype I] (hR₀ : IsStandardRMatrix D.a d R₀)
    (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)) {μ ν : X} {u : V.space}
    (hu : u ∈ V.weightSpace μ) (hu0 : ∀ i, V.E i u = 0) {y : W.space}
    (hy : y ∈ W.weightSpace ν) :
    adicEval (pairEnvAction W V) (HAdic.extend (powerMap τ.series 2) R₀) (y ⊗ₜ u) =
      (formalExp (algebraMap ℚ k (1 / 2) * ∑ j, rootCoefficient R hD μ j *
        (R.coroot j ν : k) * d j) : PowerSeries k) • (y ⊗ₜ[PowerSeries k] u) := by
  let _ : Module k V.space := Module.compHom V.space (C (R := k))
  let _ : Module k W.space := Module.compHom W.space (C (R := k))
  have tV : IsScalarTower k (PowerSeries k) V.space :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  have tW : IsScalarTower k (PowerSeries k) W.space :=
    ⟨fun r p v => by rw [PowerSeries.smul_eq_C_mul, mul_smul]; rfl⟩
  let πV : D.lieAlgebra k →ₗ⁅k⁆ Module.End k V.space :=
    { toFun := fun x => (lieAction V x).restrictScalars k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => LinearMap.ext fun v => by
        simp only [map_smul, RingHom.id_apply, endAlgebra_smul]
        rfl
      map_lie' := fun {x y} => LinearMap.ext fun v => by
        simp [LieHom.map_lie, LieRing.of_associative_ring_bracket] }
  let πW : D.lieAlgebra k →ₗ⁅k⁆ Module.End k W.space :=
    { toFun := fun x => (lieAction W x).restrictScalars k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => LinearMap.ext fun v => by
        simp only [map_smul, RingHom.id_apply, endAlgebra_smul]
        rfl
      map_lie' := fun {x y} => LinearMap.ext fun v => by
        simp [LieHom.map_lie, LieRing.of_associative_ring_bracket] }
  let _ : LieRingModule (D.lieAlgebra k) V.space := LieRingModule.compLieHom _ πV
  have : LieModule k (D.lieAlgebra k) V.space := LieModule.compLieHom _ πV
  have hσ : LieModule.toEnd k (D.lieAlgebra k) V.space = πV :=
    LieHom.ext fun x => LinearMap.ext fun v => rfl
  have hs : symbolMap τ.equiv = τ.series := AlgHom.ext fun x =>
    (τ.equiv_mk _).trans (HAdic.extend_apply_C _ _)
  let Q := (gramMatrix D.a d)⁻¹
  have hQ : gramMatrix D.a d * Q = 1 :=
    Matrix.mul_nonsing_inv _ (FormalQuantumGroup.isUnit_det_gramMatrix hD d)
  set c := algebraMap ℚ k (1 / 2) * ∑ j, rootCoefficient R hD μ j * (R.coroot j ν : k) * d j
    with hc
  let φ : W.space ⊗[k] V.space →ₗ[k] W.space ⊗[PowerSeries k] V.space :=
    TensorProduct.mapOfCompatibleSMul (PowerSeries k) k k W.space V.space
  have hφ : ∀ a z, φ (tensorAction πW πV a z) = pairEnvAction W V a (φ z) := fun a => by
    have ha : a ∈ Algebra.adjoin k
        (Set.range fun p : Fin 2 × D.lieAlgebra k => leg (k := k) p.1 p.2) := by
      rw [BraidedPair.adjoin_leg]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem _ hp =>
      obtain ⟨⟨i, x⟩, rfl⟩ := hp
      intro z
      refine LinearMap.congr_fun (f := φ ∘ₗ tensorAction πW πV (leg i x))
        (g := (pairEnvAction W V (leg i x)).restrictScalars k ∘ₗ φ)
        (TensorProduct.ext' fun w v => ?_) z
      fin_cases i
      · simp only [φ, Fin.zero_eta, LinearMap.comp_apply, tensorAction_leg_zero,
          (pairEnvAction_leg W V x).1, LinearMap.restrictScalars_apply]
        rfl
      · simp only [φ, Fin.mk_one, LinearMap.comp_apply, tensorAction_leg_one,
          (pairEnvAction_leg W V x).2, LinearMap.restrictScalars_apply]
        rfl
    | algebraMap r =>
      intro z
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
      exact (algebraMap_smul (PowerSeries k) r (φ z)).symm
    | add a b _ _ ha hb =>
      intro z
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | mul a b _ _ ha hb =>
      intro z
      simp only [map_mul, Module.End.mul_apply, ha, hb]
  have key : ∀ N, pairEnvAction W V
      (PowerSeries.coeff N (HAdic.extend (powerMap τ.series 2) R₀)) (y ⊗ₜ u) =
      PowerSeries.coeff N (formalExp c : PowerSeries k) • (y ⊗ₜ[PowerSeries k] u) := fun N => by
    have h := congrArg φ (tensorAction_coeff_transport_rMatrix (V := V.space) (ρ := πW)
      (lam := fun i => (R.coroot i μ : k)) (v := u) (e := τ.equiv) hD
      (fun i => show lieAction V _ u = 0 by
        exact (LinearMap.congr_fun (lieAction_gen V i).2.1 u).trans (hu0 i))
      (fun i => show lieAction V _ u = _ by
        rw [show lieAction V (serreGen D k (.H i)) = _ from (lieAction_gen V i).1,
          V.weightScalar_apply _ hu]
        show _ = C ((R.coroot i μ : ℤ) : k) • u
        rw [map_intCast])
      (fun i j n => by rw [hs]; exact (τ.coeff_series_weight i j n).1)
      (fun i j n => by rw [hs]; exact (τ.coeff_series_weight i j n).2)
      (fun i => by rw [hs]; exact τ.series_H i)
      (fun w => by rw [hs]; exact τ.equiv_mk w) hR₀ hQ (u := y)
      (ν := fun i => (R.coroot i ν : k))
      (fun i => show lieAction W _ y = _ by
        rw [show lieAction W (serreGen D k (.H i)) = _ from (lieAction_gen W i).1,
          W.weightScalar_apply _ hy]
        show _ = C ((R.coroot i ν : ℤ) : k) • y
        rw [map_intCast]) N)
    rw [hσ, hs, hφ, sum_gramInverse_coroot hD hd hQ, map_smul, ← hc,
      TensorProduct.mapOfCompatibleSMul_tmul] at h
    refine h.trans (congrArg (fun r : k => r • (y ⊗ₜ[PowerSeries k] u)) ?_)
    show _ = PowerSeries.coeff N (PowerSeries.rescale c (PowerSeries.exp k))
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, mul_comm]
    norm_num
  rw [adicEval_apply]
  refine ((map_adicSum (LinearMap.applyₗ (y ⊗ₜ[PowerSeries k] u)) _).trans
    (congrArg (adicSum k _) (funext key))).trans (adicSum_unique _ fun N => ?_).symm
  obtain ⟨r, hr⟩ := (PowerSeries.X_pow_dvd_iff (n := N) (φ := (formalExp c : PowerSeries k) -
    ∑ m ∈ Finset.range N,
      PowerSeries.X ^ m * C (PowerSeries.coeff m (formalExp c : PowerSeries k)))).2
    fun m hm => by
      rw [map_sub, map_sum, Finset.sum_eq_single m, sub_eq_zero]
      · simp
      · intro j _ hj
        rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_C]
        split_ifs <;> first | rfl | omega
      · simp [hm]
  refine ⟨r • (y ⊗ₜ[PowerSeries k] u), ?_⟩
  rw [smul_smul, ← hr, sub_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← algebraMap_smul (PowerSeries k) (PowerSeries.coeff m _), smul_smul]
  rfl

variable {t : D.lieAlgebra k ⊗[k] D.lieAlgebra k}
  {F Rm E : (PowerSeries (EnvelopingPower k (D.lieAlgebra k) 2))ˣ}

include hd in
/-- The comparison by the exchanged twist carries the exponential of half the tensor and the
exchange to the scalar of the Cartan part on vectors killed by the deformed `E i`. -/
theorem braiding_value [Fintype I] (hR₀ : IsStandardRMatrix D.a d R₀)
    (hRm : Rm.val = HAdic.extend (powerMap τ.series 2) R₀) (hE : E.val = halfExp t)
    (hgauge : gaugedRMatrix F Rm = E) (hswap : legUnit ![some 1, some 0] E = E)
    {q : (PowerSeries k)ˣ} (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
    (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    {P : Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)}
    (hP : IsAdicSum (expTerm (C (algebraMap ℚ k (1 / 2)) • pairAction V W t)) P)
    {μ : X} {u : V.space} (hu : u ∈ V.weightSpace μ)
    (hu0 : ∀ i, (τ.deform V hD hq).E i u = 0) {ν : X} {y : W.space}
    (hy : y ∈ W.weightSpace ν) :
    adicEval (pairEnvAction W V) (legUnit ![some 1, some 0] F).val
        (TensorProduct.comm _ V.space W.space
          (P (adicEval (pairEnvAction V W) (legUnit ![some 1, some 0] F)⁻¹.val (u ⊗ₜ y)))) =
      (formalExp (algebraMap ℚ k (1 / 2) * ∑ j, rootCoefficient R hD μ j *
        (R.coroot j ν : k) * d j) : PowerSeries k) • (y ⊗ₜ[PowerSeries k] u) := by
  rw [IsAdicSum.unique hP (isAdicSum_expTerm_pairAction V W t), ← hE,
    ← adicEval_transport_rMatrix_tmul τ hD hd hR₀ V W hu
      (τ.E_apply_eq_zero_of_deform V hD hq hu hu0) hy, ← hRm]
  set G := legUnit ![some 1, some 0] F with hG
  have e : legUnit ![some 1, some 0] G * E * G⁻¹ = legUnit ![some 1, some 0] Rm :=
    mul_inv_eq_iff_eq_mul.2 (swap_rMatrix_mul hgauge hswap).symm
  have e' : legMapSeries ![some 1, some 0] G.val * E.val * G⁻¹.val =
      legMapSeries ![some 1, some 0] Rm.val := by
    simpa [coe_legUnit] using congrArg Units.val e
  have h1 := LinearMap.congr_fun (comm_comp_adicEval_pairEnvAction V W G.val)
    (adicEval (pairEnvAction V W) E.val (adicEval (pairEnvAction V W) G⁻¹.val (u ⊗ₜ y)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
  rw [← h1, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, e']
  exact (LinearMap.congr_fun (comm_comp_adicEval_pairEnvAction V W Rm.val) (u ⊗ₜ y)).trans
    (by simp)

end Canon.WeightRepresentation

end
