/-
Two fibre integrals along one reduction differ by an exact term.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterCombinations
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Lagrangian.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleActionBracket
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleMasterEquation
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleStateDegree

/-!
# Independence of the Lagrangian

Past the exponential of the smaller residual action and the restriction, the reduced operator is
the operator of the master equation of the smaller space with the propagator of the larger one.
So for a series that the operator of the Feynman series kills, the difference of the exponentials
of two contractions, hence of two fibre integrals of the state along one reduction, is the image
under that operator of an explicit series.

## Main definitions

* `QuantisationTheory.BVBFV.primitiveTerm`: the approximations of that series.

## Main results

* `QuantisationTheory.BVBFV.masterOperator_mul_exp_comap`: the operator past both.
* `QuantisationTheory.BVBFV.exists_primitive_sub_contractionExp_of_master`: the differences are
  exact.
* `QuantisationTheory.BVBFV.exists_primitive_sub_contractionExp`: those for the Feynman series.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {c c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {X : List (W.gaugeData.variables ι).Point → StateRing} {V : Interaction n P.M ι}

/-- A substitution of residual coordinates adds no weight. -/
theorem variableWeight_le_of_mem_apply_substitutionMap
    (M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ) :
    ∀ x, ∀ y ∈ (substitutionMap M).apply x, variableWeight y ≤ variableWeight x := by
  rintro ⟨x | a, v⟩ y hy
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc
    exact le_rfl
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
    obtain rfl := List.mem_singleton.1 hc
    exact le_rfl

/-- A second derivative lowers the degree by that of its tensor. -/
theorem hasDegree_secondOrder {d a : ℤ}
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ d → c y z = 0)
    (hX : HasDegree a X) : HasDegree (a - d) (secondOrder c X) := fun l hl => by
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => ?_
  by_cases h : coordinateDegree W.deg y + coordinateDegree W.deg z = d
  swap; · rw [hc y z h, zero_smul]
  rw [hX _ fun h' => hl ?_, smul_zero]
  rw [listDegree_cons, listDegree_cons] at h'
  have h2 : (W.gaugeData.variables ι).degree (coordinatePoint W y).1 +
      (W.gaugeData.variables ι).degree (coordinatePoint W z).1 = d := h
  omega

/-- A second derivative costs the weight of two coordinates. -/
theorem hasWeightBound_secondOrder {b : ℤ} (hX : HasWeightBound variableWeight b X) :
    HasWeightBound variableWeight (b + 2) (secondOrder c X) := fun l =>
  HasOrderBound.sum fun y _ => HasOrderBound.sum fun z _ =>
    ((hX (coordinatePoint W y :: coordinatePoint W z :: l)).mono (le_of_eq (by
      simp only [List.map_cons, List.sum_cons, coordinatePoint, variableWeight, Sum.elim_inl]
      push_cast
      ring))).smul _

/-- The sums of contractions keep the degree. -/
theorem hasDegree_contractionSum {a : ℤ}
    (hc₀ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c₀ y z = 0)
    (hc₁ : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c₁ y z = 0)
    (hX : HasDegree a X) (j : ℕ) : HasDegree a (contractionSum c₁ c₀ j X) := by
  have hit : ∀ j, HasDegree a ((scaledContraction c₀)^[j] X) := by
    intro j
    induction j with
    | zero => exact hX
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simpa [scaledContraction] using (hasDegree_secondOrder hc₀ ih).smul _
  induction j with
  | zero => exact hX
  | succ j ih =>
    rw [contractionSum_succ]
    exact HasDegree.add (by simpa [scaledContraction] using (hasDegree_secondOrder hc₁ ih).smul _)
      (hit (j + 1))

/-- The sums of contractions keep the bound on the vertices. -/
theorem hasWeightBound_contractionSum {b : ℤ} (hX : HasWeightBound variableWeight b X) (j : ℕ) :
    HasWeightBound variableWeight b (contractionSum c₁ c₀ j X) := by
  have hT : ∀ (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) Y,
      HasWeightBound variableWeight b Y →
        HasWeightBound variableWeight b (scaledContraction c Y) := fun c Y hY l =>
    ((hasOrderBound_constantCoefficient _ _).mul (hasWeightBound_secondOrder hY l)).mono (by omega)
  have hit : ∀ j, HasWeightBound variableWeight b ((scaledContraction c₀)^[j] X) := by
    intro j
    induction j with
    | zero => exact hX
    | succ j ih => rw [Function.iterate_succ_apply']; exact hT _ _ ih
  induction j with
  | zero => exact hX
  | succ j ih =>
    rw [contractionSum_succ]
    exact fun l => (hT _ _ ih l).add (hit (j + 1) l)

/-- The operator on the smaller space that the exponential of its action turns into the operator
of the master equation. -/
private theorem comap_reducedMaster (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    comap (substitutionMap (componentMatrix ι M)) (reducedMaster V W W' M X) =
      constantCoefficient 1 2 • residualLaplacian { W'.gaugeData with eta := W.propagator }
          (comap (substitutionMap (componentMatrix ι M)) X) +
        boundaryOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation
          (comap (substitutionMap (componentMatrix ι M)) X) +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 •
          derivation (residualDifferential W' ι)
            (comap (substitutionMap (componentMatrix ι M)) X) := by
  set S := substitutionMap (componentMatrix ι M)
  rw [reducedMaster, comap_add, comap_add, comap_smul, comap_smul,
    comap_residualDifferential (fun _ _ => reductionMatrix_eq_zero hM)
      (componentMatrix_mul_differentialMatrix hM) hX]
  refine congrArg (· + _) (congrArg₂ (fun A B => constantCoefficient 1 2 • A + B) ?_ ?_)
  · rw [show (2⁻¹ : ℝ) • (Matrix.transpose (reductionMatrix W W' ι M) *
        pairingMatrix (ι := ι) n W'.deg * reductionMatrix W W' ι M) =
      Matrix.transpose (reductionMatrix W W' ι M) * ((2⁻¹ : ℝ) • pairingMatrix (ι := ι) n W'.deg) *
        reductionMatrix W W' ι M by rw [Matrix.mul_smul, Matrix.smul_mul],
      comap_secondOrder (fun _ _ => reductionMatrix_eq_zero hM) hX]
    exact (residualLaplacian_eq_secondOrder (comap_mem S hX)).symm
  · exact (boundaryOperator_comap (W' := W') (componentMatrix ι M) V P.boundaryOrientation hn
      W.propagator X).symm

variable [hd : DecidableEq ι]

/-- **The operator of the master equation past the exponential of the action and the
restriction.** -/
theorem masterOperator_mul_exp_comap (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) :
    masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation
        (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M)) X)) =
      mul (exp W'.residualAction)
        (comap (substitutionMap (componentMatrix ι M)) (reducedMaster V W W' M X)) := by
  rw [comap_reducedMaster hn hM hX]
  set Y := comap (substitutionMap (componentMatrix ι M)) X
  have hY : Y ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing := comap_mem _ hX
  set G' : GaugeData n P.M P.N := { W'.gaugeData with eta := W.propagator }
  funext l
  show constantCoefficient 1 2 * residualLaplacian W'.gaugeData (mul (exp W'.residualAction) Y) l +
    boundaryOperator V G' P.boundaryOrientation (mul (exp W'.residualAction) Y) l = _
  rw [residualLaplacian_mul_exp,
    boundaryOperator_mul_left (G := G') V P.isClopen_aPart hn _
      (isResidualOnly_exp_residualAction W') (hasDegree_exp_residualAction W'),
    show ∀ (a : StateRing) Z₁ Z₂, a * mul (exp W'.residualAction) Z₁ l +
        mul (exp W'.residualAction) Z₂ l = mul (exp W'.residualAction) (a • Z₁ + Z₂) l from
      fun a Z₁ Z₂ => by rw [mul_add', mul_smul']; rfl]
  refine congrArg (fun Z => mul (exp W'.residualAction) Z l) (funext fun k => ?_)
  have h := crossTerm_eq_derivation W' hY k
  show constantCoefficient 1 2 * (crossTerm W' Y k + residualLaplacian G' Y k) +
      boundaryOperator V G' P.boundaryOrientation Y k =
    constantCoefficient 1 2 * residualLaplacian G' Y k +
      boundaryOperator V G' P.boundaryOrientation Y k +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (residualDifferential W' ι) Y k
  rw [mul_add, h]
  abel

/-- The operator that kills the Feynman series. -/
theorem feynmanMaster_feynmanState (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V W.gaugeData) :
    feynmanMaster V W (feynmanState V W.gaugeData P.orientation P.boundaryOrientation) = 0 := by
  funext l
  refine PowerSeries.ext fun K => ?_
  rw [feynmanMaster, ← residualLaplacian_eq_secondOrder
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))]
  exact (coeff_master_feynmanState_add_derivation_eq_zero W hcme hV hhidden K l).trans
    (map_zero _).symm

/-- The approximations of the primitive of a difference of two fibre integrals. -/
def primitiveTerm (W W' : ResidualSpace P) (M : Bool → W'.Res → W.Res → ℝ)
    (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing)
    (N : ℕ) : List (W'.gaugeData.variables ι).Point → StateRing :=
  algebraMap ℝ StateRing (2⁻¹ : ℝ) • mul (exp W'.residualAction)
    (comap (substitutionMap (componentMatrix ι M))
      (secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
        (contractionMean c₁ c₀ (N + 1) X)))

omit hd in
/-- The tensor of the primitive has degree one. -/
theorem sub_tensor_eq_zero (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (y z : Bool × ι × W.Res) (h : coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 1) :
    (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)) y z = 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : coordinateDegree W.deg y + coordinateDegree W.deg b = 0
  swap; · simp [h₀.homogeneous y b ha]
  by_cases hb : coordinateDegree W.deg a + coordinateDegree W.deg z = 0
  swap; · simp [h₀.homogeneous a z hb, h₁.homogeneous a z hb]
  rw [pairingMatrix_eq_zero b a (by omega), mul_zero, zero_mul]

/-- The approximations bound their vertices. -/
theorem hasWeightBound_primitiveTerm (hX : HasWeightBound variableWeight 1 X)
    (c₁ c₀ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) (N : ℕ) :
    HasWeightBound variableWeight 3 (primitiveTerm W W' M c₁ c₀ X N) := by
  set b := c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)
  have hmean : HasWeightBound variableWeight 1 (contractionMean c₁ c₀ (N + 1) X) := fun l => by
    simp only [contractionMean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact HasOrderBound.sum fun j _ => ((hasOrderBound_algebraMap _).mul
      (hasWeightBound_contractionSum hX j l)).mono (by omega)
  have h := (hasWeightBound_residualAction W').exp.mul
    ((hasWeightBound_secondOrder (c := b) hmean).comap (substitutionMap (componentMatrix ι M))
      (variableWeight_le_of_mem_apply_substitutionMap _))
  exact fun l => ((hasOrderBound_algebraMap _).mul (h l)).mono (by omega)

/-- The approximations are formal of degree minus one. -/
theorem primitiveTerm_bounds (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (hdeg : HasDegree 0 X)
    (N : ℕ) :
    primitiveTerm W W' M c₁ c₀ X N ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing ∧
      HasDegree (-1) (primitiveTerm W W' M c₁ c₀ X N) := by
  set b := c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)
  refine ⟨Submodule.smul_mem _ _ (mul_mem (exp_mem (residualAction_mem W'))
    (comap_mem _ (secondOrder_mem (contractionMean_mem hX _)))), ?_⟩
  have hmean : HasDegree 0 (contractionMean c₁ c₀ (N + 1) X) := fun l hl => by
    simp only [contractionMean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ => by
      rw [hasDegree_contractionSum h₀.homogeneous h₁.homogeneous hdeg j l hl, mul_zero]
  have h := hasDegree_secondOrder (sub_tensor_eq_zero h₀ h₁) hmean
  rw [zero_sub] at h
  have hc : HasDegree (-1) (comap (substitutionMap (componentMatrix ι M))
      (secondOrder b (contractionMean c₁ c₀ (N + 1) X))) := hasDegree_comap _ h
  have hm := (hasDegree_exp_residualAction W').mul hc
  rw [zero_add] at hm
  exact hm.smul _

/-- **The approximations stabilise** for a functional with boundedly many residual coordinates at
each order and weight. -/
theorem eventuallyAgree_primitiveTerm_succ (hvan : ∀ K C, ∃ m, VanishesBeyond K C m X) :
    EventuallyAgree variableWeight (fun N => primitiveTerm W W' M c₁ c₀ X (N + 1))
      (primitiveTerm W W' M c₁ c₀ X) := by
  set b := c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)
  refine ((EventuallyAgree.comap (w := variableWeight) (substitutionMap (componentMatrix ι M))
    (variableWeight_le_of_mem_apply_substitutionMap _) fun K C => ?_).mul _).smul fun _ => _
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((eventuallyAgree_secondOrder_contractionSum (W' := W') hvan b c₁ c₀ M).1 K C)
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN l hl j hj => ?_⟩
  rw [contractionMean, Finset.sum_range_succ, ← contractionMean, secondOrder_add,
    secondOrder_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
    (AgreeUpTo.mul_left (hN₀ (N + 1) (by omega) l hl) _) j hj]
  simp

/-- **The operator on an approximation** is the difference of the exponentials up to a term with
many contractions. -/
theorem masterOperator_primitiveTerm (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (h₀ : IsHomotopyTensor W W' M c₀) (h₁ : IsHomotopyTensor W W' M c₁)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hmaster : feynmanMaster V W X = 0) (N : ℕ) :
    masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation
        (primitiveTerm W W' M c₁ c₀ X N) =
      mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
          (contractionExp c₁ (N + 2) X)) -
        mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
          (contractionExp c₀ (N + 2) X)) +
        algebraMap ℝ StateRing (2⁻¹ : ℝ) • mul (exp W'.residualAction)
          (comap (substitutionMap (componentMatrix ι M))
            (algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹) •
              secondOrder (c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀))
                (complementLaplacian W W' M (contractionSum c₁ c₀ N X)))) := by
  set S := substitutionMap (componentMatrix ι M)
  set b := c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)
  let Φ : (List (W.gaugeData.variables ι).Point → StateRing) →ₗ[StateRing]
      (List (W'.gaugeData.variables ι).Point → StateRing) :=
    { toFun := fun Y => mul (exp W'.residualAction) (comap S Y)
      map_add' := fun Y Z => by rw [comap_add, mul_add']
      map_smul' := fun t Y => by rw [comap_smul, mul_smul', RingHom.id_apply] }
  have hT := hasCombinations_masterOperator (V := V)
    (G := { W'.gaugeData with eta := W.propagator }) P.boundaryOrientation hn P.isClopen_aPart
  have hlin : masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation
      (primitiveTerm W W' M c₁ c₀ X N) = algebraMap ℝ StateRing (2⁻¹ : ℝ) •
        Φ (reducedMaster V W W' M (secondOrder b (contractionMean c₁ c₀ (N + 1) X))) := by
    have hop := masterOperator_mul_exp_comap (V := V) (W := W) (W' := W') hn hM
      (secondOrder_mem (c := b) (contractionMean_mem (c₁ := c₁) (c₀ := c₀) hX (N + 1)))
    funext l
    have h := hT.apply_sum (Finset.univ : Finset Unit)
      (fun _ => algebraMap ℝ StateRing (2⁻¹ : ℝ))
      (fun _ => mul (exp W'.residualAction) (comap S (secondOrder b
        (contractionMean c₁ c₀ (N + 1) X)))) l
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    rw [hop] at h
    exact h
  have h := contractionExp_sub_eq (V := V) hn hM h₀ h₁ hX hmaster N
  rw [smul_sub, eq_sub_iff_add_eq] at h
  rw [hlin, ← map_smul, ← h, map_add, map_sub, map_smul]
  rfl

/-- **Series that agree, coefficient by coefficient, with the exponentials of two homotopy
contractions of a series killed by the operator of the Feynman series, times that of the smaller
action, differ by exact terms** for the propagator of the larger space. -/
theorem exists_primitive_sub_contractionExp_of_master (hn : n ≠ 0)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (hX₀ : HasDegree 0 X)
    (hmaster : feynmanMaster V W X = 0) (hvan : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (hM : IsResidualReduction W W' M)
    (hc₀ : IsHomotopyTensor W W' M c₀) (hc₁ : IsHomotopyTensor W W' M c₁)
    {Ψ₀ Ψ₁ : List (W'.gaugeData.variables ι).Point → StateRing}
    (he₀ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₀ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c₀ N X)) l))
    (he₁ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₁ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c₁ N X)) l)) :
    ∃ ξ : List (W'.gaugeData.variables ι).Point → StateRing,
      EventuallyAgree variableWeight (fun _ => ξ) (primitiveTerm W W' M c₁ c₀ X) ∧
      ξ ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing ∧ HasDegree (-1) ξ ∧
      (HasWeightBound variableWeight 1 X → HasWeightBound variableWeight 3 ξ) ∧
      masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation ξ =
        Ψ₁ - Ψ₀ := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set b := c₀ * pairingMatrix (ι := ι) n W.deg * (c₁ - c₀)
  set S := substitutionMap (componentMatrix ι M)
  set G' : GaugeData n P.M P.N := { W'.gaugeData with eta := W.propagator }
  obtain ⟨ξ, hξ, hmem, hdeg, hw⟩ :=
    exists_stable_limit _ (eventuallyAgree_primitiveTerm_succ (W' := W') (M := M)
      (c₁ := c₁) (c₀ := c₀) hvan)
  have hb := primitiveTerm_bounds hc₀ hc₁ hX hX₀
  refine ⟨ξ, hξ, hmem fun N => (hb N).1, hdeg _ fun N => (hb N).2,
    fun h1 => hw _ _ fun N => hasWeightBound_primitiveTerm h1 c₁ c₀ N,
    funext fun l => PowerSeries.ext fun K => ?_⟩
  let E := fun (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) N =>
    mul (exp W'.residualAction) (comap S (contractionExp c N X))
  let R : ℕ → List (W'.gaugeData.variables ι).Point → StateRing := fun N =>
    algebraMap ℝ StateRing (2⁻¹ : ℝ) •
      mul (exp W'.residualAction) (comap S (algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹) •
        secondOrder b (complementLaplacian W W' M (contractionSum c₁ c₀ N X))))
  have hR : EventuallyAgree variableWeight R fun _ => 0 := by
    intro K C
    refine ((((eventuallyAgree_secondOrder_contractionSum (W' := W') hvan b c₁ c₀ M).2.smul
      fun N => algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹)).comap S
        (variableWeight_le_of_mem_apply_substitutionMap _)).mul (exp W'.residualAction) |>.smul
          (fun _ => algebraMap ℝ StateRing (2⁻¹ : ℝ)) K C).mono fun N hN l hl j hj => ?_
    refine (hN l hl j hj).trans (congrArg _ ?_)
    dsimp only
    rw [smul_zero, show comap S (0 : List (W.gaugeData.variables ι).Point → StateRing) = 0 from
      funext fun k => List.sum_eq_zero fun v hv => by
        obtain ⟨k', -, rfl⟩ := List.mem_map.1 hv; rfl, mul_zero', smul_zero]
  have hstep : ∀ N, masterOperator V G' P.boundaryOrientation (primitiveTerm W W' M c₁ c₀ X N) =
      E c₁ (N + 2) - E c₀ (N + 2) + R N :=
    masterOperator_primitiveTerm hn hM hc₀ hc₁ hX hmaster
  obtain ⟨p, hp⟩ :=
    hasCombinations_masterOperator (V := V) (G := G') P.boundaryOrientation hn P.isClopen_aPart K l
  have hev : ∀ᶠ N in Filter.atTop, ∀ k ∈ {k | k ∈ p}, ∀ j ∈ Set.Iic K,
      PowerSeries.coeff j (ξ k.2) = PowerSeries.coeff j (primitiveTerm W W' M c₁ c₀ X N k.2) :=
    (List.finite_toSet p).eventually_all.2 fun k _ =>
      (Set.finite_Iic K).eventually_all.2 fun j _ => hξ.apply k.2 j
  obtain ⟨N, hN, h0, h1, hr⟩ := (hev.and
    (((Filter.tendsto_add_atTop_nat 2).eventually (he₀ l K)).and
      (((Filter.tendsto_add_atTop_nat 2).eventually (he₁ l K)).and (hR.apply l K)))).exists
  rw [hp ξ K le_rfl,
    show PowerSeries.coeff K (listKernelValue p ξ) =
      PowerSeries.coeff K (listKernelValue p (primitiveTerm W W' M c₁ c₀ X N)) from
      (AgreeUpTo.list_sum p fun k hk =>
        AgreeUpTo.mul_left (fun j hj => hN k hk j hj) k.1) K le_rfl,
    ← hp _ K le_rfl, hstep, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, map_add, map_sub, map_sub,
    h0, h1, hr, Pi.zero_apply, map_zero, add_zero]

/-- **Series that agree, coefficient by coefficient, with the exponentials of two homotopy
contractions of the Feynman series times that of the smaller action differ by exact terms** for the
propagator of the larger space. -/
theorem exists_primitive_sub_contractionExp (hn : n ≠ 0) (hcme : V.SatisfiesCME)
    (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
    (hM : IsResidualReduction W W' M)
    (hc₀ : IsHomotopyTensor W W' M c₀) (hc₁ : IsHomotopyTensor W W' M c₁)
    {Ψ₀ Ψ₁ : List (W'.gaugeData.variables ι).Point → StateRing}
    (he₀ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₀ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c₀ N
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation))) l))
    (he₁ : ∀ l K, ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (Ψ₁ l) = PowerSeries.coeff K
      (mul (exp W'.residualAction) (comap (substitutionMap (componentMatrix ι M))
        (contractionExp c₁ N
          (feynmanState V W.gaugeData P.orientation P.boundaryOrientation))) l)) :
    ∃ ξ : List (W'.gaugeData.variables ι).Point → StateRing,
      EventuallyAgree variableWeight (fun _ => ξ) (primitiveTerm W W' M c₁ c₀
        (feynmanState V W.gaugeData P.orientation P.boundaryOrientation)) ∧
      ξ ∈ formalFunctionals (W'.gaugeData.variables ι) StateRing ∧ HasDegree (-1) ξ ∧
      ((∀ t, 3 ≤ V.arity t) → HasWeightBound variableWeight 3 ξ) ∧
      masterOperator V { W'.gaugeData with eta := W.propagator } P.boundaryOrientation ξ =
        Ψ₁ - Ψ₀ := by
  obtain ⟨ξ, h, hmem, hdeg, hw, heq⟩ := exists_primitive_sub_contractionExp_of_master hn
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W V))
    (hasDegree_feynmanState P.orientation P.boundaryOrientation W.deg_le)
    (feynmanMaster_feynmanState hcme hV hhidden) (exists_vanishesBeyond_feynmanState V)
    hM hc₀ hc₁ he₀ he₁
  exact ⟨ξ, h, hmem, hdeg, fun h3 => hw fun l =>
    (hasWeightBound_feynmanState P.orientation P.boundaryOrientation h3 l).mono (by omega), heq⟩

end QuantisationTheory.BVBFV
