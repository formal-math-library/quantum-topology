/-
Exponentials of contractions of functionals with boundedly many residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Equivalence.Space
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.TwoSteps

/-!
# The Wick transform

On functionals with boundedly many residual fields at each order the exponential of a contraction
is a finite sum in each coefficient.  It is linear there, and the exponential of minus the
contraction is its inverse.  It commutes with the boundary operator, and for a homotopy tensor of a
reduction it carries the Laplacian past the exponential of the residual action to the one with the
pairing of the image.

## Main definitions

* `QuantisationTheory.BVBFV.wickTransform`: the exponential of a contraction.
* `QuantisationTheory.BVBFV.wickEquiv`: it is an automorphism.

## Main results

* `QuantisationTheory.BVBFV.eventuallyAgree_wickTransform`: it is the limit of the truncated ones.
* `QuantisationTheory.BVBFV.wickTransform_boundaryOperator`: the boundary operator.
* `QuantisationTheory.BVBFV.wickTransform_twistedLaplacian`: the Laplacian.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- An operator that is a finite combination up to each order commutes with limits. -/
theorem HasCombinations.eventually_coeff_eq {G : GradedSpace.{0}} {w : G.Point → ℕ}
    {T : (List G.Point → StateRing) → List G.Point → StateRing} (hT : HasCombinations T)
    {a : ℕ → List G.Point → StateRing} {b : List G.Point → StateRing}
    (h : EventuallyAgree w (fun _ => b) a) (l : List G.Point) (K : ℕ) :
    ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (T (a N) l) = PowerSeries.coeff K (T b l) := by
  obtain ⟨q, hq⟩ := hT K l
  have hev : ∀ᶠ N in Filter.atTop, ∀ k ∈ {k | k ∈ q}, ∀ j ∈ Set.Iic K,
      PowerSeries.coeff j (a N k.2) = PowerSeries.coeff j (b k.2) :=
    (List.finite_toSet q).eventually_all.2 fun k _ =>
      (Set.finite_Iic K).eventually_all.2 fun j _ => (h.apply k.2 j).mono fun _ h => h.symm
  refine hev.mono fun N hN => ?_
  rw [hq _ K le_rfl, hq _ K le_rfl]
  exact (AgreeUpTo.list_sum q fun k hk =>
    AgreeUpTo.mul_left (fun j hj => hN k hk j hj) k.1) K le_rfl

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}
  {c c₀ c₁ : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ}
  {X Y : List (W.gaugeData.variables ι).Point → StateRing} {K C m : ℕ}

/-- The exponential of a contraction, coefficient by coefficient. -/
def wickTransform (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (X : List (W.gaugeData.variables ι).Point → StateRing) :
    List (W.gaugeData.variables ι).Point → StateRing := fun l =>
  PowerSeries.mk fun K => ∑ᶠ j : ℕ, PowerSeries.coeff K
    ((algebraMap ℝ StateRing ((j.factorial : ℝ)⁻¹) • (scaledContraction c)^[j] X) l)

/-- A coefficient at which the truncated exponentials stabilise. -/
theorem coeff_wickTransform_of_eventually {l : List (W.gaugeData.variables ι).Point}
    {a : LaurentPolynomial ℂ}
    (h : ∀ᶠ N in Filter.atTop, PowerSeries.coeff K (contractionExp c N X l) = a) :
    PowerSeries.coeff K (wickTransform c X l) = a := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h
  rw [wickTransform, PowerSeries.coeff_mk,
    finsum_eq_finsetSum_of_support_subset (s := Finset.range N₀) _ fun i hi => ?_, ← map_sum,
    ← Finset.sum_apply]
  · exact hN₀ N₀ le_rfl
  by_contra hc
  have hi' : N₀ ≤ i := by simpa using hc
  have h1 := hN₀ (i + 1) (by omega)
  rw [contractionExp, Finset.sum_range_succ, ← contractionExp, Pi.add_apply, map_add, hN₀ i hi',
    add_eq_left] at h1
  exact hi h1

/-- A limit of the truncated exponentials is the exponential. -/
theorem wickTransform_eq
    (hY : EventuallyAgree variableWeight (fun _ => Y) fun N => contractionExp c N X) :
    wickTransform c X = Y :=
  funext fun l => PowerSeries.ext fun K =>
    coeff_wickTransform_of_eventually ((hY.apply l K).mono fun _ h => h.symm)

/-- **The exponential is the limit of the truncated ones.** -/
theorem eventuallyAgree_wickTransform (hX : ∀ K C, ∃ m, VanishesBeyond K C m X) :
    EventuallyAgree variableWeight (fun _ => wickTransform c X) fun N => contractionExp c N X := by
  obtain ⟨Y, hY, -⟩ := exists_stable_limit (fun N => contractionExp c N X)
    (eventuallyAgree_contractionExp_succ hX c)
  rwa [wickTransform_eq hY]

/-- **The exponential keeps the functionals with boundedly many residual fields.** -/
theorem wickTransform_mem_boundedFunctionals (hX : X ∈ boundedFunctionals W ι) :
    wickTransform c X ∈ boundedFunctionals W ι := by
  have hi : ∀ j, (scaledContraction c)^[j] X ∈ boundedFunctionals W ι := fun j => by
    induction j with
    | zero => exact hX
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact Submodule.smul_mem _ _ (secondOrder_mem_boundedFunctionals ih c)
  have hE : ∀ N, contractionExp c N X ∈ boundedFunctionals W ι := fun N =>
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hi j)
  obtain ⟨Y, hY, hmem, -⟩ := exists_stable_limit (fun N => contractionExp c N X)
    (eventuallyAgree_contractionExp_succ hX.2 c)
  rw [wickTransform_eq hY]
  refine ⟨⟨hmem fun N => (hE N).1.1, fun pre post inA u v i j q α => PowerSeries.ext fun K => ?_⟩,
    fun K C => (hX.2 K C).imp fun m hm res k hres hk hlen j hj => ?_⟩
  · obtain ⟨N, h₁, h₂⟩ := ((hY.apply (pre ++ ⟨Sum.inr (inA, ⟨u ++ i :: j :: v, by simp⟩, q), α⟩ ::
      post) K).and (hY.apply (pre ++ ⟨Sum.inr (inA, ⟨u ++ j :: i :: v, by simp⟩, q), α⟩ ::
        post) K)).exists
    rw [h₁, (hE N).1.2, koszulSign, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, h₂]
  · obtain ⟨N, hN⟩ := (hY.apply (res ++ k) j).exists
    rw [hN, contractionExp, Finset.sum_apply, map_sum, map_zero]
    exact Finset.sum_eq_zero fun i _ =>
      (((hm.iterate c i).smul _) res k hres hk (by omega) j hj).trans (map_zero _)

/-- The exponential is additive. -/
theorem wickTransform_add (hX : ∀ K C, ∃ m, VanishesBeyond K C m X)
    (hY : ∀ K C, ∃ m, VanishesBeyond K C m Y) :
    wickTransform c (X + Y) = wickTransform c X + wickTransform c Y := by
  refine wickTransform_eq fun K C => ((eventuallyAgree_wickTransform (c := c) hX K C).and
    (eventuallyAgree_wickTransform (c := c) hY K C)).mono fun N hN l hl j hj => ?_
  have h : contractionExp c N (X + Y) = contractionExp c N X + contractionExp c N Y := by
    rw [contractionExp, contractionExp, contractionExp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (iterate_map_add
      (AddMonoidHom.mk' (scaledContraction c) scaledContraction_add) i X Y)).trans (smul_add _ _ _)
  dsimp only
  rw [h, Pi.add_apply, Pi.add_apply, map_add, map_add, hN.1 l hl j hj, hN.2 l hl j hj]

/-- The exponential commutes with multiples. -/
theorem wickTransform_smul (a : StateRing) (hX : ∀ K C, ∃ m, VanishesBeyond K C m X) :
    wickTransform c (a • X) = a • wickTransform c X := by
  have h : ∀ N, contractionExp c N (a • X) = a • contractionExp c N X := fun N => by
    have hi : ∀ i, (scaledContraction c)^[i] (a • X) = a • (scaledContraction c)^[i] X := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, scaledContraction_smul]
    simp only [contractionExp, hi, Finset.smul_sum, smul_comm a]
  exact wickTransform_eq (by
    simpa only [h] using (eventuallyAgree_wickTransform hX).smul fun _ => a)

/-- The exponential of a contraction of degree zero keeps the degree. -/
theorem hasDegree_wickTransform
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ boundedFunctionals W ι) {d : ℤ} (hd : HasDegree d X) :
    HasDegree d (wickTransform c X) := by
  obtain ⟨Y, hY, -, hdeg, -⟩ := exists_stable_limit (fun N => contractionExp c N X)
    (eventuallyAgree_contractionExp_succ hX.2 c)
  rw [wickTransform_eq hY]
  exact hdeg d fun N => hasDegree_contractionExp hc hd N

/-- **The exponential of minus the contraction is the inverse.** -/
theorem wickTransform_neg_wickTransform
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ boundedFunctionals W ι) : wickTransform (-c) (wickTransform c X) = X := by
  have h0 : ∀ Y, scaledContraction (0 : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ) Y = 0 :=
    fun Y => by
      funext l
      simp [scaledContraction, secondOrder]
  funext l
  refine PowerSeries.ext fun K => coeff_wickTransform_of_eventually ?_
  obtain ⟨m, hm⟩ := hX.2 K (l.map variableWeight).sum
  refine Filter.eventually_atTop.2 ⟨m + 1, fun N hN => ?_⟩
  obtain ⟨N', hN', hY⟩ := ((Filter.eventually_ge_atTop N).and (eventuallyAgree_wickTransform
    (c := c) hX.2 K ((l.map variableWeight).sum + 2 * N))).exists
  refine (agreeUpTo_contractionExp hY le_rfl K le_rfl).trans ((agreeUpTo_contractionExp_add
    (fun y z h => by rw [Matrix.neg_apply, hc y z h, neg_zero]) hc hX.1.1 hm (by omega) hN' le_rfl K
      le_rfl).trans ?_)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  rw [neg_add_cancel, contractionExp, Finset.sum_range_succ']
  simp [Function.iterate_succ_apply', h0]

/-- **The exponential of a contraction of degree zero** as a linear automorphism of the functionals
with boundedly many residual fields. -/
def wickEquiv (c : Matrix (Bool × ι × W.Res) (Bool × ι × W.Res) ℝ)
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0) :
    boundedFunctionals W ι ≃ₗ[StateRing] boundedFunctionals W ι where
  toFun X := ⟨wickTransform c X.1, wickTransform_mem_boundedFunctionals X.2⟩
  map_add' X Y := Subtype.ext (wickTransform_add X.2.2 Y.2.2)
  map_smul' a X := Subtype.ext (wickTransform_smul a X.2.2)
  invFun X := ⟨wickTransform (-c) X.1, wickTransform_mem_boundedFunctionals X.2⟩
  left_inv X := Subtype.ext (wickTransform_neg_wickTransform hc X.2)
  right_inv X := Subtype.ext (by
    simpa only [neg_neg] using wickTransform_neg_wickTransform (c := -c)
      (fun y z h => by rw [Matrix.neg_apply, hc y z h, neg_zero]) X.2)

variable {M : Bool → W'.Res → W.Res → ℝ} {V : Interaction n P.M ι}

/-- Iterated contractions commute with the boundary operator. -/
theorem iterate_scaledContraction_boundaryOperator (hn : n ≠ 0)
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    (scaledContraction c)^[j] (boundaryOperator V W.gaugeData P.boundaryOrientation X) =
      boundaryOperator V W.gaugeData P.boundaryOrientation ((scaledContraction c)^[j] X) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := boundaryOperator_secondOrder V hn (iterate_scaledContraction_mem (c := c) hX j) hc
    rw [koszulSign_zero_right, one_smul] at h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, scaledContraction,
      scaledContraction, StateScaling.boundaryOperator_smul, h]

/-- **The exponential commutes with the boundary operator.** -/
theorem wickTransform_boundaryOperator (hn : n ≠ 0)
    (hc : ∀ y z, coordinateDegree W.deg y + coordinateDegree W.deg z ≠ 0 → c y z = 0)
    (hX : X ∈ boundedFunctionals W ι) :
    wickTransform c (boundaryOperator V W.gaugeData P.boundaryOrientation X) =
      boundaryOperator V W.gaugeData P.boundaryOrientation (wickTransform c X) := by
  have hT : HasCombinations (boundaryOperator V W.gaugeData P.boundaryOrientation) := by
    intro K l
    obtain ⟨q, -, hq⟩ := ((isCombination_derivation_apply
        (boundaryMap W.gaugeData P.isClopen_aPart) l).const_mul
          (constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1)).add
      (isCombination_collapseField_apply (operatorKernel V W.gaugeData P.boundaryOrientation K) l)
    exact ⟨q, fun f j hj => (agreeUpTo_boundaryOperator W.gaugeData P.isClopen_aPart V hn
      P.boundaryOrientation K f l j hj).trans (congrArg (PowerSeries.coeff j) (hq f))⟩
  refine funext fun l => PowerSeries.ext fun K => coeff_wickTransform_of_eventually
    ((hT.eventually_coeff_eq (eventuallyAgree_wickTransform (c := c) hX.2) l K).mono
      fun N hN => ?_)
  rw [← hN, contractionExp, contractionExp, hT.apply_sum]
  simp only [iterate_scaledContraction_boundaryOperator hn hc hX.1.1, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]

/-- Iterated contractions past the Laplacian leave the Laplacian of the complement. -/
theorem iterate_scaledContraction_twistedLaplacian (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (j : ℕ) :
    (scaledContraction c)^[j + 1] (twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) X) +
        ((j + 1 : ℕ) : StateRing) • complementLaplacian W W' M ((scaledContraction c)^[j] X) =
      twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) ((scaledContraction c)^[j + 1] X) := by
  let V : Interaction n P.M ι :=
    { Monomial := Empty, arity := Empty.elim, field := fun t => t.elim, coeffDegree := Empty.elim,
      coeff := fun t => t.elim, degree_eq := fun t => t.elim, isSmooth := fun t => t.elim,
      closed := fun t => t.elim }
  have hF : ∀ Y, feynmanMaster V W Y = twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) Y +
      boundaryOperator V W.gaugeData P.boundaryOrientation Y := fun Y => by
    rw [feynmanMaster, twistedLaplacian]
    abel
  have h := iterate_scaledContraction_feynmanMaster (V := V) hn hM hc hX j
  rw [hF, hF, ← iterate_scaledContraction_boundaryOperator hn hc.homogeneous hX,
    show ∀ Y Z, (scaledContraction c)^[j + 1] (Y + Z) = _ + _ from
      iterate_map_add (AddMonoidHom.mk' (scaledContraction c) scaledContraction_add) (j + 1),
    add_right_comm] at h
  exact add_right_cancel h

/-- The truncated exponentials past the Laplacian. -/
theorem contractionExp_twistedLaplacian (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c)
    (hX : X ∈ formalFunctionals (W.gaugeData.variables ι) StateRing) (N : ℕ) :
    contractionExp c (N + 1) (twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) X) =
      twistedLaplacian W ((reductionMatrix W W' ι M)ᵀ * pairingMatrix (ι := ι) n W'.deg *
          reductionMatrix W W' ι M) (contractionExp c (N + 1) X) +
        algebraMap ℝ StateRing ((N.factorial : ℝ)⁻¹) •
          complementLaplacian W W' M ((scaledContraction c)^[N] X) := by
  set Q := (reductionMatrix W W' ι M)ᵀ * pairingMatrix (ι := ι) n W'.deg * reductionMatrix W W' ι M
  have hs : ∀ Y, twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) Y =
      twistedLaplacian W Q Y + complementLaplacian W W' M Y := fun Y => by
    rw [twistedLaplacian, twistedLaplacian, complementLaplacian, smul_sub, secondOrder_matrix_sub,
      smul_sub]
    abel
  have ha : ∀ Y (a : StateRing) Z,
      twistedLaplacian W Q (Y + a • Z) = twistedLaplacian W Q Y + a • twistedLaplacian W Q Z :=
    fun Y a Z => by
      simp only [twistedLaplacian, secondOrder_add, secondOrder_smul, derivation_add,
        derivation_smul, smul_add, smul_comm a]
      abel
  induction N with
  | zero => simp [contractionExp, hs]
  | succ N ih =>
    have hN : algebraMap ℝ StateRing (((N + 1).factorial : ℝ)⁻¹) * ((N + 1 : ℕ) : StateRing) =
        algebraMap ℝ StateRing ((N.factorial : ℝ)⁻¹) := by
      rw [← map_natCast (algebraMap ℝ StateRing), ← map_mul, Nat.factorial_succ]
      refine congrArg _ ?_
      push_cast
      field_simp
    rw [contractionExp, Finset.sum_range_succ, ← contractionExp, ih,
      eq_sub_of_add_eq (iterate_scaledContraction_twistedLaplacian hn hM hc hX N), smul_sub,
      smul_smul, hN, hs, smul_add, contractionExp, contractionExp, Finset.sum_range_succ _ (N + 1),
      ha]
    abel

/-- **The exponential of a homotopy contraction carries the Laplacian to that of the image**, both
past the exponential of the residual action. -/
theorem wickTransform_twistedLaplacian (hn : n ≠ 0) (hM : IsResidualReduction W W' M)
    (hc : IsHomotopyTensor W W' M c) (hX : X ∈ boundedFunctionals W ι) :
    wickTransform c (twistedLaplacian W (pairingMatrix (ι := ι) n W.deg) X) =
      twistedLaplacian W ((reductionMatrix W W' ι M)ᵀ * pairingMatrix (ι := ι) n W'.deg *
        reductionMatrix W W' ι M) (wickTransform c X) := by
  refine funext fun l => PowerSeries.ext fun K => coeff_wickTransform_of_eventually ?_
  obtain ⟨m, hm⟩ := hX.2 K (l.map variableWeight).sum
  rw [← Filter.map_add_atTop_eq_nat 1, Filter.eventually_map]
  filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually
    ((hasCombinations_twistedLaplacian _).eventually_coeff_eq
      (eventuallyAgree_wickTransform (c := c) hX.2) l K),
    Filter.eventually_ge_atTop m] with N h₁ hN
  have h := hm.iterate c N
  rw [show m - 2 * N = 0 by omega] at h
  rw [contractionExp_twistedLaplacian hn hM hc hX.1.1, Pi.add_apply, map_add, h₁, add_eq_left]
  exact (((h.secondOrder _).smul _).smul _).eq_zero le_rfl K le_rfl

end QuantisationTheory.BVBFV
