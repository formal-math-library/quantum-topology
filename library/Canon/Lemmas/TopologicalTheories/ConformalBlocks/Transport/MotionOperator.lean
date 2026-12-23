/-
The operators of families of motions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SeriesFamilies

/-!
# Operators of families of motions

Families of series at the points give families of motion and connection operators which move every
tensor in a family of finite type and differentiate with their series.  The bracket of such an
operator with a tuple of loops is the tuple of loops of the derivatives along the fields.

## Main results

* `FarTopology.ConformalBlocks.motionOperator_mem_finiteFamilies`.
* `FarTopology.ConformalBlocks.hasWeakLineDerivAt_motionOperator`.
* `FarTopology.ConformalBlocks.connectionOperator_tupleAction_sub`.
-/

noncomputable section

open Function BordismB CFT LieAlgebra QuantumGroup HahnSeries
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}

section Series

variable {ι : Type*} [DecidableEq ι] {H : ι → Type*} [∀ i, AddCommGroup (H i)]
  [∀ i, Module ℂ (H i)] {i : ι} {L : ℤ → Module.End ℂ (H i)}

/-- On a vector the operator of a series at one point is a finite sum over a window. -/
theorem factorMap_seriesOperator_tprod (hL : ∀ v, ∃ N : ℤ, ∀ k, N < k → L k v = 0)
    {c : LaurentSeries ℂ} {b N : ℤ} (hb : ∀ k < b, c.coeff k = 0) (v : ∀ j, H j)
    (hN : ∀ k, N < k → L k (v i) = 0) (r : ℂ) :
    factorMap H i (LaurentSeries.seriesOperator hL c) (r • PiTensorProduct.tprod ℂ v) =
      ∑ k ∈ Finset.Icc b N,
        c.coeff k • (r • PiTensorProduct.tprod ℂ (update v i (L k (v i)))) := by
  rw [map_smul, factorMap_tprod, LaurentSeries.seriesOperator_apply_eq_sum hL hb hN,
    MultilinearMap.map_update_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MultilinearMap.map_update_smul, smul_comm]

/-- A family of series gives a family of operators at one point. -/
theorem factorMap_seriesOperator_mem_finiteFamilies (hL : ∀ v, ∃ N : ℤ, ∀ k, N < k → L k v = 0)
    {c : P → LaurentSeries ℂ} (hc : IsSeriesFamily n J c) (u : ⨂[ℂ] j, H j) :
    (fun t => factorMap H i (LaurentSeries.seriesOperator hL (c t)) u) ∈
      finiteFamilies (⨂[ℂ] j, H j) n J := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    obtain ⟨N, hN⟩ := hL (v i)
    obtain ⟨b, hb⟩ := hc.2
    have h : (fun t => factorMap H i (LaurentSeries.seriesOperator hL (c t))
        (r • PiTensorProduct.tprod ℂ v)) = ∑ k ∈ Finset.Icc b N, fun t =>
          (c t).coeff k • (r • PiTensorProduct.tprod ℂ (update v i (L k (v i)))) :=
      funext fun t => by rw [factorMap_seriesOperator_tprod hL (hb t) v hN r, Finset.sum_apply]
    rw [h]
    exact sum_mem fun k _ => smul_mem_finiteFamilies (hc.1 k) _
  | add a b ha hb => simpa only [map_add] using! add_mem ha hb

/-- The derivative of a family of operators at one point. -/
theorem hasWeakLineDerivAt_factorMap_seriesOperator
    (hL : ∀ v, ∃ N : ℤ, ∀ k, N < k → L k v = 0) {c c' : P → LaurentSeries ℂ}
    (hc : IsSeriesFamily n J c) (hc' : IsSeriesFamily n J c') {t e : P}
    (hd : ∀ k, HasLineDerivAt ℝ (fun s => (c s).coeff k) ((c' t).coeff k) t e) (u : ⨂[ℂ] j, H j) :
    HasWeakLineDerivAt (fun s => factorMap H i (LaurentSeries.seriesOperator hL (c s)) u)
      (factorMap H i (LaurentSeries.seriesOperator hL (c' t)) u) t e := by
  induction u using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    obtain ⟨N, hN⟩ := hL (v i)
    obtain ⟨b, hb⟩ := hc.2
    obtain ⟨b', hb'⟩ := hc'.2
    have h : ∀ d : LaurentSeries ℂ, (∀ k < min b b', d.coeff k = 0) →
        factorMap H i (LaurentSeries.seriesOperator hL d) (r • PiTensorProduct.tprod ℂ v) =
          ∑ k ∈ Finset.Icc (min b b') N,
            d.coeff k • (r • PiTensorProduct.tprod ℂ (update v i (L k (v i)))) :=
      fun d hd => factorMap_seriesOperator_tprod hL hd v hN r
    intro φ
    have e1 : (fun s => φ (factorMap H i (LaurentSeries.seriesOperator hL (c s))
        (r • PiTensorProduct.tprod ℂ v))) = fun s => ∑ k ∈ Finset.Icc (min b b') N,
          (c s).coeff k * φ (r • PiTensorProduct.tprod ℂ (update v i (L k (v i)))) :=
      funext fun s => by
        rw [h (c s) fun k hk => hb s k (by omega), map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    rw [e1, h (c' t) fun k hk => hb' t k (by omega), map_sum]
    simp only [HasLineDerivAt, map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum fun k _ => HasDerivAt.mul_const (hd k) _
  | add a b ha hb => simpa only [map_add] using! ha.add hb

end Series

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ} {l : S.points → Weight N K}

/-- The operator of a motion, point by point. -/
theorem motionOperator_eq_neg_sum [DecidableEq (PointIndex S m)]
    (ℓ : PointIndex S m → LaurentSeries ℂ) :
    motionOperator hN l ℓ = -∑ i, factorMap (fun j => slModule hN (pointWeight hN l j)) i
      (LaurentSeries.seriesOperator (exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i))
        (single (-1 : ℤ) (1 : ℂ) * ℓ i)) := by
  rw [motionOperator_eq_neg_tupleOperator, tupleOperator_apply]

/-- Series times a fixed monomial form families. -/
theorem IsSeriesFamily.single_mul {ℓ : P → LaurentSeries ℂ} (hℓ : IsSeriesFamily n J ℓ) :
    IsSeriesFamily n J fun t => single (-1 : ℤ) (1 : ℂ) * ℓ t :=
  (IsSeriesFamily.const _).mul hℓ

/-- **Families of motions move every tensor in a family of finite type.** -/
theorem motionOperator_mem_finiteFamilies {ℓ : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (u : StateSpace hN l m) :
    (fun t => motionOperator hN l (ℓ t) u) ∈ finiteFamilies (StateSpace hN l m) n J := by
  classical
  have h : (fun t => motionOperator hN l (ℓ t) u) = -∑ i, fun t =>
      factorMap (fun j => slModule hN (pointWeight hN l j)) i (LaurentSeries.seriesOperator
        (exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i))
        (single (-1 : ℤ) (1 : ℂ) * ℓ t i)) u :=
    funext fun t => by
      rw [motionOperator_eq_neg_sum, LinearMap.neg_apply, LinearMap.sum_apply, Pi.neg_apply,
        Finset.sum_apply]
  rw [h]
  exact neg_mem (sum_mem fun i _ => factorMap_seriesOperator_mem_finiteFamilies
    (H := fun j => slModule hN (pointWeight hN l j)) (i := i)
    (exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i)) (hℓ i).single_mul u)

/-- The coefficients of a product with a fixed monomial differentiate with those of the series. -/
theorem hasLineDerivAt_coeff_single_mul {ℓ : P → LaurentSeries ℂ} {ℓ' : LaurentSeries ℂ} {t e : P}
    (hd : ∀ k, HasLineDerivAt ℝ (fun s => (ℓ s).coeff k) (ℓ'.coeff k) t e) (k : ℤ) :
    HasLineDerivAt ℝ (fun s => (single (-1 : ℤ) (1 : ℂ) * ℓ s).coeff k)
      ((single (-1 : ℤ) (1 : ℂ) * ℓ').coeff k) t e := by
  simpa only [HahnSeries.coeff_single_mul, one_mul] using! hd (k - -1)

/-- **The derivative of a family of motion operators.** -/
theorem hasWeakLineDerivAt_motionOperator {ℓ ℓ' : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (hℓ' : ∀ i, IsSeriesFamily n J fun t => ℓ' t i)
    {t e : P} (hd : ∀ i k, HasLineDerivAt ℝ (fun s => (ℓ s i).coeff k) ((ℓ' t i).coeff k) t e)
    (u : StateSpace hN l m) :
    HasWeakLineDerivAt (fun s => motionOperator hN l (ℓ s) u) (motionOperator hN l (ℓ' t) u)
      t e := by
  classical
  intro φ
  simp only [motionOperator_eq_neg_sum, LinearMap.neg_apply, LinearMap.sum_apply, map_neg,
    map_sum, HasLineDerivAt]
  exact (HasDerivAt.fun_sum fun i _ => hasWeakLineDerivAt_factorMap_seriesOperator
    (H := fun j => slModule hN (pointWeight hN l j)) (i := i)
    (exists_sugawaraOperator_apply_eq_zero hN (pointWeight hN l i)) (hℓ i).single_mul
    (hℓ' i).single_mul (hasLineDerivAt_coeff_single_mul (hd i)) u φ).fun_neg

/-- The scalar of the connection is of class `C^n`. -/
theorem contDiffOn_sum_residue {ℓ σ : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (hσ : ∀ i, IsSeriesFamily n J fun t => σ t i) :
    ContDiffOn ℝ n (fun t => ∑ i, (σ t i * ℓ t i).coeff (-1)) J :=
  ContDiffOn.sum fun i _ => ((hσ i).mul (hℓ i)).1 _

/-- **Families of connection operators move every tensor in a family of finite type.** -/
theorem connectionOperator_mem_finiteFamilies {ℓ σ : P → PointIndex S m → LaurentSeries ℂ}
    (hℓ : ∀ i, IsSeriesFamily n J fun t => ℓ t i) (hσ : ∀ i, IsSeriesFamily n J fun t => σ t i)
    (u : StateSpace hN l m) :
    (fun t => connectionOperator hN l (ℓ t) (σ t) u) ∈ finiteFamilies (StateSpace hN l m) n J := by
  simpa only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, Pi.add_def] using! add_mem (motionOperator_mem_finiteFamilies (hN := hN) (l := l) hℓ u)
      (smul_mem_finiteFamilies ((contDiffOn_const (c := centralCharge N K / 12)).mul
        (contDiffOn_sum_residue hℓ hσ)) u)

/-- The operator of a field brackets loops to those of the derivatives along it. -/
theorem fieldOperator_loop_sub (w : Weight N K) (ℓ f : LaurentSeries ℂ)
    (x : SpecialLinear.sl (Fin N) ℂ) :
    fieldOperator hN w ℓ * (slRep hN w).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) -
        (slRep hN w).toLieHom (AffineLaurent.loop _ _ (f ⊗ₜ x)) * fieldOperator hN w ℓ =
      (slRep hN w).toLieHom (AffineLaurent.loop _ _
        ((ℓ * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ f)) ⊗ₜ x)) := by
  have : NeZero N := ⟨by omega⟩
  let b := Module.finBasis ℂ (SpecialLinear.sl (Fin N) ℂ)
  have h := AffineLaurent.seriesOperator_commutator_loop (slRep hN w)
    (isSmoothModule_slRep hN w) (exists_sugawaraOperator_apply_eq_zero hN w)
    (fun k f x => AffineLaurent.sugawara_commutator_loop SpecialLinear.traceForm_nondegenerate
      b (slRep hN w) (isSmoothModule_slRep hN w) (SpecialLinear.sum_lie_lie_dualBasis_trace b)
      (by exact_mod_cast (show K + N ≠ 0 by omega)) k f x)
    (single (-1) 1 * ℓ) f x
  rw [show ℓ * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ f) =
    single (-1) 1 * ℓ * LaurentSeries.eulerDerivation ℂ f by ring]
  simp only [fieldOperator, neg_mul, mul_neg]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans (neg_neg _))
  abel

/-- **The connection operator brackets tuples of loops to those of the derivatives along the
fields.** -/
theorem connectionOperator_tupleAction_sub [DecidableEq (PointIndex S m)]
    (ℓ σ f : PointIndex S m → LaurentSeries ℂ) (x : SpecialLinear.sl (Fin N) ℂ) :
    connectionOperator hN l ℓ σ * tupleAction (fun i => slRep hN (pointWeight hN l i)) f x -
        tupleAction (fun i => slRep hN (pointWeight hN l i)) f x * connectionOperator hN l ℓ σ =
      tupleAction (fun i => slRep hN (pointWeight hN l i))
        (fun i => ℓ i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (f i))) x := by
  have hM : motionOperator hN l ℓ * tupleAction (fun i => slRep hN (pointWeight hN l i)) f x -
        tupleAction (fun i => slRep hN (pointWeight hN l i)) f x * motionOperator hN l ℓ =
      tupleAction (fun i => slRep hN (pointWeight hN l i))
        (fun i => ℓ i * (single (-1) 1 * LaurentSeries.eulerDerivation ℂ (f i))) x := by
    have h : motionOperator hN l ℓ = tupleOperator (fun i => slModule hN (pointWeight hN l i))
        (fun i => fieldOperator hN (pointWeight hN l i) (ℓ i)) := by
      rw [motionOperator_eq_neg_tupleOperator, ← map_neg]
      rfl
    rw [h, ← tupleOperator_loop, tupleOperator_commutator, ← tupleOperator_loop]
    exact congrArg _ (funext fun i => fieldOperator_loop_sub _ (ℓ i) (f i) x)
  rw [connectionOperator, ← hM, add_mul, mul_add]
  simp only [← Module.End.one_eq_id, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

end FarTopology.ConformalBlocks

end
