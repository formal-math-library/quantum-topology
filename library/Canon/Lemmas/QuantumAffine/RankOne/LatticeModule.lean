import Canon.Lemmas.QuantumAffine.RankOne.Lattice
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# The relations of the quantum loop algebra of `sl₂` on the lattice

The currents and Cartan eigenvalues of the rank-one modules, as operators of the lattice
`subsetAlgebra c` and multiplications by its elements, with the relations of the quantum loop
algebra of `sl₂` at level zero.
-/

namespace QuantumAffine.RankOne

variable (k O K ι : Type*) [Field k] [CommRing O] [Algebra k O] [Field K] [Algebra O K]

/-- A parameter `q` that is not `0` and unit points of `O` that are distinct in the field `K`. -/
structure Configuration where
  /-- The parameter. -/
  q : k
  q_ne_zero : q ≠ 0
  /-- The points. -/
  point : ι → Oˣ
  point_injective : Function.Injective fun j => algebraMap O K (point j : O)

variable {k O K ι} [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K] (D : Configuration k O K ι)

namespace Configuration

/-- The points in the field. -/
def node (j : ι) : K := algebraMap O K (D.point j : O)

/-- The parameter in the field. -/
def param : K := algebraMap k K D.q

omit [Fintype ι] [DecidableEq ι] [FaithfulSMul O K] [Algebra k O] [Nontrivial O] [Algebra k K]
  [IsScalarTower k O K] in
/-- The points are distinct in the field. -/
theorem node_injective : Function.Injective D.node :=
  D.point_injective

omit [Fintype ι] [DecidableEq ι] [IsScalarTower k O K] [Algebra k K] [FaithfulSMul O K]
  [Algebra k O] [Nontrivial O] in
/-- The points are nonzero in the field. -/
theorem node_ne_zero (j : ι) : D.node j ≠ 0 :=
  ((D.point j).isUnit.map (algebraMap O K)).ne_zero

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [IsScalarTower k O K] [FaithfulSMul O K]
  [Algebra k O] in
/-- The parameter is nonzero in the field. -/
theorem param_ne_zero : D.param ≠ 0 :=
  (_root_.map_ne_zero _).2 D.q_ne_zero

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [IsScalarTower k O K] [FaithfulSMul O K]
  [Algebra k O] in
/-- The parameter in the field, folded. -/
theorem algebraMap_q : algebraMap k K D.q = D.param :=
  rfl

/-- The lattice. -/
abbrev Lattice : Type _ := subsetAlgebra D.point

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k O] [Algebra k K]
  [IsScalarTower k O K] in
/-- Lattice elements with the same values in the field are equal. -/
theorem ext_toField {g g' : D.Lattice}
    (h : toField K (g : Finset ι → O) = toField K (g' : Finset ι → O)) : g = g' :=
  Subtype.ext <| funext fun T => FaithfulSMul.algebraMap_injective O K (congrFun h T)

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K] [Algebra k O] in
/-- `toField` turns the product of the lattice into the pointwise product. -/
theorem toField_mul (g g' : D.Lattice) (T : Finset ι) :
    toField K ((g * g' : D.Lattice) : Finset ι → O) T =
      toField K (g : Finset ι → O) T * toField K (g' : Finset ι → O) T := by
  simp

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [FaithfulSMul O K] in
/-- Scalars of `k` come out of `toField`. -/
theorem toField_scalar_smul (a : k) (g : D.Lattice) (T : Finset ι) :
    toField K ((algebraMap k O a • g : D.Lattice) : Finset ι → O) T =
      algebraMap k K a * toField K (g : Finset ι → O) T := by
  rw [Subalgebra.coe_smul, map_smul, Pi.smul_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

omit [Fintype ι] [DecidableEq ι] [Nontrivial O] [Algebra k K] [IsScalarTower k O K]
  [FaithfulSMul O K] [Algebra k O] in
/-- Natural numbers come out of `toField`. -/
theorem toField_natCast_smul (N : ℕ) (g : D.Lattice) (T : Finset ι) :
    toField K (((N : O) • g : D.Lattice) : Finset ι → O) T =
      N * toField K (g : Finset ι → O) T := by
  simp

/-- The mode `m` of `x⁻` on an element of the lattice. -/
noncomputable def lowerFun (m : ℤ) (g : D.Lattice) : D.Lattice :=
  ⟨(exists_mem_lowering D.point D.point_injective D.q_ne_zero m g.2).choose,
    (exists_mem_lowering D.point D.point_injective D.q_ne_zero m g.2).choose_spec.1⟩

omit [FaithfulSMul O K] in
/-- The values of `lowerFun`. -/
theorem toField_lowerFun (m : ℤ) (g : D.Lattice) :
    toField K (D.lowerFun m g : Finset ι → O) =
      lowering D.node D.param m (toField K (g : Finset ι → O)) :=
  (exists_mem_lowering D.point D.point_injective D.q_ne_zero m g.2).choose_spec.2

/-- The mode `m` of `x⁻` on the lattice. -/
noncomputable def lowerOp (m : ℤ) : Module.End O D.Lattice where
  toFun := D.lowerFun m
  map_add' g g' := D.ext_toField <| by
    simp only [Subalgebra.coe_add, map_add, toField_lowerFun]
  map_smul' a g := D.ext_toField <| by
    simp only [RingHom.id_apply, Subalgebra.coe_smul, map_smul, toField_lowerFun,
      LinearMap.map_smul_of_tower]

/-- The mode `m` of `x⁺` on an element of the lattice. -/
noncomputable def raiseFun (m : ℤ) (g : D.Lattice) : D.Lattice :=
  ⟨(exists_mem_raising D.point D.point_injective D.q_ne_zero m g.2).choose,
    (exists_mem_raising D.point D.point_injective D.q_ne_zero m g.2).choose_spec.1⟩

omit [FaithfulSMul O K] in
/-- The values of `raiseFun`. -/
theorem toField_raiseFun (m : ℤ) (g : D.Lattice) :
    toField K (D.raiseFun m g : Finset ι → O) =
      raising D.node D.param m (toField K (g : Finset ι → O)) :=
  (exists_mem_raising D.point D.point_injective D.q_ne_zero m g.2).choose_spec.2

/-- The mode `m` of `x⁺` on the lattice. -/
noncomputable def raiseOp (m : ℤ) : Module.End O D.Lattice where
  toFun := D.raiseFun m
  map_add' g g' := D.ext_toField <| by
    simp only [Subalgebra.coe_add, map_add, toField_raiseFun]
  map_smul' a g := D.ext_toField <| by
    simp only [RingHom.id_apply, Subalgebra.coe_smul, map_smul, toField_raiseFun,
      LinearMap.map_smul_of_tower]

/-- The values of `lowerOp`. -/
theorem toField_lowerOp (m : ℤ) (g : D.Lattice) :
    toField K (D.lowerOp m g : Finset ι → O) =
      lowering D.node D.param m (toField K (g : Finset ι → O)) :=
  D.toField_lowerFun m g

/-- The values of `raiseOp`. -/
theorem toField_raiseOp (m : ℤ) (g : D.Lattice) :
    toField K (D.raiseOp m g : Finset ι → O) =
      raising D.node D.param m (toField K (g : Finset ι → O)) :=
  D.toField_raiseFun m g

/-- The eigenvalue of `k` as an element of the lattice. -/
noncomputable def weightElt : D.Lattice :=
  ⟨fun T => algebraMap k O (D.q ^ Tᶜ.card * D.q⁻¹ ^ T.card),
    exists_of_layers _ _ (fun l =>
      algebraMap O _ (algebraMap k O (D.q ^ (Fintype.card ι - l) * D.q⁻¹ ^ l)))
      fun T => by simp [Finset.card_compl]⟩

/-- The eigenvalue of `k⁻¹` as an element of the lattice. -/
noncomputable def weightInvElt : D.Lattice :=
  ⟨fun T => algebraMap k O (D.q⁻¹ ^ Tᶜ.card * D.q ^ T.card),
    exists_of_layers _ _ (fun l =>
      algebraMap O _ (algebraMap k O (D.q⁻¹ ^ (Fintype.card ι - l) * D.q ^ l)))
      fun T => by simp [Finset.card_compl]⟩

/-- The eigenvalue of `h M` as an element of the lattice. -/
noncomputable def imagElt (M : ℤ) : D.Lattice :=
  algebraMap k O ((M * (D.q - D.q⁻¹))⁻¹ * (1 - (D.q ^ 2) ^ (-M))) •
      ⟨_, compl_mem _ (powerSum_mem D.point D.point_injective M)⟩ +
    algebraMap k O ((M * (D.q - D.q⁻¹))⁻¹ * (1 - (D.q ^ 2) ^ M)) •
      ⟨_, powerSum_mem D.point D.point_injective M⟩

/-- The eigenvalue of the commutator of `x⁺` and `x⁻` in total mode `N`. -/
noncomputable def commutatorElt (N : ℤ) : D.Lattice :=
  D.raiseOp N (D.lowerOp 0 1) - D.lowerOp 0 (D.raiseOp N 1)

/-- The coefficients of the series `φ⁺`. -/
noncomputable def plusElt (N : ℕ) : D.Lattice :=
  if N = 0 then D.weightElt else algebraMap k O (D.q - D.q⁻¹) • D.commutatorElt N

/-- The coefficients of the series `φ⁻`, in powers of `u⁻¹`. -/
noncomputable def minusElt (N : ℕ) : D.Lattice :=
  if N = 0 then D.weightInvElt else -algebraMap k O (D.q - D.q⁻¹) • D.commutatorElt (-N)

omit [IsScalarTower k O K] [FaithfulSMul O K] [Nontrivial O] [Algebra k O] in
/-- The weight at a set in terms of cardinalities. -/
theorem weightValue_param (T : Finset ι) :
    weightValue D.param T = D.param ^ Tᶜ.card * D.param⁻¹ ^ T.card := by
  rw [weightValue, ← Finset.prod_compl_mul_prod T]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr => if_neg (Finset.mem_compl.1 hr)
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun r hr => if_pos hr

omit [Nontrivial O] [FaithfulSMul O K] in
/-- The values of `weightElt`. -/
theorem toField_weightElt :
    toField K (D.weightElt : Finset ι → O) = weightValue D.param := by
  funext T
  rw [toField_apply, weightValue_param]
  show algebraMap O K (algebraMap k O _) = _
  rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow, map_pow, map_inv₀, param]

omit [Nontrivial O] [FaithfulSMul O K] in
/-- The values of `weightInvElt`. -/
theorem toField_weightInvElt :
    toField K (D.weightInvElt : Finset ι → O) = fun T => (weightValue D.param T)⁻¹ := by
  funext T
  rw [toField_apply, weightValue_param, mul_inv, ← inv_pow, ← inv_pow, inv_inv]
  show algebraMap O K (algebraMap k O _) = _
  rw [← IsScalarTower.algebraMap_apply, map_mul, map_pow, map_pow, map_inv₀, param]

/-- The values of `imagElt`. -/
theorem toField_imagElt (M : ℤ) (T : Finset ι) :
    toField K (D.imagElt M : Finset ι → O) T =
      (∑ r, (D.node r ^ M - zeroPoint D.node D.param T r ^ M)) /
        ((M : K) * (D.param - D.param⁻¹)) := by
  have hz : ∀ r, algebraMap O K ((D.point r ^ M : Oˣ) : O) = D.node r ^ M := fun r =>
    (congrArg Units.val (map_zpow (Units.map (algebraMap O K : O →* K)) (D.point r) M)).trans
      (Units.val_zpow_eq_zpow_val _ M)
  simp only [imagElt, Subalgebra.coe_add, Subalgebra.coe_smul, toField_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, map_add, map_mul, map_sum, hz, ← IsScalarTower.algebraMap_apply,
    map_sub, map_one, map_inv₀, map_intCast, map_zpow₀, map_pow, algebraMap_q]
  rw [← Finset.sum_compl_add_sum T, div_eq_inv_mul, mul_add, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [zeroPoint, if_neg (Finset.mem_compl.1 hr), mul_zpow, inv_pow, inv_zpow', mul_inv]
    ring
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [zeroPoint, if_pos hr, mul_zpow, mul_inv]
    ring

/-- The commutator of `x⁺ a` and `x⁻ b` is multiplication by a function of `a + b`. -/
theorem toField_commutator (a b : ℤ) (g : D.Lattice) :
    toField K ((D.raiseOp a (D.lowerOp b g) - D.lowerOp b (D.raiseOp a g) : D.Lattice) :
      Finset ι → O) = fun T => commutatorValue D.node D.param (a + b) T *
        toField K (g : Finset ι → O) T := by
  funext T
  rw [Subalgebra.coe_sub, map_sub, Pi.sub_apply, toField_raiseOp, toField_lowerOp,
    toField_lowerOp, toField_raiseOp]
  exact raising_lowering_commutator D.node_injective D.node_ne_zero D.param_ne_zero a b _ T

/-- The values of `commutatorElt`. -/
theorem toField_commutatorElt (N : ℤ) :
    toField K (D.commutatorElt N : Finset ι → O) = commutatorValue D.node D.param N := by
  funext T
  rw [commutatorElt, toField_commutator]
  simp

/-- The commutator relation of the currents. -/
theorem raiseOp_lowerOp_commutator (a b : ℤ) :
    D.raiseOp a * D.lowerOp b - D.lowerOp b * D.raiseOp a =
      LinearMap.mulLeft O (D.commutatorElt (a + b)) := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, toField_commutator,
    LinearMap.mulLeft_apply, toField_mul, toField_commutatorElt]

/-- The exchange relation of `x⁻`. -/
theorem lowerOp_exchange (n m : ℤ) :
    D.lowerOp (n + 1) * D.lowerOp m -
        algebraMap k O (D.q⁻¹ ^ 2) • (D.lowerOp m * D.lowerOp (n + 1)) =
      algebraMap k O (D.q⁻¹ ^ 2) • (D.lowerOp n * D.lowerOp (m + 1)) -
        D.lowerOp (m + 1) * D.lowerOp n := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  have h := congrFun (LinearMap.congr_fun (lowering_exchange D.node_injective D.node_ne_zero
    D.param_ne_zero n m) (toField K (g : Finset ι → O))) T
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply,
    Pi.smul_apply, Subalgebra.coe_sub, Subalgebra.coe_smul, map_sub, map_smul,
    toField_lowerOp, algebra_compatible_smul K (algebraMap k O (D.q⁻¹ ^ 2))] at h ⊢
  rw [← IsScalarTower.algebraMap_apply, map_pow, map_inv₀]
  exact h

/-- The exchange relation of `x⁺`. -/
theorem raiseOp_exchange (n m : ℤ) :
    D.raiseOp (n + 1) * D.raiseOp m -
        algebraMap k O (D.q ^ 2) • (D.raiseOp m * D.raiseOp (n + 1)) =
      algebraMap k O (D.q ^ 2) • (D.raiseOp n * D.raiseOp (m + 1)) -
        D.raiseOp (m + 1) * D.raiseOp n := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  have h := congrFun (LinearMap.congr_fun (raising_exchange D.node_injective D.node_ne_zero
    D.param_ne_zero n m) (toField K (g : Finset ι → O))) T
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Pi.sub_apply,
    Pi.smul_apply, Subalgebra.coe_sub, Subalgebra.coe_smul, map_sub, map_smul,
    toField_raiseOp, algebra_compatible_smul K (algebraMap k O (D.q ^ 2))] at h ⊢
  rw [← IsScalarTower.algebraMap_apply, map_pow]
  exact h

omit [Nontrivial O] [IsScalarTower k O K] [FaithfulSMul O K] [Algebra k O] in
/-- Removing a point from the set multiplies the weight by `q²`. -/
theorem weightValue_erase {T : Finset ι} {j : ι} (hj : j ∈ T) :
    weightValue D.param (T.erase j) = D.param ^ 2 * weightValue D.param T := by
  rw [weightValue, weightValue, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase (f := fun r => if r ∈ T then D.param⁻¹ else D.param) _
      (Finset.mem_univ j), if_pos hj, if_neg (Finset.notMem_erase j T), ← mul_assoc]
  congr 1
  · have := D.param_ne_zero
    field_simp
  · exact Finset.prod_congr rfl fun r hr => by
      simp [Finset.mem_erase, (Finset.mem_erase.1 hr).1]

/-- `k` conjugates `x⁻` by `q⁻²`. -/
theorem weightElt_mul_lowerOp (m : ℤ) :
    LinearMap.mulLeft O D.weightElt * D.lowerOp m =
      algebraMap k O (D.q⁻¹ ^ 2) • (D.lowerOp m * LinearMap.mulLeft O D.weightElt) := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, toField_mul,
    toField_scalar_smul, toField_lowerOp, lowering_apply, toField_weightElt, Finset.mul_sum]
  simp only [map_pow, map_inv₀, algebraMap_q]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [weightValue_erase D hj]
  have := D.param_ne_zero
  field_simp

/-- `k` conjugates `x⁺` by `q²`. -/
theorem weightElt_mul_raiseOp (m : ℤ) :
    LinearMap.mulLeft O D.weightElt * D.raiseOp m =
      algebraMap k O (D.q ^ 2) • (D.raiseOp m * LinearMap.mulLeft O D.weightElt) := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  simp only [LinearMap.smul_apply, Module.End.mul_apply, LinearMap.mulLeft_apply, toField_mul,
    toField_scalar_smul, toField_raiseOp, raising_apply, toField_weightElt, Finset.mul_sum]
  simp only [map_pow, algebraMap_q]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := weightValue_erase D (T := insert j T) (Finset.mem_insert_self j T)
  rw [Finset.erase_insert (Finset.mem_compl.1 hj)] at h
  rw [h]
  ring

omit [Nontrivial O] in
/-- `k` is inverted by `k⁻¹`. -/
theorem weightElt_mul_weightInvElt : D.weightElt * D.weightInvElt = 1 := by
  refine D.ext_toField (funext fun T => ?_)
  rw [toField_mul, toField_weightElt, toField_weightInvElt]
  have : weightValue D.param T ≠ 0 := by
    rw [weightValue_param]; exact mul_ne_zero (pow_ne_zero _ D.param_ne_zero)
      (pow_ne_zero _ (inv_ne_zero D.param_ne_zero))
  simp [this]

omit [Nontrivial O] [IsScalarTower k O K] [FaithfulSMul O K] [Algebra k O] in
/-- The power sums of zeros change by one term when a point leaves the set. -/
theorem sum_zpow_erase {T : Finset ι} {j : ι} (hj : j ∈ T) (M : ℤ) :
    ∑ r, (D.node r ^ M - zeroPoint D.node D.param T r ^ M) -
        ∑ r, (D.node r ^ M - zeroPoint D.node D.param (T.erase j) r ^ M) =
      -(((D.param ^ 2) ^ M - (D.param⁻¹ ^ 2) ^ M) * D.node j ^ M) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [zeroPoint, zeroPoint, if_pos hj, if_neg (Finset.notMem_erase j T), mul_zpow, mul_zpow]
    ring
  · intro r _ hr
    simp [zeroPoint, Finset.mem_erase, hr]
  · simp

/-- `h M` shifts the modes of `x⁻`. -/
theorem imagElt_commutator_lowerOp (M m : ℤ) :
    LinearMap.mulLeft O (D.imagElt M) * D.lowerOp m -
        D.lowerOp m * LinearMap.mulLeft O (D.imagElt M) =
      -algebraMap k O (((D.q ^ 2) ^ M - (D.q⁻¹ ^ 2) ^ M) / (M * (D.q - D.q⁻¹))) •
        D.lowerOp (m + M) := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.mulLeft_apply, toField_mul, Subalgebra.coe_sub, map_sub, Pi.sub_apply,
    toField_lowerOp, lowering_apply, toField_imagElt, Finset.mul_sum, neg_smul, Subalgebra.coe_neg,
    map_neg, Pi.neg_apply, toField_scalar_smul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  simp only [map_div₀, map_mul, map_sub, map_zpow₀, map_pow, map_inv₀, map_intCast, algebraMap_q]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [zpow_add₀ (D.node_ne_zero j)]
  rw [Finset.sum_congr rfl fun r _ => rfl, div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  linear_combination ((M : K) * (D.param - D.param⁻¹))⁻¹ * D.node j ^ m *
    edgeCoeff D.node D.param (T.erase j) j * toField K (g : Finset ι → O) (T.erase j) *
      sum_zpow_erase D hj M

/-- `h M` shifts the modes of `x⁺`. -/
theorem imagElt_commutator_raiseOp (M m : ℤ) :
    LinearMap.mulLeft O (D.imagElt M) * D.raiseOp m -
        D.raiseOp m * LinearMap.mulLeft O (D.imagElt M) =
      algebraMap k O (((D.q ^ 2) ^ M - (D.q⁻¹ ^ 2) ^ M) / (M * (D.q - D.q⁻¹))) •
        D.raiseOp (m + M) := by
  refine LinearMap.ext fun g => D.ext_toField (funext fun T => ?_)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    LinearMap.mulLeft_apply, toField_mul, Subalgebra.coe_sub, map_sub, Pi.sub_apply,
    toField_raiseOp, raising_apply, toField_imagElt, Finset.mul_sum, toField_scalar_smul,
    ← Finset.sum_sub_distrib]
  simp only [map_div₀, map_mul, map_sub, map_zpow₀, map_pow, map_inv₀, map_intCast, algebraMap_q]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := sum_zpow_erase D (T := insert j T) (Finset.mem_insert_self j T) M
  rw [Finset.erase_insert (Finset.mem_compl.1 hj)] at h
  rw [zpow_add₀ (D.node_ne_zero j), div_eq_inv_mul, div_eq_inv_mul, div_eq_inv_mul]
  linear_combination -(((M : K) * (D.param - D.param⁻¹))⁻¹ * D.node j ^ m *
    edgeCoeff D.node D.param⁻¹ (Tᶜ.erase j) j * toField K (g : Finset ι → O) (insert j T)) * h

variable [CharZero K] (hq : D.q - D.q⁻¹ ≠ 0)

include hq in
/-- The values of `plusElt` are the coefficients of `plusSeries`. -/
theorem toField_plusElt (N : ℕ) (T : Finset ι) :
    toField K (D.plusElt N : Finset ι → O) T =
      PowerSeries.coeff N (plusSeries D.node D.param T) := by
  have hp : D.param - D.param⁻¹ ≠ 0 := by
    rw [param, ← map_inv₀, ← map_sub]; exact (_root_.map_ne_zero _).2 hq
  rw [plusElt]
  split_ifs with hN
  · subst hN
    rw [toField_weightElt, plusSeries, PowerSeries.coeff_C_mul,
      coeff_ratioSeries D.node_injective D.node_ne_zero]
    simp
  · rw [Subalgebra.coe_smul, map_smul, Pi.smul_apply, toField_commutatorElt,
      coeff_plusSeries D.node_injective D.node_ne_zero D.param_ne_zero hp hN, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, map_sub, map_inv₀, algebraMap_q]

include hq in
/-- The values of `minusElt` are the coefficients of `minusSeries`. -/
theorem toField_minusElt (N : ℕ) (T : Finset ι) :
    toField K (D.minusElt N : Finset ι → O) T =
      PowerSeries.coeff N (minusSeries D.node D.param T) := by
  have hp : D.param - D.param⁻¹ ≠ 0 := by
    rw [param, ← map_inv₀, ← map_sub]; exact (_root_.map_ne_zero _).2 hq
  rw [minusElt]
  split_ifs with hN
  · subst hN
    rw [toField_weightInvElt, minusSeries, PowerSeries.coeff_C_mul,
      coeff_ratioSeries (x := fun r => (D.node r)⁻¹)
        (inv_injective.comp D.node_injective) (fun j => inv_ne_zero (D.node_ne_zero j))]
    simp
  · rw [Subalgebra.coe_smul, map_smul, Pi.smul_apply, toField_commutatorElt,
      coeff_minusSeries D.node_injective D.node_ne_zero D.param_ne_zero hp hN, Algebra.smul_def,
      map_neg, ← IsScalarTower.algebraMap_apply, map_sub, map_inv₀, algebraMap_q]

include hq in
omit [CharZero K] in
/-- At total mode zero the commutator is `(k - k⁻¹) / (q - q⁻¹)`. -/
theorem smul_commutatorElt_zero :
    algebraMap k O (D.q - D.q⁻¹) • D.commutatorElt 0 = D.weightElt - D.weightInvElt := by
  have hp : D.param - D.param⁻¹ ≠ 0 := by
    rw [param, ← map_inv₀, ← map_sub]; exact (_root_.map_ne_zero _).2 hq
  refine D.ext_toField (funext fun T => ?_)
  rw [Subalgebra.coe_smul, map_smul, Pi.smul_apply, toField_commutatorElt,
    commutatorValue_zero D.node_injective D.node_ne_zero D.param_ne_zero hp, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply, map_sub, map_inv₀, algebraMap_q, mul_div_cancel₀ _ hp,
    Subalgebra.coe_sub, map_sub, Pi.sub_apply, toField_weightElt, toField_weightInvElt]

include hq in
/-- `φ⁺` is `k` times the exponential of the `h l`, coefficient by coefficient. -/
theorem natCast_smul_plusElt (N : ℕ) :
    (N : O) • D.plusElt N = ∑ t ∈ Finset.range N,
      algebraMap k O ((D.q - D.q⁻¹) * (t + 1 : ℕ)) •
        (D.imagElt (t + 1 : ℕ) * D.plusElt (N - 1 - t)) := by
  have hp : D.param - D.param⁻¹ ≠ 0 := by
    rw [param, ← map_inv₀, ← map_sub]; exact (_root_.map_ne_zero _).2 hq
  refine D.ext_toField (funext fun T => ?_)
  have hd := congrArg (PowerSeries.coeff N)
    (X_mul_derivative_ratioSeries D.node (zeroPoint D.node D.param T))
  have hd' : (N : K) * PowerSeries.coeff N (plusSeries D.node D.param T) =
      ∑ t ∈ Finset.range N, (∑ r, (D.node r ^ (t + 1) -
        zeroPoint D.node D.param T r ^ (t + 1))) *
          PowerSeries.coeff (N - 1 - t) (plusSeries D.node D.param T) := by
    rw [mul_comm (ratioSeries _ _) _] at hd
    simp only [plusSeries, PowerSeries.coeff_C_mul]
    rcases N with _ | M
    · simp
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hd
    simp only [PowerSeries.coeff_mk, pow_zero, sub_self, Finset.sum_const_zero, zero_mul,
      add_zero] at hd
    rw [Nat.cast_add_one, mul_left_comm, mul_comm ((M : K) + 1), hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show M + 1 - (t + 1) = M + 1 - 1 - t by omega]
    ring
  simp only [toField_natCast_smul, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_apply,
    toField_scalar_smul, toField_mul, toField_plusElt D hq, toField_imagElt,
    Int.cast_natCast, zpow_natCast]
  simp only [map_natCast, map_mul, map_sub, map_inv₀, algebraMap_q]
  rw [hd']
  refine Finset.sum_congr rfl fun t _ => ?_
  have : ((t + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  generalize D.param - D.param⁻¹ = w at hp ⊢
  field_simp

include hq in
/-- `φ⁻` is `k⁻¹` times the exponential of the `-h (-l)`, coefficient by coefficient. -/
theorem natCast_smul_minusElt (N : ℕ) :
    (N : O) • D.minusElt N = -∑ t ∈ Finset.range N,
      algebraMap k O ((D.q - D.q⁻¹) * (t + 1 : ℕ)) •
        (D.imagElt (-(t + 1 : ℕ)) * D.minusElt (N - 1 - t)) := by
  have hp : D.param - D.param⁻¹ ≠ 0 := by
    rw [param, ← map_inv₀, ← map_sub]; exact (_root_.map_ne_zero _).2 hq
  refine D.ext_toField (funext fun T => ?_)
  have hd := congrArg (PowerSeries.coeff N)
    (X_mul_derivative_ratioSeries (fun r => (D.node r)⁻¹)
      fun r => (zeroPoint D.node D.param T r)⁻¹)
  have hd' : (N : K) * PowerSeries.coeff N (minusSeries D.node D.param T) =
      ∑ t ∈ Finset.range N, (∑ r, ((D.node r)⁻¹ ^ (t + 1) -
        (zeroPoint D.node D.param T r)⁻¹ ^ (t + 1))) *
          PowerSeries.coeff (N - 1 - t) (minusSeries D.node D.param T) := by
    rw [mul_comm (ratioSeries _ _) _] at hd
    simp only [minusSeries, PowerSeries.coeff_C_mul]
    rcases N with _ | M
    · simp
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at hd
    simp only [PowerSeries.coeff_mk, pow_zero, sub_self, Finset.sum_const_zero, zero_mul,
      add_zero] at hd
    rw [Nat.cast_add_one, mul_left_comm, mul_comm ((M : K) + 1), hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show M + 1 - (t + 1) = M + 1 - 1 - t by omega]
    ring
  simp only [toField_natCast_smul, Subalgebra.coe_neg, map_neg, Pi.neg_apply,
    AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_apply, toField_scalar_smul, toField_mul,
    toField_minusElt D hq, toField_imagElt, Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast]
  simp only [map_natCast, map_mul, map_sub, map_inv₀, algebraMap_q]
  rw [hd', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : ((t + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [inv_pow]
  generalize D.param - D.param⁻¹ = w at hp ⊢
  field_simp

end Configuration

end QuantumAffine.RankOne
