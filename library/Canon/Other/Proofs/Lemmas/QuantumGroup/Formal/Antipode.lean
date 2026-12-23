import Canon.Other.Proofs.Lemmas.Algebra.SeriesEndomorphisms
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.UniversalInvariant

/-!
# The antipode of the formal quantum group

The antipode satisfies its axiom with the comultiplication already on series over the symbols,
and for a symmetrised Cartan matrix it maps the relations into the relations, so it passes to
`U_ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.convolveRight_comul`, `convolveLeft_comul`: the antipode axiom.
* `Canon.FormalQuantumGroup.antipodeSeries_mem`: the antipode descends to `U_ℏ`.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon

/-- Factors that commute up to scalars leave an iterated q-commutator up to a scalar. -/
theorem qCommIter_mul_of_qCommute {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]
    (p : Rˣ) (a : ℤ) {x y u v : B} {α β : R} (huv : Commute u v)
    (hxu : x * u = α • (u * x)) (hxv : x * v = β • (v * x)) (hyu : y * u = β • (u * y))
    (m : ℕ) :
    ∃ c : R, qCommIter p a (u * x) (v * y) m = c • (u ^ m * v * qCommIter p a x y m) := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    have hQ : ∀ l, qCommIter p a x y l * u = (α ^ l * β) • (u * qCommIter p a x y l)
        := fun l ↦ by
      induction l with
      | zero => simpa using hyu
      | succ l hl =>
        rw [qCommIter_succ, sub_mul, smul_mul_assoc, mul_assoc x, hl, mul_smul_comm, ← mul_assoc,
          hxu, mul_assoc (qCommIter p a x y l), hxu, mul_smul_comm, ← mul_assoc, hl, mul_sub,
          mul_smul_comm]
        simp only [smul_mul_assoc, smul_smul, mul_assoc, pow_succ, smul_sub]
        congr 2 <;> ring
    have hx : ∀ l, x * (u ^ l * v) = (α ^ l * β) • (u ^ l * v * x) := fun l ↦ by
      induction l with
      | zero => simpa using hxv
      | succ l hl =>
        rw [pow_succ', mul_assoc u, ← mul_assoc x u, hxu, smul_mul_assoc, mul_assoc u x, hl]
        simp only [mul_smul_comm, smul_smul, mul_assoc, pow_succ']
    have hU : Commute u (u ^ m * v) := (Commute.self_pow u m).mul_right huv
    have h₁ : u * x * (u ^ m * v * qCommIter p a x y m) =
        (α ^ m * β) • (u ^ (m + 1) * v * (x * qCommIter p a x y m)) := by
      rw [mul_assoc u x, ← mul_assoc x, hx, smul_mul_assoc, mul_smul_comm, pow_succ']
      simp only [mul_assoc]
    have h₂ : u ^ m * v * qCommIter p a x y m * (u * x) =
        (α ^ m * β) • (u ^ (m + 1) * v * (qCommIter p a x y m * x)) := by
      rw [← mul_assoc, mul_assoc (u ^ m * v), hQ, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
        ← hU.eq, pow_succ']
      simp only [mul_assoc]
    refine ⟨c * (α ^ m * β), ?_⟩
    rw [qCommIter_succ, hc, mul_smul_comm, smul_mul_assoc, h₁, h₂, qCommIter_succ, mul_sub,
      mul_smul_comm]
    simp only [smul_sub, smul_smul]
    congr 2; ring

namespace FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ)

/-- The antipode on the series over the symbols, as an antihomomorphism. -/
def antipodeSeries : PowerSeries (Free I k) →ₐ[k] (PowerSeries (Free I k))ᵐᵒᵖ :=
  HAdic.unopSeriesHom.comp (HAdic.extend (antipode d))

/-- `exp (ℏ y)` read in the opposite algebra. -/
theorem unop_expSeries {A : Type*} [Ring A] [Algebra k A] (y : A) :
    (HAdic.unopSeriesHom (k := k) (expSeries (k := k) (op y))).unop = expSeries (k := k) y := by
  ext N
  simp [HAdic.coeff_unop_unopSeriesHom, expSeries]

/-- The extended antipode on a constant series. -/
theorem antipodeSeries_C (x : Free I k) :
    antipodeSeries d (PowerSeries.C x) = HAdic.unopSeriesHom (k := k) (antipode d x) := by
  rw [antipodeSeries, AlgHom.comp_apply, HAdic.extend_apply_C]

omit [Algebra ℚ k] in
/-- A series read in the opposite algebra and back. -/
theorem unop_unopSeriesHom_opSeries (u : PowerSeries (Free I k)) :
    (HAdic.unopSeriesHom (k := k) (opSeries u)).unop = u := by
  ext N
  simp [HAdic.coeff_unop_unopSeriesHom, opSeries]

/-- `S (H i) = -H i`. -/
theorem antipodeSeries_H (i : I) :
    (antipodeSeries d (PowerSeries.C (freeH i))).unop = -PowerSeries.C (freeH i) := by
  rw [antipodeSeries_C]
  simp [antipode, freeH, unop_unopSeriesHom_opSeries]

/-- `S (E i) = -(K i)⁻¹ E i`. -/
theorem antipodeSeries_E (i : I) :
    (antipodeSeries d (PowerSeries.C (freeE i))).unop =
      -(kSeries d i (-freeH i) * PowerSeries.C (freeE i)) := by
  rw [antipodeSeries_C]
  simp [antipode, freeE, unop_unopSeriesHom_opSeries]

/-- `S (F i) = -F i K i`. -/
theorem antipodeSeries_F (i : I) :
    (antipodeSeries d (PowerSeries.C (freeF i))).unop =
      -(PowerSeries.C (freeF i) * kSeries d i (freeH i)) := by
  rw [antipodeSeries_C]
  simp [antipode, freeF, unop_unopSeriesHom_opSeries]

/-- The antipode of `H i` is constant. -/
theorem antipode_freeH_eq_C (i : I) :
    antipode d (freeH i) = PowerSeries.C (op (-freeH i)) := by
  ext N : 1
  simp only [antipode, freeH, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  rcases N with _ | N <;> simp [opSeries]

/-- `S (exp (c ℏ H i)) = exp (-c ℏ H i)`. -/
theorem antipodeSeries_expSeries {x y : Free I k} (h : antipode d x = PowerSeries.C (op y)) :
    (antipodeSeries d (expSeries (k := k) x)).unop = expSeries (k := k) y := by
  rw [antipodeSeries, AlgHom.comp_apply, extend_expSeries_of_apply _ h, unop_expSeries]

/-- `S K = K⁻¹` and `S K⁻¹ = K`. -/
theorem antipodeSeries_kSeries (i : I) :
    (antipodeSeries d (kSeries d i (freeH i))).unop = kSeries d i (-freeH i) ∧
      (antipodeSeries d (kSeries d i (-freeH i))).unop = kSeries d i (freeH i) := by
  constructor <;> refine antipodeSeries_expSeries d ?_
  · rw [map_smul, antipode_freeH_eq_C, smul_constant, ← op_smul]
  · rw [map_smul, map_neg, antipode_freeH_eq_C, ← map_neg, smul_constant, ← op_neg,
      ← op_smul,
      neg_neg]

section Convolution

/-- The leg maps of `z ↦ x₁ z S (x₂)`. -/
def convolveLegsRight :
    (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (Module.End k (Free I k)) :=
  tensorPowerLift
    ![(constSeries k _).comp (Algebra.lmul k (Free I k)),
      (mapAlgHom HAdic.mulRightEnd).comp (antipode d)]
    fun i j h x y ↦ by
      have key : ∀ x y, Commute ((constSeries k _).comp (Algebra.lmul k (Free I k)) x)
          ((mapAlgHom HAdic.mulRightEnd).comp (antipode d) y) := fun x y ↦
        HAdic.commute_of_coeff fun a b ↦ by
          simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
          change Commute (coeff a (PowerSeries.C _)) _
          rw [coeff_C]
          split_ifs
          exacts [HAdic.commute_lmul_mulRightEnd _ _, Commute.zero_left _]
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact key x y
      · exact (key y x).symm
      · exact absurd rfl h

/-- The leg maps of `z ↦ S (x₁) z x₂`. -/
def convolveLegsLeft :
    (⨂[k] _ : Fin 2, Free I k) →ₐ[k] PowerSeries (Module.End k (Free I k))ᵐᵒᵖ :=
  tensorPowerLift
    ![(mapAlgHom (AlgHom.op (Algebra.lmul k (Free I k)))).comp (antipode d),
      (constSeries k _).comp (AlgHom.opComm.symm (HAdic.mulRightEnd (k := k) (A := Free I k)))]
    fun i j h x y ↦ by
      have key : ∀ x y, Commute
          ((mapAlgHom (AlgHom.op (Algebra.lmul k (Free I k)))).comp (antipode d) x)
          ((constSeries k _).comp
            (AlgHom.opComm.symm (HAdic.mulRightEnd (k := k) (A := Free I k))) y) := fun x y ↦
        HAdic.commute_of_coeff fun a b ↦ by
          simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
          change Commute _ (coeff b (PowerSeries.C _))
          rw [coeff_C]
          split_ifs
          exacts [(HAdic.commute_lmul_mulRightEnd _ _).op, Commute.zero_right _]
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact key x y
      · exact (key y x).symm
      · exact absurd rfl h

/-- For a series `Σ u₁ ⊗ u₂` over the square the map `z ↦ Σ u₁ z S (u₂)`. -/
def convolveRight :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₐ[k] Module.End k (PowerSeries (Free I k)) :=
  HAdic.seriesEndAct.comp (HAdic.extend (convolveLegsRight d))

/-- For a series `Σ u₁ ⊗ u₂` over the square the map `z ↦ Σ S (u₁) z u₂`. -/
def convolveLeft :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₐ[k]
      (Module.End k (PowerSeries (Free I k)))ᵐᵒᵖ :=
  (AlgHom.op HAdic.seriesEndAct).comp (HAdic.unopSeriesHom.comp (HAdic.extend (convolveLegsLeft d)))

/-- `convolveRight` on a product of one series in each leg. -/
theorem convolveRight_legs (u v z : PowerSeries (Free I k)) :
    convolveRight d (legSeries 0 u * legSeries 1 v) z =
      u * z * (antipodeSeries d v).unop := by
  rw [map_mul, convolveRight, AlgHom.comp_apply, AlgHom.comp_apply, legSeries, legSeries,
    HAdic.extend_map_right, HAdic.extend_map_right, Module.End.mul_apply]
  have e0 : (convolveLegsRight d).comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 0) = (constSeries k _).comp (Algebra.lmul k (Free I k)) :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, convolveLegsRight, tensorPowerLift_single]; rfl
  have e1 : (convolveLegsRight d).comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 1) = (mapAlgHom HAdic.mulRightEnd).comp (antipode d) :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, convolveLegsRight, tensorPowerLift_single]; rfl
  rw [e0, e1, HAdic.extend_constSeries_comp, HAdic.extend_map_left, HAdic.seriesEndAct_lmul,
    HAdic.seriesEndAct_mulRightEnd, mul_assoc]
  rfl

/-- `convolveLeft` on a product of one series in each leg. -/
theorem convolveLeft_legs (u v z : PowerSeries (Free I k)) :
    (convolveLeft d (legSeries 0 u * legSeries 1 v)).unop z =
      (antipodeSeries d u).unop * z * v := by
  rw [map_mul, convolveLeft, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    AlgHom.comp_apply, legSeries, legSeries, HAdic.extend_map_right, HAdic.extend_map_right,
    unop_mul, Module.End.mul_apply]
  have e0 : (convolveLegsLeft d).comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 0) =
      (mapAlgHom (AlgHom.op (Algebra.lmul k (Free I k)))).comp (antipode d) :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, convolveLegsLeft, tensorPowerLift_single]; rfl
  have e1 : (convolveLegsLeft d).comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 1) =
      (constSeries k _).comp (AlgHom.opComm.symm (HAdic.mulRightEnd (k := k) (A := Free I k))) :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, convolveLegsLeft, tensorPowerLift_single]; rfl
  rw [e0, e1, HAdic.extend_constSeries_comp, HAdic.extend_map_left]
  have hl : ∀ w : PowerSeries (Free I k)ᵐᵒᵖ,
      (HAdic.unopSeriesHom (k := k) (mapAlgHom (AlgHom.op (Algebra.lmul k (Free I k))) w)).unop =
        mapAlgHom (Algebra.lmul k (Free I k)) (HAdic.unopSeriesHom (k := k) w).unop := fun w ↦ by
    ext N : 1
    simp [HAdic.coeff_unop_unopSeriesHom, mapAlgHom_apply]
  have hr : ∀ w : PowerSeries (Free I k),
      (HAdic.unopSeriesHom (k := k)
        (mapAlgHom (AlgHom.opComm.symm (HAdic.mulRightEnd (k := k) (A := Free I k))) w)).unop =
        mapAlgHom (HAdic.mulRightEnd (k := k)) (opSeries w) := fun w ↦ by
    ext N : 1
    simp [HAdic.coeff_unop_unopSeriesHom, mapAlgHom_apply, opSeries]
  simp only [AlgHom.op_apply_apply, unop_op]
  rw [hl, hr, HAdic.seriesEndAct_lmul, HAdic.seriesEndAct_mulRightEnd, unop_unopSeriesHom_opSeries]
  simp [antipodeSeries, mul_assoc]

/-- The antipode axiom `Σ x₁ S (x₂) = ε x`, which holds already for series over the
symbols. -/
theorem convolveRight_comul (x : Free I k) :
    convolveRight d (comul d x) 1 = algebraMap k _ (counit I k x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 g =>
    rcases g with i | i | i
    · change convolveRight d (comul d (freeH i)) 1 = _
      rw [show comul d (freeH i) = legSeries 0 (PowerSeries.C (freeH i)) * legSeries 1 1 +
        legSeries 0 1 * legSeries 1 (PowerSeries.C (freeH i)) by simp [comul, freeH],
        map_add, LinearMap.add_apply, convolveRight_legs, convolveRight_legs,
        antipodeSeries_H, map_one]
      simp [counit]
    · change convolveRight d (comul d (freeE i)) 1 = _
      rw [show comul d (freeE i) = legSeries 0 (PowerSeries.C (freeE i)) * legSeries 1 1 +
        legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) by
          simp [comul, freeE],
        map_add, LinearMap.add_apply, convolveRight_legs, convolveRight_legs,
        antipodeSeries_E, map_one]
      simp [counit, ← mul_assoc, kSeries, smul_neg, expSeries_mul_neg]
    · change convolveRight d (comul d (freeF i)) 1 = _
      rw [show comul d (freeF i) = legSeries 0 (PowerSeries.C (freeF i)) *
          legSeries 1 (kSeries d i (-freeH i)) +
        legSeries 0 1 * legSeries 1 (PowerSeries.C (freeF i)) by simp [comul, freeF],
        map_add, LinearMap.add_apply, convolveRight_legs, convolveRight_legs,
        antipodeSeries_F, (antipodeSeries_kSeries d i).2]
      simp [counit]
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply, hy, Algebra.algebraMap_eq_smul_one, map_smul, hx,
      map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  | add x y hx hy => simp [hx, hy]

/-- The antipode axiom `Σ S (x₁) x₂ = ε x`, which holds already for series over the
symbols. -/
theorem convolveLeft_comul (x : Free I k) :
    (convolveLeft d (comul d x)).unop 1 = algebraMap k _ (counit I k x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 g =>
    rcases g with i | i | i
    · change (convolveLeft d (comul d (freeH i))).unop 1 = _
      rw [show comul d (freeH i) = legSeries 0 (PowerSeries.C (freeH i)) * legSeries 1 1 +
        legSeries 0 1 * legSeries 1 (PowerSeries.C (freeH i)) by simp [comul, freeH],
        map_add, unop_add, LinearMap.add_apply, convolveLeft_legs, convolveLeft_legs,
        antipodeSeries_H, map_one]
      simp [counit]
    · change (convolveLeft d (comul d (freeE i))).unop 1 = _
      rw [show comul d (freeE i) = legSeries 0 (PowerSeries.C (freeE i)) * legSeries 1 1 +
        legSeries 0 (kSeries d i (freeH i)) * legSeries 1 (PowerSeries.C (freeE i)) by
          simp [comul, freeE],
        map_add, unop_add, LinearMap.add_apply, convolveLeft_legs, convolveLeft_legs,
        antipodeSeries_E, (antipodeSeries_kSeries d i).1]
      simp [counit]
    · change (convolveLeft d (comul d (freeF i))).unop 1 = _
      rw [show comul d (freeF i) = legSeries 0 (PowerSeries.C (freeF i)) *
          legSeries 1 (kSeries d i (-freeH i)) +
        legSeries 0 1 * legSeries 1 (PowerSeries.C (freeF i)) by simp [comul, freeF],
        map_add, unop_add, LinearMap.add_apply, convolveLeft_legs, convolveLeft_legs,
        antipodeSeries_F, map_one]
      simp [counit, mul_assoc, kSeries, smul_neg, expSeries_mul_neg]
  | mul x y hx hy =>
    rw [map_mul, map_mul, unop_mul, Module.End.mul_apply, hx, Algebra.algebraMap_eq_smul_one,
      map_smul, hy, map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_smul]
  | add x y hx hy => simp [hx, hy]

end Convolution

section Relations


/-- `(K - K⁻¹) / (q - q⁻¹)` is odd in the Cartan element. -/
theorem kRatio_neg {A : Type*} [Ring A] [Algebra k A] (i : I) (h : A) :
    kRatio (k := k) d i (-h) = -kRatio (k := k) d i h := by
  refine qDiff_mul_left_cancel d i ?_
  rw [mul_neg, qDiff_mul_kRatio, qDiff_mul_kRatio, neg_neg, neg_sub]

/-- The antipode fixes series of scalars. -/
theorem antipodeSeries_scalarSeries (s : PowerSeries k) :
    antipodeSeries d (scalarSeries s) = op (scalarSeries s) := by
  rw [antipodeSeries, AlgHom.comp_apply, HAdic.extend_scalarSeries]
  refine unop_injective ?_
  ext N
  simp [HAdic.coeff_unop_unopSeriesHom, scalarSeries]

/-- The antipode changes the sign of `(K - K⁻¹) / (q - q⁻¹)`. -/
theorem antipodeSeries_kRatio (i : I) :
    (antipodeSeries d (kRatio d i (freeH i))).unop = -kRatio d i (freeH i) := by
  refine qDiff_mul_left_cancel d i ?_
  rw [mul_neg, qDiff_mul_kRatio, (scalarSeries_commute (qDiff d i) _).eq]
  conv_lhs => rw [← unop_op (scalarSeries (qDiff d i)), ← antipodeSeries_scalarSeries,
    ← unop_mul, ← map_mul, qDiff_mul_kRatio, map_sub, unop_sub, (antipodeSeries_kSeries d i).1,
    (antipodeSeries_kSeries d i).2]
  rw [neg_sub]

/-- The antipode sends a Serre element to the Serre element of the images, up to sign. -/
theorem antipodeSeries_serre (a : I → I → ℤ) (x : I → PowerSeries (Free I k)) (i j : I) :
    (antipodeSeries d (serre d a x i j)).unop =
      (-1) ^ (1 - a i j).toNat * serre d a (fun l ↦ (antipodeSeries d (x l)).unop) i j := by
  simp only [serre, map_sum, map_mul, map_pow, antipodeSeries_scalarSeries, Finset.unop_sum,
    Finset.mul_sum]
  set n := (1 - a i j).toNat with hn
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' : s ≤ n := by have := Finset.mem_range.1 hs; omega
  rw [show n + 1 - 1 - s = n - s by omega, show n - (n - s) = s by omega,
    qBinom_symm _ hs']
  have e : ((-1 : PowerSeries k)) ^ (n - s) = (-1) ^ n * (-1) ^ s := by
    conv_rhs => rw [← Nat.sub_add_cancel hs', pow_add, mul_assoc, ← mul_pow]
    simp
  simp only [unop_mul, unop_pow, unop_op]
  rw [show ((-1) : PowerSeries (Free I k)) ^ n =
      scalarSeries (((-1) : PowerSeries k) ^ n) by simp]
  simp only [← map_pow (scalarSeries (k := k) (A := Free I k)),
    ← map_mul (scalarSeries (k := k) (A := Free I k))]
  rw [← (scalarSeries_commute _ _).eq, e,
    ← mul_assoc (scalarSeries (A := Free I k) ((-1) ^ n)), ← map_mul]
  simp only [mul_assoc]
  congr 2
  ring

variable {a : I → I → ℤ}

/-- The series over the symbols in the first completed tensor power of the quantum group. -/
def oneLegClass : PowerSeries (Free I k) →+* TensorPower a d 1 :=
  (tensorMk a d).toRingHom.comp (legSeries (0 : Fin 1)).toRingHom

/-- The class of a constant series. -/
theorem oneLegClass_C (x : Free I k) :
    oneLegClass d (a := a) (PowerSeries.C x) = symClass d a 0 x :=
  tensorMk_legSeries_C d a 0 x

/-- The class of an exponential. -/
theorem oneLegClass_kSeries (i : I) (x : Free I k) :
    oneLegClass d (a := a) (kSeries d i x) = expClass d a 0 i x :=
  congrArg (tensorMk a d) (legSeries_kSeries d (0 : Fin 1) i x)

/-- `E j (K i)⁻¹ = q_i ^ a_ij (K i)⁻¹ E j`. -/
theorem mul_expClass'_E (i j : I) :
    symClass d a (0 : Fin 1) (freeE j) * expClass d a 0 i (-freeH i) =
      ((q d i ^ a i j : (PowerSeries k)ˣ) : PowerSeries k) •
        (expClass d a 0 i (-freeH i) * symClass d a 0 (freeE j)) := by
  rw [expClass'_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

/-- `F j K i = q_i ^ a_ij K i F j`. -/
theorem mul_expClass_F (i j : I) :
    symClass d a (0 : Fin 1) (freeF j) * expClass d a 0 i (freeH i) =
      ((q d i ^ a i j : (PowerSeries k)ˣ) : PowerSeries k) •
        (expClass d a 0 i (freeH i) * symClass d a 0 (freeF j)) := by
  rw [expClass_mul_F, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul]

variable {d}
  (hsym : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k))
  (hoff : ∀ i j, i ≠ j → a i j ≤ 0)

include hsym hoff

/-- The antipode sends a relator to a relation. -/
theorem oneLegClass_antipode_rel {r : PowerSeries (Free I k)} (hr : Rel d a r) :
    oneLegClass d (a := a) (antipodeSeries d r).unop = 0 := by
  classical
  have hK : ∀ i j, Commute (expClass d a (0 : Fin 1) j (-freeH j)) (symClass d a 0 (freeH i)) :=
    fun i j ↦ commute_expClass d a (by
      rw [map_neg]; exact (commute_symClass_H d a 0 0 j i).neg_left)
  have hK' : ∀ i j, Commute (expClass d a (0 : Fin 1) j (freeH j)) (symClass d a 0 (freeH i)) :=
    fun i j ↦ commute_expClass d a (commute_symClass_H d a 0 0 j i)
  cases hr with
  | H_H i j =>
    simp only [map_sub, map_mul, unop_sub, unop_mul, antipodeSeries_H, oneLegClass_C,
      neg_mul_neg]
    exact sub_eq_zero.2 (commute_symClass_H d a 0 0 j i).eq
  | H_E i j =>
    rw [show PowerSeries.C (freeH i * freeE j - freeE j * freeH i - (a i j : k) • freeE j) =
      PowerSeries.C (freeH i) * PowerSeries.C (freeE j) -
        PowerSeries.C (freeE j) * PowerSeries.C (freeH i) -
        (a i j : k) • PowerSeries.C (freeE j) by
      rw [smul_constant, map_sub, map_sub, map_mul, map_mul]]
    simp only [map_sub, map_mul, unop_sub, unop_mul, map_smul, unop_smul, antipodeSeries_H,
      antipodeSeries_E, oneLegClass_C, oneLegClass_kSeries, neg_mul_neg]
    rw [show oneLegClass d (a := a) ((a i j : k) • -(kSeries d j (-freeH j) *
        PowerSeries.C (freeE j))) = -((a i j : k) • (expClass d a 0 j (-freeH j) *
        symClass d a 0 (freeE j))) by
      rw [← oneLegClass_kSeries, ← oneLegClass_C, ← map_mul, ← smul_neg, ← map_neg]
      exact map_smul ((tensorMk a d).comp (legSeries 0)) _ _,
      mul_assoc, ← mul_assoc (symClass d a 0 (freeH i)), ← (hK i j).eq, mul_assoc,
      symClass_H_mul_E, mul_add, mul_smul_comm]
    abel
  | H_F i j =>
    rw [show PowerSeries.C (freeH i * freeF j - freeF j * freeH i + (a i j : k) • freeF j) =
      PowerSeries.C (freeH i) * PowerSeries.C (freeF j) -
        PowerSeries.C (freeF j) * PowerSeries.C (freeH i) +
        (a i j : k) • PowerSeries.C (freeF j) by
      rw [smul_constant, map_add, map_sub, map_mul, map_mul]]
    simp only [map_sub, map_add, map_mul, unop_sub, unop_add, unop_mul, map_smul, unop_smul,
      antipodeSeries_H, antipodeSeries_F, oneLegClass_C, oneLegClass_kSeries,
      neg_mul_neg]
    rw [show oneLegClass d (a := a) ((a i j : k) • -(PowerSeries.C (freeF j) *
        kSeries d j (freeH j))) = -((a i j : k) • (symClass d a 0 (freeF j) *
        expClass d a 0 j (freeH j))) by
      rw [← oneLegClass_kSeries, ← oneLegClass_C, ← map_mul, ← smul_neg, ← map_neg]
      exact map_smul ((tensorMk a d).comp (legSeries 0)) _ _,
      mul_assoc, (hK' i j).eq, ← mul_assoc, ← mul_assoc, symClass_H_mul_F, add_mul,
      smul_mul_assoc, neg_smul]
    abel
  | E_F i j =>
    have cross : symClass d a (0 : Fin 1) (freeF j) * expClass d a 0 j (freeH j) *
          (expClass d a 0 i (-freeH i) * symClass d a 0 (freeE i)) =
        expClass d a 0 i (-freeH i) * (symClass d a 0 (freeF j) * symClass d a 0 (freeE i)) *
          expClass d a 0 j (freeH j) := by
      have hKK : Commute (expClass d a (0 : Fin 1) j (freeH j))
          (expClass d a 0 i (-freeH i)) := by
        simpa using commute_expClass_expClass d a (0 : Fin 1) 0 j i 1 (-1)
      calc _ = symClass d a 0 (freeF j) * expClass d a 0 i (-freeH i) *
            (expClass d a 0 j (freeH j) * symClass d a 0 (freeE i)) := by
            simp only [mul_assoc]; rw [← mul_assoc _ (expClass d a 0 i _), hKK.eq, mul_assoc]
        _ = ((q d i ^ a i j : (PowerSeries k)ˣ) : PowerSeries k) •
            (symClass d a 0 (freeF j) * expClass d a 0 i (-freeH i) *
              (symClass d a 0 (freeE i) * expClass d a 0 j (freeH j))) := by
            rw [expClass_mul_E, mul_smul_comm, q_zpow_symm hsym]
        _ = _ := by
            rw [← smul_mul_assoc, ← expClass'_mul_F]
            simp only [mul_assoc]
    simp only [map_sub, map_mul, unop_sub, unop_mul, antipodeSeries_E, antipodeSeries_F,
      oneLegClass_C, oneLegClass_kSeries, neg_mul_neg]
    rw [cross, show expClass d a (0 : Fin 1) i (-freeH i) * symClass d a 0 (freeE i) *
        (symClass d a 0 (freeF j) * expClass d a 0 j (freeH j)) = expClass d a 0 i (-freeH i) *
        (symClass d a 0 (freeE i) * symClass d a 0 (freeF j)) * expClass d a 0 j (freeH j) by
      simp only [mul_assoc], ← sub_mul, ← mul_sub,
      show symClass d a (0 : Fin 1) (freeF j) * symClass d a 0 (freeE i) -
        symClass d a 0 (freeE i) * symClass d a 0 (freeF j) = -(symClass d a 0 (freeE i) *
        symClass d a 0 (freeF j) - symClass d a 0 (freeF j) * symClass d a 0 (freeE i)) from
      (neg_sub _ _).symm, symClass_E_F]
    split_ifs with hij
    · subst hij
      rw [antipodeSeries_kRatio, map_neg,
        show oneLegClass d (a := a) (kRatio d i (freeH i)) =
          tensorMk a d (kRatio d i (inLeg (0 : Fin 1) (freeH i))) from
          congrArg (tensorMk a d) (mapAlgHom_kRatio d _ i (freeH i))]
      have hc : Commute (expClass d a (0 : Fin 1) i (-freeH i))
          (tensorMk a d (kRatio d i (inLeg (0 : Fin 1) (freeH i)))) := by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
        refine congrArg (tensorMk a d) (qDiff_mul_left_cancel d i ?_)
        rw [← mul_assoc, (scalarSeries_commute _ _).eq,
          mul_assoc, qDiff_mul_kRatio, ← mul_assoc,
          qDiff_mul_kRatio, mul_sub, sub_mul, kSeries, kSeries, kSeries, map_neg]
        simp only [smul_neg]
        congr 1
        exact ((expSeries_mul_neg _).trans (expSeries_neg_mul _).symm).symm
      rw [mul_neg, neg_mul, hc.eq, mul_assoc, ← map_mul (tensorMk a d) (kSeries d i _),
        show kSeries (k := k) d i (inLeg (0 : Fin 1) (-freeH i)) *
          kSeries d i (inLeg (0 : Fin 1) (freeH i)) = 1 by
          simp only [kSeries, map_neg, smul_neg]
          exact expSeries_neg_mul _,
        map_one, mul_one, sub_self]
    · simp
  | serre_E i j hij =>
    rw [antipodeSeries_serre, map_mul, map_serre d a (oneLegClass d)
      (fun s ↦ congrArg (tensorMk a d) (mapAlgHom_scalarSeries _ s)) _ (hoff i j hij)]
    have hz := tensorMk_rel d a (Rel.serre_E (d := d) i j hij) (0 : Fin 1)
    rw [show tensorMk a d (legSeries (0 : Fin 1)
        (serre d a (fun l ↦ PowerSeries.C (freeE l)) i j)) = _ from
      map_serre d a (oneLegClass d)
        (fun s ↦ congrArg (tensorMk a d) (mapAlgHom_scalarSeries _ s)) _ (hoff i j hij),
      oneLegClass_C, oneLegClass_C] at hz
    have e : ∀ l, oneLegClass d (a := a) (antipodeSeries d (PowerSeries.C (freeE l))).unop =
        -expClass d a 0 l (-freeH l) * symClass d a 0 (freeE l) := fun l ↦ by
      rw [antipodeSeries_E, map_neg, map_mul, oneLegClass_kSeries, oneLegClass_C, neg_mul]
    have hKK : Commute (expClass d a (0 : Fin 1) i (-freeH i))
        (expClass d a 0 j (-freeH j)) := by
      simpa using commute_expClass_expClass d a (0 : Fin 1) 0 i j (-1) (-1)
    have hE : ∀ m m', symClass d a (0 : Fin 1) (freeE m') * -expClass d a 0 m (-freeH m) =
        ((q d m ^ a m m' : (PowerSeries k)ˣ) : PowerSeries k) •
          (-expClass d a 0 m (-freeH m) * symClass d a 0 (freeE m')) := fun m m' ↦ by
      rw [mul_neg, mul_expClass'_E, neg_mul, smul_neg]
    obtain ⟨c, hc⟩ := qCommIter_mul_of_qCommute (q d i) (a i j) hKK.neg_left.neg_right
      (hE i i) (hE j i) (by rw [hE i j, q_zpow_symm hsym]) (1 - a i j).toNat
    rw [e, e, hc, hz, mul_zero, smul_zero, mul_zero]
  | serre_F i j hij =>
    rw [antipodeSeries_serre, map_mul, map_serre d a (oneLegClass d)
      (fun s ↦ congrArg (tensorMk a d) (mapAlgHom_scalarSeries _ s)) _ (hoff i j hij)]
    have hz := tensorMk_rel d a (Rel.serre_F (d := d) i j hij) (0 : Fin 1)
    rw [show tensorMk a d (legSeries (0 : Fin 1)
        (serre d a (fun l ↦ PowerSeries.C (freeF l)) i j)) = _ from
      map_serre d a (oneLegClass d)
        (fun s ↦ congrArg (tensorMk a d) (mapAlgHom_scalarSeries _ s)) _ (hoff i j hij),
      oneLegClass_C, oneLegClass_C] at hz
    let K : I → TensorPower a d 1 := fun l ↦
      -(((q d l ^ a l l : (PowerSeries k)ˣ) : PowerSeries k) • expClass d a 0 l (freeH l))
    have e : ∀ l, oneLegClass d (a := a) (antipodeSeries d (PowerSeries.C (freeF l))).unop =
        K l * symClass d a 0 (freeF l) := fun l ↦ by
      rw [antipodeSeries_F, map_neg, map_mul, oneLegClass_kSeries, oneLegClass_C, mul_expClass_F]
      simp only [K, neg_mul, smul_mul_assoc]
    have hKK : Commute (K i) (K j) := by
      have := commute_expClass_expClass d a (0 : Fin 1) 0 i j 1 1
      simp only [one_zsmul] at this
      exact ((this.smul_left _).smul_right _).neg_left.neg_right
    have hF : ∀ m m', symClass d a (0 : Fin 1) (freeF m') * K m =
        ((q d m ^ a m m' : (PowerSeries k)ˣ) : PowerSeries k) •
          (K m * symClass d a 0 (freeF m')) := fun m m' ↦ by
      simp only [K, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_expClass_F, smul_neg,
        smul_smul]
      rw [mul_comm]
    obtain ⟨c, hc⟩ := qCommIter_mul_of_qCommute (q d i) (a i j) hKK
      (hF i i) (hF j i) (by rw [hF i j, q_zpow_symm hsym]) (1 - a i j).toNat
    rw [e, e, hc, hz, mul_zero, smul_zero, mul_zero]

omit hsym hoff in
/-- Series with the same class in the first completed power have the same class in `U_ℏ`. -/
theorem sub_mem_definingIdeal_of_oneLegClass {u v : PowerSeries (Free I k)}
    (h : oneLegClass d (a := a) u = oneLegClass d v) : u - v ∈ definingIdeal a d := by
  have h' := (tensorMk_eq_tensorMk_iff (x := legSeries (0 : Fin 1) u)
    (y := legSeries (0 : Fin 1) v)).1 h
  rw [← map_sub] at h'
  rw [← oneLeg_legSeries (u - v)]
  exact oneLeg_mem h'

/-- The antipode maps the defining ideal of the quantum group into itself. -/
theorem antipodeSeries_mem {u : PowerSeries (Free I k)} (hu : u ∈ definingIdeal a d) :
    (antipodeSeries d u).unop ∈ definingIdeal a d := by
  have hrel : ∀ r, Rel d a r → (antipodeSeries d r).unop ∈ definingIdeal a d
      := fun r hr ↦ by
    simpa using sub_mem_definingIdeal_of_oneLegClass (u := (antipodeSeries d r).unop) (v := 0)
      ((oneLegClass_antipode_rel hsym hoff hr).trans (map_zero _).symm)
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  let T := TwoSidedIdeal.span ({x | Rel d a x} ∪ {PowerSeries.X ^ N})
  let J : TwoSidedIdeal (PowerSeries (Free I k)) := .mk' {y | (antipodeSeries d y).unop ∈ T}
    (by simp [T.zero_mem]) (fun hx hy ↦ by simpa using T.add_mem hx hy)
    (fun hx ↦ by simpa using T.neg_mem hx)
    (fun hy ↦ by simpa using T.mul_mem_right _ _ hy)
    (fun hx ↦ by simpa using T.mul_mem_left _ _ hx)
  have hJ : T ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro y (hy | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    · exact (TwoSidedIdeal.mem_iInf _).1 (hrel y hy) N
    · have := antipodeSeries_scalarSeries d ((PowerSeries.X : PowerSeries k) ^ N)
      rw [map_pow, scalarSeries, PowerSeries.map_X] at this
      rw [Set.mem_ofPred_eq, this, unop_op]
      exact TwoSidedIdeal.subset_span (Or.inr rfl)
  have h := hJ ((TwoSidedIdeal.mem_iInf _).1 hu N)
  rwa [TwoSidedIdeal.mem_mk'] at h

end Relations

end FormalQuantumGroup

end Canon

end
