import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Antipode

/-!
# Operators of series over the cube through the antipode

A series over the cube acts on series over the square with the antipode in the first leg, or in
the two outer legs; the relations act as operators into the relations.

## Main definitions

* `Canon.FormalQuantumGroup.cubeLeft`, `cubeRight`: the operators.

## Main statements

* `Canon.FormalQuantumGroup.cubeLeft_mem`, `cubeRight_mem`: they respect the relations.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ)

section Cube

variable {A : Type*} [Ring A] [Algebra k A] (ι : Fin 2 → Free I k →ₐ[k] A)

/-- `z ↦ ι₀ (S x) z`, reversing products. -/
def antipodeLeftLeg : Free I k →ₐ[k] PowerSeries (Module.End k A)ᵐᵒᵖ :=
  (mapAlgHom (AlgHom.op ((Algebra.lmul k A).comp (ι 0)))).comp (antipode d)

/-- `z ↦ z ι_l x`, reversing products. -/
def rightLeg (l : Fin 2) : Free I k →ₐ[k] PowerSeries (Module.End k A)ᵐᵒᵖ :=
  (constSeries k _).comp
    (AlgHom.opComm.symm ((HAdic.mulRightEnd (k := k)).comp (AlgHom.op (ι l))))

/-- `z ↦ ι₁ x z`. -/
def leftLeg : Free I k →ₐ[k] PowerSeries (Module.End k A) :=
  (constSeries k _).comp ((Algebra.lmul k A).comp (ι 1))

/-- `z ↦ z ι_l (S x)`. -/
def antipodeRightLeg (l : Fin 2) : Free I k →ₐ[k] PowerSeries (Module.End k A) :=
  (mapAlgHom ((HAdic.mulRightEnd (k := k)).comp (AlgHom.op (ι l)))).comp (antipode d)

variable {ι} (hι : ∀ x y, Commute (ι 0 x) (ι 1 y))

/-- The legs of `z ↦ ι₀ (S x₁) z ι₀ x₂ ι₁ x₃`. -/
def cubeLegsLeft : (⨂[k] _ : Fin 3, Free I k) →ₐ[k] PowerSeries (Module.End k A)ᵐᵒᵖ :=
  tensorPowerLift ![antipodeLeftLeg d ι, rightLeg ι 0, rightLeg ι 1] <| by
    have h01 : ∀ l x y, Commute (antipodeLeftLeg d ι x) (rightLeg ι l y) := fun l x y ↦
      HAdic.commute_of_coeff fun a b ↦ by
        simp only [antipodeLeftLeg, rightLeg, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
        change Commute _ (coeff b (PowerSeries.C _))
        rw [coeff_C]
        split_ifs
        exacts [(HAdic.commute_lmul_mulRightEnd _ _).op, Commute.zero_right _]
    exact HAdic.commute_vecThree (h01 0) (h01 1) fun x y ↦
      Commute.map (Commute.op (Commute.map (Commute.op (hι x y))
        (HAdic.mulRightEnd (k := k)))) PowerSeries.C

/-- The legs of `z ↦ ι₁ x₂ z ι₀ (S x₁) ι₁ (S x₃)`. -/
def cubeLegsRight : (⨂[k] _ : Fin 3, Free I k) →ₐ[k] PowerSeries (Module.End k A) :=
  tensorPowerLift ![antipodeRightLeg d ι 0, leftLeg ι, antipodeRightLeg d ι 1] <| by
    have h01 : ∀ l x y, Commute (leftLeg ι x) (antipodeRightLeg d ι l y) := fun l x y ↦
      HAdic.commute_of_coeff fun a b ↦ by
        simp only [antipodeRightLeg, leftLeg, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
        change Commute (coeff a (PowerSeries.C _)) _
        rw [coeff_C]
        split_ifs
        exacts [HAdic.commute_lmul_mulRightEnd _ _, Commute.zero_left _]
    exact HAdic.commute_vecThree (fun x y ↦ (h01 0 y x).symm)
      (fun x y ↦ HAdic.commute_of_coeff fun a b ↦ by
        simp only [antipodeRightLeg, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
        exact Commute.map (Commute.op (hι _ _)) (HAdic.mulRightEnd (k := k)))
      (h01 1)

/-- For a series over the cube the operator `z ↦ ι₀ (S x₁) z ι₀ x₂ ι₁ x₃`, reversing products. -/
def cubeLeft :
    PowerSeries (⨂[k] _ : Fin 3, Free I k) →ₐ[k] (Module.End k (PowerSeries A))ᵐᵒᵖ :=
  (AlgHom.op HAdic.seriesEndAct).comp
    (HAdic.unopSeriesHom.comp (HAdic.extend (cubeLegsLeft d hι)))

/-- For a series over the cube the operator `z ↦ ι₁ x₂ z ι₀ (S x₁) ι₁ (S x₃)`. -/
def cubeRight :
    PowerSeries (⨂[k] _ : Fin 3, Free I k) →ₐ[k] Module.End k (PowerSeries A) :=
  HAdic.seriesEndAct.comp (HAdic.extend (cubeLegsRight d hι))

/-- `cubeLeft` at the first leg. -/
theorem cubeLeft_leg₀ (u : PowerSeries (Free I k)) (z : PowerSeries A) :
    (cubeLeft d hι (legSeries 0 u)).unop z = mapAlgHom (ι 0) (antipodeSeries d u).unop * z := by
  have e : (cubeLegsLeft d hι).comp (inLeg 0) = antipodeLeftLeg d ι :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, cubeLegsLeft, tensorPowerLift_single]; rfl
  rw [cubeLeft, AlgHom.comp_apply, AlgHom.comp_apply, legSeries, HAdic.extend_map_right, e,
    antipodeLeftLeg, HAdic.extend_map_left]
  have hl : ∀ w : PowerSeries (Free I k)ᵐᵒᵖ,
      (HAdic.unopSeriesHom (k := k)
        (mapAlgHom (AlgHom.op ((Algebra.lmul k A).comp (ι 0))) w)).unop =
        mapAlgHom ((Algebra.lmul k A).comp (ι 0)) (HAdic.unopSeriesHom (k := k) w).unop := fun
            w ↦ by
    ext N : 1
    simp [HAdic.coeff_unop_unopSeriesHom, mapAlgHom_apply]
  simp only [AlgHom.op_apply_apply, unop_op]
  rw [hl, HAdic.seriesEndAct_lmul_comp]
  rfl

/-- `cubeLeft` at the other legs. -/
theorem cubeLeft_leg_succ (j : Fin 2) (u : PowerSeries (Free I k)) (z : PowerSeries A) :
    (cubeLeft d hι (legSeries j.succ u)).unop z = z * mapAlgHom (ι j) u := by
  have e : (cubeLegsLeft d hι).comp (inLeg j.succ) = rightLeg ι j :=
    AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, cubeLegsLeft, tensorPowerLift_single]; fin_cases j <;> rfl
  rw [cubeLeft, AlgHom.comp_apply, AlgHom.comp_apply, legSeries, HAdic.extend_map_right, e,
    rightLeg, HAdic.extend_constSeries_comp]
  have hr : (HAdic.unopSeriesHom (k := k) (mapAlgHom
      (AlgHom.opComm.symm ((HAdic.mulRightEnd (k := k)).comp (AlgHom.op (ι j)))) u)).unop =
      mapAlgHom ((HAdic.mulRightEnd (k := k)).comp (AlgHom.op (ι j))) (opSeries u) := by
    ext N : 1
    simp [HAdic.coeff_unop_unopSeriesHom, mapAlgHom_apply, opSeries]
  simp only [AlgHom.op_apply_apply, unop_op]
  rw [hr, HAdic.seriesEndAct_mulRightEnd_comp, unop_unopSeriesHom_opSeries]

/-- `cubeRight` at the middle leg. -/
theorem cubeRight_leg₁ (u : PowerSeries (Free I k)) (z : PowerSeries A) :
    cubeRight d hι (legSeries 1 u) z = mapAlgHom (ι 1) u * z := by
  have e : (cubeLegsRight d hι).comp (inLeg 1) = leftLeg ι :=
    AlgHom.ext fun x ↦ by rw [AlgHom.comp_apply, cubeLegsRight, tensorPowerLift_single]; rfl
  rw [cubeRight, AlgHom.comp_apply, legSeries, HAdic.extend_map_right, e, leftLeg,
    HAdic.extend_constSeries_comp, HAdic.seriesEndAct_lmul_comp]

/-- `cubeRight` at the outer legs. -/
theorem cubeRight_leg_outer (j : Fin 2) (u : PowerSeries (Free I k)) (z : PowerSeries A) :
    cubeRight d hι (legSeries (![0, 2] j : Fin 3) u) z =
      z * mapAlgHom (ι j) (antipodeSeries d u).unop := by
  have e : (cubeLegsRight d hι).comp (inLeg (![0, 2] j)) = antipodeRightLeg d ι j :=
    AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, cubeLegsRight, tensorPowerLift_single]; fin_cases j <;> rfl
  rw [cubeRight, AlgHom.comp_apply, legSeries, HAdic.extend_map_right, e, antipodeRightLeg,
    HAdic.extend_map_left, HAdic.seriesEndAct_mulRightEnd_comp]
  rfl

/-- `cubeLeft` commutes with `ℏ`. -/
theorem cubeLeft_X_mul (w : PowerSeries (⨂[k] _ : Fin 3, Free I k)) (z : PowerSeries A) :
    (cubeLeft d hι (PowerSeries.X * w)).unop z = PowerSeries.X * (cubeLeft d hι w).unop z := by
  have hS := antipodeSeries_scalarSeries d (PowerSeries.X : PowerSeries k)
  rw [scalarSeries, PowerSeries.map_X] at hS
  rw [← (PowerSeries.commute_X w).eq, map_mul, unop_mul, Module.End.mul_apply,
    show (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 3, Free I k)) =
      legSeries 0 PowerSeries.X by simp [legSeries, mapAlgHom_apply],
    cubeLeft_leg₀, hS, unop_op]
  simp [mapAlgHom_apply]

/-- `cubeRight` commutes with `ℏ`. -/
theorem cubeRight_X_mul (w : PowerSeries (⨂[k] _ : Fin 3, Free I k)) (z : PowerSeries A) :
    cubeRight d hι (PowerSeries.X * w) z = PowerSeries.X * cubeRight d hι w z := by
  rw [map_mul, Module.End.mul_apply,
    show (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 3, Free I k)) =
      legSeries 1 PowerSeries.X by simp [legSeries, mapAlgHom_apply], cubeRight_leg₁]
  simp [mapAlgHom_apply]

end Cube

omit [Algebra ℚ k] in
/-- A constant pure tensor of three symbols as a product over its legs. -/
theorem C_tprod_three (f : Fin 3 → Free I k) :
    PowerSeries.C (PiTensorProduct.tprod k f) =
      legSeries 0 (PowerSeries.C (f 0)) * legSeries 1 (PowerSeries.C (f 1)) *
        legSeries 2 (PowerSeries.C (f 2)) := by
  simp only [legSeries_C_apply, ← map_mul, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (congrArg _ (funext fun i ↦ by fin_cases i <;> simp [Pi.mulSingle]))

omit [Algebra ℚ k] in
/-- A constant pure tensor of two symbols as a product over its legs. -/
theorem C_tprod_two (f : Fin 2 → Free I k) :
    PowerSeries.C (PiTensorProduct.tprod k f) =
      legSeries 0 (PowerSeries.C (f 0)) * legSeries 1 (PowerSeries.C (f 1)) := by
  simp only [legSeries_C_apply, ← map_mul, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  exact congrArg _ (congrArg _ (funext fun i ↦ by fin_cases i <;> simp [Pi.mulSingle]))

omit [Algebra ℚ k] in
/-- The legs of the square commute. -/
theorem commute_inLeg (x y : Free I k) :
    Commute (inLeg (0 : Fin 2) x) (inLeg (1 : Fin 2) y) :=
  commute_singleAlgHom (by decide) x y

omit [Algebra ℚ k] in
/-- Two linear maps of series over the square that commute with `ℏ` and agree on products of
constants in the legs are equal. -/
theorem squareSeries_ext {A : Type*} [Ring A] [Algebra k A]
    {L M : PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₗ[k] PowerSeries A}
    (hL : ∀ w, L (PowerSeries.X * w) = PowerSeries.X * L w)
    (hM : ∀ w, M (PowerSeries.X * w) = PowerSeries.X * M w)
    (h : ∀ x y, L (legSeries 0 (PowerSeries.C x) * legSeries 1 (PowerSeries.C y)) =
      M (legSeries 0 (PowerSeries.C x) * legSeries 1 (PowerSeries.C y)))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) : L u = M u := by
  refine HAdic.linearMap_ext_of_apply_C hL hM (fun b ↦ ?_) u
  induction b using PiTensorProduct.induction_on with
  | smul_tprod r f => rw [← smul_constant, map_smul, map_smul, C_tprod_two, h]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

section Ideals

variable {a : I → I → ℤ}
  (hsym : ∀ i j, (d i : k) * (a i j : k) = (d j : k) * (a j i : k))
  (hoff : ∀ i j, i ≠ j → a i j ≤ 0)

include hsym hoff

/-- `cubeLeft` sends the relations of the cube to operators into those of the square. -/
theorem cubeLeft_mem {u : PowerSeries (⨂[k] _ : Fin 3, Free I k)}
    (hu : u ∈ relationIdeal d a 3) (z : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    (cubeLeft d (commute_inLeg (I := I) (k := k)) u).unop z ∈ relationIdeal d a 2 := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  set T := TwoSidedIdeal.span
    ({x | ∃ (i : Fin 2) (r : _), Rel d a r ∧ legSeries (k := k) i r = x} ∪
      {PowerSeries.X ^ N}) with hT
  have hTN : PowerSeries.X ^ N ∈ T := TwoSidedIdeal.subset_span (Or.inr rfl)
  let L : PowerSeries (⨂[k] _ : Fin 3, Free I k) →ₗ[k]
      Module.End k (PowerSeries (⨂[k] _ : Fin 2, Free I k)) :=
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (cubeLeft d (commute_inLeg (I := I) (k :=
        k))).toLinearMap
  have pres : ∀ v, ∀ z ∈ T, (cubeLeft d (commute_inLeg (I := I) (k := k)) v).unop z ∈ T :=
    HAdic.apply_mem_of_apply_C_mem L (cubeLeft_X_mul d (commute_inLeg (I := I) (k := k))) hTN
        fun b ↦ by
      intro z hz
      change (cubeLeft d (commute_inLeg (I := I) (k := k)) (PowerSeries.C b)).unop z ∈ T
      induction b using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        rw [← smul_constant, map_smul, unop_smul, LinearMap.smul_apply]
        refine HAdic.smul_mem_ideal T r ?_
        rw [C_tprod_three, map_mul, map_mul, unop_mul, unop_mul, Module.End.mul_apply,
          Module.End.mul_apply, cubeLeft_leg₀]
        rw [show (legSeries (2 : Fin 3) (PowerSeries.C (f 2))) =
          legSeries (Fin.succ (1 : Fin 2)) (PowerSeries.C (f 2)) from rfl, cubeLeft_leg_succ,
          show (legSeries (1 : Fin 3) (PowerSeries.C (f 1))) =
          legSeries (Fin.succ (0 : Fin 2)) (PowerSeries.C (f 1)) from rfl, cubeLeft_leg_succ]
        exact T.mul_mem_right _ _ (T.mul_mem_right _ _ (T.mul_mem_left _ _ hz))
      | add x y hx hy =>
        rw [map_add, map_add, unop_add, LinearMap.add_apply]
        exact T.add_mem hx hy
  let J : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin 3, Free I k)) :=
    .mk' {v | ∀ z, (cubeLeft d (commute_inLeg (I := I) (k := k)) v).unop z ∈ T}
      (fun z ↦ by simp [T.zero_mem]) (fun hx hy z ↦ by simpa using T.add_mem (hx z) (hy z))
      (fun hx z ↦ by simpa using T.neg_mem (hx z))
      (fun hy z ↦ by rw [map_mul, unop_mul, Module.End.mul_apply]; exact hy _)
      (fun hx z ↦ by rw [map_mul, unop_mul, Module.End.mul_apply]; exact pres _ _ (hx z))
  have hJ : TwoSidedIdeal.span ({x | ∃ (i : Fin 3) (r : _), Rel d a r ∧ legSeries (k := k) i r
      = x} ∪
      {PowerSeries.X ^ N}) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ (⟨i, r, hr, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    · intro z
      obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
      · rw [cubeLeft_leg₀]
        refine T.mul_mem_right _ _ ((TwoSidedIdeal.mem_iInf _).1
          (?_ : legSeries (0 : Fin 2) (antipodeSeries d r).unop ∈ relationIdeal d a 2) N)
        exact HAdic.map_mem_closedSpan (legSeries (0 : Fin 2)).toRingHom
          (by simp [legSeries, mapAlgHom_apply, PowerSeries.map_X])
          (S := {x | Rel d a x})
          (T := {x | ∃ (i : Fin 2) (r : _), Rel d a r ∧ legSeries (k := k) i r = x})
          (fun x hx ↦ HAdic.subset_closedSpan _ ⟨0, x, hx, rfl⟩)
          (antipodeSeries_mem hsym hoff (HAdic.subset_closedSpan _ hr))
      · rw [cubeLeft_leg_succ]
        exact T.mul_mem_left _ _ (TwoSidedIdeal.subset_span (Or.inl ⟨j, r, hr, rfl⟩))
    · intro z
      have hXi : ∀ i, (cubeLeft d (commute_inLeg (I := I) (k := k)) (PowerSeries.X ^ i)).unop z =
          PowerSeries.X ^ i * z := fun i ↦ by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', cubeLeft_X_mul, ih, ← mul_assoc, ← pow_succ']
      rw [hXi]
      exact T.mul_mem_right _ _ hTN
  have h := hJ ((TwoSidedIdeal.mem_iInf _).1 hu N)
  rw [TwoSidedIdeal.mem_mk'] at h
  exact h z

/-- `cubeRight` sends the relations of the cube to operators into those of the square. -/
theorem cubeRight_mem {u : PowerSeries (⨂[k] _ : Fin 3, Free I k)}
    (hu : u ∈ relationIdeal d a 3) (z : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    cubeRight d (commute_inLeg (I := I) (k := k)) u z ∈ relationIdeal d a 2 := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  set T := TwoSidedIdeal.span
    ({x | ∃ (i : Fin 2) (r : _), Rel d a r ∧ legSeries (k := k) i r = x} ∪
      {PowerSeries.X ^ N}) with hT
  have hTN : PowerSeries.X ^ N ∈ T := TwoSidedIdeal.subset_span (Or.inr rfl)
  have pres : ∀ v, ∀ z ∈ T, cubeRight d (commute_inLeg (I := I) (k := k)) v z ∈ T :=
    HAdic.apply_mem_of_apply_C_mem (cubeRight d (commute_inLeg (I := I) (k := k))).toLinearMap
      (cubeRight_X_mul d (commute_inLeg (I := I) (k := k))) hTN fun b ↦ by
      intro z hz
      change cubeRight d (commute_inLeg (I := I) (k := k)) (PowerSeries.C b) z ∈ T
      induction b using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        rw [← smul_constant, map_smul, LinearMap.smul_apply]
        refine HAdic.smul_mem_ideal T r ?_
        rw [C_tprod_three, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          show (legSeries (2 : Fin 3) (PowerSeries.C (f 2))) =
            legSeries (![0, 2] (1 : Fin 2) : Fin 3) (PowerSeries.C (f 2)) from rfl,
          cubeRight_leg_outer, cubeRight_leg₁,
          show (legSeries (0 : Fin 3) (PowerSeries.C (f 0))) =
            legSeries (![0, 2] (0 : Fin 2) : Fin 3) (PowerSeries.C (f 0)) from rfl,
          cubeRight_leg_outer]
        exact T.mul_mem_right _ _ (T.mul_mem_left _ _ (T.mul_mem_right _ _ hz))
      | add x y hx hy =>
        rw [map_add, map_add, LinearMap.add_apply]
        exact T.add_mem hx hy
  let J : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin 3, Free I k)) :=
    .mk' {v | ∀ z, cubeRight d (commute_inLeg (I := I) (k := k)) v z ∈ T}
      (fun z ↦ by simp [T.zero_mem]) (fun hx hy z ↦ by simpa using T.add_mem (hx z) (hy z))
      (fun hx z ↦ by simpa using T.neg_mem (hx z))
      (fun hy z ↦ by rw [map_mul, Module.End.mul_apply]; exact pres _ _ (hy z))
      (fun hx z ↦ by rw [map_mul, Module.End.mul_apply]; exact hx _)
  have hJ : TwoSidedIdeal.span ({x | ∃ (i : Fin 3) (r : _), Rel d a r ∧ legSeries (k := k) i r
      = x} ∪
      {PowerSeries.X ^ N}) ≤ J := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ (⟨i, r, hr, rfl⟩ | rfl) <;> rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    · intro z
      have hS : ∀ j : Fin 2, legSeries j (antipodeSeries d r).unop ∈ T := fun j ↦ by
        refine (TwoSidedIdeal.mem_iInf _).1
          (?_ : legSeries j (antipodeSeries d r).unop ∈ relationIdeal d a 2) N
        exact HAdic.map_mem_closedSpan (legSeries j).toRingHom
          (by simp [legSeries, mapAlgHom_apply, PowerSeries.map_X])
          (S := {x | Rel d a x})
          (T := {x | ∃ (i : Fin 2) (r : _), Rel d a r ∧ legSeries (k := k) i r = x})
          (fun x hx ↦ HAdic.subset_closedSpan _ ⟨j, x, hx, rfl⟩)
          (antipodeSeries_mem hsym hoff (HAdic.subset_closedSpan _ hr))
      fin_cases i
      · exact (cubeRight_leg_outer d (commute_inLeg (I := I) (k := k)) 0 r z).symm ▸
          T.mul_mem_left _ _ (hS 0)
      · exact (cubeRight_leg₁ d (commute_inLeg (I := I) (k := k)) r z).symm ▸
          T.mul_mem_right _ _ (TwoSidedIdeal.subset_span (Or.inl ⟨1, r, hr, rfl⟩))
      · exact (cubeRight_leg_outer d (commute_inLeg (I := I) (k := k)) 1 r z).symm ▸
          T.mul_mem_left _ _ (hS 1)
    · intro z
      have hXi : ∀ i, cubeRight d (commute_inLeg (I := I) (k := k)) (PowerSeries.X ^ i) z =
          PowerSeries.X ^ i * z := fun i ↦ by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ', cubeRight_X_mul, ih, ← mul_assoc, ← pow_succ']
      rw [hXi]
      exact T.mul_mem_right _ _ hTN
  have h := hJ ((TwoSidedIdeal.mem_iInf _).1 hu N)
  rw [TwoSidedIdeal.mem_mk'] at h
  exact h z

end Ideals

end Canon.FormalQuantumGroup

end
