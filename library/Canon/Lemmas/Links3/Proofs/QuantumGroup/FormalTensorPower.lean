import Canon.Bridge.Proofs.QuantumGroup.Formal.RootPower
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.TensorPower

/-!
# Completed tensor powers of the quantum group over formal power series

`Canon.FormalQuantumGroup.TensorPower a d n` is presented by series over the tensor power of a free
algebra.  It is separated and complete, and maps out of it are the commuting families of maps out
of the quantum group.  So for `n = 2` it is the official completed tensor square.

## Main definitions and results

* `powerLift`: the map out of a completed tensor power with given values on the legs.
* `square`: the second completed tensor power is the completed tensor square.
-/

noncomputable section

namespace Published3.Links.FormalQuantumGroup

open PowerSeries Canon Canon.FormalQuantumGroup

open scoped TensorProduct

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {m n : ℕ}

/-- The class of the variable in a completed tensor power. -/
theorem tensorMk_X : tensorMk a d (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) =
    (X : k⟦X⟧) • (1 : TensorPower a d n) := by
  rw [Algebra.smul_def, mul_one]
  change _ = tensorMk a d (scalarSeries (X : k⟦X⟧))
  rw [scalarSeries, map_X]

/-- The class of a scalar in a completed tensor power. -/
theorem tensorMk_C_algebraMap (c : k) :
    tensorMk a d (PowerSeries.C (algebraMap k (⨂[k] _ : Fin n, Free I k) c)) =
      algebraMap k⟦X⟧ (TensorPower a d n) (PowerSeries.C c) := by
  change _ = tensorMk a d (scalarSeries (PowerSeries.C c))
  rw [scalarSeries, PowerSeries.map_C]

/-- The class of the variable in the quantum group. -/
theorem mk_X : mk a d (X : PowerSeries (Free I k)) =
    (X : k⟦X⟧) • (1 : Canon.FormalQuantumGroup a d) := by
  rw [Algebra.smul_def, mul_one]
  change _ = mk a d (scalarSeries (X : k⟦X⟧))
  rw [scalarSeries, map_X]

/-- Every element of the quantum group is the class of a series. -/
theorem mk_surjective : Function.Surjective (mk a d) :=
  RingCon.mk'_surjective (c := (definingIdeal a d).ringCon)

/-- The quantum group is separated and complete. -/
instance isAdicComplete_formalQuantumGroup :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Canon.FormalQuantumGroup a d) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧) {x | Rel d a x} (mk a d).toRingHom mk_surjective
    mk_X fun p => by
      change mk a d p = 0 ↔ _
      rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero, HAdic.closedSpan]
      simp only [Bridge.UhFormal.span_union_eq_sup]

/-- The completed tensor powers are separated and complete. -/
instance isAdicComplete_tensorPower :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (TensorPower a d n) :=
  Hadic.isAdicComplete_of_surjective (X : k⟦X⟧)
    {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x}
    (tensorMk a d).toRingHom tensorMk_surjective tensorMk_X fun p => by
      change tensorMk a d p = 0 ↔ _
      rw [← map_zero (tensorMk a d), tensorMk_eq_tensorMk_iff, sub_zero, relationIdeal,
        HAdic.closedSpan]
      simp only [Bridge.UhFormal.span_union_eq_sup]

section Lift

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  (φ : Fin n → Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧] B)
  (hφ : ∀ i j, i ≠ j → ∀ x y, Commute (φ i x) (φ j y))

/-- Commuting maps out of the quantum group, on the tensor power of the free algebra. -/
def powerConst : (⨂[k] _ : Fin n, Free I k) →+* B :=
  letI := Algebra.compHom B (PowerSeries.C : k →+* k⟦X⟧)
  haveI : IsScalarTower k k⟦X⟧ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  (tensorPowerLift (k := k)
    (fun i => ((φ i).restrictScalars k).comp ((mk a d).comp (constSeries k (Free I k))))
    fun i j hij _ _ => hφ i j hij _ _).toRingHom

/-- A symbol in a leg. -/
theorem powerConst_single (i : Fin n) (x : Free I k) :
    powerConst φ hφ
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n => Free I k) i x) =
      φ i (mk a d (PowerSeries.C x)) := by
  let := Algebra.compHom B (PowerSeries.C : k →+* k⟦X⟧)
  have : IsScalarTower k k⟦X⟧ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact tensorPowerLift_single _ _ i x

/-- The scalars. -/
theorem powerConst_algebraMap (c : k) :
    powerConst φ hφ (algebraMap k _ c) = algebraMap k⟦X⟧ B (PowerSeries.C c) := by
  let := Algebra.compHom B (PowerSeries.C : k →+* k⟦X⟧)
  have : IsScalarTower k k⟦X⟧ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact AlgHom.commutes (tensorPowerLift _ _) c

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- Commuting maps out of the quantum group, on series over the tensor power of the free algebra. -/
def powerEval : PowerSeries (⨂[k] _ : Fin n, Free I k) →+* B :=
  Hadic.seriesEval (X : k⟦X⟧) (powerConst φ hφ)

/-- The value on a series in a leg. -/
theorem powerEval_legSeries (i : Fin n) (u : PowerSeries (Free I k)) :
    powerEval φ hφ (legSeries (k := k) i u) = φ i (mk a d u) := by
  refine DFunLike.congr_fun (Hadic.ringHom_ext_of_C (X : k⟦X⟧)
    ((powerEval φ hφ).comp (legSeries (k := k) i).toRingHom)
    ((φ i).toRingHom.comp (mk a d).toRingHom) ?_ ?_ fun x => ?_) u
  · simp [powerEval, legSeries, mapAlgHom_apply]
  · simp [mk_X]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, legSeries_C_apply,
      powerEval, Hadic.seriesEval_C]
    exact powerConst_single φ hφ i x

/-- The map out of a completed tensor power with given commuting values on the legs. -/
def powerLift : TensorPower a d n →ₐ[k⟦X⟧] B where
  toRingHom := (relationIdeal d a n).ringCon.lift (powerEval φ hφ) fun x y h => by
    refine sub_eq_zero.1 ?_
    rw [← map_sub]
    refine Hadic.eq_zero_of_mem_iInf_span_sup (X : k⟦X⟧)
      {x | ∃ (i : Fin n) (r : _), Rel d a r ∧ legSeries (k := k) i r = x} _
      (Hadic.seriesEval_X _ _) ?_ _ ?_
    · rintro _ ⟨i, r, hr, rfl⟩
      have h0 : mk a d r = 0 := by
        rw [← map_zero (mk a d), mk_eq_mk_iff, sub_zero]
        exact HAdic.subset_closedSpan _ hr
      exact (powerEval_legSeries φ hφ i r).trans (by rw [h0, map_zero])
    · have := (TwoSidedIdeal.rel_iff _ _ _).1 h
      simpa only [relationIdeal, HAdic.closedSpan, Bridge.UhFormal.span_union_eq_sup] using this
  commutes' r := Hadic.seriesEval_map_algebraMap _ (powerConst_algebraMap φ hφ) r

/-- The value on a leg. -/
@[simp]
theorem powerLift_tensorLeg (i : Fin n) (x : Canon.FormalQuantumGroup a d) :
    powerLift φ hφ (tensorLeg a d i x) = φ i x := by
  obtain ⟨u, rfl⟩ := mk_surjective x
  exact powerEval_legSeries φ hφ i u

end Lift

section Ext

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]

omit [Algebra ℚ k] in
/-- Continuous maps out of the series over a tensor power are determined by their values on scalars
and on the series in one leg. -/
theorem seriesHom_ext {f g : PowerSeries (⨂[k] _ : Fin n, Free I k) →+* B}
    (hf : f X = (X : k⟦X⟧) • (1 : B)) (hg : g X = (X : k⟦X⟧) • (1 : B))
    (hc : ∀ c : k, f (PowerSeries.C (algebraMap k _ c)) = g (PowerSeries.C (algebraMap k _ c)))
    (h : ∀ i u, f (legSeries (k := k) i u) = g (legSeries (k := k) i u)) : f = g := by
  refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) f g hf hg fun z => ?_
  induction z using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul_tprod c v =>
    have e : c • PiTensorProduct.tprod k v = algebraMap k _ c * PiTensorProduct.tprod k v := by
      convert Algebra.smul_def (R := k) (A := ⨂[k] _ : Fin n, Free I k) c
        (PiTensorProduct.tprod k v)
    rw [e, map_mul, map_mul, map_mul, hc, tprod_eq_prod_single]
    simp only [map_list_prod, List.map_ofFn]
    refine congrArg _ (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_)))
    simp only [Function.comp_apply]
    rw [← legSeries_C_apply, h]

/-- Maps out of a completed tensor power are determined by their values on the legs. -/
theorem algHom_ext_legs {f g : TensorPower a d n →ₐ[k⟦X⟧] B}
    (h : ∀ i x, f (tensorLeg a d i x) = g (tensorLeg a d i x)) : f = g := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨u, rfl⟩ := tensorMk_surjective x
  refine DFunLike.congr_fun (seriesHom_ext (f := f.toRingHom.comp (tensorMk a d).toRingHom)
    (g := g.toRingHom.comp (tensorMk a d).toRingHom) ?_ ?_ (fun c => ?_) fun i u => ?_) u
  · simp [tensorMk_X]
  · simp [tensorMk_X]
  · simp [tensorMk_C_algebraMap]
  · exact h i (mk a d u)

end Ext

section Square

variable (a d)

/-- The two inclusions in the completed tensor square. -/
def inclusion : Fin 2 → Canon.FormalQuantumGroup a d →ₐ[k⟦X⟧]
    Hadic.completedTensor k (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d) :=
  ![Hadic.inl k _ _, Hadic.inr k _ _]

/-- The two inclusions in the completed tensor square commute. -/
theorem commute_inclusion (i j : Fin 2) (hij : i ≠ j) (x y : Canon.FormalQuantumGroup a d) :
    Commute (inclusion a d i x) (inclusion a d j y) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact (Hadic.inl_mul_inr k x y).trans (Hadic.inr_mul_inl k x y).symm
  · exact (Hadic.inr_mul_inl k y x).trans (Hadic.inl_mul_inr k y x).symm
  · exact absurd rfl hij

/-- **The completed tensor square.**  The second completed tensor power is the official completed
tensor square of the quantum group. -/
def square : Hadic.completedTensor k (Canon.FormalQuantumGroup a d) (Canon.FormalQuantumGroup a d)
    ≃ₐ[k⟦X⟧] TensorPower a d 2 :=
  AlgEquiv.ofAlgHom
    (Hadic.completedTensorLift k (tensorLeg a d 0) (tensorLeg a d 1)
      (commute_tensorLeg_of_ne (by decide)))
    (powerLift (inclusion a d) (commute_inclusion a d))
    (algHom_ext_legs fun i x => by
      rw [AlgHom.comp_apply, powerLift_tensorLeg, AlgHom.id_apply]
      fin_cases i <;>
        simp [inclusion, Hadic.inl_apply, Hadic.inr_apply, Hadic.completedTensorLift_tmul])
    (Hadic.completedTensor_algHom_ext k
      (fun x => by
        rw [AlgHom.comp_apply, Hadic.inl_apply, Hadic.completedTensorLift_tmul, map_one, mul_one,
          powerLift_tensorLeg]
        simp [inclusion, Hadic.inl_apply])
      fun y => by
        rw [AlgHom.comp_apply, Hadic.inr_apply, Hadic.completedTensorLift_tmul, map_one, one_mul,
          powerLift_tensorLeg]
        simp [inclusion, Hadic.inr_apply])

variable {a d}

/-- The value on a tensor product. -/
theorem square_tmul (x y : Canon.FormalQuantumGroup a d) :
    square a d (Hadic.tmul k x y) = tensorLeg a d 0 x * tensorLeg a d 1 y :=
  Hadic.completedTensorLift_tmul k _ _ _ x y

/-- The value on the first factor. -/
@[simp]
theorem square_inl (x : Canon.FormalQuantumGroup a d) :
    square a d (Hadic.inl k _ _ x) = tensorLeg a d 0 x := by
  rw [Hadic.inl_apply, square_tmul, map_one, mul_one]

/-- The value on the second factor. -/
@[simp]
theorem square_inr (x : Canon.FormalQuantumGroup a d) :
    square a d (Hadic.inr k _ _ x) = tensorLeg a d 1 x := by
  rw [Hadic.inr_apply, square_tmul, map_one, one_mul]

end Square

end Published3.Links.FormalQuantumGroup
