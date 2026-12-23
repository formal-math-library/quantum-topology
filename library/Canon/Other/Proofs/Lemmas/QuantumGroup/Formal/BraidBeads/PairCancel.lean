import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CommutatorTwoLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.LegAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Project

/-!
# A comultiplied element on two ends of a maximum or of a minimum

At a maximum the left leg multiplies from the left and the right one, with its antipode, from the
right; at a minimum two such legs of neighbouring maxima meet. By the antipode axioms a
comultiplied element on the two ends gives its counit.

## Main definitions

* `Canon.FormalQuantumGroup.rootCounit`: the counit, with values in any power.

## Main statements

* `Canon.FormalQuantumGroup.rootMerge_meet`: elements meeting in a merged leg.
* `Canon.FormalQuantumGroup.legAction_rootComul_cap`, `legAction_rootComul_cup`.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ}
  {m n M N : ℕ}

/-- Projecting a leg outside the chosen ones gives its counit. -/
theorem rootProject_rootLeg_of_forall_ne (σ : Fin m ↪ Fin n) {j : Fin n} (hj : ∀ i, σ i ≠ j)
    (u : PowerSeries (Free I k)) :
    rootProject a d σ (rootLeg a d j (mk a d u)) =
      rootMk a d m (HAdic.squareParameter (k := k)
        (scalarSeries (mapAlgHom (counit I k) u))) := by
  rw [rootLeg_mk, rootProject_rootMk, HAdic.mapAlgHom_squareParameter]
  congr 2
  ext p
  simp [legSeries, scalarSeries, mapAlgHom_apply, projectLegs_single, projectLeg,
    show ¬∃ i, σ i = j from fun ⟨i, hi⟩ ↦ hj i hi, -PiTensorProduct.singleAlgHom_apply]

/-- Placing a scalar series gives the scalar series. -/
theorem rootPlace_scalarSeries (σ : Fin m ↪ Fin n) (r : PowerSeries k) :
    rootPlace a d σ (rootMk a d m (HAdic.squareParameter (k := k) (scalarSeries r))) =
      rootMk a d n (HAdic.squareParameter (k := k) (scalarSeries r)) := by
  rw [rootPlace_rootMk, HAdic.mapAlgHom_squareParameter]
  congr 2
  ext p
  simp [scalarSeries, mapAlgHom_apply]

/-- The counit of `U_√ℏ`, with values in the scalars of a power. -/
def rootCounit (a : I → I → ℤ) (d : I → kˣ) (M : ℕ) :
    RootPower a d 1 →ₐ[PowerSeries k] RootPower a d M :=
  (rootPlace a d (Function.Embedding.ofIsEmpty (α := Fin 0))).comp
    (rootProject a d (Function.Embedding.ofIsEmpty (α := Fin 0)))

/-- The power without legs consists of scalars. -/
theorem exists_eq_algebraMap_of_zero (x : RootPower a d 0) :
    ∃ r : PowerSeries k, x = algebraMap (PowerSeries k) _ r := by
  have hsurj : ∀ c : ⨂[k] _ : Fin 0, Free I k, ∃ r : k, c = algebraMap k _ r := by
    intro c
    induction c using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      exact ⟨r, by rw [Algebra.algebraMap_eq_smul_one, Subsingleton.elim f 1]; rfl⟩
    | add y z hy hz =>
      obtain ⟨r, rfl⟩ := hy
      obtain ⟨s, rfl⟩ := hz
      exact ⟨r + s, (map_add _ r s).symm⟩
  obtain ⟨u, rfl⟩ := rootMk_surjective (a := a) (d := d) x
  choose r hr using fun p ↦ hsurj (coeff p u)
  refine ⟨PowerSeries.mk r, ?_⟩
  rw [algebraMap_rootPower]
  congr 1
  ext p
  simp [scalarSeries, hr p]

/-- The counit is one scalar in all powers. -/
theorem exists_rootCounit_eq (x : RootPower a d 1) :
    ∃ r : PowerSeries k, ∀ M, rootCounit a d M x = algebraMap (PowerSeries k) _ r := by
  obtain ⟨r, hr⟩ := exists_eq_algebraMap_of_zero
    (rootProject a d (Function.Embedding.ofIsEmpty (α := Fin 0)) x)
  exact ⟨r, fun M ↦ by rw [rootCounit, AlgHom.comp_apply, hr, AlgHom.commutes]⟩

/-- The counit on a leg. -/
theorem rootCounit_rootLeg (M : ℕ) (u : PowerSeries (Free I k)) :
    rootCounit a d M (rootLeg a d 0 (mk a d u)) =
      rootMk a d M (HAdic.squareParameter (k := k)
        (scalarSeries (mapAlgHom (counit I k) u))) := by
  rw [rootCounit, AlgHom.comp_apply, rootProject_rootLeg_of_forall_ne _ (fun i ↦ i.elim0),
    rootPlace_scalarSeries]

/-- The counit kills the generators. -/
theorem rootCounit_gen (M : ℕ) {x : Free I k} (hx : counit I k x = 0) :
    rootCounit a d M (rootLeg a d 0 (mk a d (C x))) = 0 := by
  rw [rootCounit_rootLeg, show mapAlgHom (counit I k) (C x) = 0 by
    ext p; simp [mapAlgHom_apply, hx], map_zero, map_zero, map_zero]

/-- Linear maps out of `U_√ℏ` agree if they agree on a subalgebra with the generators. -/
theorem rootPower_one_ext {L L' : RootPower a d 1 →ₗ[PowerSeries k] RootPower a d M}
    (S : Subalgebra k (RootPower a d 1)) (hS : ∀ x ∈ S, L x = L' x)
    (hH : ∀ i, rootLeg a d 0 (mk a d (C (freeH i))) ∈ S)
    (hE : ∀ i, rootLeg a d 0 (mk a d (C (freeE i))) ∈ S)
    (hF : ∀ i, rootLeg a d 0 (mk a d (C (freeF i))) ∈ S) : L = L' := by
  refine rootPower_linearMap_ext fun b ↦ hS _ ?_
  induction b using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    rw [show (C (c • PiTensorProduct.tprod k f) :
        PowerSeries (⨂[k] _ : Fin 1, Free I k)) = c • C (PiTensorProduct.tprod k f) by
      ext j; simp [coeff_C], AlgHom.map_smul_of_tower]
    refine Subalgebra.smul_mem _ ?_ c
    rw [rootMk_C_tprod, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    let φ : Free I k →ₐ[k] RootPower a d 1 :=
      (rootMk a d 1).comp ((HAdic.squareParameter (k := k)).comp
        ((legSeries (k := k) (A := Free I k) (0 : Fin 1)).comp (constSeries k (Free I k))))
    have hφ : ∀ y : Free I k, rootLeg a d 0 (mk a d (C y)) = φ y := fun y ↦
      rootLeg_mk (a := a) (d := d) _ _
    rw [hφ]
    induction f 0 using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 g =>
      rw [← hφ]
      rcases g with i | i | i
      exacts [hH i, hE i, hF i]
    | mul y z hy hz => rw [map_mul]; exact mul_mem hy hz
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- An element behind the merged leg and one in front of the other meet in it. -/
theorem rootMerge_meet {p q : Fin N} (hpq : p ≠ q) (Z : RootPower D.a d N)
    (v u : FormalQuantumGroup D.a d) :
    rootMerge D.a d p q (rootLeg D.a d q v * Z * rootLeg D.a d p u) =
      rootMerge D.a d p q (Z * rootLeg D.a d p (u * v)) := by
  refine LinearMap.congr_fun (rootPower_linearMap_ext
    (L := rootMergeLinear hpq ∘ₗ LinearMap.mulRight (PowerSeries k) (rootLeg D.a d p u) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (rootLeg D.a d q v))
    (L' := rootMergeLinear hpq ∘ₗ
      LinearMap.mulRight (PowerSeries k) (rootLeg D.a d p (u * v))) fun b ↦ ?_) Z
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    rootMergeLinear_apply]
  induction b using PiTensorProduct.induction_on with
  | add y z hy hz =>
    simp only [map_add, mul_add, add_mul] at hy hz ⊢
    rw [hy, hz]
  | smul_tprod c f =>
    rw [show (C (c • PiTensorProduct.tprod k f) :
        PowerSeries (⨂[k] _ : Fin N, Free I k)) = c • C (PiTensorProduct.tprod k f) by
      ext j; simp [coeff_C], AlgHom.map_smul_of_tower, mul_smul_comm, smul_mul_assoc,
      smul_mul_assoc, algebra_compatible_smul (PowerSeries k) c, rootMerge_smul hpq,
      algebra_compatible_smul (PowerSeries k) c, rootMerge_smul hpq]
    congr 1
    rw [rootMk_C_tprod, List.ofFn_eq_map]
    set g : Fin N → RootPower D.a d N :=
      fun i ↦ rootLeg D.a d i (FormalQuantumGroup.mk D.a d (C (f i))) with hg
    have hgS : ∀ i, g i ∈ legSupp D.a d {i} := fun i ↦ rootLeg_mem_legSupp i _
    suffices hl : ∀ l : List (Fin N), l.Nodup →
        rootMerge D.a d p q (rootLeg D.a d q v * (l.map g).prod * rootLeg D.a d p u) =
          rootMerge D.a d p q ((l.map g).prod * rootLeg D.a d p (u * v)) from
      hl _ (List.nodup_finRange N)
    intro l hnodup
    induction l with
    | nil =>
      have hc : Commute (rootLeg D.a d q v) (rootLeg D.a d p u) :=
        commute_of_mem_legSupp (by simpa using hpq.symm) (rootLeg_mem_legSupp q v)
          (rootLeg_mem_legSupp p u)
      have hp' : p ∉ ({q} : Finset (Fin N)) := by simpa using hpq
      have hq' : q ∉ ({p} : Finset (Fin N)) := by simpa using hpq.symm
      simp only [List.map_nil, List.prod_nil, mul_one, one_mul]
      rw [hc.eq, rootMerge_mul_left _ hpq (rootLeg_mem_legSupp p u) hq',
        rootMerge_rootLeg hpq hpq.symm, if_pos rfl, ← map_mul]
      have := rootMerge_mul_left (1 : RootPower D.a d N) hpq
        (rootLeg_mem_legSupp p (u * v)) hq'
      rw [mul_one, rootMerge_one, mul_one] at this
      exact this.symm
    | cons i l ih =>
      have hl := (List.nodup_cons.1 hnodup)
      have hih := ih hl.2
      rw [List.map_cons, List.prod_cons]
      set Q := (l.map g).prod
      rcases eq_or_ne i q with rfl | hiq
      · have hcQ : Commute (g i) Q := Commute.list_prod_right _ _ fun z hz ↦ by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
          exact commute_of_mem_legSupp
            (by simpa using fun e : i = j ↦ hl.1 (e ▸ hj)) (hgS i) (hgS j)
        have hcu : Commute (g i) (rootLeg D.a d p u) :=
          commute_of_mem_legSupp (by simpa using hpq.symm) (hgS i) (rootLeg_mem_legSupp p u)
        have hcuv : Commute (g i) (rootLeg D.a d p (u * v)) :=
          commute_of_mem_legSupp (by simpa using hpq.symm) (hgS i) (rootLeg_mem_legSupp p _)
        have hp' : p ∉ ({i} : Finset (Fin N)) := by simpa using hpq
        rw [hcQ.eq, ← mul_assoc, mul_assoc _ (g i), hcu.eq, ← mul_assoc,
          rootMerge_mul_right _ hpq (hgS i) hp', hih, mul_assoc Q (g i), hcuv.eq, ← mul_assoc,
          rootMerge_mul_right _ hpq (hgS i) hp']
      · have hc : Commute (g i) (rootLeg D.a d q v) :=
          commute_of_mem_legSupp (by simpa using hiq) (hgS i) (rootLeg_mem_legSupp q v)
        have hq' : q ∉ ({i} : Finset (Fin N)) := by simpa using hiq.symm
        rw [← mul_assoc, ← hc.eq, mul_assoc (g i), mul_assoc (g i),
          rootMerge_mul_left _ hpq (hgS i) hq', hih, mul_assoc (g i),
          rootMerge_mul_left _ hpq (hgS i) hq']

variable (h : IsStandardData D d w) {σ : Fin N → Fin M} {side : Fin N → Bool}
  (hinj : ∀ i j, i ≠ j → σ i ≠ σ j ∨ side i ≠ side j) {A B : Fin N} (hAB : A ≠ B)

/-- A comultiplied element, placed in two legs, as operators. -/
def pairComulAction : RootPower D.a d 1 →ₐ[PowerSeries k]
    Module.End (PowerSeries k) (RootPower D.a d M) :=
  (legAction h hinj).comp ((rootPlace D.a d (pairLeg hAB)).comp h.rootComul)

/-- The operator of a symbol whose comultiplication has two terms. -/
theorem pairComulAction_apply {x : Free I k} {u₀ u₁ v₀ v₁ : PowerSeries (Free I k)}
    (hx : comul d x = legSeries 0 u₀ * legSeries 1 u₁ + legSeries 0 v₀ * legSeries 1 v₁)
    (Z : RootPower D.a d M) :
    pairComulAction h hinj hAB (rootLeg D.a d 0 (mk D.a d (C x))) Z =
      legAction h hinj (rootLeg D.a d A (mk D.a d u₀))
          (legAction h hinj (rootLeg D.a d B (mk D.a d u₁)) Z) +
        legAction h hinj (rootLeg D.a d A (mk D.a d v₀))
          (legAction h hinj (rootLeg D.a d B (mk D.a d v₁)) Z) := by
  rw [pairComulAction, AlgHom.comp_apply, AlgHom.comp_apply, h.rootComul_rootLeg,
    HAdic.extend_apply_C, hx]
  simp only [map_add, map_mul, ← rootLeg_mk, rootPlace_rootLeg, pairLeg_zero, pairLeg_one,
    LinearMap.add_apply, Module.End.mul_apply]

include hAB in
/-- On the two ends of a maximum a comultiplied element gives its counit. -/
theorem legAction_rootComul_cap (hA : side A = false) (hB : side B = true) (hσ : σ A = σ B)
    (x : RootPower D.a d 1) :
    pairComulAction h hinj hAB x 1 = rootCounit D.a d M x := by
  let S : Subalgebra k (RootPower D.a d 1) :=
    { carrier := {y | pairComulAction h hinj hAB y 1 = rootCounit D.a d M y}
      mul_mem' := fun {y z} hy hz ↦ by
        obtain ⟨r, hr⟩ := exists_rootCounit_eq (a := D.a) (d := d) z
        simp only [Set.mem_ofPred_eq] at hy hz ⊢
        rw [map_mul, Module.End.mul_apply, hz, map_mul, hr M, Algebra.algebraMap_eq_smul_one,
          map_smul, hy, mul_smul_comm, mul_one]
      add_mem' := fun {y z} hy hz ↦ by
        simp only [Set.mem_ofPred_eq] at hy hz ⊢
        rw [map_add, LinearMap.add_apply, hy, hz, map_add]
      algebraMap_mem' := fun r ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [IsScalarTower.algebraMap_apply k (PowerSeries k) (RootPower D.a d 1), AlgHom.commutes,
          AlgHom.commutes, Module.algebraMap_end_apply]
        exact (Algebra.algebraMap_eq_smul_one _).symm }
  refine LinearMap.congr_fun (rootPower_one_ext
    (L := (pairComulAction h hinj hAB).toLinearMap.flip 1)
    (L' := (rootCounit D.a d M).toLinearMap) S (fun y hy ↦ hy) ?_ ?_ ?_) x <;> intro i
  all_goals
    show pairComulAction h hinj hAB _ 1 = _
    rw [rootCounit_gen M (by simp [counit, freeH, freeE, freeF])]
  · rw [pairComulAction_apply h hinj hAB
      (u₀ := C (freeH i)) (u₁ := 1) (v₀ := 1) (v₁ := C (freeH i)) (by simp [comul, freeH]),
      legAction_rootLeg_right h hinj hB, legAction_rootLeg_right h hinj hB,
      legAction_rootLeg_left h hinj hA, legAction_rootLeg_left h hinj hA, antipodeSeries_H, hσ]
    simp only [map_one, MulOpposite.unop_one, map_neg, one_mul, mul_one]
    abel
  · rw [pairComulAction_apply h hinj hAB
      (u₀ := C (freeE i)) (u₁ := 1) (v₀ := kSeries d i (freeH i)) (v₁ := C (freeE i))
      (by simp [comul, freeE]),
      legAction_rootLeg_right h hinj hB, legAction_rootLeg_right h hinj hB,
      legAction_rootLeg_left h hinj hA, legAction_rootLeg_left h hinj hA, antipodeSeries_E, hσ]
    simp only [map_one, MulOpposite.unop_one, one_mul, mul_one]
    rw [← map_mul, ← map_mul, ← map_add, ← map_add, mul_neg, ← mul_assoc,
      show kSeries d i (freeH i) * kSeries d i (-freeH i) = 1 by
        simp [kSeries, smul_neg, expSeries_mul_neg], one_mul, add_neg_cancel, map_zero, map_zero]
  · rw [pairComulAction_apply h hinj hAB
      (u₀ := C (freeF i)) (u₁ := kSeries d i (-freeH i)) (v₀ := 1) (v₁ := C (freeF i))
      (by simp [comul, freeF]),
      legAction_rootLeg_right h hinj hB, legAction_rootLeg_right h hinj hB,
      legAction_rootLeg_left h hinj hA, legAction_rootLeg_left h hinj hA,
      (antipodeSeries_kSeries d i).2, antipodeSeries_F, hσ]
    simp only [map_one, one_mul]
    rw [← map_mul, ← map_mul, ← map_add, ← map_add, add_neg_cancel, map_zero, map_zero]

include hAB in
/-- On the two ends of a minimum, between neighbouring maxima, a comultiplied element gives its
counit under what multiplies their values. -/
theorem legAction_rootComul_cup (hA : side A = true) (hB : side B = false) (hσ : σ A ≠ σ B)
    (Φ : RootPower D.a d M →ₗ[PowerSeries k] RootPower D.a d m)
    (hΦ : ∀ z, Φ (rootMerge D.a d (σ A) (σ B) z) = Φ z)
    (x : RootPower D.a d 1) (Z : RootPower D.a d M) :
    Φ (pairComulAction h hinj hAB x Z) = rootCounit D.a d m x * Φ Z := by
  have hmeet : ∀ (Y : RootPower D.a d M) (v u : FormalQuantumGroup D.a d),
      Φ (rootLeg D.a d (σ B) v * (Y * rootLeg D.a d (σ A) u)) =
        Φ (Y * rootLeg D.a d (σ A) (u * v)) := fun Y v u ↦ by
    rw [← hΦ, ← mul_assoc, rootMerge_meet hσ, hΦ]
  let S : Subalgebra k (RootPower D.a d 1) :=
    { carrier := {y | ∀ Y, Φ (pairComulAction h hinj hAB y Y) = rootCounit D.a d m y * Φ Y}
      mul_mem' := fun {y z} hy hz Y ↦ by
        rw [map_mul, Module.End.mul_apply, hy, hz, map_mul, mul_assoc]
      add_mem' := fun {y z} hy hz Y ↦ by
        rw [map_add, LinearMap.add_apply, map_add, hy, hz, map_add, add_mul]
      algebraMap_mem' := fun r Y ↦ by
        rw [IsScalarTower.algebraMap_apply k (PowerSeries k) (RootPower D.a d 1), AlgHom.commutes,
          AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
        exact Algebra.smul_def _ _ }
  refine LinearMap.congr_fun (rootPower_one_ext
    (L := Φ ∘ₗ (pairComulAction h hinj hAB).toLinearMap.flip Z)
    (L' := LinearMap.mulRight (PowerSeries k) (Φ Z) ∘ₗ (rootCounit D.a d m).toLinearMap) S
    (fun y hy ↦ hy Z) ?_ ?_ ?_) x <;> intro i Y
  all_goals
    rw [rootCounit_gen m (by simp [counit, freeH, freeE, freeF]), zero_mul]
  · rw [pairComulAction_apply h hinj hAB
      (u₀ := C (freeH i)) (u₁ := 1) (v₀ := 1) (v₁ := C (freeH i)) (by simp [comul, freeH]),
      legAction_rootLeg_left h hinj hB, legAction_rootLeg_left h hinj hB,
      legAction_rootLeg_right h hinj hA, legAction_rootLeg_right h hinj hA, antipodeSeries_H,
      map_add, mul_assoc (rootLeg D.a d (σ B) _), mul_assoc (rootLeg D.a d (σ B) _), hmeet, hmeet,
      ← map_add, ← mul_add, ← map_add, ← map_mul, ← map_mul, ← map_add]
    simp only [mul_one, map_one, MulOpposite.unop_one, one_mul, neg_add_cancel, map_zero,
      mul_zero]
  · rw [pairComulAction_apply h hinj hAB
      (u₀ := C (freeE i)) (u₁ := 1) (v₀ := kSeries d i (freeH i)) (v₁ := C (freeE i))
      (by simp [comul, freeE]),
      legAction_rootLeg_left h hinj hB, legAction_rootLeg_left h hinj hB,
      legAction_rootLeg_right h hinj hA, legAction_rootLeg_right h hinj hA, antipodeSeries_E,
      (antipodeSeries_kSeries d i).1, map_add, mul_assoc (rootLeg D.a d (σ B) _),
      mul_assoc (rootLeg D.a d (σ B) _), hmeet, hmeet,
      ← map_add, ← mul_add, ← map_add, ← map_mul, ← map_mul, ← map_add]
    simp only [mul_one, neg_add_cancel, map_zero, mul_zero]
  · rw [pairComulAction_apply h hinj hAB
      (u₀ := C (freeF i)) (u₁ := kSeries d i (-freeH i)) (v₀ := 1) (v₁ := C (freeF i))
      (by simp [comul, freeF]),
      legAction_rootLeg_left h hinj hB, legAction_rootLeg_left h hinj hB,
      legAction_rootLeg_right h hinj hA, legAction_rootLeg_right h hinj hA, antipodeSeries_F,
      map_add, mul_assoc (rootLeg D.a d (σ B) _), mul_assoc (rootLeg D.a d (σ B) _), hmeet, hmeet,
      ← map_add, ← mul_add, ← map_add, ← map_mul, ← map_mul, ← map_add]
    have hk : kSeries d i (freeH i : Free I k) * kSeries d i (-freeH i) = 1 := by
      rw [kSeries, kSeries, smul_neg, expSeries_mul_neg]
    simp only [map_one, MulOpposite.unop_one, one_mul, neg_mul, mul_assoc, hk, mul_one,
      neg_add_cancel, map_zero, mul_zero]

end Canon.FormalQuantumGroup

end
