import Canon.Export.QuantumGroup.DrinfeldTraceVanishing.Proofs
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalCompletedPower
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalQuantumGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Lattice

/-!
# The lattice of elements with divisible defects

The elements of the quantum group over `k⟦ℏ⟧` whose defect at every set `S` of legs is divisible by
`ℏ ^ |S|` form the subring `Canon.FormalQuantumGroup.IsStandardData.defectSubring`.  It is the
official lattice `Export.drinfeldLattice`, which asks this of the set of all legs only.

## Main statements

* `power_legsComul`: the iterated comultiplications into a set of legs.
* `power_defect`: the defects.
* `mem_defectSubring_iff`: the lattices agree.
-/

noncomputable section

namespace Published3.Links.DrinfeldLattice

open PowerSeries Canon Canon.FormalQuantumGroup Export Export.DrinfeldLattice
open QuantumGroup (UhB)
open QuantumGroup.UhB (halfParameter)
open Published3.Links.FormalQuantumGroup (powerLift powerLift_tensorLeg tensorMk_X seriesHom_ext)
open Published3.Links.CompletedPower

open scoped TensorProduct

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {m n : ℕ}

/-! ### Alternating sums -/

/-- An additive map takes alternating sums to alternating sums. -/
theorem map_subsetDefect {ι M N F : Type*} [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (g : Finset ι → M) (S : Finset ι) :
    f (subsetDefect g S) = subsetDefect (fun T => f (g T)) S := by
  simp [subsetDefect, map_sum, map_zsmul]

/-- The alternating sum over the subsets of an image. -/
theorem subsetDefect_map {ι κ M : Type*} [DecidableEq ι] [DecidableEq κ] [AddCommGroup M]
    (σ : ι ↪ κ) (g : Finset κ → M) (S : Finset ι) :
    subsetDefect g (S.map σ) = subsetDefect (fun T => g (T.map σ)) S := by
  induction S using Finset.induction generalizing g with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.map_insert, subsetDefect_insert _ (by simpa using hi), subsetDefect_insert _ hi, ih]
    simp only [Finset.map_insert]

/-! ### Placing the legs -/

section Place

/-- The class of a constant scalar. -/
theorem tensorMk_algebraMap (c : k) :
    tensorMk a d (PowerSeries.C (algebraMap k (⨂[k] _ : Fin n, Free I k) c)) =
      algebraMap k⟦X⟧ (TensorPower a d n) (PowerSeries.C c) := by
  change _ = tensorMk a d (scalarSeries (PowerSeries.C c))
  rw [scalarSeries, PowerSeries.map_C]

variable (a d) in
/-- The legs of a completed tensor power as legs of another one. -/
def place (σ : Fin m ↪ Fin n) : TensorPower a d m →ₐ[k⟦X⟧] TensorPower a d n :=
  powerLift (fun i => tensorLeg a d (σ i)) fun _ _ hij =>
    commute_tensorLeg_of_ne (σ.injective.ne hij)

/-- The value on the class of a series. -/
theorem place_tensorMk (σ : Fin m ↪ Fin n) (u : PowerSeries (⨂[k] _ : Fin m, Free I k)) :
    place a d σ (tensorMk a d u) = tensorMk a d (mapAlgHom (placeLegs (k := k) σ) u) := by
  refine DFunLike.congr_fun (seriesHom_ext
    (f := (place a d σ).toRingHom.comp (tensorMk a d).toRingHom)
    (g := (tensorMk a d).toRingHom.comp (mapAlgHom (placeLegs (k := k) σ)).toRingHom)
    ?_ ?_ (fun c => ?_) fun i u => ?_) u
  · simp [tensorMk_X]
  · simp [tensorMk_X, mapAlgHom_apply]
  · simp [tensorMk_algebraMap, mapAlgHom_apply]
  · exact (powerLift_tensorLeg _ _ i (mk a d u)).trans
      (congrArg (tensorMk a d) (HAdic.mapAlgHom_placeLegs_legSeries σ i u).symm)

variable (d) in
/-- The iterated comultiplication into the images of a set of legs under an increasing map. -/
theorem legsComulSymbol_map (σ : Fin m ↪o Fin n) (T : Finset (Fin m)) :
    legsComulSymbol (k := k) d (T.map σ.toEmbedding) =
      (mapAlgHom (placeLegs (k := k) σ.toEmbedding)).comp (legsComulSymbol d T) := by
  have hl (j : Fin m) (x : Free I k) :
      placeLegs (k := k) σ.toEmbedding (inLeg j x) = inLeg (σ j) x := by
    rw [placeLegs, tensorPowerLift_single]
    rfl
  refine FreeAlgebra.hom_ext (funext fun y => ?_)
  rcases y with i | i | i <;> simp only [Function.comp_apply, AlgHom.comp_apply]
  · rw [← freeH, legsComulSymbol_freeH, legsComulSymbol_freeH, Finset.sum_map, mapAlgHom_apply,
      PowerSeries.map_C]
    simp [hl, -PiTensorProduct.singleAlgHom_apply]
  · rw [← freeE, legsComulSymbol_freeE, legsComulSymbol_freeE, Finset.sum_map, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, mapAlgHom_expSeries_apply, map_smul, map_sum, Finset.filter_map, Finset.sum_map]
    simp [hl, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]
  · rw [← freeF, legsComulSymbol_freeF, legsComulSymbol_freeF, Finset.sum_map, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, mapAlgHom_expSeries_apply, map_neg, map_smul, map_sum, Finset.filter_map,
      Finset.sum_map]
    simp [hl, mapAlgHom_apply, -PiTensorProduct.singleAlgHom_apply]

variable {D : CartanDatum I} {w : List I} (h : IsStandardData D d w)

/-- The iterated comultiplication into the images of a set of legs under an increasing map. -/
theorem legsComul_map (σ : Fin m ↪o Fin n) (T : Finset (Fin m))
    (x : Canon.FormalQuantumGroup D.a d) :
    h.legsComul (T.map σ.toEmbedding) x = place D.a d σ.toEmbedding (h.legsComul T x) := by
  obtain ⟨u, rfl⟩ := FormalQuantumGroup.mk_surjective x
  rw [h.legsComul_mk, h.legsComul_mk, place_tensorMk, legsComulSymbol_map, HAdic.extend_map_left]

/-- The defect at the images of a set of legs under an increasing map. -/
theorem defect_map (σ : Fin m ↪o Fin n) (S : Finset (Fin m))
    (x : Canon.FormalQuantumGroup D.a d) :
    h.defect (S.map σ.toEmbedding) x = place D.a d σ.toEmbedding (h.defect S x) := by
  rw [h.defect_apply, h.defect_apply, subsetDefect_map, map_subsetDefect]
  simp only [legsComul_map]

/-- An element is in the lattice as soon as its defects at all of the legs are divisible. -/
theorem mem_defectLattice_iff_univ {x : Canon.FormalQuantumGroup D.a d} :
    x ∈ h.defectLattice ↔ ∀ n : ℕ, ∃ y : TensorPower D.a d n,
      h.defect Finset.univ x = (X : k⟦X⟧) ^ n • y := by
  rw [IsStandardData.mem_defectLattice_iff]
  refine ⟨fun hx n => by simpa using hx n Finset.univ, fun hx n S => ?_⟩
  obtain ⟨y, hy⟩ := hx S.card
  refine ⟨place D.a d (S.orderEmbOfFin rfl).toEmbedding y, ?_⟩
  rw [← map_smul, ← hy, ← defect_map]
  simp

end Place

/-! ### The official lattice -/

section Official

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (e : Canon.FormalQuantumGroup a d ≃ₐ[k⟦X⟧] A)

omit [Algebra ℚ k] in
/-- The unit is a pure tensor. -/
theorem pure_one : DrinfeldLattice.pure k (fun _ : Fin n => (1 : A)) = 1 :=
  map_one (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A))

omit [Algebra ℚ k] in
/-- An element in a leg is a pure tensor. -/
theorem leg_eq (l : Fin n) (x : A) :
    CompletedPower.leg k A l x = DrinfeldLattice.pure k (Pi.mulSingle l x) :=
  rfl

/-- The exponential of a sum of copies of a symbol in the legs `S`. -/
theorem power_expSeries (S : Finset (Fin n)) (c : k) (x : Free I k) :
    power n e (tensorMk a d (expSeries (k := k) (c • ∑ l ∈ S, inLeg l x))) =
      DrinfeldLattice.pure k fun l =>
        if l ∈ S then e (FormalQuantumGroup.mk a d (expSeries (k := k) (c • x))) else 1 := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, smul_zero, expSeries_zero_eq_one, map_one, map_one, ← pure_one]
    simp
  | insert l S hl ih =>
    have hc : Commute (c • inLeg (k := k) l x) (c • ∑ j ∈ S, inLeg j x) :=
      ((Commute.sum_right _ _ _ fun j hj => commute_singleAlgHom
        (ne_of_mem_of_not_mem hj hl).symm x x).smul_left c).smul_right c
    have hs : tensorMk a d (expSeries (k := k) (c • inLeg l x)) =
        tensorLeg a d l (FormalQuantumGroup.mk a d (expSeries (k := k) (c • x))) := by
      rw [tensorLeg_mk, legSeries, mapAlgHom_expSeries_apply, map_smul]
    rw [Finset.sum_insert hl, smul_add, expSeries_add_of_commute hc, map_mul, map_mul, ih, hs,
      power_tensorLeg, leg_eq, pure_mul_pure]
    congr 1
    funext j
    by_cases hj : j = l
    · subst hj
      simp [hl]
    · simp [hj]

omit [Algebra ℚ k] in
/-- A pure tensor with a zero factor vanishes. -/
theorem pure_eq_zero (f : Fin n → A) (l : Fin n) (h : f l = 0) : DrinfeldLattice.pure k f = 0 := by
  rw [DrinfeldLattice.pure, MultilinearMap.map_coord_zero (PiTensorProduct.tprod k⟦X⟧) l h,
    map_zero]

variable {C : QuantumGroup.CartanDatum I} {w : List I} (h : IsStandardData C.toOther d w)
  (hd : ∀ i, (d i : k) = C.d i)

open Published3.Links.FormalQuantumGroup (equiv equiv_H equiv_E equiv_F equiv_kSeries)

omit [Algebra ℚ k] in
/-- The counit in the legs outside `T`, on a pure tensor whose factors there have counit one. -/
theorem gMap_pure_eq {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (T : Finset (Fin n)) {f g : Fin n → A}
    (hT : ∀ l ∈ T, f l = g l) (h1 : ∀ l ∉ T, ε (f l) = 1 ∧ g l = 1) :
    gMap ε T (DrinfeldLattice.pure k f) = DrinfeldLattice.pure k g := by
  classical
  rw [gMap_pure]
  congr 1
  funext l
  split_ifs with hl
  · exact hT l hl
  · rw [augUnit_apply, (h1 l hl).1, (h1 l hl).2, map_one]

omit [Algebra ℚ k] in
/-- The counit in the legs outside `T`, on a pure tensor with a factor of counit zero there. -/
theorem gMap_pure_eq_zero {ε : A →ₐ[k⟦X⟧] k⟦X⟧} (T : Finset (Fin n)) {f : Fin n → A} {l : Fin n}
    (hl : l ∉ T) (h0 : ε (f l) = 0) : gMap ε T (DrinfeldLattice.pure k f) = 0 := by
  classical
  rw [gMap_pure]
  exact pure_eq_zero _ l (by rw [if_neg hl, augUnit_apply, h0, map_zero])

/-- The inverse of `K_i`. -/
theorem equiv_kSeries_neg (i : I) :
    equiv C d hd (FormalQuantumGroup.mk C.toOther.a d (expSeries (k := k) (-half d i • freeH i))) =
      ((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) := by
  refine Units.eq_inv_of_mul_eq_one_left ?_
  rw [← equiv_kSeries hd i, ← map_mul, ← map_mul, kSeries, neg_smul, expSeries_mul_neg, map_one,
    map_one]

/-- **The iterated comultiplications.**  The iterated comultiplication into a set of legs is the
official iterated coproduct with the counit in the other legs. -/
theorem power_legsComul (T : Finset (Fin n)) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    power n (equiv C d hd) (h.legsComul T x) =
      gMap (UhB.counit k C (halfParameter k)) T
        (iteratedComul k C (halfParameter k) n (equiv C d hd x)) := by
  classical
  set e := equiv C d hd
  suffices hs : ∀ y, power n e (h.legsComul T (e.symm y)) =
      gMap (UhB.counit k C (halfParameter k)) T (iteratedComul k C (halfParameter k) n y) by
    simpa using hs (e x)
  refine fun y => DFunLike.congr_fun
    (f := ((power n e).toAlgHom.comp (h.legsComul T)).comp e.symm.toAlgHom)
    (g := (gMap (UhB.counit k C (halfParameter k)) T).comp (iteratedComul k C (halfParameter k) n))
    (UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_) y
  · change power n e (h.legsComul T (e.symm _)) =
      gMap _ T (iteratedComul k C (halfParameter k) n _)
    rw [(iteratedComul_values n i).1, e.symm_apply_eq.2 (equiv_E hd i).symm, E, h.legsComul_mk,
      HAdic.extend_apply_C, legsComulSymbol_freeE, map_sum, map_sum, map_sum,
      ← Finset.sum_subset (Finset.subset_univ T) fun l _ hl => ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, map_mul, power_expSeries, ← legSeries_C_apply, ← tensorLeg_mk, power_tensorLeg,
        leg_eq, pure_mul_pure, ← E, equiv_E, ← kSeries, equiv_kSeries]
      refine (gMap_pure_eq T (fun j hj => ?_) fun j hj => ?_).symm
      · rcases lt_trichotomy j l with hjl | rfl | hjl
        · simp [hjl, hjl.ne, hj]
        · simp
        · simp [hjl.not_gt, hjl.ne']
      · have hjl : j ≠ l := fun e => hj (e ▸ hl)
        by_cases h' : j < l <;> simp [hj, hjl, h', UhB.counit_K]
    · exact gMap_pure_eq_zero T hl (by simp [UhB.counit_E])
  · change power n e (h.legsComul T (e.symm _)) =
      gMap _ T (iteratedComul k C (halfParameter k) n _)
    rw [(iteratedComul_values n i).2.1, e.symm_apply_eq.2 (equiv_F hd i).symm, F, h.legsComul_mk,
      HAdic.extend_apply_C, legsComulSymbol_freeF, map_sum, map_sum, map_sum,
      ← Finset.sum_subset (Finset.subset_univ T) fun l _ hl => ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hn : -(half d i • ∑ j ∈ T.filter (l < ·), inLeg (k := k) j (freeH i)) =
          -half d i • ∑ j ∈ T.filter (l < ·), inLeg j (freeH i) := (neg_smul _ _).symm
      rw [map_mul, map_mul, hn, power_expSeries, ← legSeries_C_apply, ← tensorLeg_mk,
        power_tensorLeg, leg_eq, pure_mul_pure, ← F, equiv_F, equiv_kSeries_neg]
      refine (gMap_pure_eq T (fun j hj => ?_) fun j hj => ?_).symm
      · rcases lt_trichotomy j l with hjl | rfl | hjl
        · simp [hjl, hjl.ne, hjl.not_gt]
        · simp
        · simp [hjl.not_gt, hjl.ne', hjl, hj]
      · have hjl : j ≠ l := fun e => hj (e ▸ hl)
        by_cases h' : j < l <;> simp [hj, hjl, h', UhB.counit_K_inv]
    · exact gMap_pure_eq_zero T hl (by simp [UhB.counit_F])
  · change power n e (h.legsComul T (e.symm _)) =
      gMap _ T (iteratedComul k C (halfParameter k) n _)
    rw [(iteratedComul_values n i).2.2.1, e.symm_apply_eq.2 (equiv_H hd i).symm, H, h.legsComul_mk,
      HAdic.extend_apply_C, legsComulSymbol_freeH, map_sum, map_sum, map_sum, map_sum,
      ← Finset.sum_subset (Finset.subset_univ T) fun l _ hl => ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      rw [← legSeries_C_apply, ← tensorLeg_mk, power_tensorLeg, leg_eq, ← H, equiv_H]
      refine (gMap_pure_eq T (fun j hj => ?_) fun j hj => ?_).symm
      · simp [Pi.mulSingle_apply]
      · have hjl : j ≠ l := fun e => hj (e ▸ hl)
        simp [hjl]
    · exact gMap_pure_eq_zero T hl (by simp [UhB.counit_H])

/-- **The defects.**  The defect at all of the legs is the official one. -/
theorem power_defect (x : Canon.FormalQuantumGroup C.toOther.a d) :
    power n (equiv C d hd) (h.defect Finset.univ x) =
      uhDefect k C (halfParameter k) n (equiv C d hd x) := by
  rw [h.defect_apply, map_subsetDefect]
  simp only [power_legsComul h hd]
  refine (subsetDefect_eq_of_sum_powerset
    (f := fun S => qMap (UhB.counit k C (halfParameter k)) S
      (iteratedComul k C (halfParameter k) n (equiv C d hd x)))
    fun U _ => sum_powerset_qMap _ U _).trans ?_
  exact congrArg (fun f => f (iteratedComul k C (halfParameter k) n (equiv C d hd x)))
    (qMap_univ (UhB.counit k C (halfParameter k)))

/-- The elements with divisible defects are those of the official Drinfeld lattice. -/
theorem mem_defectLattice_iff (x : Canon.FormalQuantumGroup C.toOther.a d) :
    x ∈ h.defectLattice ↔ equiv C d hd x ∈ drinfeldLattice k C (halfParameter k) := by
  rw [mem_defectLattice_iff_univ, drinfeldLattice, Submodule.mem_iInf]
  refine forall_congr' fun n => ?_
  rw [Submodule.mem_comap, LinearMap.mem_range, ← power_defect h hd]
  refine ⟨fun ⟨y, hy⟩ => ⟨power n (equiv C d hd) y, ?_⟩, fun ⟨y, hy⟩ =>
    ⟨(power n (equiv C d hd)).symm y, ?_⟩⟩
  · rw [hy, map_smul, LinearMap.lsmul_apply]
  · rw [← map_smul, AlgEquiv.eq_symm_apply, ← hy, LinearMap.lsmul_apply]

end Official

/-- **The lattice of elements with divisible defects** is the official Drinfeld lattice. -/
theorem mem_defectSubring_iff {I k : Type*} [Fintype I] [Field k] [CharZero k] [Algebra ℚ k]
    {C : QuantumGroup.CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData C.toOther d w)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    x ∈ h.defectSubring ↔
      Published3.Links.FormalQuantumGroup.equiv C d h.coe_scaling x ∈
        drinfeldLattice k C (halfParameter k) :=
  mem_defectLattice_iff h h.coe_scaling x

end Published3.Links.DrinfeldLattice
