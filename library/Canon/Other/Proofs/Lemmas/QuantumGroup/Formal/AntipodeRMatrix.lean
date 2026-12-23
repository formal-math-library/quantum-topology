import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeLegs
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Counit
import Mathlib.Tactic.Abel

/-!
# The antipode and the universal R-matrix

For a Cartan datum of finite type the universal R-matrix of `U_ℏ` satisfies
`(S ⊗ id) R = R⁻¹` and `(S ⊗ S) R = R` modulo the relations: both follow from the hexagon
identities, the counit and the antipode axiom.

## Main statements

* `Canon.FormalQuantumGroup.antipodeFirst_mul_mem`: `(S ⊗ id) R` is inverse to `R`.
* `Canon.FormalQuantumGroup.antipodeBoth_sub_mem`: `(S ⊗ S) R = R`.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ)

omit [Algebra ℚ k] in
/-- Placing a product of series in the legs of the square in two legs of the cube. -/
theorem placeLegs_legSeries (σ : Fin 2 ↪ Fin 3) (u v : PowerSeries (Free I k)) :
    mapAlgHom (placeLegs (k := k) σ) (legSeries 0 u * legSeries 1 v) =
      legSeries (σ 0) u * legSeries (σ 1) v := by
  rw [map_mul, HAdic.mapAlgHom_placeLegs_legSeries, HAdic.mapAlgHom_placeLegs_legSeries]

omit [Algebra ℚ k] in
/-- Maps applied in each degree fix `ℏ`. -/
theorem mapAlgHom_X {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] (g : A →ₐ[k] B) :
    mapAlgHom g PowerSeries.X = PowerSeries.X := by
  simp [mapAlgHom_apply]

section Values

variable {A : Type*} [Ring A] [Algebra k A] {ι : Fin 2 → Free I k →ₐ[k] A}
  (hι : ∀ x y, Commute (ι 0 x) (ι 1 y))

/-- The square mapped into an algebra by two commuting maps of its legs. -/
def squareLift : (⨂[k] _ : Fin 2, Free I k) →ₐ[k] A :=
  tensorPowerLift ι fun i j h x y ↦ by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl h, hι x y, (hι y x).symm, absurd rfl h]

omit [Algebra ℚ k] in
/-- `squareLift` on a leg. -/
theorem mapAlgHom_squareLift_leg (l : Fin 2) (u : PowerSeries (Free I k)) :
    mapAlgHom (squareLift hι) (legSeries l u) = mapAlgHom (ι l) u := by
  ext N
  simp [squareLift, legSeries, mapAlgHom_apply, tensorPowerLift_single,
    -PiTensorProduct.singleAlgHom_apply]

/-- `cubeRight` on the two outer legs, at `1`, on a product of series in the legs. -/
theorem cubeRight_leg13_legs (u v : PowerSeries (Free I k)) (z : PowerSeries A) :
    cubeRight d hι (HAdic.leg13 (legSeries 0 u * legSeries 1 v)) z =
      z * mapAlgHom (ι 1) (antipodeSeries d v).unop *
        mapAlgHom (ι 0) (antipodeSeries d u).unop := by
  rw [HAdic.leg13, placeLegs_legSeries, map_mul, Module.End.mul_apply]
  change cubeRight d hι (legSeries (![0, 2] (0 : Fin 2) : Fin 3) u)
    (cubeRight d hι (legSeries (![0, 2] (1 : Fin 2) : Fin 3) v) z) = _
  rw [cubeRight_leg_outer, cubeRight_leg_outer]

/-- `cubeLeft` on the two outer legs, on a product of series in the legs. -/
theorem cubeLeft_leg13_legs (u v : PowerSeries (Free I k)) (z : PowerSeries A) :
    (cubeLeft d hι (HAdic.leg13 (legSeries 0 u * legSeries 1 v))).unop z =
      mapAlgHom (ι 0) (antipodeSeries d u).unop * z * mapAlgHom (ι 1) v := by
  rw [HAdic.leg13, placeLegs_legSeries, map_mul, unop_mul, Module.End.mul_apply]
  change (cubeLeft d hι (legSeries (Fin.succ (1 : Fin 2)) v)).unop
    ((cubeLeft d hι (legSeries 0 u)).unop z) = _
  rw [cubeLeft_leg_succ, cubeLeft_leg₀]

/-- `cubeLeft` on the last two legs multiplies on the right. -/
theorem cubeLeft_leg23 (w : PowerSeries (⨂[k] _ : Fin 2, Free I k)) (z : PowerSeries A) :
    (cubeLeft d hι (HAdic.leg23 w)).unop z = z * mapAlgHom (squareLift hι) w := by
  refine squareSeries_ext (L := HAdic.applyOpAt ((cubeLeft d hι).comp HAdic.leg23) z)
    (M := HAdic.seriesMulLeft z ∘ₗ (mapAlgHom (squareLift hι)).toLinearMap)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) w
  · simp only [HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul, show HAdic.leg23 (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) =
      PowerSeries.X from mapAlgHom_X _, cubeLeft_X_mul]
  · simp only [LinearMap.comp_apply, HAdic.seriesMulLeft_apply, AlgHom.toLinearMap_apply]
    rw [map_mul, mapAlgHom_X, ← mul_assoc, (PowerSeries.commute_X z).eq, mul_assoc]
  · simp only [HAdic.applyOpAt_apply, AlgHom.comp_apply, LinearMap.comp_apply,
      HAdic.seriesMulLeft_apply, AlgHom.toLinearMap_apply]
    rw [HAdic.leg23, placeLegs_legSeries, map_mul, unop_mul, Module.End.mul_apply]
    change (cubeLeft d hι (legSeries (Fin.succ (1 : Fin 2)) (PowerSeries.C y))).unop
      ((cubeLeft d hι (legSeries (Fin.succ (0 : Fin 2)) (PowerSeries.C x))).unop z) = _
    rw [cubeLeft_leg_succ, cubeLeft_leg_succ, mul_assoc, map_mul, mapAlgHom_squareLift_leg,
      mapAlgHom_squareLift_leg]

/-- `cubeRight` on the outer legs multiplies on the right by its value at `1`. -/
theorem cubeRight_leg13 (w : PowerSeries (⨂[k] _ : Fin 2, Free I k)) (z : PowerSeries A) :
    cubeRight d hι (HAdic.leg13 w) z = z * cubeRight d hι (HAdic.leg13 w) 1 := by
  refine squareSeries_ext (L := HAdic.applyAt ((cubeRight d hι).comp HAdic.leg13) z)
    (M := HAdic.seriesMulLeft z ∘ₗ HAdic.applyAt ((cubeRight d hι).comp HAdic.leg13) 1)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) w
  · simp only [HAdic.applyAt_apply, AlgHom.comp_apply]
    rw [map_mul, show HAdic.leg13 (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) =
      PowerSeries.X from mapAlgHom_X _, cubeRight_X_mul]
  · simp only [LinearMap.comp_apply, HAdic.seriesMulLeft_apply, HAdic.applyAt_apply,
      AlgHom.comp_apply]
    rw [map_mul, show HAdic.leg13 (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) =
      PowerSeries.X from mapAlgHom_X _, cubeRight_X_mul, ← mul_assoc,
      (PowerSeries.commute_X z).eq, mul_assoc]
  · simp only [LinearMap.comp_apply, HAdic.seriesMulLeft_apply, HAdic.applyAt_apply,
      AlgHom.comp_apply]
    rw [cubeRight_leg13_legs, cubeRight_leg13_legs, one_mul, mul_assoc]

/-- `cubeRight` on the first two legs at `1` is `cubeLeft` on the outer legs at `1`. -/
theorem cubeRight_leg12 (w : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    cubeRight d hι (HAdic.leg12 w) 1 = (cubeLeft d hι (HAdic.leg13 w)).unop 1 := by
  refine squareSeries_ext (L := HAdic.applyAt ((cubeRight d hι).comp HAdic.leg12) 1)
    (M := HAdic.applyOpAt ((cubeLeft d hι).comp HAdic.leg13) 1)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) w
  · simp only [HAdic.applyAt_apply, AlgHom.comp_apply]
    rw [map_mul, show HAdic.leg12 (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) =
      PowerSeries.X from mapAlgHom_X _, cubeRight_X_mul]
  · simp only [HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul, show HAdic.leg13 (PowerSeries.X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) =
      PowerSeries.X from mapAlgHom_X _, cubeLeft_X_mul]
  · simp only [HAdic.applyAt_apply, AlgHom.comp_apply, HAdic.applyOpAt_apply]
    rw [cubeLeft_leg13_legs, HAdic.leg12, placeLegs_legSeries, map_mul, Module.End.mul_apply]
    change cubeRight d hι (legSeries (![0, 2] (0 : Fin 2) : Fin 3) (PowerSeries.C x))
      (cubeRight d hι (legSeries 1 (PowerSeries.C y)) 1) = _
    rw [cubeRight_leg₁, cubeRight_leg_outer, mul_one, mul_one]
    exact (HAdic.commute_of_coeff fun i j ↦ by
      simp only [mapAlgHom_apply, coeff_map, PowerSeries.map_C, RingHom.coe_coe]
      rw [coeff_C]
      split_ifs
      exacts [hι _ _, Commute.zero_right _]).eq.symm

/-- The operator of a leg of the comultiplication at `1` is the counit. -/
theorem cubeLeft_comulFirst_one (x : Free I k) :
    (cubeLeft d hι (comulFirst (comul d) (inLeg 0 x))).unop 1 =
      algebraMap k _ (counit I k x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, -PiTensorProduct.singleAlgHom_apply]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, unop_mul, Module.End.mul_apply, hx,
      Algebra.algebraMap_eq_smul_one, map_smul, hy, map_mul, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul]
  | add x y hx hy => simp [hx, hy, -PiTensorProduct.singleAlgHom_apply]
  | grade1 g =>
    rw [← AlgHom.comp_apply (comulFirst (comul d)) (inLeg 0), comulFirst_comp_zero,
      AlgHom.comp_apply]
    have key : ∀ p q r t : PowerSeries (Free I k), comul d (FreeAlgebra.ι k g) =
          legSeries 0 p * legSeries 1 q + legSeries 0 r * legSeries 1 t →
        (cubeLeft d hι (mapAlgHom (placeLegs ⟨![(0 : Fin 3), 1], by decide⟩)
          (comul d (FreeAlgebra.ι k g)))).unop 1 =
          mapAlgHom (ι 0) ((convolveLeft d (comul d (FreeAlgebra.ι k g))).unop 1) := by
      intro p q r t e
      rw [e, map_add, map_add, unop_add, LinearMap.add_apply, placeLegs_legSeries,
        placeLegs_legSeries, map_mul, map_mul, unop_mul, unop_mul, Module.End.mul_apply,
        Module.End.mul_apply, map_add (convolveLeft d), unop_add, LinearMap.add_apply,
        convolveLeft_legs, convolveLeft_legs]
      change (cubeLeft d hι (legSeries (Fin.succ (0 : Fin 2)) q)).unop
          ((cubeLeft d hι (legSeries 0 p)).unop 1) +
        (cubeLeft d hι (legSeries (Fin.succ (0 : Fin 2)) t)).unop
          ((cubeLeft d hι (legSeries 0 r)).unop 1) = _
      rw [cubeLeft_leg₀, cubeLeft_leg₀, cubeLeft_leg_succ, cubeLeft_leg_succ, mul_one, mul_one,
        mul_one, mul_one, map_add, map_mul, map_mul]
    have h : ∃ p q r t : PowerSeries (Free I k), comul d (FreeAlgebra.ι k g) =
        legSeries 0 p * legSeries 1 q + legSeries 0 r * legSeries 1 t := by
      rcases g with i | i | i
      · exact ⟨PowerSeries.C (freeH i), 1, 1, PowerSeries.C (freeH i), by simp [comul]⟩
      · exact ⟨PowerSeries.C (freeE i), 1, kSeries d i (freeH i), PowerSeries.C (freeE i),
          by simp [comul]⟩
      · exact ⟨PowerSeries.C (freeF i), kSeries d i (-freeH i), 1, PowerSeries.C (freeF i),
          by simp [comul]⟩
    obtain ⟨p, q, r, t, e⟩ := h
    rw [key p q r t e, convolveLeft_comul, AlgHom.commutes]

/-- The operator of a leg of the comultiplication at `1` is the counit. -/
theorem cubeRight_comulSecond_one (x : Free I k) :
    cubeRight d hι (comulSecond (comul d) (inLeg 1 x)) 1 = algebraMap k _ (counit I k x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one, -PiTensorProduct.singleAlgHom_apply]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, hy, Algebra.algebraMap_eq_smul_one,
      map_smul, hx, map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_smul, mul_comm]
  | add x y hx hy => simp [hx, hy, -PiTensorProduct.singleAlgHom_apply]
  | grade1 g =>
    rw [← AlgHom.comp_apply (comulSecond (comul d)) (inLeg 1), comulSecond_comp_one,
      AlgHom.comp_apply]
    have key : ∀ p q r t : PowerSeries (Free I k), comul d (FreeAlgebra.ι k g) =
          legSeries 0 p * legSeries 1 q + legSeries 0 r * legSeries 1 t →
        cubeRight d hι (mapAlgHom (placeLegs ⟨![(1 : Fin 3), 2], by decide⟩)
          (comul d (FreeAlgebra.ι k g))) 1 =
          mapAlgHom (ι 1) (convolveRight d (comul d (FreeAlgebra.ι k g)) 1) := by
      intro p q r t e
      rw [e, map_add, map_add, LinearMap.add_apply, placeLegs_legSeries,
        placeLegs_legSeries, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, map_add (convolveRight d), LinearMap.add_apply,
        convolveRight_legs, convolveRight_legs]
      change cubeRight d hι (legSeries 1 p)
          (cubeRight d hι (legSeries (![0, 2] (1 : Fin 2) : Fin 3) q) 1) +
        cubeRight d hι (legSeries 1 r)
          (cubeRight d hι (legSeries (![0, 2] (1 : Fin 2) : Fin 3) t) 1) = _
      rw [cubeRight_leg_outer, cubeRight_leg_outer, cubeRight_leg₁, cubeRight_leg₁, one_mul,
        one_mul, mul_one, mul_one, map_add, map_mul, map_mul]
    have h : ∃ p q r t : PowerSeries (Free I k), comul d (FreeAlgebra.ι k g) =
        legSeries 0 p * legSeries 1 q + legSeries 0 r * legSeries 1 t := by
      rcases g with i | i | i
      · exact ⟨PowerSeries.C (freeH i), 1, 1, PowerSeries.C (freeH i), by simp [comul]⟩
      · exact ⟨PowerSeries.C (freeE i), 1, kSeries d i (freeH i), PowerSeries.C (freeE i),
          by simp [comul]⟩
      · exact ⟨PowerSeries.C (freeF i), kSeries d i (-freeH i), 1, PowerSeries.C (freeF i),
          by simp [comul]⟩
    obtain ⟨p, q, r, t, e⟩ := h
    rw [key p q r t e, convolveRight_comul, AlgHom.commutes]

/-- `(m (S ⊗ id) ⊗ id)` after `Δ ⊗ id` is the counit in the first leg. -/
theorem cubeLeft_extend_comulFirst (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    (cubeLeft d hι (HAdic.extend (comulFirst (comul d)) u)).unop 1 =
      mapAlgHom (ι 1) (oneLeg (mapAlgHom (HAdic.counitLeg (counit I k) 0) u)) := by
  refine squareSeries_ext
    (L := HAdic.applyOpAt ((cubeLeft d hι).comp (HAdic.extend (comulFirst (comul d)))) 1)
    (M := ((mapAlgHom (ι 1)).comp ((oneLeg).comp
      (mapAlgHom (HAdic.counitLeg (counit I k) (0 : Fin 2))))).toLinearMap)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) u
  · simp only [HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul, HAdic.extend_X, cubeLeft_X_mul]
  · simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
    simp only [oneLeg]
    rw [map_mul, mapAlgHom_X, map_mul, mapAlgHom_X, map_mul, mapAlgHom_X]
  · simp only [HAdic.applyOpAt_apply, AlgHom.comp_apply, AlgHom.toLinearMap_apply]
    rw [map_mul, map_mul, unop_mul, Module.End.mul_apply, legSeries_C_apply, legSeries_C_apply,
      HAdic.extend_apply_C, HAdic.extend_apply_C, cubeLeft_comulFirst_one,
      ← AlgHom.comp_apply (comulFirst (comul d)), comulFirst_comp_one, AlgHom.comp_apply]
    change (cubeLeft d hι (legSeries (Fin.succ (1 : Fin 2)) (PowerSeries.C y))).unop _ = _
    rw [cubeLeft_leg_succ, ← map_mul PowerSeries.C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    simp only [oneLeg, mapAlgHom_apply, PowerSeries.map_C, RingHom.coe_coe, smul_constant, map_mul,
      HAdic.counitLeg, tensorPowerLift_single]
    simp [oneLeg, tensorPowerLift_single, Algebra.smul_def, -PiTensorProduct.singleAlgHom_apply]

/-- `(S ⊗ m (id ⊗ S))` after `id ⊗ Δ` is the antipode of the counit in the second leg. -/
theorem cubeRight_extend_comulSecond (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    cubeRight d hι (HAdic.extend (comulSecond (comul d)) u) 1 =
      mapAlgHom (ι 0) (antipodeSeries d
        (oneLeg (mapAlgHom (HAdic.counitLeg (counit I k) 1) u))).unop := by
  refine squareSeries_ext
    (L := HAdic.applyAt ((cubeRight d hι).comp (HAdic.extend (comulSecond (comul d)))) 1)
    (M := (mapAlgHom (ι 0)).toLinearMap ∘ₗ (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ
      ((antipodeSeries d).comp ((oneLeg).comp
        (mapAlgHom (HAdic.counitLeg (counit I k) (1 : Fin 2))))).toLinearMap)
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_) u
  · simp only [HAdic.applyAt_apply, AlgHom.comp_apply]
    rw [map_mul, HAdic.extend_X, cubeRight_X_mul]
  · have hS := antipodeSeries_scalarSeries d (PowerSeries.X : PowerSeries k)
    rw [scalarSeries, PowerSeries.map_X] at hS
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      LinearEquiv.coe_coe, MulOpposite.coe_opLinearEquiv_symm]
    simp only [oneLeg]
    rw [map_mul, mapAlgHom_X, map_mul, mapAlgHom_X, map_mul, hS, unop_mul, unop_op, map_mul,
      mapAlgHom_X, (PowerSeries.commute_X _).eq]
  · simp only [HAdic.applyAt_apply, AlgHom.comp_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      MulOpposite.coe_opLinearEquiv_symm]
    rw [map_mul, map_mul, Module.End.mul_apply, legSeries_C_apply, legSeries_C_apply,
      HAdic.extend_apply_C, HAdic.extend_apply_C, cubeRight_comulSecond_one,
      ← AlgHom.comp_apply (comulSecond (comul d)), comulSecond_comp_zero, AlgHom.comp_apply]
    change cubeRight d hι (legSeries (![0, 2] (0 : Fin 2) : Fin 3) (PowerSeries.C x)) _ = _
    rw [cubeRight_leg_outer, ← map_mul PowerSeries.C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, ← map_smul, ← unop_smul, ← map_smul]
    congr 3
    simp only [oneLeg, mapAlgHom_apply, PowerSeries.map_C, RingHom.coe_coe, smul_constant, map_mul,
      HAdic.counitLeg, tensorPowerLift_single]
    simp [oneLeg, tensorPowerLift_single, Algebra.smul_def, Algebra.commutes, Fin.insertNth,
      Fin.succAboveCases, -PiTensorProduct.singleAlgHom_apply]

end Values

omit [Algebra ℚ k] in
/-- The legs of the square give back the square. -/
theorem mapAlgHom_squareLift_inLeg (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    mapAlgHom (squareLift (commute_inLeg (I := I) (k := k))) u = u := by
  refine squareSeries_ext
    (L := (mapAlgHom (squareLift (commute_inLeg (I := I) (k := k)))).toLinearMap)
    (M := LinearMap.id) (fun x ↦ ?_) (fun x ↦ rfl) (fun x y ↦ ?_) u
  · simp only [AlgHom.toLinearMap_apply]
    rw [map_mul, mapAlgHom_X]
  · simp only [AlgHom.toLinearMap_apply, LinearMap.id_apply]
    rw [map_mul, mapAlgHom_squareLift_leg, mapAlgHom_squareLift_leg]
    rfl

/-- `S ⊗ id` on series over the square. -/
def antipodeFirst (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  (cubeLeft d (commute_inLeg (I := I) (k := k)) (HAdic.leg13 u)).unop 1

/-- `S ⊗ S` on series over the square. -/
def antipodeBoth (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  cubeRight d (commute_inLeg (I := I) (k := k)) (HAdic.leg13 u) 1

/-- `S ⊗ id` on a product of series in the legs. -/
theorem antipodeFirst_legs (u v : PowerSeries (Free I k)) :
    antipodeFirst d (legSeries 0 u * legSeries 1 v) =
      legSeries 0 (antipodeSeries d u).unop * legSeries 1 v := by
  rw [antipodeFirst, cubeLeft_leg13_legs, mul_one]
  rfl

/-- `S ⊗ S` on a product of series in the legs. -/
theorem antipodeBoth_legs (u v : PowerSeries (Free I k)) :
    antipodeBoth d (legSeries 0 u * legSeries 1 v) =
      legSeries 0 (antipodeSeries d u).unop * legSeries 1 (antipodeSeries d v).unop := by
  rw [antipodeBoth, cubeRight_leg13_legs, one_mul]
  exact ((HAdic.commute_of_coeff fun i j ↦ by
    simpa [mapAlgHom_apply] using commute_inLeg (I := I) (k := k) _ _).eq).symm

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} (hD : D.IsFiniteType) {d}
  {R : PowerSeries (⨂[k] _ : Fin 2, Free I k)}

include hD

/-- `(S ⊗ id) R` is inverse to the universal R-matrix `R` modulo the relations. -/
theorem antipodeFirst_mul_mem (hR : IsStandardRMatrix D.a d R) :
    antipodeFirst d R * R - 1 ∈ relationIdeal d D.a 2 := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  set U := universalRMatrix D.a d w with hU
  have he : R - U ∈ relationIdeal d D.a 2 :=
    hR.sub_mem (isUniversalR_universalRMatrix hD hR.symmetrizes hw)
  have hax := (isUniversalR_universalRMatrix hD hR.symmetrizes hw).isUniversalRMatrix hD
  have hsym := hR.symmetrizes
  have hoff : ∀ i j, i ≠ j → D.a i j ≤ 0 := fun _ _ h ↦ D.a_nonpos h
  have key := cubeLeft_mem d hsym hoff hax.comul_first 1
  rw [map_sub, unop_sub, LinearMap.sub_apply, map_mul, unop_mul, Module.End.mul_apply,
    cubeLeft_extend_comulFirst, cubeLeft_leg23, counit_universalRMatrix, map_one, map_one,
    mapAlgHom_squareLift_inLeg] at key
  have hdiff : antipodeFirst d R - antipodeFirst d U ∈ relationIdeal d D.a 2 := by
    have h := cubeLeft_mem d hsym hoff
      (mapAlgHom_placeLegs_mem (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) he) 1
    rw [map_sub, map_sub, unop_sub, LinearMap.sub_apply] at h
    exact h
  rw [show antipodeFirst d R * R - 1 =
      (antipodeFirst d R - antipodeFirst d U) * R + antipodeFirst d U * (R - U) -
        (1 - antipodeFirst d U * U) by rw [sub_mul, mul_sub]; abel]
  exact sub_mem (add_mem (TwoSidedIdeal.mul_mem_right _ _ _ hdiff)
    (TwoSidedIdeal.mul_mem_left _ _ _ he)) key

/-- `(S ⊗ S) R = R` modulo the relations for the universal R-matrix. -/
theorem antipodeBoth_sub_mem (hR : IsStandardRMatrix D.a d R) :
    antipodeBoth d R - R ∈ relationIdeal d D.a 2 := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  set U := universalRMatrix D.a d w with hU
  have he : R - U ∈ relationIdeal d D.a 2 :=
    hR.sub_mem (isUniversalR_universalRMatrix hD hR.symmetrizes hw)
  have hax := (isUniversalR_universalRMatrix hD hR.symmetrizes hw).isUniversalRMatrix hD
  have hsym := hR.symmetrizes
  have hoff : ∀ i j, i ≠ j → D.a i j ≤ 0 := fun _ _ h ↦ D.a_nonpos h
  have h1 := antipodeFirst_mul_mem hD (isUniversalR_universalRMatrix hD hsym hw)
  have h2 := cubeRight_mem d hsym hoff hax.comul_second 1
  rw [map_sub, LinearMap.sub_apply, map_mul, Module.End.mul_apply,
    cubeRight_extend_comulSecond, cubeRight_leg12, cubeRight_leg13, counit_universalRMatrix,
    map_one, map_one, unop_one, map_one] at h2
  obtain ⟨U', e₁, e₂⟩ := hax.isUnit
  have h3 : antipodeFirst d U - U' ∈ relationIdeal d D.a 2 := by
    rw [show antipodeFirst d U - U' =
      (antipodeFirst d U * U - 1) * U' - antipodeFirst d U * (U * U' - 1) by
        rw [sub_mul, mul_sub, mul_assoc, one_mul, mul_one]; abel]
    exact sub_mem (TwoSidedIdeal.mul_mem_right _ _ _ h1) (TwoSidedIdeal.mul_mem_left _ _ _ e₁)
  have hdiff : antipodeBoth d R - antipodeBoth d U ∈ relationIdeal d D.a 2 := by
    have h := cubeRight_mem d hsym hoff
      (mapAlgHom_placeLegs_mem (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) he) 1
    rw [map_sub, map_sub, LinearMap.sub_apply] at h
    exact h
  change 1 - antipodeFirst d U * antipodeBoth d U ∈ relationIdeal d D.a 2 at h2
  rw [show antipodeBoth d R - R = (antipodeBoth d R - antipodeBoth d U) - (R - U) +
      ((-(U * U' - 1)) * antipodeBoth d U - U * ((antipodeFirst d U - U') * antipodeBoth d U) -
        U * (1 - antipodeFirst d U * antipodeBoth d U)) by
    simp only [neg_sub, sub_mul, mul_sub, mul_one, one_mul, mul_assoc]; abel]
  refine add_mem (sub_mem hdiff he) (sub_mem (sub_mem
    (TwoSidedIdeal.mul_mem_right _ _ _ (neg_mem e₁))
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.mul_mem_right _ _ _ h3)))
    (TwoSidedIdeal.mul_mem_left _ _ _ h2))

end Canon.FormalQuantumGroup

end
