/-
Data moved along the field of the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConstantSolution
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.EndBounds

/-!
# Data moved along the field of the ends

Let the frame of a datum on a manifold with torus ends be moved along the field of the ends by a
weight which on each end is constant in the turned fields and horizontal, and let a class have,
in the new frame, the field as its form on the ends.  Then the new frame with the same field,
circle maps, exhaustion and reference, with coordinates of the ends sheared in the first
coordinate, is a datum of the new class; the perturbation may be any closed form which is the old
one on the ends, for there the constant solution still solves the equations.

## Main definitions

* `SeibergWitten.TorsionSide.shearEquiv`: the shear of the coordinates.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.Shift`: a move to a nearby class.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.Shift.preData`: the datum after the move.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.Shift.flatField_frame`: the new turned fields.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The linear map `y ↦ y + (a ⬝ y) e₀`. -/
def shearEquiv (a : Fin 3 → ℝ) (h : 1 + a 0 ≠ 0) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => y + (a ⬝ᵥ y) • Pi.single 0 1
      map_add' := fun y z => by
        simp only [dotProduct_add, add_smul]
        abel
      map_smul' := fun c y => by
        simp [dotProduct_smul, smul_add, smul_smul]
      invFun := fun y => y - ((a ⬝ᵥ y) / (1 + a 0)) • Pi.single 0 1
      left_inv := fun y => by
        simp only [dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
        rw [show (a ⬝ᵥ y + a ⬝ᵥ y * a 0) / (1 + a 0) = a ⬝ᵥ y by rw [div_eq_iff h]; ring]
        abel
      right_inv := fun y => by
        simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
        rw [show a ⬝ᵥ y - a ⬝ᵥ y / (1 + a 0) * a 0 = a ⬝ᵥ y / (1 + a 0) by
          rw [div_mul_eq_mul_div, sub_eq_iff_eq_add, ← add_div, eq_div_iff h]
          ring]
        abel }

/-- An alternating form changes sign with its arguments exchanged. -/
private theorem apply_swap {V : Type*} [AddCommGroup V] [Module ℝ V] (η : V [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (u v : V) : η ![u, v] = -η ![v, u] := by
  rw [← η.map_swap ![v, u] (i := 0) (j := 1) (by decide)]
  congr 1
  funext m
  fin_cases m <;> rfl

/-- An alternating form at two vectors moved along a third. -/
private theorem apply_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (η : V [⋀^Fin 2]→ₗ[ℝ] ℝ) (u v w : V) (s t : ℝ) :
    η ![u + s • w, v + t • w] = η ![u, v] + t * η ![u, w] + s * η ![w, v] := by
  have h1 : ∀ x, η ![x, v + t • w] = η ![x, v] + t * η ![x, w] := fun x => by
    rw [apply_swap η x, η.map_vecCons_add, η.map_vecCons_smul, smul_eq_mul, apply_swap η x v,
      apply_swap η x w]
    ring
  rw [η.map_vecCons_add, η.map_vecCons_smul, smul_eq_mul, h1, h1,
    η.map_eq_zero_of_eq ![w, w] (i := 0) (j := 1) rfl (by decide)]
  ring

section Shear

variable {a : Fin 3 → ℝ} {h : 1 + a 0 ≠ 0}

theorem shearEquiv_apply (y : Fin 3 → ℝ) :
    shearEquiv a h y = y + (a ⬝ᵥ y) • Pi.single 0 1 := rfl

theorem shearEquiv_single (k : Fin 3) :
    shearEquiv a h (Pi.single k 1) =
      (Pi.single k 1 : Fin 3 → ℝ) + a k • Pi.single 0 1 := by
  rw [shearEquiv_apply, dotProduct_single, mul_one]

theorem shearEquiv_apply_of_ne (y : Fin 3 → ℝ) {k : Fin 3} (hk : k ≠ 0) :
    shearEquiv a h y k = y k := by
  simp [shearEquiv_apply, hk]

theorem shearEquiv_symm_apply_of_ne (y : Fin 3 → ℝ) {k : Fin 3} (hk : k ≠ 0) :
    (shearEquiv a h).symm y k = y k := by
  conv_rhs => rw [← (shearEquiv a h).apply_symm_apply y]
  rw [shearEquiv_apply_of_ne _ hk]

end Shear

namespace TorusManifold

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

namespace PreData

variable (d : P.PreData b)

/-- The reference has no derivatives on the ends. -/
theorem frameDeriv_reference {x : P.carrier} (hx : 0 < d.exhaustion x) (e : Fin 3 → P.Field)
    (i : Fin 3) : frameDeriv e i d.reference x = 0 := by
  have hev : d.reference =ᶠ[𝓝 x] fun _ => (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0) := by
    filter_upwards [d.isRotatedFlatRegion.isOpen.mem_nhds hx] with y hy
    exact d.reference_eq hy
  rw [frameDeriv, hev.mfderiv_eq, mfderiv_const]
  rfl

/-- **The perturbation on the ends** has in the turned fields the components of half the
quadratic map at the reference. -/
theorem form_flatField {x : P.carrier} (hx : 0 < d.exhaustion x) (k : Fin 3) :
    d.form d.endField x ![flatField d.isFrame d.endField (k + 1) x,
        flatField d.isFrame d.endField (k + 2) x] =
      (1 / 2) * (quadratic (Pi.single 0 1) ((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ])
        (Pi.single k 1)).im := by
  refine (d.isRotatedFlatRegion.seibergWittenAt_constant_eq_zero_iff d.isEndField.contMDiff
    d.isEndField.ne_zero hx).1 ?_ k
  have hJ : (d.reference x, fun i => frameDeriv d.frame i d.reference x) =
      ((((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0), 0) :=
    Prod.ext (d.reference_eq hx) (funext fun i => d.frameDeriv_reference hx _ i)
  rw [← hJ]
  exact d.reference_equation x hx

/-- A move to a nearby class. -/
structure Shift where
  /-- The weight. -/
  weight : P.carrier → Fin 3 → ℝ
  /-- It is smooth. -/
  contMDiff_weight : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ weight
  /-- The moved frame is positive. -/
  pos : ∀ x, 0 < 1 + direction d.isFrame d.endField x ⬝ᵥ weight x
  /-- Its values on the ends in the turned fields. -/
  coeff : Fin P.numEnds → Fin 3 → ℝ
  /-- They are horizontal. -/
  coeff_two : ∀ i, coeff i 2 = 0
  /-- The weight has these values there. -/
  mulVec_weight : ∀ i (y : Fin 3 → ℝ), 0 < y 2 →
    axisTurn (direction d.isFrame d.endField (P.endMap i (d.endCoord i) y)) *ᵥ
      weight (P.endMap i (d.endCoord i) y) = coeff i
  /-- The class. -/
  periods : Fin n → ℝ
  /-- On the ends its form is the field in the moved frame. -/
  angularForm_eq : ∀ x, 0 < d.exhaustion x → ∀ i,
    ∑ j, periods j * angularForm (𝓡 3) (d.circleMap j) x
      (fun _ => shiftFrame d.isFrame d.endField weight i x) = direction d.isFrame d.endField x i
  /-- The perturbation. -/
  form : P.TwoForm
  /-- It is smooth. -/
  isSmoothForm_form : IsSmoothForm (𝓡 3) form
  /-- It is closed. -/
  integral_form : ∀ w : P.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w → HasCompactSupport w →
    ∫ x, ∑ i : Fin 3, frameDeriv d.frame i w x * form x ![d.frame (i + 1) x, d.frame (i + 2) x]
      ∂frameVolume d.frame = 0
  /-- On the ends it is the old one. -/
  form_eq : ∀ x, 0 < d.exhaustion x → form x = d.form d.endField x

namespace Shift

variable {d} (S : d.Shift)

/-- The moved frame. -/
def frame : Fin 3 → P.Field :=
  shiftFrame d.isFrame d.endField S.weight

theorem isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ S.frame univ :=
  isLocalFrameOn_shiftFrame d.contMDiff_direction_endField S.contMDiff_weight S.pos

theorem direction_eq : direction S.isFrame d.endField = direction d.isFrame d.endField :=
  funext fun x => direction_shiftFrame S.isFrame (d.isEndField.ne_zero x) (S.pos x)

theorem isEndField_iff {u : P.Field} :
    IsEndField S.isFrame d.endField u ↔ IsEndField d.isFrame d.endField u :=
  isEndField_shiftFrame_iff S.isFrame d.isEndField.ne_zero S.pos

/-- The last component of the weight vanishes on the ends. -/
theorem weight_two {x : P.carrier} (hx : 0 < d.exhaustion x) : S.weight x 2 = 0 := by
  obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq hx
  simpa [Matrix.mulVec, dotProduct, axisTurn, Fin.sum_univ_three, S.coeff_two] using
    congrFun (S.mulVec_weight i y hy) 2

/-- On the ends the weight is constant in the turned fields. -/
theorem frameDeriv_mulVec_weight {x : P.carrier} (hx : 0 < d.exhaustion x) (i k : Fin 3) :
    frameDeriv d.frame k
      (fun y => (axisTurn (direction d.isFrame d.endField y) *ᵥ S.weight y) i) x = 0 := by
  set g : P.carrier → ℝ := fun y =>
    (axisTurn (direction d.isFrame d.endField y) *ᵥ S.weight y) i
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x := by
    have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ g {x | 0 < d.exhaustion x} := by
      simp only [g, Matrix.mulVec, dotProduct]
      exact contMDiffOn_finsetSum fun m _ => (d.isRotatedFlatRegion.contMDiffOn_axisTurn i m).mul
        (contMDiff_pi_space.1 S.contMDiff_weight m).contMDiffOn
    exact (hs.contMDiffAt (d.isRotatedFlatRegion.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨j, y, hy, rfl⟩ := d.exists_endMap_eq hx
  have hev : (fun z => g (P.endMap j (d.endCoord j) z)) =ᶠ[𝓝 y] fun _ => S.coeff j i := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz
    exact congrFun (S.mulVec_weight j z hz) i
  have h0 : ∀ m, ∑ p, axisTurn (direction d.isFrame d.endField (P.endMap j (d.endCoord j) y)) m p •
      frameDeriv d.frame p g (P.endMap j (d.endCoord j) y) = 0 := fun m => by
    rw [← d.fderiv_comp_endMap j hy hg m, hev.fderiv_eq, fderiv_fun_const]
    rfl
  have h := d.sum_axisTurn_smul_sum hx
    (fun p => frameDeriv d.frame p g (P.endMap j (d.endCoord j) y)) k
  simp only [h0, smul_zero, Finset.sum_const_zero] at h
  exact h.symm

theorem isRotatedFlatRegion :
    IsRotatedFlatRegion S.isFrame d.endField {x | 0 < d.exhaustion x} :=
  d.isRotatedFlatRegion.shiftFrame S.isFrame S.contMDiff_weight d.isEndField.ne_zero S.pos
    (fun _ hx => S.weight_two hx) fun _ hx i k => S.frameDeriv_mulVec_weight hx i k

/-- **The new turned fields.** -/
theorem flatField_frame (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) (k : Fin 3) :
    flatField S.isFrame d.endField k (P.endMap i (d.endCoord i) y) =
      flatField d.isFrame d.endField k (P.endMap i (d.endCoord i) y) +
        S.coeff i k • flatField d.isFrame d.endField 0 (P.endMap i (d.endCoord i) y) := by
  have hx : 0 < d.exhaustion (P.endMap i (d.endCoord i) y) := by rwa [d.exhaustion_endMap i hy]
  refine (flatField_shiftFrame S.isFrame (d.direction_two _ hx) (d.isEndField.ne_zero _)
    (S.pos _) k).trans ?_
  rw [congrFun (S.mulVec_weight i y hy) k]

/-- The shear does not collapse the first coordinate. -/
theorem one_add_coeff_ne_zero (i : Fin P.numEnds) : 1 + S.coeff i 0 ≠ 0 := by
  have hy : 0 < (Pi.single 2 1 : Fin 3 → ℝ) 2 := by simp
  set x := P.endMap i (d.endCoord i) (Pi.single 2 1)
  have hx : 0 < d.exhaustion x := by
    show 0 < d.exhaustion (P.endMap i (d.endCoord i) (Pi.single 2 1))
    rwa [d.exhaustion_endMap i hy]
  have h : (axisTurn (direction d.isFrame d.endField x) *ᵥ S.weight x) 0 =
      direction d.isFrame d.endField x ⬝ᵥ S.weight x := by
    simp [Matrix.mulVec, dotProduct, axisTurn, Fin.sum_univ_three, d.direction_two x hx]
  rw [← congrFun (S.mulVec_weight i _ hy) 0, h]
  exact (S.pos x).ne'

/-- The sheared coordinates of an end. -/
def endCoord (i : Fin P.numEnds) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i)).trans (d.endCoord i)

theorem endMap_endCoord (i : Fin P.numEnds) (y : Fin 3 → ℝ) :
    P.endMap i (S.endCoord i) y =
      P.endMap i (d.endCoord i) (shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i) y) := rfl

/-- The coordinate fields of the sheared coordinates. -/
theorem mfderiv_endMap (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) (k : Fin 3) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (S.endCoord i)) y (Pi.single k 1) =
      flatField S.isFrame d.endField k (P.endMap i (S.endCoord i) y) := by
  set L := shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i)
  have hz : 0 < L y 2 := by rwa [shearEquiv_apply_of_ne _ (by decide)]
  set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) (L y)
  have hL : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) L y = (L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  have hcomp : mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (S.endCoord i)) y (Pi.single k 1) =
      D (L (Pi.single k 1)) := by
    have h := mfderiv_comp y (d.mdifferentiableAt_endMap i hz)
      (L.differentiableAt.mdifferentiableAt (x := y))
    rw [hL] at h
    exact DFunLike.congr_fun h (Pi.single k 1 : Fin 3 → ℝ)
  rw [hcomp, shearEquiv_single, S.endMap_endCoord, S.flatField_frame i hz, map_add, map_smul]
  exact congrArg₂ (· + S.coeff i k • ·) (d.mfderiv_endMap i (L y) hz k)
    (d.mfderiv_endMap i (L y) hz 0)

/-- On an end the forms of the circle maps are constant in the new turned fields. -/
theorem exists_angularForm_eq (i : Fin P.numEnds) (j : Fin n) : ∃ a : Fin 3 → ℝ, a 2 = 0 ∧
    ∀ (y : Fin 3 → ℝ), 0 < y 2 → ∀ k,
      angularForm (𝓡 3) (d.circleMap j) (P.endMap i (S.endCoord i) y)
        (fun _ => flatField S.isFrame d.endField k (P.endMap i (S.endCoord i) y)) = a k := by
  obtain ⟨a, ha2, ha⟩ := d.exists_angularForm_eq i j
  refine ⟨fun k => a k + S.coeff i k * a 0, by simp [ha2, S.coeff_two], fun y hy k => ?_⟩
  have hz : 0 < shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i) y 2 := by
    rwa [shearEquiv_apply_of_ne _ (by decide)]
  set x := P.endMap i (S.endCoord i) y
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • (Complex.imCLM ∘L
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (d.circleMap j x)) ∘L
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (d.circleMap j) x)))
  show _ = a k + S.coeff i k * a 0
  rw [show flatField S.isFrame d.endField k x = _ from S.flatField_frame i hz k, ← ha _ hz k,
    ← ha _ hz 0]
  exact (map_add L _ _).trans (congrArg _ ((map_smul L _ _).trans (smul_eq_mul _ _)))

/-- The constant solution still solves the equations on the ends. -/
theorem reference_equation {x : P.carrier} (hx : 0 < d.exhaustion x) :
    seibergWittenAt S.isFrame d.endField S.form x
      (d.reference x, fun i => frameDeriv S.frame i d.reference x) = 0 := by
  have hJ : (d.reference x, fun i => frameDeriv S.frame i d.reference x) =
      ((((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0), 0) :=
    Prod.ext (d.reference_eq hx) (funext fun i => d.frameDeriv_reference hx _ i)
  rw [hJ]
  refine (S.isRotatedFlatRegion.seibergWittenAt_constant_eq_zero_iff d.isEndField.contMDiff
    d.isEndField.ne_zero hx).2 fun k => ?_
  have hk := d.form_flatField hx
  obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq hx
  rw [← S.form_eq _ hx] at hk
  set η := (S.form (P.endMap i (d.endCoord i) y)).toAlternatingMap
  set f := fun m => flatField d.isFrame d.endField m (P.endMap i (d.endCoord i) y)
  have hq : ∀ m : Fin 3, m ≠ 0 → (quadratic (Pi.single 0 1)
      ((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]) (Pi.single m 1)).im = 0 := fun m hm => by
    fin_cases m
    · exact absurd rfl hm
    all_goals simp [quadratic, clifford, spinorInner, spinorSMul, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK, Complex.mul_im]
  have h00 : η ![f 0, f 0] = 0 := η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have h20 : η ![f 2, f 0] = 0 := (hk 1).trans (by rw [hq 1 (by decide), mul_zero])
  have h01 : η ![f 0, f 1] = 0 := (hk 2).trans (by rw [hq 2 (by decide), mul_zero])
  have h02 : η ![f 0, f 2] = 0 := by rw [apply_swap, h20, neg_zero]
  rw [S.flatField_frame i hy, S.flatField_frame i hy]
  refine (apply_add_smul η _ _ _ _ _).trans ?_
  show η ![f (k + 1), f (k + 2)] + S.coeff i (k + 2) * η ![f (k + 1), f 0] +
    S.coeff i (k + 1) * η ![f 0, f (k + 2)] = _
  rw [show η ![f (k + 1), f (k + 2)] = _ from hk k]
  clear_value f η
  fin_cases k <;> simp [S.coeff_two, h00, h20, h01, h02]

/-- **The datum after the move.** -/
def preData (hP : P.numEnds ≠ 0) : P.PreData b where
  frame := S.frame
  isFrame := S.isFrame
  orientation_eq x :=
    (orientation_shiftFrame S.isFrame _ (S.pos x)).trans (d.orientation_eq x)
  exhaustion := d.exhaustion
  contMDiff_exhaustion := d.contMDiff_exhaustion
  exhaustion_pos_iff := d.exhaustion_pos_iff
  exhaustion_torusEnd := d.exhaustion_torusEnd
  endField := d.endField
  isEndField := S.isEndField_iff.2 d.isEndField
  isRotatedFlatRegion := S.isRotatedFlatRegion
  endCoord := S.endCoord
  endCoord_two i y := (d.endCoord_two i _).trans (shearEquiv_apply_of_ne y (by decide))
  mfderiv_endMap i _ hy k := S.mfderiv_endMap i hy k
  dense_periods i := by
    have key : ∀ v, (S.endCoord i).symm v 1 = (d.endCoord i).symm v 1 := fun v =>
      shearEquiv_symm_apply_of_ne (h := S.one_add_coeff_ne_zero i) ((d.endCoord i).symm v)
        (by decide)
    simp only [key]
    exact d.dense_periods i
  circleMap := d.circleMap
  contMDiff_circleMap := d.contMDiff_circleMap
  isWindingHom_circleMap := d.isWindingHom_circleMap
  periods := S.periods
  angularForm_eq x hx i := (S.angularForm_eq x hx i).trans
    (congrFun (congrFun S.direction_eq x) i).symm
  exists_angularForm_eq := S.exists_angularForm_eq
  strength := d.strength
  strength_pos := d.strength_pos
  form _ := S.form
  form_conjugate _ _ _ := rfl
  form_eq _ _ := rfl
  isSmoothForm_form _ := S.isSmoothForm_form
  integral_form _ w hw hc :=
    (integral_sum_frameDeriv_mul_shiftFrame S.isFrame S.pos _ w).trans (S.integral_form w hw hc)
  chamber h := absurd h hP
  finite_form _ := (Set.finite_singleton S.form).subset (by rintro _ ⟨u, -, rfl⟩; rfl)
  reference := d.reference
  contMDiff_reference := d.contMDiff_reference
  reference_spinor := d.reference_spinor
  reference_equation _ hx := S.reference_equation hx

end Shift

end PreData

end TorusManifold

end SeibergWitten.TorsionSide

end
