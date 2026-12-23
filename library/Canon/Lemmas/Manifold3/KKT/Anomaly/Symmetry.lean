/-
The symmetry of the density on screens under signed permutations of the axes.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.CurvatureExpansion
import Canon.Lemmas.Manifold3.KKT.Anomaly.SignedPermutation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Rotations of screens

The gauge of a screen is the logarithm of the length of its configuration.  A signed permutation of
the axes that preserves the determinant, applied to the screen and to the components of the
curvature, leaves the density in this gauge unchanged.

## Main definitions

* `Manifold3.KKT.gaugeSlope`: the differential of the gauge.
* `Manifold3.KKT.curvatureCoefficient`: the density on a test curvature.

## Main results

* `Manifold3.KKT.screenValue_signedPerm`
* `Manifold3.KKT.curvatureCoefficient_signedPerm`

This file contains lemmas and auxiliary definitions only.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Manifold3.KKT

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Type*} [AddCommGroup P] [Module ℝ P]
  {p : V × Fin 3 → V × Fin 3} {T : Finset (V × Fin 3)}

/-- The differential at the screen `u` of half the logarithm of the sum of the squared lengths. -/
def gaugeSlope (u : V → R3) : (V → R3) →ₗ[ℝ] ℝ :=
  (∑ v, ‖u v‖ ^ 2)⁻¹ • ∑ v, (innerSL ℝ (u v)).toLinearMap.comp
    (LinearMap.proj (R := ℝ) (φ := fun _ : V => R3) v)

omit [DecidableEq V] in
theorem gaugeSlope_apply (u z : V → R3) :
    gaugeSlope u z = (∑ v, ‖u v‖ ^ 2)⁻¹ * ∑ v, ⟪u v, z v⟫ := by
  simp [gaugeSlope]

omit [DecidableEq V] in
theorem gaugeSlope_isometry (R : R3 ≃ₗᵢ[ℝ] R3) (u z : V → R3) :
    gaugeSlope (fun v => R (u v)) (fun v => R (z v)) = gaugeSlope u z := by
  simp [gaugeSlope_apply, R.norm_map, R.inner_map_map]

/-- The curvature with components exchanged and signed as the axes are. -/
def turnedCurvature (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤˣ)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (i : Fin 3) : P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  ((ε i : ℤ) : ℝ) • F (π i)

variable {a : V} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

include hp hT

/-- Turning the screen and the curvature together does not change the density. -/
theorem screenValue_signedPerm (k : ℝ) {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ}
    (hdet : ∀ y X Z : R3, Jacobi.Convergence.tripleDet (signedPerm π ε y) (signedPerm π ε X)
      (signedPerm π ε Z) = Jacobi.Convergence.tripleDet y X Z)
    (hsign : Equiv.Perm.sign π * ∏ i, ε i = 1) (u : V → R3)
    (F : Fin 3 → P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (Y : Fin 4 → P) :
    screenValue a hp hT (flatEdgeForm k p (fun v => signedPerm π ε (u v))
        (turnedCurvature π ε F)) (gaugeSlope fun v => signedPerm π ε (u v)) Y =
      screenValue a hp hT (flatEdgeForm k p u F) (gaugeSlope u) Y := by
  set R := signedPerm π ε with hR
  set RV : (V → R3) →ₗ[ℝ] V → R3 := LinearMap.compLeft R.toLinearEquiv.toLinearMap V with hRV
  have hRVa : ∀ z v, RV z v = R (z v) := fun z v => rfl
  set g : P × (V → R3) →ₗ[ℝ] P × (V → R3) := LinearMap.id.prodMap RV with hg
  have hdiff : ∀ h z, edgeDifference p h (fun v => R (z v)) = R (edgeDifference p h z) :=
    fun h z => by simp [edgeDifference, map_sub]
  -- the forms correspond
  have hforms : ∀ h X Z, flatEdgeForm k p (fun v => R (u v)) (turnedCurvature π ε F) h (g X) (g Z) =
      flatEdgeForm k p u F h X Z := by
    intro h X Z
    have hX : (g X).2 = fun v => R (X.2 v) := funext fun v => rfl
    have hZ : (g Z).2 = fun v => R (Z.2 v) := funext fun v => rfl
    rw [flatEdgeForm_apply, flatEdgeForm_apply, hX, hZ, hdiff, hdiff, hdiff,
      solidAngleForm_signedPerm hdet, R.norm_map]
    refine congrArg (fun x => _ + k * x) ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Equiv.sum_comp π fun i =>
      edgeDifference p h u i / ‖edgeDifference p h u‖ * F i X.1 Z.1)
    have hi : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    simp only [turnedCurvature, LinearMap.smul_apply, smul_eq_mul, hR, signedPerm_apply, hg,
      LinearMap.prodMap_apply, LinearMap.id_coe, id_eq]
    linear_combination (edgeDifference p h u (π i) / ‖edgeDifference p h u‖ * F (π i) X.1 Z.1) * hi
  -- the frames correspond up to a signed renaming of the slots
  set τ : Equiv.Perm (V × Fin 3) :=
    Equiv.prodCongrRight (fun v => if v = a then (1 : Equiv.Perm (Fin 3)) else π) with hτ
  set δ : V × Fin 3 → ℤˣ := fun c => if c.1 = a then 1 else ε c.2 with hδ
  have hframe : frameVector a (gaugeSlope fun v => R (u v)) Y =
      fun c => ((δ c : ℤ) : ℝ) • g (frameVector a (gaugeSlope u) Y (τ c)) := by
    funext c
    obtain ⟨v, i⟩ := c
    by_cases h : v = a
    · subst h
      simp [frameVector, hτ, hδ, hg]
    · have hvec : RV (screenVector (v, π i)) = ((ε i : ℤ) : ℝ) • screenVector (v, i) := by
        funext w
        rw [hRVa]
        by_cases hw : w = v
        · subst hw
          simp [screenVector, hR, signedPerm_single]
        · simp [screenVector, hw]
      have hi : ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
      have hslope : gaugeSlope u (screenVector (v, π i)) =
          ((ε i : ℤ) : ℝ) * gaugeSlope (fun w => R (u w)) (screenVector (v, i)) := by
        rw [← smul_eq_mul, ← map_smul, ← hvec,
          show RV (screenVector (v, π i)) = fun w => R (screenVector (v, π i) w) from rfl,
          gaugeSlope_isometry]
      simp [frameVector, hτ, hδ, hg, h, hvec, hslope, smul_smul, ← mul_assoc, hi]
  have hmul : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ c, ((δ c : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_prod, ← Units.coeHom_apply, ← Int.cast_mul]
    simp only [Units.coeHom_apply]
    rw [← Units.coe_prod, ← Units.val_mul, hτ, Equiv.Perm.sign_prodCongrRight,
      Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one]
    · simp
    · intro v _
      by_cases h : v = a <;> simp [hδ, h, hsign]
  calc screenValue a hp hT (flatEdgeForm k p (fun v => R (u v)) (turnedCurvature π ε F))
        (gaugeSlope fun v => R (u v)) Y
      = (∏ c, ((δ c : ℤ) : ℝ)) * edgeForm hp hT
          (flatEdgeForm k p (fun v => R (u v)) (turnedCurvature π ε F))
          ((fun c => g (frameVector a (gaugeSlope u) Y c)) ∘ τ) := by
        rw [screenValue, hframe]
        exact ((edgeForm hp hT _).map_smul_univ (fun c => ((δ c : ℤ) : ℝ))
          fun c => g (frameVector a (gaugeSlope u) Y (τ c))).trans (smul_eq_mul _ _)
    _ = screenValue a hp hT (flatEdgeForm k p u F) (gaugeSlope u) Y := by
        rw [AlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul, ← mul_assoc,
          mul_comm (∏ c, ((δ c : ℤ) : ℝ)), hmul, one_mul]
        exact edgeForm_congr hp hT fun h _ c d => hforms h _ _

/-- The density on a test curvature in the coordinate directions. -/
def curvatureCoefficient (a : V) (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (k : ℝ) (u : V → R3) (i j : Fin 3) : ℝ :=
  screenValue a hp hT (flatEdgeForm k p u (curvaturePair i j)) (gaugeSlope u) standardDirections

/-- The coefficients are symmetric. -/
theorem curvatureCoefficient_comm (k : ℝ) {u : V → R3} (hua : u a = 0) (hu : u ≠ 0)
    (i j : Fin 3) :
    curvatureCoefficient a hp hT k u i j = curvatureCoefficient a hp hT k u j i := by
  simp only [curvatureCoefficient]
  rw [screenValue_flatEdgeForm hp hT k hua hu _ (curvaturePair i j),
    screenValue_flatEdgeForm hp hT k hua hu _ (curvaturePair j i)]
  simp only [fourValue_curvaturePair]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by
    rw [add_comm (if l = j ∧ m = i then (1 : ℝ) else 0)])

/-- The coefficients follow a signed permutation of the axes. -/
theorem curvatureCoefficient_signedPerm (k : ℝ) {π : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℤˣ}
    (hdet : ∀ y X Z : R3, Jacobi.Convergence.tripleDet (signedPerm π ε y) (signedPerm π ε X)
      (signedPerm π ε Z) = Jacobi.Convergence.tripleDet y X Z)
    (hsign : Equiv.Perm.sign π * ∏ i, ε i = 1) {u : V → R3} (hua : u a = 0) (hu : u ≠ 0)
    (i j : Fin 3) :
    curvatureCoefficient a hp hT k u (π i) (π j) = ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) *
      curvatureCoefficient a hp hT k (fun v => signedPerm π ε (u v)) i j := by
  set R := signedPerm π ε with hR
  have hua' : (fun v => R (u v)) a = 0 := by simp [hua]
  have hu' : (fun v => R (u v)) ≠ 0 := fun h => hu (funext fun v => by
    simpa using congrFun h v)
  have hrot := screenValue_signedPerm (a := a) hp hT k hdet hsign u
    (curvaturePair (π i) (π j)) standardDirections
  rw [screenValue_flatEdgeForm hp hT k hua' hu'] at hrot
  refine hrot.symm.trans ?_
  have hfour : ∀ l m, fourValue (turnedCurvature π ε (curvaturePair (π i) (π j)) l)
      (turnedCurvature π ε (curvaturePair (π i) (π j)) m) standardDirections =
        ((ε l : ℤ) : ℝ) * ((ε m : ℤ) : ℝ) *
          ((if l = i ∧ m = j then (1 : ℝ) else 0) + (if l = j ∧ m = i then 1 else 0)) := by
    intro l m
    have hs : fourValue (turnedCurvature π ε (curvaturePair (π i) (π j)) l)
        (turnedCurvature π ε (curvaturePair (π i) (π j)) m) standardDirections =
        ((ε l : ℤ) : ℝ) * ((ε m : ℤ) : ℝ) * fourValue (curvaturePair (π i) (π j) (π l))
          (curvaturePair (π i) (π j) (π m)) standardDirections := by
      simp only [fourValue, turnedCurvature, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs, fourValue_curvaturePair]
    simp only [π.injective.eq_iff]
  simp only [hfour]
  have hsym := curvatureCoefficient_comm hp hT k hua' hu' i j
  simp only [curvatureCoefficient] at hsym ⊢
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← hsym]
  ring

end Manifold3.KKT

end
