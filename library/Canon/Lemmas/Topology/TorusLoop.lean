/-
Loops on the torus `Circle × Circle` and the action of the monomial maps on them.
-/
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Homeomorph.Defs

/-!
# Loops on the torus and monomial maps

A loop `γ : Circle → Circle × Circle` on the torus has a *class* in `ℤ²`: the degrees of its two
coordinate maps.  An integer matrix `A` gives the monomial map
`(z, w) ↦ (z ^ A₀₀ * w ^ A₀₁, z ^ A₁₀ * w ^ A₁₁)` of the torus, the map induced by the linear map
`A` of the plane `ℝ²` on the quotient `ℝ² / (2πℤ)²`.

## Main definitions and results

* `Torus.loopClass γ`: the class of the loop `γ`, a vector in `Fin 2 → ℤ`.
* `Torus.loopClass_eq_of_homotopic`: freely homotopic loops have the same class.
* `Torus.loopClass_eq_zero_iff`: the loops of class `0` are the null-homotopic ones.
* `Torus.monomialMap A`: the monomial map of the matrix `A`.
* `Torus.loopClass_monomialMap_comp`: the monomial map of `A` acts on classes by `A`.
* `Torus.monomialMap_homotopic_iff`: monomial maps of different matrices are not homotopic.
* `Torus.monomialHomeo`: the homomorphism from the invertible integer matrices to the
  homeomorphisms of the torus.
* `Torus.loopClass_comp_homeomorph`: reparametrising a loop by a homeomorphism of the circle
  changes its class at most by a sign.
-/

open Topology

namespace Torus

/-- The class in `ℤ²` of a loop on the torus `Circle × Circle`: the degrees of its first and
second coordinate maps. -/
noncomputable def loopClass (γ : C(Circle, Circle × Circle)) : Fin 2 → ℤ :=
  ![Circle.degree (ContinuousMap.fst.comp γ), Circle.degree (ContinuousMap.snd.comp γ)]

theorem loopClass_zero (γ : C(Circle, Circle × Circle)) :
    loopClass γ 0 = Circle.degree (ContinuousMap.fst.comp γ) := rfl

theorem loopClass_one (γ : C(Circle, Circle × Circle)) :
    loopClass γ 1 = Circle.degree (ContinuousMap.snd.comp γ) := rfl

/-- Freely homotopic loops on the torus have the same class. -/
theorem loopClass_eq_of_homotopic {γ γ' : C(Circle, Circle × Circle)} (h : γ.Homotopic γ') :
    loopClass γ = loopClass γ' := by
  have h1 := Circle.degree_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp h)
  have h2 := Circle.degree_eq_of_homotopic
    ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp h)
  unfold loopClass
  rw [h1, h2]

/-- A constant loop has class `0`. -/
theorem loopClass_const (x : Circle × Circle) : loopClass (ContinuousMap.const Circle x) = 0 := by
  have h1 : ContinuousMap.fst.comp (ContinuousMap.const Circle x) =
      ContinuousMap.const Circle x.1 := rfl
  have h2 : ContinuousMap.snd.comp (ContinuousMap.const Circle x) =
      ContinuousMap.const Circle x.2 := rfl
  unfold loopClass
  rw [h1, h2, Circle.degree_const, Circle.degree_const]
  ext i
  fin_cases i <;> rfl

/-- A loop on the torus has class `0` exactly when it is null-homotopic. -/
theorem loopClass_eq_zero_iff {γ : C(Circle, Circle × Circle)} :
    loopClass γ = 0 ↔ γ.Nullhomotopic := by
  constructor
  · intro h
    have h1 : Circle.degree (ContinuousMap.fst.comp γ) = 0 := congrFun h 0
    have h2 : Circle.degree (ContinuousMap.snd.comp γ) = 0 := congrFun h 1
    obtain ⟨φ₁, hφ₁⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h1
    obtain ⟨φ₂, hφ₂⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero h2
    -- the loop factors through the contractible plane
    let E : C(ℝ × ℝ, Circle × Circle) :=
      ⟨fun p => (Circle.exp p.1, Circle.exp p.2), by fun_prop⟩
    have e : γ = E.comp (φ₁.prodMk φ₂) := by
      ext z : 1
      exact Prod.ext (hφ₁ z) (hφ₂ z)
    rw [e]
    have h0 : (φ₁.prodMk φ₂).Nullhomotopic := by
      have := (id_nullhomotopic (ℝ × ℝ)).comp_left (φ₁.prodMk φ₂)
      simpa using this
    exact h0.comp_right _
  · rintro ⟨c, hc⟩
    rw [loopClass_eq_of_homotopic hc, loopClass_const]

/-- The monomial map of the torus given by an integer matrix `A`:
`(z, w) ↦ (z ^ A 0 0 * w ^ A 0 1, z ^ A 1 0 * w ^ A 1 1)`. -/
noncomputable def monomialMap (A : Matrix (Fin 2) (Fin 2) ℤ) : C(Circle × Circle, Circle × Circle) where
  toFun x := (x.1 ^ A 0 0 * x.2 ^ A 0 1, x.1 ^ A 1 0 * x.2 ^ A 1 1)
  continuous_toFun :=
    ((((continuous_zpow (A 0 0)).comp continuous_fst).mul
      ((continuous_zpow (A 0 1)).comp continuous_snd))).prodMk
    (((continuous_zpow (A 1 0)).comp continuous_fst).mul
      ((continuous_zpow (A 1 1)).comp continuous_snd))

theorem monomialMap_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (x : Circle × Circle) :
    monomialMap A x = (x.1 ^ A 0 0 * x.2 ^ A 0 1, x.1 ^ A 1 0 * x.2 ^ A 1 1) := rfl

/-- The monomial map of the identity matrix is the identity. -/
theorem monomialMap_one : monomialMap 1 = ContinuousMap.id (Circle × Circle) := by
  ext x : 1
  simp [monomialMap_apply]

/-- The monomial map of a product of matrices is the composite of the monomial maps. -/
theorem monomialMap_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    monomialMap (A * B) = (monomialMap A).comp (monomialMap B) := by
  ext x : 1
  simp only [monomialMap_apply, ContinuousMap.comp_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine Prod.ext ?_ ?_
  · simp only [mul_zpow, ← zpow_mul, zpow_add]
    rw [mul_comm (B 0 0) (A 0 0), mul_comm (B 0 1) (A 0 0), mul_comm (B 1 0) (A 0 1),
      mul_comm (B 1 1) (A 0 1)]
    exact mul_mul_mul_comm _ _ _ _
  · simp only [mul_zpow, ← zpow_mul, zpow_add]
    rw [mul_comm (B 0 0) (A 1 0), mul_comm (B 0 1) (A 1 0), mul_comm (B 1 0) (A 1 1),
      mul_comm (B 1 1) (A 1 1)]
    exact mul_mul_mul_comm _ _ _ _

/-- The monomial map of `A` acts on the classes of loops by the matrix `A`. -/
theorem loopClass_monomialMap_comp (A : Matrix (Fin 2) (Fin 2) ℤ)
    (γ : C(Circle, Circle × Circle)) :
    loopClass ((monomialMap A).comp γ) = A.mulVec (loopClass γ) := by
  have h1 := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp γ) (ContinuousMap.snd.comp γ)
    (A 0 0) (A 0 1)
  have h2 := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp γ) (ContinuousMap.snd.comp γ)
    (A 1 0) (A 1 1)
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, loopClass_zero,
      loopClass_one]
    exact h1
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, loopClass_zero,
      loopClass_one]
    exact h2

/-- A self-map of the torus homotopic to the monomial map of `A` acts on the classes of loops by
the matrix `A`. -/
theorem loopClass_comp_of_homotopic {g : C(Circle × Circle, Circle × Circle)}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (h : g.Homotopic (monomialMap A))
    (γ : C(Circle, Circle × Circle)) : loopClass (g.comp γ) = A.mulVec (loopClass γ) := by
  rw [loopClass_eq_of_homotopic (h.comp (ContinuousMap.Homotopic.refl γ)),
    loopClass_monomialMap_comp]

/-- The loop `z ↦ (z, 1)` running once around the first circle factor. -/
noncomputable def loopFst : C(Circle, Circle × Circle) := ⟨fun z => (z, 1), by fun_prop⟩

/-- The loop `z ↦ (1, z)` running once around the second circle factor. -/
noncomputable def loopSnd : C(Circle, Circle × Circle) := ⟨fun z => (1, z), by fun_prop⟩

/-- The loop around the first circle factor has class `(1, 0)`. -/
theorem loopClass_loopFst : loopClass loopFst = ![1, 0] := by
  have h1 : ContinuousMap.fst.comp loopFst = ContinuousMap.id Circle := rfl
  have h2 : ContinuousMap.snd.comp loopFst = ContinuousMap.const Circle 1 := rfl
  unfold loopClass
  rw [h1, h2, Circle.degree_id, Circle.degree_const]

/-- The loop around the second circle factor has class `(0, 1)`. -/
theorem loopClass_loopSnd : loopClass loopSnd = ![0, 1] := by
  have h1 : ContinuousMap.fst.comp loopSnd = ContinuousMap.const Circle 1 := rfl
  have h2 : ContinuousMap.snd.comp loopSnd = ContinuousMap.id Circle := rfl
  unfold loopClass
  rw [h1, h2, Circle.degree_id, Circle.degree_const]

/-- The monomial maps of two integer matrices are homotopic only if the matrices are equal. -/
theorem monomialMap_homotopic_iff {A B : Matrix (Fin 2) (Fin 2) ℤ} :
    (monomialMap A).Homotopic (monomialMap B) ↔ A = B := by
  constructor
  · intro h
    have h1 := loopClass_comp_of_homotopic h loopFst
    have h2 := loopClass_comp_of_homotopic h loopSnd
    rw [loopClass_monomialMap_comp, loopClass_loopFst] at h1
    rw [loopClass_monomialMap_comp, loopClass_loopSnd] at h2
    ext i j
    fin_cases j
    · have := congrFun h1 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun h2 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  · rintro rfl
    exact ContinuousMap.Homotopic.refl _

/-- The homeomorphism of the torus given by an invertible integer matrix, as a homomorphism from
the group of invertible `2 × 2` integer matrices to the group of homeomorphisms of the torus. -/
noncomputable def monomialHomeo : (Matrix (Fin 2) (Fin 2) ℤ)ˣ →* (Circle × Circle ≃ₜ Circle × Circle) where
  toFun A :=
    { toFun := monomialMap (A : Matrix (Fin 2) (Fin 2) ℤ)
      invFun := monomialMap ((A⁻¹ : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ)
      left_inv := fun x => by
        rw [← ContinuousMap.comp_apply, ← monomialMap_mul, Units.inv_mul, monomialMap_one]
        rfl
      right_inv := fun x => by
        rw [← ContinuousMap.comp_apply, ← monomialMap_mul, Units.mul_inv, monomialMap_one]
        rfl
      continuous_toFun := (monomialMap _).continuous
      continuous_invFun := (monomialMap _).continuous }
  map_one' := by
    ext x : 1
    show monomialMap ((1 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) x = x
    rw [Units.val_one, monomialMap_one]
    rfl
  map_mul' A B := by
    ext x : 1
    show monomialMap ((A * B : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) : Matrix (Fin 2) (Fin 2) ℤ) x =
      monomialMap A (monomialMap B x)
    rw [Units.val_mul, monomialMap_mul]
    rfl

theorem monomialHomeo_apply (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (x : Circle × Circle) :
    monomialHomeo A x = monomialMap (A : Matrix (Fin 2) (Fin 2) ℤ) x := rfl

/-- The continuous map underlying `monomialHomeo A` is the monomial map of `A`. -/
theorem coe_monomialHomeo (A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
    (monomialHomeo A : C(Circle × Circle, Circle × Circle)) =
      monomialMap (A : Matrix (Fin 2) (Fin 2) ℤ) := rfl

/-- Reparametrising a loop on the torus by a homeomorphism of the circle changes its class at
most by a sign. -/
theorem loopClass_comp_homeomorph (γ : C(Circle, Circle × Circle)) (s : Circle ≃ₜ Circle) :
    loopClass (γ.comp (s : C(Circle, Circle))) = loopClass γ ∨
      loopClass (γ.comp (s : C(Circle, Circle))) = -loopClass γ := by
  have h1 : Circle.degree (ContinuousMap.fst.comp (γ.comp (s : C(Circle, Circle)))) =
      Circle.degree (ContinuousMap.fst.comp γ) * Circle.degree (s : C(Circle, Circle)) := by
    rw [← Circle.degree_comp]
    rfl
  have h2 : Circle.degree (ContinuousMap.snd.comp (γ.comp (s : C(Circle, Circle)))) =
      Circle.degree (ContinuousMap.snd.comp γ) * Circle.degree (s : C(Circle, Circle)) := by
    rw [← Circle.degree_comp]
    rfl
  rcases Circle.degree_homeomorph s with hs | hs
  · left
    unfold loopClass
    rw [h1, h2, hs, mul_one, mul_one]
  · right
    unfold loopClass
    rw [h1, h2, hs]
    ext i
    fin_cases i <;> simp

end Torus
