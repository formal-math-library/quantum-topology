import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

namespace CentralOrbit

open Real

/-- The loop `t ↦ act (exp (2π t), x₀)` traced by a point as the circle turns once. -/
def orbitLoop {X : Type*} [TopologicalSpace X] (act : C(Circle × X, X))
    (h1 : ∀ x, act (1, x) = x) (x₀ : X) : Path x₀ x₀ where
  toFun t := act (Circle.exp (2 * π * t), x₀)
  continuous_toFun := by fun_prop
  source' := by simp [h1]
  target' := by simp [h1]

/-- The homotopy from the identity to itself that turns each point once around its orbit. -/
def orbitHomotopy {X : Type*} [TopologicalSpace X] (act : C(Circle × X, X))
    (h1 : ∀ x, act (1, x) = x) :
    ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.id X) where
  toFun q := act (Circle.exp (2 * π * q.1), q.2)
  continuous_toFun := by fun_prop
  map_zero_left x := by simp [h1]
  map_one_left x := by simp [h1]

/-- The trajectory of a point under the orbit homotopy is its orbit loop. -/
theorem evalAt_orbitHomotopy {X : Type*} [TopologicalSpace X] (act : C(Circle × X, X))
    (h1 : ∀ x, act (1, x) = x) (x₀ : X) :
    (orbitHomotopy act h1).evalAt x₀ = orbitLoop act h1 x₀ :=
  rfl

/-- The orbit loop of a point commutes, up to homotopy, with every loop at that point. -/
theorem orbitLoop_trans_homotopic {X : Type*} [TopologicalSpace X] (act : C(Circle × X, X))
    (h1 : ∀ x, act (1, x) = x) (x₀ : X) (γ : Path x₀ x₀) :
    ((orbitLoop act h1 x₀).trans γ).Homotopic (γ.trans (orbitLoop act h1 x₀)) :=
  (Path.Homotopic.map_trans_evalAt (orbitHomotopy act h1) γ).symm

/-- A loop that commutes with every loop keeps this property under a homeomorphism. -/
theorem map_commutes {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    {x₀ : X} (c : Path x₀ x₀) (hc : ∀ γ : Path x₀ x₀, (c.trans γ).Homotopic (γ.trans c))
    (δ : Path (e x₀) (e x₀)) :
    ((c.map e.continuous).trans δ).Homotopic (δ.trans (c.map e.continuous)) := by
  set γ : Path x₀ x₀ := (δ.map e.symm.continuous).cast (e.symm_apply_apply x₀).symm
    (e.symm_apply_apply x₀).symm
  have hγ : γ.map e.continuous = δ := by
    ext t
    simp [γ]
  have h := (hc γ).map (e : C(X, Y))
  rw [Path.map_trans, Path.map_trans] at h
  rw [← hγ]
  exact h

/-- The class of a loop in the fundamental group. -/
def cls {X : Type*} [TopologicalSpace X] {x₀ : X} (p : Path x₀ x₀) : FundamentalGroup X x₀ :=
  Path.Homotopic.Quotient.mk p

/-- Two loops have the same class exactly when they are homotopic. -/
theorem cls_eq_iff {X : Type*} [TopologicalSpace X] {x₀ : X} (p q : Path x₀ x₀) :
    cls p = cls q ↔ p.Homotopic q :=
  Path.Homotopic.Quotient.eq

/-- The class of a concatenation is the product of the classes, second factor first. -/
theorem cls_trans {X : Type*} [TopologicalSpace X] {x₀ : X} (p q : Path x₀ x₀) :
    cls (p.trans q) = cls q * cls p :=
  rfl

/-- If loops `c` and `d` commute with every loop and `d ≃ c · μ`, then so does `μ`. -/
theorem commutes_of_mul {X} [TopologicalSpace X] {x₀ : X} (c d μ : Path x₀ x₀)
    (hc : ∀ γ, (c.trans γ).Homotopic (γ.trans c)) (hd : ∀ γ, (d.trans γ).Homotopic (γ.trans d))
    (h : d.Homotopic (c.trans μ)) (γ : Path x₀ x₀) :
    (μ.trans γ).Homotopic (γ.trans μ) := by
  have hc' := (cls_eq_iff _ _).2 (hc γ)
  have hd' := (cls_eq_iff _ _).2 (hd γ)
  have h' := (cls_eq_iff _ _).2 h
  rw [cls_trans, cls_trans] at hc' hd'
  rw [cls_trans] at h'
  have hM : cls μ = cls d * (cls c)⁻¹ := by rw [h', mul_inv_cancel_right]
  rw [← cls_eq_iff, cls_trans, cls_trans, hM]
  exact Commute.mul_right hd' (Commute.inv_right hc')

/-- Cancelling a path class against its inverse on the left. -/
theorem symm_trans_trans {X : Type*} [TopologicalSpace X] {x₀ x₁ x₂ : X}
    (P : Path.Homotopic.Quotient x₀ x₁) (Q : Path.Homotopic.Quotient x₁ x₂) :
    (P.symm.trans (P.trans Q)) = Q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The conjugate of a loop that commutes with every loop, moved along a path, commutes with
every loop at the new point. -/
theorem commutes_conj {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} (c : Path x₀ x₀)
    (hc : ∀ γ : Path x₀ x₀, (c.trans γ).Homotopic (γ.trans c)) (p : Path x₀ x₁)
    (δ : Path x₁ x₁) :
    ((p.symm.trans (c.trans p)).trans δ).Homotopic (δ.trans (p.symm.trans (c.trans p))) := by
  have h := Path.Homotopic.Quotient.eq.2 (hc (p.trans (δ.trans p.symm)))
  have h' := congrArg
    (fun z => (Path.Homotopic.Quotient.mk p).symm.trans (z.trans (Path.Homotopic.Quotient.mk p)))
    h
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, symm_trans_trans] at h' ⊢
  exact h'

end CentralOrbit
