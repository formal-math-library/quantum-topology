import Canon.Lemmas.Checks.Quantum.Completion
import Mathlib.LinearAlgebra.Trace
import Mathlib.Order.DirectedInverseSystem

/-!
# Algebras of finite sets of sites

The inclusion `x ↦ x ⊗ 1` of the algebra of a finite set of sites of a spin system in that of a
larger one, as a homomorphism of star algebras, and the normalised trace of these algebras.

* `Published3.SpinSystem.inclusion`: the inclusion.
* `Published3.SpinSystem.inclusion_injective`: it is injective.
* `Published3.SpinSystem.volumeTrace`: the trace of operators, divided by the dimension of the
  space.
* `Published3.SpinSystem.volumeTrace_unique`: it is the only trace with the value one at the
  identity.
* `Published3.SpinSystem.volumeTrace_inclusion`: `x ⊗ 1` has the trace of `x`.
-/

open Quantum.Lattice

namespace Published3.SpinSystem

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {X Y : Finset V}

/-- The inclusion `x ↦ x ⊗ 1` of the algebra of a finite set of sites in the algebra of a larger
one, as a homomorphism of star algebras. -/
noncomputable def inclusion (h : X ⊆ Y) : VolumeOp d X →⋆ₐ[ℂ] VolumeOp d Y where
  toFun := includeOp h
  map_one' := by rw [← includeHom_apply, map_one]
  map_mul' x y := by rw [← includeHom_apply, map_mul, includeHom_apply, includeHom_apply]
  map_zero' := by rw [← includeHom_apply, map_zero]
  map_add' x y := by rw [← includeHom_apply, map_add, includeHom_apply, includeHom_apply]
  commutes' r := by rw [← includeHom_apply, AlgHomClass.commutes]
  map_star' x := by rw [← includeHom_apply, map_star, includeHom_apply]

/-- The inclusions are compatible with one another. -/
instance directedSystem_inclusion :
    DirectedSystem (fun X : Finset V => VolumeOp d X) fun _ _ h => ⇑(inclusion (d := d) h) where
  map_self _ x := opMatrix_injective (Matrix.ext fun u v =>
    (opMatrix_includeOp subset_rfl x u v).trans (if_pos fun i hi => absurd i.2 hi))
  map_map _ _ _ h h' x := Checks.Quantum.includeOp_trans h h' x

/-- The inclusion is injective if every site has at least one level. -/
theorem inclusion_injective [∀ x, NeZero (d x)] (h : X ⊆ Y) :
    Function.Injective (inclusion (d := d) h) := fun x y hxy => by
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  let e : (∀ i : X, Fin (d i)) → ∀ i : Y, Fin (d i) := fun w i =>
    if hi : (i : V) ∈ X then w ⟨i, hi⟩ else 0
  have he : ∀ w, (fun i : X => e w ⟨i, h i.2⟩) = w := fun w => funext fun i => dif_pos i.2
  have hm : ∀ z : VolumeOp d X, opMatrix (inclusion h z) (e u) (e v) = opMatrix z u v := fun z => by
    refine (opMatrix_includeOp h z _ _).trans ?_
    rw [if_pos fun i hi => by simp [e, hi], he u, he v]
  rw [← hm x, ← hm y, hxy]

variable (X) in
/-- The trace of an operator of a finite set of sites, divided by the dimension of the space. -/
noncomputable def volumeTrace : VolumeOp d X →ₗ[ℂ] ℂ :=
  (Module.finrank ℂ (EuclideanSpace ℂ (∀ x : X, Fin (d x))) : ℂ)⁻¹ •
    (LinearMap.trace ℂ (EuclideanSpace ℂ (∀ x : X, Fin (d x)))).comp (ContinuousLinearMap.coeLM ℂ)

/-- The normalised trace of the identity is one. -/
theorem volumeTrace_one [∀ x, NeZero (d x)] : volumeTrace X (1 : VolumeOp d X) = 1 := by
  have h : (Module.finrank ℂ (EuclideanSpace ℂ (∀ x : X, Fin (d x))) : ℂ) ≠ 0 := by
    rw [finrank_euclideanSpace]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (congrArg
    (fun t : ℂ => (Module.finrank ℂ (EuclideanSpace ℂ (∀ x : X, Fin (d x))) : ℂ)⁻¹ • t)
    (LinearMap.trace_one ℂ (EuclideanSpace ℂ (∀ x : X, Fin (d x))))).trans (inv_mul_cancel₀ h)

/-- The normalised trace is a trace. -/
theorem volumeTrace_mul_comm (x y : VolumeOp d X) :
    volumeTrace X (x * y) = volumeTrace X (y * x) :=
  congrArg (fun t : ℂ => (Module.finrank ℂ (EuclideanSpace ℂ (∀ x : X, Fin (d x))) : ℂ)⁻¹ • t)
    (LinearMap.trace_mul_comm ℂ (x : EuclideanSpace ℂ (∀ x : X, Fin (d x)) →ₗ[ℂ] _) y)

/-- A trace with the value one at the identity is the mean of the diagonal entries. -/
theorem trace_eq_mean [∀ x, NeZero (d x)] (f : VolumeOp d X →ₗ[ℂ] ℂ) (h1 : f 1 = 1)
    (hc : ∀ a b, f (a * b) = f (b * a)) (a : VolumeOp d X) :
    f a = (∑ u, opMatrix a u u) / Fintype.card (∀ x : X, Fin (d x)) := by
  classical
  set z : ∀ x : X, Fin (d x) := fun _ => 0
  have hoff : ∀ u v, u ≠ v → f (matrixUnit X u v) = 0 := fun u v huv => by
    have := hc (matrixUnit X u u) (matrixUnit X u v)
    rwa [matrixUnit_mul, matrixUnit_mul, if_pos rfl, if_neg (Ne.symm huv), map_zero] at this
  have hdiag : ∀ u, f (matrixUnit X u u) = f (matrixUnit X z z) := fun u => by
    have := hc (matrixUnit X u z) (matrixUnit X z u)
    rwa [matrixUnit_mul, matrixUnit_mul, if_pos rfl, if_pos rfl] at this
  have hz : (Fintype.card (∀ x : X, Fin (d x)) : ℂ) * f (matrixUnit X z z) = 1 := by
    have := congrArg f (sum_matrixUnit_self (d := d) X)
    rw [map_sum, h1, Finset.sum_congr rfl fun u _ => hdiag u, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at this
    exact this
  conv_lhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single u (fun v _ hv => by rw [hoff u v hv.symm, mul_zero]) (by simp), hdiag,
    eq_one_div_of_mul_eq_one_right hz]
  ring

/-- The normalised trace is the only trace with the value one at the identity. -/
theorem volumeTrace_unique [∀ x, NeZero (d x)] (f : VolumeOp d X →ₗ[ℂ] ℂ) (h1 : f 1 = 1)
    (hc : ∀ a b, f (a * b) = f (b * a)) : f = volumeTrace X :=
  LinearMap.ext fun a => (trace_eq_mean f h1 hc a).trans
    (trace_eq_mean _ volumeTrace_one volumeTrace_mul_comm a).symm

/-- The normalised trace of `x ⊗ 1` is that of `x`. -/
theorem volumeTrace_inclusion [∀ x, NeZero (d x)] (h : X ⊆ Y) (x : VolumeOp d X) :
    volumeTrace Y (inclusion h x) = volumeTrace X x :=
  DFunLike.congr_fun (volumeTrace_unique
    ((volumeTrace Y).comp (inclusion (d := d) h).toAlgHom.toLinearMap)
    ((congrArg _ (map_one (inclusion h))).trans volumeTrace_one)
    (fun a b => (congrArg _ (map_mul (inclusion h) a b)).trans ((volumeTrace_mul_comm _ _).trans
      (congrArg _ (map_mul (inclusion h) b a).symm)))) x

end Published3.SpinSystem
