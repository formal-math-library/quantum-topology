/-
Base change of a module over an algebra, with the action of the base change of the algebra.
-/
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Base change of a module over an algebra

Let `A → B` be a map of commutative rings, `S` an `A`-algebra and `M` an `S`-module.  The base
change `B ⊗_A M` is a module over the base change `B ⊗_A S`:

* `Tilting.baseChangeAction A B S M`: the action, `(b ⊗ s) (c ⊗ m) = b c ⊗ s m`;
* `Tilting.exists_baseChangeAction_eq`: a generator `v` of `M` gives the generator `1 ⊗ v`;
* `Tilting.baseChangeCoord B e`: coordinates on `B ⊗_A M` from coordinates `e` on `M`, and
  `Tilting.baseChangeCoord_baseChangeAction`: the matrix of `b ⊗ s` in these coordinates.
-/

namespace Tilting

open TensorProduct

section
variable (A B S M : Type*) [CommRing A] [CommRing B] [Algebra A B] [Ring S] [Algebra A S]
  [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]

/-- The action of the base change `B ⊗_A S` of an `A`-algebra `S` on the base change `B ⊗_A M`
of an `S`-module `M`: the element `b ⊗ s` sends `c ⊗ m` to `b c ⊗ s m`. -/
noncomputable def baseChangeAction : B ⊗[A] S →ₐ[B] Module.End B (B ⊗[A] M) :=
  Algebra.TensorProduct.lift (Algebra.ofId B (Module.End B (B ⊗[A] M)))
    ((Module.End.baseChangeHom A B M).comp (Algebra.lsmul A A M))
    (fun b _ => Algebra.commutes' b _)

variable {A B S M}

theorem baseChangeAction_tmul (b c : B) (s : S) (m : M) :
    baseChangeAction A B S M (b ⊗ₜ s) (c ⊗ₜ m) = (b * c) ⊗ₜ (s • m) := by
  have h := Algebra.TensorProduct.lift_tmul (Algebra.ofId B (Module.End B (B ⊗[A] M)))
    ((Module.End.baseChangeHom A B M).comp (Algebra.lsmul A A M))
    (fun b _ => Algebra.commutes' b _) b s
  refine (LinearMap.congr_fun h (c ⊗ₜ m)).trans ?_
  rw [Module.End.mul_apply, AlgHom.comp_apply]
  have h2 : (Module.End.baseChangeHom A B M ((Algebra.lsmul A A M) s)) (c ⊗ₜ[A] m) =
      c ⊗ₜ[A] (s • m) := by
    change (LinearMap.baseChange B ((Algebra.lsmul A A M) s)) (c ⊗ₜ[A] m) = _
    rw [LinearMap.baseChange_tmul, Algebra.lsmul_coe]
  rw [h2, Algebra.ofId_apply, Module.algebraMap_end_apply, smul_tmul', smul_eq_mul]

/-- If `v` generates the `S`-module `M`, then `1 ⊗ v` generates `B ⊗_A M` under the action of
`B ⊗_A S`. -/
theorem exists_baseChangeAction_eq {v : M} (hv : Submodule.span S {v} = ⊤) (w : B ⊗[A] M) :
    ∃ u : B ⊗[A] S, baseChangeAction A B S M u ((1 : B) ⊗ₜ[A] v) = w := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [map_zero, LinearMap.zero_apply]⟩
  | tmul b m =>
    have hm : m ∈ Submodule.span S {v} := hv ▸ Submodule.mem_top
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hm
    exact ⟨b ⊗ₜ[A] s, by rw [baseChangeAction_tmul, mul_one]⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨u₁, rfl⟩ := h₁
    obtain ⟨u₂, rfl⟩ := h₂
    exact ⟨u₁ + u₂, by rw [map_add, LinearMap.add_apply]⟩

/-- If `s` acts on `m` as the scalar `a` of `A`, then `1 ⊗ s` acts on `1 ⊗ m` as the image of
`a` in `B`. -/
theorem baseChangeAction_one_tmul_of_smul_eq {s : S} {m : M} {a : A} (h : s • m = a • m) :
    baseChangeAction A B S M ((1 : B) ⊗ₜ[A] s) ((1 : B) ⊗ₜ[A] m) =
      algebraMap A B a • ((1 : B) ⊗ₜ[A] m) := by
  rw [baseChangeAction_tmul, h, mul_one, tmul_smul, algebraMap_smul]

end

section Free

variable {A B S M : Type*} [CommRing A] [CommRing B] [Algebra A B] [Ring S] [Algebra A S]
  [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates on the base change `B ⊗_A M` of a module `M` with coordinates
`e : M ≃ (ι → A)`: the element `b ⊗ m` has coordinates `b * e m i`. -/
noncomputable def baseChangeCoord (B : Type*) [CommRing B] [Algebra A B] (e : M ≃ₗ[A] (ι → A)) :
    B ⊗[A] M ≃ₗ[B] (ι → B) :=
  (LinearEquiv.baseChange A B M (ι → A) e).trans (TensorProduct.piScalarRight A B B ι)

theorem baseChangeCoord_tmul (e : M ≃ₗ[A] (ι → A)) (b : B) (m : M) (i : ι) :
    baseChangeCoord B e (b ⊗ₜ[A] m) i = b * algebraMap A B (e m i) := by
  simp [baseChangeCoord, LinearEquiv.baseChange, Algebra.smul_def, mul_comm]

/-- If `s` acts on `M` in the coordinates `e` by the matrix `N`, then `b ⊗ s` acts on `B ⊗_A M`
in the induced coordinates by `b` times the image of `N` in the matrices over `B`. -/
theorem baseChangeCoord_baseChangeAction (e : M ≃ₗ[A] (ι → A)) {s : S} {N : Matrix ι ι A}
    (h : ∀ m : M, e (s • m) = N.mulVec (e m)) (b : B) (w : B ⊗[A] M) :
    baseChangeCoord B e (baseChangeAction A B S M (b ⊗ₜ[A] s) w) =
      b • (N.map (algebraMap A B)).mulVec (baseChangeCoord B e w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c m =>
    rw [baseChangeAction_tmul]
    funext i
    rw [baseChangeCoord_tmul, h, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.mulVec,
      dotProduct, map_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [baseChangeCoord_tmul, Matrix.map_apply, map_mul]
    ring
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, map_add, Matrix.mulVec_add, smul_add]

end Free

end Tilting
