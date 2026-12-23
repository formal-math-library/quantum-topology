import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RootComulFirst
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.ComultiplicationStability
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core

/-!
# The antipode and the adjoint action of `U_√ℏ` as leg actions

The antipode and the adjoint action of `U_√ℏ` given by leg actions extend those of `U_ℏ`, so the
core subalgebra is stable under them.

## Main statements

* `Canon.FormalQuantumGroup.rootAntipode_rootLeg`: the antipode extends that of `U_ℏ`.
* `Canon.FormalQuantumGroup.sandwichLeg_rootComul_rootLeg`: the adjoint action does.
* `Canon.FormalQuantumGroup.IsStandardData.rootAntipode_mem_coreTensorPower`,
  `sandwichLeg_rootComul_mem_coreTensorPower`: stability of the core subalgebra.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Links

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

omit [Fintype I] [DecidableEq I] in
/-- Linear maps out of `U_√ℏ` that agree on `U_ℏ` are equal. -/
theorem rootLeg_linearMap_ext {a : I → I → ℤ} {M : Type*} [AddCommGroup M]
    [Module (PowerSeries k) M] {L L' : RootPower a d 1 →ₗ[PowerSeries k] M}
    (hL : ∀ x, L (rootLeg a d 0 x) = L' (rootLeg a d 0 x)) : L = L' :=
  LinearMap.ext fun x ↦ by
    rw [← rootLeg_evenValue_add x, map_add, map_add, map_smul, map_smul, hL, hL]

/-- The antipode of `U_√ℏ` extends that of `U_ℏ`. -/
theorem rootAntipode_rootLeg (x : FormalQuantumGroup D.a d) :
    rootAntipode h (rootLeg D.a d 0 x) = rootLeg D.a d 0 (h.antipode x).unop := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change rootAntipode h (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d u)) = _
  rw [rootAntipode, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    legAction_rootLeg_right h _ (i := (0 : Fin 1)) rfl, one_mul]
  rfl

/-- A series of the square sandwiches `U_ℏ` as it does through `convolveRight`. -/
theorem sandwichLeg_rootMk_squareParameter (v : PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (z : PowerSeries (Free I k)) :
    sandwichLeg h (0 : Fin 1) (rootMk D.a d 2 (HAdic.squareParameter (k := k) v))
        (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d z)) =
      rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (convolveRight d v z)) := by
  refine LinearMap.congr_fun (squareLinear_ext
    (f := ((sandwichLeg h (0 : Fin 1)).toLinearMap.flip
        (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d z))).restrictScalars k ∘ₗ
      squareClass D.a d 2)
    (g := squareClass D.a d 1 ∘ₗ
      (legSeries (0 : Fin 1)).toLinearMap ∘ₗ (convolveRight d).toLinearMap.flip z)
    (fun u ↦ ?_) (fun u ↦ ?_) (fun t ↦ ?_)) v |>.trans (rootLeg_mk _ _).symm
  · simp only [LinearMap.comp_apply, squareClass_X_mul, LinearMap.coe_restrictScalars,
      LinearMap.flip_apply, map_smul]
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply]
    rw [convolveRight_X_mul, map_mul, show legSeries (0 : Fin 1) (X : PowerSeries (Free I k)) = X
      from mapAlgHom_X _, squareClass_X_mul]
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.flip_apply,
      AlgHom.toLinearMap_apply, squareClass_tprod_two]
    rw [squareClass_apply, ← rootLeg_mk, C_tprod_two, convolveRight_legs,
      map_mul (sandwichLeg h (0 : Fin 1)), Module.End.mul_apply, sandwichLeg,
      legAction_rootLeg_left h _ (i := (0 : Fin 2)) rfl,
      legAction_rootLeg_right h _ (i := (1 : Fin 2)) rfl, map_mul, map_mul, map_mul, map_mul,
      mul_assoc]

/-- The adjoint action of `U_√ℏ` extends that of `U_ℏ`. -/
theorem sandwichLeg_rootComul_rootLeg (u : FormalQuantumGroup D.a d) :
    sandwichLeg h (0 : Fin 1) (h.rootComul (rootLeg D.a d 0 u)) = rootExtend (h.adjoint u) := by
  refine rootLeg_linearMap_ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) u
  obtain ⟨z, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change sandwichLeg h (0 : Fin 1) (h.rootComul (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d v)))
      (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d z)) =
    rootExtend (h.adjoint (FormalQuantumGroup.mk D.a d v))
      (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d z))
  rw [rootExtend_rootLeg, h.rootComul_rootLeg, sandwichLeg_rootMk_squareParameter,
    IsStandardData.adjoint_mk]

end Links

namespace IsStandardData

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

/-- The core subalgebra is stable under the antipode of `U_√ℏ`. -/
theorem rootAntipode_mem_coreTensorPower {x : RootPower D.a d 1}
    (hx : x ∈ coreTensorPower D d w h 1) : rootAntipode h x ∈ coreTensorPower D d w h 1 := by
  rw [show rootAntipode h = rootExtend ((MulOpposite.opLinearEquiv (PowerSeries k)).symm.toLinearMap
      ∘ₗ h.antipode.toLinearMap) from rootLeg_linearMap_ext fun y ↦ by
    rw [rootAntipode_rootLeg, rootExtend_rootLeg]; rfl]
  exact h.rootExtend_antipode_mem_coreTensorPower hx

/-- The core subalgebra is stable under the adjoint action of `U_√ℏ`. -/
theorem sandwichLeg_rootComul_mem_coreTensorPower (u : RootPower D.a d 1) {x : RootPower D.a d 1}
    (hx : x ∈ coreTensorPower D d w h 1) :
    sandwichLeg h (0 : Fin 1) (h.rootComul u) x ∈ coreTensorPower D d w h 1 := by
  rw [← rootLeg_evenValue_add u, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, sandwichLeg_rootComul_rootLeg, sandwichLeg_rootComul_rootLeg]
  exact Submodule.add_mem _ (h.rootExtend_adjoint_mem_coreTensorPower _ hx)
    (Submodule.smul_mem _ _ (h.rootExtend_adjoint_mem_coreTensorPower _ hx))

end IsStandardData

end Canon.FormalQuantumGroup

end
