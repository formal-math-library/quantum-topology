import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroupUnits
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Sanity checks for `PGL(V)`

Two automorphisms have one class exactly when they differ by a non-zero scalar; a basis identifies
the group with Mathlib's `PGL(n, k)`, and its units form is `LinearMap.ProjGenLinGroup`; it is
trivial for a line and is not trivial for a plane.
-/

namespace LinearEquiv.ProjGenLinGroupTest

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem mk_eq_mk_iff (f g : V ≃ₗ[k] V) :
    (QuotientGroup.mk f : ProjGenLinGroup k V) = QuotientGroup.mk g ↔
      ∃ c : kˣ, ∀ v, g v = c • f v :=
  mk_eq_mk_iff_exists_smul

/-- Non-zero scalars are trivial in `PGL(V)`. -/
theorem mk_smulOfUnit (c : kˣ) :
    (QuotientGroup.mk (LinearEquiv.smulOfUnit c) : ProjGenLinGroup k V) = 1 :=
  ((mk_eq_mk_iff 1 (LinearEquiv.smulOfUnit c)).2 ⟨c, fun _ => rfl⟩).symm

/-- In coordinates `PGL(V)` is Mathlib's `PGL(n, k)`. -/
theorem mulEquiv_matrix {n : Type*} [Fintype n] [DecidableEq n] (b : Module.Basis n k V) :
    Nonempty (Matrix.ProjGenLinGroup n k ≃* ProjGenLinGroup k V) :=
  nonempty_mulEquiv_matrixProjGenLinGroup b

/-- The group is also the units of `End V` modulo the scalar units, `LinearMap.ProjGenLinGroup`. -/
theorem mulEquiv_units : Nonempty (LinearMap.ProjGenLinGroup k V ≃* ProjGenLinGroup k V) :=
  nonempty_mulEquiv_unitsProjGenLinGroup k V

/-- `PGL(1)` is trivial. -/
theorem subsingleton_line : Subsingleton (ProjGenLinGroup k k) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hf : f 1 ≠ 0 := by simp
  have hg : g 1 ≠ 0 := by simp
  refine (mk_eq_mk_iff f g).2 ⟨Units.mk0 (g 1 / f 1) (div_ne_zero hg hf), fun v => ?_⟩
  have h : ∀ e : k ≃ₗ[k] k, e v = v * e 1 := fun e => by
    simpa using e.map_smul v 1
  rw [Units.smul_def, Units.val_mk0, smul_eq_mul, h f, h g]
  field_simp

/-- Over the rationals `PGL(1)` is trivial, though `GL(1)` is not. -/
theorem subsingleton_line_rat : Subsingleton (ProjGenLinGroup ℚ ℚ) :=
  subsingleton_line

/-- Exchanging the two axes is not trivial in `PGL(2)`. -/
theorem mk_piCongrLeft_swap_ne_one :
    (QuotientGroup.mk (LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap (0 : Fin 2) 1)) :
      ProjGenLinGroup ℚ (Fin 2 → ℚ)) ≠ 1 := by
  intro h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff 1 _).1 h.symm
  simpa using congrFun (hc ![1, 0]) 1

/-- `PGL(2)` over the rationals is not trivial. -/
theorem nontrivial_plane : Nontrivial (ProjGenLinGroup ℚ (Fin 2 → ℚ)) :=
  nontrivial_of_ne _ _ mk_piCongrLeft_swap_ne_one

end LinearEquiv.ProjGenLinGroupTest
