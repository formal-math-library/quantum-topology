/-
The shell of the open solid torus as a collar of its end.
-/
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.UnknotComplement.AnnulusShell

/-!
# The shell as a collar of the end of the solid torus

The shell `Skein.Lens.shell` puts the thickened torus `(S¹ × S¹) × ℝ` into the open solid torus
`(S¹ × ℝ) × ℝ` as the complement of the core, the torus of height `t` at distance `e^t` from the
core.  It is therefore a collar of the end of the solid torus, along which the skein algebra of
the torus acts on the skein module of the solid torus.

## Main results

* `Skein.Lens.isCollarOfEnd_shell`: the shell is an end collar.
* `Skein.Lens.map_shell_mul`: the homomorphism induced by the shell is linear over the skein
  algebra of the torus, which acts on the skein module of the solid torus along the shell.
* `Skein.Lens.exists_map_shell_eq_linearEquiv`: the homomorphism induced by the shell is, up to
  an isomorphism, the action on the empty link along the collar of the standard tube of the great
  circle.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

open Knot.SphereTube

/-- The square of the distance to the core of a point of the shell is `e^{2 t}`. -/
theorem sq_add_sq_shell (x : (Circle × Circle) × ℝ) :
    (shell x).1.2 ^ 2 + (shell x).2 ^ 2 = Real.exp x.2 ^ 2 := by
  have h := x.1.2.normSq_coe
  rw [Complex.normSq_apply] at h
  simp only [shell]
  linear_combination (Real.exp x.2 ^ 2) * h

/-- The part of height at least `0` of the shell is the set of points at distance at least `1`
from the core. -/
theorem image_shell_nonneg :
    shell '' {x : (Circle × Circle) × ℝ | 0 ≤ x.2} =
      {y : (Circle × ℝ) × ℝ | 1 ≤ y.1.2 ^ 2 + y.2 ^ 2} := by
  have key : ∀ x : (Circle × Circle) × ℝ,
      1 ≤ (shell x).1.2 ^ 2 + (shell x).2 ^ 2 ↔ 0 ≤ x.2 := fun x => by
    rw [sq_add_sq_shell, one_le_sq_iff₀ (Real.exp_pos _).le, Real.one_le_exp_iff]
  ext y
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact (key x).2 hx
  · have hne : (y.1.2, y.2) ≠ (0, 0) := fun h0 => by
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h0
      rw [h1, h2] at hy
      norm_num at hy
    obtain ⟨x, rfl⟩ : y ∈ range shell := by rw [range_shell]; exact hne
    exact ⟨x, (key x).1 hy, rfl⟩

/-- **The shell is a collar of the end of the open solid torus.** -/
theorem isCollarOfEnd_shell :
    IsCollarOfEnd Surface.torusOrientation (thickenedOrientation annulusOrientation) shell := by
  obtain ⟨o, h⟩ := UnknotComplement.exists_isCollarOfEnd_tubeCollar
  refine ⟨?_, injective_shell, preserves_shell, ?_⟩
  · rw [UnknotComplement.shell_eq_comp (s := shell) fun _ => rfl]
    exact fun x => IsLocalDiffeomorphAt.comp _ _ (h.1 x)
      (UnknotComplement.isLocalDiffeomorph_shellMap _)
  · rw [image_shell_nonneg]
    exact isClosed_le continuous_const (by fun_prop)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The image of a product `x * y` under the homomorphism induced by the shell is `x` acting on
the image of `y`. -/
theorem map_shell_mul (x y : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation)
        (thickenedOrientation annulusOrientation) R A shell (x * y) =
      collarAction isCollarOfEnd_shell R A x
        (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (thickenedOrientation annulusOrientation) R A shell y) := by
  rw [← isCollarOfEnd_shell.collarAction_mk_empty R A, ← isCollarOfEnd_shell.collarAction_mk_empty R A,
    map_mul]
  rfl

/-- The homomorphism induced by the shell is the action on the empty link along the collar of the
standard tube of the great circle of the 3-sphere, followed by an isomorphism of skein modules
which sends the empty link to the empty link. -/
theorem exists_map_shell_eq_linearEquiv :
    ∃ (o : Manifold.Orientation (𝓡 3) greatCircle.complement)
      (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
      (Φ : SkeinModule o R A ≃ₗ[R] SkeinModule (thickenedOrientation annulusOrientation) R A),
      Φ (SkeinModule.mk o R A ∅) = SkeinModule.mk (thickenedOrientation annulusOrientation) R A ∅ ∧
        ∀ x, SkeinModule.map (thickenedOrientation Surface.torusOrientation)
            (thickenedOrientation annulusOrientation) R A shell x =
          Φ (collarAction h R A x (SkeinModule.mk o R A ∅)) := by
  obtain ⟨o, h⟩ := UnknotComplement.exists_isCollarOfEnd_tubeCollar
  refine ⟨o, h, LinearEquiv.ofBijective _
    (UnknotComplement.bijective_map_shellMap h (fun _ => rfl) preserves_shell R A), ?_, fun x => ?_⟩
  · rw [LinearEquiv.ofBijective_apply, SkeinModule.map_mk
      UnknotComplement.isLocalDiffeomorph_shellMap.contMDiff UnknotComplement.bijective_shellMap.1
      (UnknotComplement.preserves_shellMap (s := shell) h (fun _ => rfl) preserves_shell),
      FramedLink.map_empty]
  · rw [LinearEquiv.ofBijective_apply, h.collarAction_mk_empty R A,
      UnknotComplement.map_shell_eq_comp (s := shell) h (fun _ => rfl) preserves_shell R A,
      LinearMap.comp_apply]

end Skein.Lens
