/-
Curves on the torus `Circle × Circle` that cross once.
-/
import Canon.Lemmas.Surface.CrossOnce

/-!
# Curves on the torus that cross once

A circle of the first factor of the torus `Circle × Circle` and a circle of the second factor
cross once, and each of them crosses once every translate of the diagonal.

## Main results

* `Torus.crossOnce_snd_eq_fst_eq`: the circles `{x | x.2 = v}` and `{x | x.1 = u}` cross once.
* `Torus.crossOnce_fst_eq_mul_snd_fst_eq`, `Torus.crossOnce_fst_eq_mul_snd_snd_eq`: the curve
  `{x | x.1 = c * x.2}` crosses each of them once.
-/

open Topology Set

namespace Torus

/-- On the torus, a circle of the second factor and a circle of the first factor cross once, in
the point `(u, v)`. -/
theorem crossOnce_snd_eq_fst_eq (u v : Circle) :
    Surface.CrossOnce {x : Circle × Circle | x.2 = v} {x : Circle × Circle | x.1 = u} := by
  refine ⟨fun p => (u * Surface.circleArc p.1, v * Surface.circleArc p.2),
    (Homeomorph.mulLeft ((u, v) : Circle × Circle)).isOpenEmbedding.comp
      (Surface.isOpenEmbedding_circleArc.prodMap Surface.isOpenEmbedding_circleArc), ?_, ?_, ?_⟩
  · ext ⟨z, w⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Surface.circleArc_zero, mul_one,
      Prod.mk.injEq]
    exact and_comm
  · ext p
    simp only [mem_preimage, mem_ofPred_eq, mul_eq_left, Surface.circleArc_eq_one]
  · ext p
    simp only [mem_preimage, mem_ofPred_eq, mul_eq_left, Surface.circleArc_eq_one]

/-- The homeomorphism `(z, w) ↦ (z * w⁻¹, w)` of the torus. -/
noncomputable def shear : Circle × Circle ≃ₜ Circle × Circle where
  toFun x := (x.1 * x.2⁻¹, x.2)
  invFun x := (x.1 * x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- On the torus, a translate of the diagonal and a circle of the second factor cross once. -/
theorem crossOnce_fst_eq_mul_snd_snd_eq (c v : Circle) :
    Surface.CrossOnce {x : Circle × Circle | x.1 = c * x.2} {x : Circle × Circle | x.2 = v} := by
  rw [← Surface.crossOnce_image_homeomorph shear]
  have h1 : shear '' {x : Circle × Circle | x.1 = c * x.2} = {x | x.1 = c} := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    show x.1 * x.2 = c * x.2 ↔ x.1 = c
    exact mul_left_inj _
  have h2 : shear '' {x : Circle × Circle | x.2 = v} = {x | x.2 = v} := by
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  rw [h1, h2]
  exact (crossOnce_snd_eq_fst_eq c v).symm

/-- On the torus, a translate of the diagonal and a circle of the first factor cross once. -/
theorem crossOnce_fst_eq_mul_snd_fst_eq (c u : Circle) :
    Surface.CrossOnce {x : Circle × Circle | x.1 = c * x.2} {x : Circle × Circle | x.1 = u} := by
  rw [← Surface.crossOnce_image_homeomorph ((Homeomorph.prodComm _ _).trans shear)]
  have h1 : (Homeomorph.prodComm _ _).trans shear '' {x : Circle × Circle | x.1 = c * x.2} =
      {x | x.1 = c⁻¹} := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    show x.2 = c * (x.1 * x.2) ↔ x.1 = c⁻¹
    rw [eq_comm, ← mul_assoc, mul_eq_right, mul_eq_one_iff_eq_inv']
  have h2 : (Homeomorph.prodComm _ _).trans shear '' {x : Circle × Circle | x.1 = u} =
      {x | x.2 = u} := by
    rw [Homeomorph.image_eq_preimage_symm]
    rfl
  rw [h1, h2]
  exact (crossOnce_snd_eq_fst_eq c⁻¹ u).symm

end Torus
