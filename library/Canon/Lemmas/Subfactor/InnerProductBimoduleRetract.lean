import Canon.Lemmas.Subfactor.InnerProductBimodule
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Inner products on direct summands of bimodules

A direct summand `X` of a bimodule `Y` with an inner product and a finite frame carries an inner
product with a finite frame, provided the endomorphisms of `Y` form a finite-dimensional algebra
and the involution of `A` is definite. The inner product is the restriction of that of `Y` along
the inclusion `i : X ⟶ Y`; a frame is obtained from a frame of `Y` through the orthogonal
projection onto the image of `i`. That projection comes from the idempotent `e = i r` by
Kaplansky's formula `p = e e⋆ (1 + (e - e⋆)(e⋆ - e))⁻¹`: the element `1 + (e - e⋆)(e⋆ - e)` is
injective because the inner product is definite, hence invertible in the finite-dimensional
algebra of endomorphisms.

## Main results

* `Subfactor.exists_projection_of_idempotent`: Kaplansky's formula in a ring with involution.
* `Subfactor.BimodPairing.nonempty_of_retract`: a direct summand has an inner product with a finite
  frame.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

/-- Kaplansky's formula. Let `e` be an idempotent of a ring with involution such that
`z = 1 + (e - e⋆)(e⋆ - e)` has a two-sided inverse `w`. Then `p = e e⋆ w` is self-adjoint with
`e p = p` and `p e = e`: it is the self-adjoint idempotent with the same range as `e`. -/
theorem exists_projection_of_idempotent {R : Type*} [Ring R] [StarRing R] (e w : R)
    (he : e * e = e) (hw : w * (1 + (e - star e) * (star e - e)) = 1)
    (hw' : (1 + (e - star e) * (star e - e)) * w = 1) :
    ∃ p : R, star p = p ∧ e * p = p ∧ p * e = e := by
  have he' : star e * star e = star e := by rw [← star_mul, he]
  have h1 : e * (1 + (e - star e) * (star e - e)) = e * star e * e := by
    have : e * (1 + (e - star e) * (star e - e)) =
        e + e * e * star e - e * e * e - e * (star e * star e) + e * star e * e := by noncomm_ring
    rw [this]
    simp only [he, he']
    noncomm_ring
  have h2 : (1 + (e - star e) * (star e - e)) * e = e * star e * e := by
    have : (1 + (e - star e) * (star e - e)) * e =
        e + e * star e * e - e * (e * e) - star e * star e * e + star e * (e * e) := by
      noncomm_ring
    rw [this]
    simp only [he, he']
    noncomm_ring
  have h3 : star e * (1 + (e - star e) * (star e - e)) = star e * e * star e := by
    have : star e * (1 + (e - star e) * (star e - e)) =
        star e + star e * e * star e - star e * (e * e) - star e * star e * star e +
          star e * star e * e := by noncomm_ring
    rw [this]
    simp only [he, he']
    noncomm_ring
  have h4 : (1 + (e - star e) * (star e - e)) * star e = star e * e * star e := by
    have : (1 + (e - star e) * (star e - e)) * star e =
        star e + e * (star e * star e) - e * e * star e - star e * (star e * star e) +
          star e * e * star e := by noncomm_ring
    rw [this]
    simp only [he, he']
    noncomm_ring
  have hzs : star (1 + (e - star e) * (star e - e)) = 1 + (e - star e) * (star e - e) := by
    simp only [star_add, star_one, star_mul, star_sub, star_star]
  generalize 1 + (e - star e) * (star e - e) = z at hw hw' h1 h2 h3 h4 hzs
  have hwe : w * e = e * w :=
    calc w * e = w * (e * z) * w := by rw [mul_assoc, mul_assoc, hw', mul_one]
      _ = w * z * e * w := by rw [h1, ← h2, mul_assoc w z e]
      _ = e * w := by rw [hw, one_mul]
  have hwe' : w * star e = star e * w :=
    calc w * star e = w * (star e * z) * w := by rw [mul_assoc, mul_assoc, hw', mul_one]
      _ = w * z * star e * w := by rw [h3, ← h4, mul_assoc w z (star e)]
      _ = star e * w := by rw [hw, one_mul]
  have hws : star w = w :=
    calc star w = star w * z * w := by rw [mul_assoc, hw', mul_one]
      _ = star (z * w) * w := by rw [star_mul, hzs]
      _ = w := by rw [hw', star_one, one_mul]
  refine ⟨e * star e * w, ?_, ?_, ?_⟩
  · rw [star_mul, star_mul, star_star, hws, ← mul_assoc, hwe, mul_assoc, hwe', mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, he]
  · rw [mul_assoc, hwe, ← mul_assoc, ← h1, mul_assoc, hw', mul_one]

namespace BimodPairing

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A] {X Y : ModuleCat.{u} (A ⊗[ℂ] Aᵐᵒᵖ)}

/-- The restriction of an inner product along the inclusion `i` of a direct summand, with the
frame obtained from a frame of the ambient bimodule through a self-adjoint endomorphism `p` with
`i r p = p` and `p i = i`, where `r` is a retraction of `i`. -/
def ofRetract (ψ : BimodPairing Y) (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X) (p : Y ⟶ Y)
    (hp : ∀ y y' : Y, ψ (p.hom y) y' = ψ y (p.hom y')) (hep : p ≫ r ≫ i = p)
    (hpi : i ≫ p = i) : BimodPairing X :=
  .mk
    (toFun := fun x x' => ψ (i.hom x) (i.hom x'))
    (map_add_right' := fun x y z => by rw [map_add, ψ.map_add_right])
    (map_rsmul_right' := fun x y a => by rw [map_smul, ψ.map_rsmul_right])
    (star_apply' := fun x y => ψ.star_apply _ _)
    (map_lsmul_left' := fun a x y => by rw [map_smul, map_smul, ψ.map_lsmul_left])
    (exists_frame' := by
      refine ⟨Fin ψ.frame.n, inferInstance, fun k => r.hom (p.hom (ψ.frame.u k)), fun x => ?_⟩
      have h1 : ∀ y : Y, i.hom (r.hom (p.hom y)) = p.hom y := fun y =>
        congrArg (fun f : Y ⟶ Y => f.hom y) hep
      have h2 : ∀ x : X, p.hom (i.hom x) = i.hom x := fun x =>
        congrArg (fun f : X ⟶ Y => f.hom x) hpi
      have h3 : ∀ x : X, r.hom (i.hom x) = x := fun x =>
        congrArg (fun f : X ⟶ X => f.hom x) hir
      have h4 : ∀ k, ((1 : A) ⊗ₜ[ℂ] op (ψ (i.hom (r.hom (p.hom (ψ.frame.u k)))) (i.hom x))) •
          r.hom (p.hom (ψ.frame.u k)) =
          r.hom (p.hom (((1 : A) ⊗ₜ[ℂ] op (ψ (ψ.frame.u k) (i.hom x))) • ψ.frame.u k)) := by
        intro k
        rw [h1, hp, h2, map_smul, map_smul]
      rw [Finset.sum_congr rfl fun k _ => h4 k, ← map_sum, ← map_sum, ψ.frame.sum_eq, h2, h3])

section Retract

variable [IsStarDefinite A]

/-- A direct summand of a bimodule with an inner product and a finite frame has an inner product
with a finite frame, when the endomorphisms of the ambient bimodule form a finite-dimensional
algebra and the involution of `A` is definite. -/
theorem nonempty_of_retract (ψ : BimodPairing Y) (i : X ⟶ Y) (r : Y ⟶ X) (hir : i ≫ r = 𝟙 X)
    (hfin : Module.Finite ℂ (Y ⟶ Y)) : Nonempty (BimodPairing X) := by
  let _ : StarRing (End Y) :=
    { star := fun f => adjoint ψ ψ f
      star_involutive := fun f => adjoint_adjoint ψ ψ f
      star_mul := fun f g => adjoint_comp ψ ψ ψ g f
      star_add := fun f g => adjoint_add ψ ψ f g }
  have hstar : ∀ (f : End Y) (y y' : Y), ψ ((star f : End Y).hom y) y' = ψ y (f.hom y') :=
    fun f y y' => adjoint_apply_left ψ ψ f y y'
  have hstar' : ∀ (f : End Y) (y y' : Y), ψ y ((star f : End Y).hom y') = ψ (f.hom y) y' :=
    fun f y y' => adjoint_apply_right ψ ψ f y y'
  let e : End Y := r ≫ i
  have he : e * e = e := by
    show (r ≫ i) ≫ (r ≫ i) = r ≫ i
    rw [Category.assoc, ← Category.assoc i, hir, Category.id_comp]
  let z : End Y := 1 + (e - star e) * (star e - e)
  -- `z` is injective as a map
  have hz : ∀ y : Y, z.hom y = 0 → y = 0 := by
    intro y hy
    have h1 : z.hom y = y + (star (star e - e) : End Y).hom ((star e - e : End Y).hom y) := by
      rw [star_sub, star_star]
      rfl
    have h2 : ψ y y + ψ ((star e - e : End Y).hom y) ((star e - e : End Y).hom y) = 0 := by
      rw [← hstar', ← ψ.map_add_right, ← h1, hy, ψ.map_zero_right]
    exact ψ.eq_zero_of_sum_self_eq_zero
      (fun k : Fin 2 => if k = 0 then y else (star e - e : End Y).hom y)
      (by simpa [Fin.sum_univ_two] using h2) 0
  -- hence left multiplication by `z` is injective, so surjective
  have hinj : Function.Injective (LinearMap.mulLeft ℂ z) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    exact hz _ (congrArg (fun g : End Y => g.hom y) hf)
  have hsurj : Function.Surjective (LinearMap.mulLeft ℂ z) :=
    haveI : Module.Finite ℂ (End Y) := hfin
    LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨w, hw⟩ := hsurj 1
  have hw' : z * w = 1 := hw
  have hw'' : w * z = 1 := by
    refine sub_eq_zero.1 (hinj ?_)
    show z * (w * z - 1) = z * 0
    rw [mul_sub, ← mul_assoc, hw', one_mul, mul_one, sub_self, mul_zero]
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_projection_of_idempotent e w he hw'' hw'
  refine ⟨ofRetract ψ i r hir p (fun y y' => ?_) hp2 ?_⟩
  · rw [← hstar p, hp1]
  · have h3 : (r ≫ i) ≫ p = r ≫ i := hp3
    have h4 := congrArg (fun f => i ≫ f) h3
    simp only [← Category.assoc, hir, Category.id_comp] at h4
    exact h4

end Retract

end BimodPairing

end Subfactor
