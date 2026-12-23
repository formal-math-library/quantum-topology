/-
The boundary torus acting on the complement of the great circle along a positively oriented collar.
-/
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensSummand
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Skein.MeridianOperator.TubeOrientation
import Canon.Lemmas.Skein.UnknotComplement.PowerBasis
import Canon.Lemmas.Skein.UnknotComplement.TwistExact
import Canon.Manifold.Orientation.Sphere

/-!
# A positively oriented collar of the great circle

The collar of the standard tube of the great circle serves one of the two orientations of the
complement. The reflection `(z, w) ↦ (z, conj w)` of the 3-sphere carries that collar to the
collar of the conjugate tube, which serves the other one, so with the orientation of the sphere
some zero-framed tube has the values of the standard one.

## Main results

* `Skein.UnknotComplement.exists_positive_collar_values`: a zero-framed tube whose collar is
  oriented as the sphere, with the longitude acting on the empty link as `-(A² + A⁻²)`, the curve
  `(1, 1)` as `-A⁻³` times the meridian, and the powers of the meridian a basis.
-/

open Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein.UnknotComplement

open Knot.SphereTube

/-- The reflection `(z, w) ↦ (z, conj w)` of `ℝ⁴ = ℂ²`, as a linear isometry. -/
def conjLast : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 4 => if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The reflection in coordinates. -/
theorem conjLast_apply (y : EuclideanSpace ℝ (Fin 4)) :
    conjLast y = !₂[y 0, y 1, y 2, -y 3] := by
  ext i
  fin_cases i <;> simp [conjLast]

/-- The reflection is an involution. -/
theorem conjLast_conjLast (y : EuclideanSpace ℝ (Fin 4)) : conjLast (conjLast y) = y := by
  rw [conjLast_apply, conjLast_apply]
  ext i
  fin_cases i <;> simp

/-- The reflection has negative determinant. -/
theorem det_conjLast_neg :
    LinearMap.det (conjLast.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (conjLast.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![1, 1, 1, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [conjLast_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The reflection of the sphere fixes the great circle, so it keeps the complement. -/
theorem sphereEquiv_conjLast_mem (x : greatCircle.complement) :
    Manifold.sphereEquiv conjLast (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      greatCircle.complement := by
  rw [Knot.Link.mem_complement]
  intro i t ht
  refine (Knot.Link.mem_complement _ _).1 x.2 i t ?_
  have h := congrArg (Manifold.sphereEquiv conjLast) ht
  have hfix : Manifold.sphereEquiv conjLast (greatCircle i t) = greatCircle i t := by
    apply Subtype.ext
    rw [Manifold.coe_sphereEquiv, conjLast_apply, ← (tube 0).core i t]
    ext j
    fin_cases j <;> simp [tube, coe_tubeMap, tubeFun, twist, rho]
  rw [hfix] at h
  exact h.trans (Subtype.ext (conjLast_conjLast _))

/-- The reflection on the complement of the great circle. -/
def mirror (x : greatCircle.complement) : greatCircle.complement :=
  ⟨Manifold.sphereEquiv conjLast (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    sphereEquiv_conjLast_mem x⟩

/-- The reflection of the complement is an involution. -/
theorem mirror_mirror (x : greatCircle.complement) : mirror (mirror x) = x :=
  Subtype.ext (Subtype.ext (conjLast_conjLast _))

/-- The reflection of the complement is smooth. -/
theorem contMDiff_mirror : ContMDiff (𝓡 3) (𝓡 3) ∞ mirror := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  intro x
  rw [ContMDiffAt, contMDiffWithinAt_iff_target]
  have h : ContMDiff (𝓡 3) (𝓡 3) ∞ fun y : greatCircle.complement =>
      (mirror y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ((Manifold.contMDiff_sphereEquiv (n := 3) conjLast).of_le le_top).comp contMDiff_subtype_val
  obtain ⟨h1, h2⟩ := (contMDiffWithinAt_iff_target (s := Set.univ)).1 (h x)
  exact ⟨Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 h1, h2⟩

/-- The reflection exchanges the two orientations of the complement. -/
theorem preserves_mirror :
    (-(Manifold.sphereOrientation 3).restrictOpens greatCircle.complement).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) mirror := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  refine Manifold.Orientation.Preserves.of_subtype_val_comp
    (contMDiff_mirror.mdifferentiable (by simp)) fun x => ?_
  have hv := (Manifold.Orientation.restrictOpens_preserves (Manifold.sphereOrientation 3)
    greatCircle.complement x).neg_neg
  have hR := ((Manifold.reverses_sphereEquiv_iff 3 conjLast).2 det_conjLast_neg
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).of_neg_right
  exact hR.comp hv
    (((Manifold.contMDiff_sphereEquiv (n := 3) conjLast) _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)

/-- The reflection carries the standard collar to that of the conjugate tube. -/
theorem mirror_comp_tubeCollar : mirror ∘ tubeCollar (tube 0) = tubeCollar (tube 0).conj := by
  funext p
  apply Subtype.ext
  apply Subtype.ext
  rw [comp_apply, mirror, Manifold.coe_sphereEquiv, coe_tubeCollar, coe_tubeCollar,
    Knot.Tube.conj_apply, conjLast_apply]
  ext j
  fin_cases j <;>
    simp [tube, coe_tubeMap, tubeFun, twist, rho] <;> ring

/-- The homomorphism of skein modules induced by the reflection is injective. -/
theorem injective_map_mirror (R : Type*) [CommRing R] (A : Rˣ) :
    Injective (SkeinModule.map
      (-(Manifold.sphereOrientation 3).restrictOpens greatCircle.complement)
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) R A mirror) := by
  set o := (Manifold.sphereOrientation 3).restrictOpens greatCircle.complement
  have hinj : Injective mirror := LeftInverse.injective mirror_mirror
  have hback : o.Preserves (-o) mirror := fun x => (preserves_mirror x).of_neg_left
  refine LeftInverse.injective (g := SkeinModule.map o (-o) R A mirror) fun w => ?_
  exact LinearMap.congr_fun (SkeinModule.map_comp_map_of_leftInverse contMDiff_mirror hinj hback
    contMDiff_mirror hinj preserves_mirror mirror_mirror) w

/-- Acting on the empty link along the conjugate collar is the mirror of acting along the
standard one. -/
theorem collarAction_conj_empty
    (h : IsCollarOfEnd Surface.torusOrientation
      (-(Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) (tubeCollar (tube 0)))
    (h' : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement)
      (tubeCollar (tube 0).conj))
    (R : Type*) [CommRing R] (A : Rˣ) (y : SkeinAlgebra Surface.torusOrientation R A) :
    collarAction h' R A y (SkeinModule.mk _ R A ∅) =
      SkeinModule.map _ _ R A mirror (collarAction h R A y (SkeinModule.mk _ R A ∅)) := by
  rw [h'.collarAction_mk_empty R A, h.collarAction_mk_empty R A]
  simp only [← mirror_comp_tubeCollar]
  exact LinearMap.congr_fun (SkeinModule.map_comp contMDiff_mirror
    (LeftInverse.injective mirror_mirror) preserves_mirror h.1.contMDiff h.2.1 h.2.2.1) y

/-- The values of the standard collar on the empty link, for the orientation that it serves. -/
theorem collarAction_tube_zero_values {o : Manifold.Orientation (𝓡 3) greatCircle.complement}
    (h : IsCollarOfEnd Surface.torusOrientation o (tubeCollar (tube 0)))
    (R : Type*) [CommRing R] (A : Rˣ) :
    collarAction h R A (torusThreaded R A (0, 1)) (SkeinModule.mk o R A ∅) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk o R A ∅) ∧
      collarAction h R A (torusThreaded R A (1, 1)) (SkeinModule.mk o R A ∅) =
        (-((A⁻¹ : Rˣ) : R) ^ 3) •
          collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk o R A ∅) := by
  constructor
  · rw [h.collarAction_mk_empty R A, map_torusThreaded_zero_one R A h.1.contMDiff h.2.1 h.2.2.1
      fun p => rfl, sq, sq]
  · rw [h.collarAction_mk_empty R A, h.collarAction_mk_empty R A,
      map_torusThreaded_one_one h R A, inv_neg, Units.val_neg, ← inv_pow,
      Units.val_pow_eq_pow_val]

/-- The values of the conjugate collar on the empty link, carried over by the reflection. -/
theorem collarAction_conj_values
    (h : IsCollarOfEnd Surface.torusOrientation
      (-(Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) (tubeCollar (tube 0)))
    (h' : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement)
      (tubeCollar (tube 0).conj))
    (R : Type*) [CommRing R] (A : Rˣ) :
    collarAction h' R A (torusThreaded R A (0, 1)) (SkeinModule.mk _ R A ∅) =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk _ R A ∅) ∧
      collarAction h' R A (torusThreaded R A (1, 1)) (SkeinModule.mk _ R A ∅) =
        (-((A⁻¹ : Rˣ) : R) ^ 3) •
          collarAction h' R A (torusThreaded R A (1, 0)) (SkeinModule.mk _ R A ∅) := by
  have hc := collarAction_conj_empty h h' R A
  obtain ⟨h01, h11⟩ := collarAction_tube_zero_values h R A
  have he := hc 1
  simp only [map_one, Module.End.one_apply] at he
  constructor
  · rw [hc, h01, map_neg, map_smul, ← he]
  · rw [hc, hc, h11, map_smul]

/-- The powers of the meridian along the conjugate collar are independent. -/
theorem linearIndependent_conj_pow_empty
    (h : IsCollarOfEnd Surface.torusOrientation
      (-(Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) (tubeCollar (tube 0)))
    (h' : IsCollarOfEnd Surface.torusOrientation
      ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement)
      (tubeCollar (tube 0).conj))
    (R : Type*) [CommRing R] (A : Rˣ) :
    LinearIndependent R fun k : ℕ =>
      (collarAction h' R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk _ R A ∅) := by
  have hc := collarAction_conj_empty h h' R A
  set o := (Manifold.sphereOrientation 3).restrictOpens greatCircle.complement
  have hk : (fun k : ℕ =>
      (collarAction h' R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk o R A ∅)) =
      SkeinModule.map (-o) o R A mirror ∘ fun k : ℕ =>
        (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk (-o) R A ∅) := by
    funext k
    rw [comp_apply, ← map_pow, ← map_pow, hc]
  rw [hk]
  exact (linearIndependent_collarAction_pow_empty h R A).map' _
    (LinearMap.ker_eq_bot.2 (injective_map_mirror R A))

/-- **A positively oriented collar of the great circle and its values.** -/
theorem exists_positive_collar_values :
    ∃ T : Knot.Tube greatCircle, T.IsZeroFramed ∧
      ∃ h : IsCollarOfEnd Surface.torusOrientation
          ((Manifold.sphereOrientation 3).restrictOpens greatCircle.complement) (tubeCollar T),
        ∀ (R : Type*) [CommRing R] (A : Rˣ),
          collarAction h R A (torusThreaded R A (0, 1)) (SkeinModule.mk _ R A ∅) =
              -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • SkeinModule.mk _ R A ∅) ∧
            collarAction h R A (torusThreaded R A (1, 1)) (SkeinModule.mk _ R A ∅) =
              (-((A⁻¹ : Rˣ) : R) ^ 3) •
                collarAction h R A (torusThreaded R A (1, 0)) (SkeinModule.mk _ R A ∅) ∧
            LinearIndependent R fun k : ℕ =>
              (collarAction h R A (torusThreaded R A (1, 0)) ^ k) (SkeinModule.mk _ R A ∅) := by
  set o := (Manifold.sphereOrientation 3).restrictOpens greatCircle.complement
  have hz : (tube 0).IsZeroFramed := (tube_isZeroFramed_iff 0).2 rfl
  rcases isCollarOfEnd_tubeCollar_or_neg (tube 0) o with h | h
  · exact ⟨_, hz, h, fun R _ A => ⟨(collarAction_tube_zero_values h R A).1,
      (collarAction_tube_zero_values h R A).2, linearIndependent_collarAction_pow_empty h R A⟩⟩
  rcases isCollarOfEnd_tubeCollar_or_neg (tube 0).conj o with h' | h'
  · exact ⟨_, (Knot.Tube.isZeroFramed_conj_iff _).2 hz, h', fun R _ A =>
      ⟨(collarAction_conj_values h h' R A).1, (collarAction_conj_values h h' R A).2,
        linearIndependent_conj_pow_empty h h' R A⟩⟩
  exfalso
  set p : (Circle × Circle) × ℝ := ((1, 1), 0)
  have hinv : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Prod.map (fun z : Circle => z⁻¹) id) (id : ℝ → ℝ)) :=
    ((contMDiff_inv (𝓡 1) ∞).prodMap (contMDiff_id (I := 𝓡 1) (M := Circle))).prodMap
      contMDiff_id
  have h1 := h'.2.2.1 p
  rw [tubeCollar_conj] at h1
  exact ((h.2.2.1 _).of_neg_right.comp (preservesAt_neg_prodMap_inv_fst p)
    ((h.1 _).mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))).not_neg h1

end Skein.UnknotComplement

end
