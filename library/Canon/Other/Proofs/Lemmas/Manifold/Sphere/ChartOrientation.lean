import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Inverse stereographic projection preserves the standard orientations

The derivative at the origin is twice the inclusion, and preserving orientations is constant on
the connected space `ℝ³`.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff Topology

namespace Canon

/-- The derivative of inverse stereographic projection at the origin: twice the inclusion. -/
def doubleInclusion : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[2 * v 0, 2 * v 1, 2 * v 2, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

lemma doubleInclusion_apply (v : EuclideanSpace ℝ (Fin 3)) :
    doubleInclusion v = !₂[2 * v 0, 2 * v 1, 2 * v 2, 0] := rfl

/-- The derivative at the origin of inverse stereographic projection into `ℝ⁴`. -/
lemma hasFDerivAt_coe_toSphereThree_zero :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => (toSphereThree p).1) doubleInclusion 0 := by
  rw [← hasFDerivWithinAt_univ]
  refine hasFDerivWithinAt_euclidean.2 fun i => ?_
  rw [hasFDerivWithinAt_univ]
  have hp : ∀ j, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hs : HasFDerivAt sqLength (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h := (((hp 0).fun_mul (hp 0)).fun_add ((hp 1).fun_mul (hp 1))).fun_add
      ((hp 2).fun_mul (hp 2))
    unfold sqLength
    simp only [pow_two]
    refine h.congr_fderiv ?_
    ext x; simp
  have hz : sqLength (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by simp [sqLength]
  have hd : HasFDerivAt (fun p => (sqLength p + 1)⁻¹) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h := (hasDerivAt_inv (x := sqLength 0 + 1) (by simp [hz])).comp_hasFDerivAt
      (0 : EuclideanSpace ℝ (Fin 3)) (hs.add_const 1)
    exact h.congr_fderiv (by simp)
  fin_cases i
  all_goals simp only [toSphereThree, SphereThree.mk', PiLp.toLp_apply, div_eq_mul_inv]
  · exact (((hp 0).const_mul 2).fun_mul hd).congr_fderiv
      (by ext x; simp [hz, doubleInclusion_apply])
  · exact (((hp 1).const_mul 2).fun_mul hd).congr_fderiv
      (by ext x; simp [hz, doubleInclusion_apply])
  · exact (((hp 2).const_mul 2).fun_mul hd).congr_fderiv
      (by ext x; simp [hz, doubleInclusion_apply])
  · exact ((hs.sub_const 1).fun_mul hd).congr_fderiv (by ext x; simp [hz, doubleInclusion_apply])

/-- Inverse stereographic projection preserves the standard orientations at every point. -/
theorem preservesOrientationAt_toSphereThree (x : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
    toSphereThree x := by
  have hc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) 1 toSphereThree :=
    contMDiff_toSphereThree.of_le (by simp)
  have hb : ∀ y, Function.Bijective
      (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree y) := fun y =>
    ⟨mfderiv_toSphereThree_injective y,
      (LinearMap.injective_iff_surjective
        (f := (differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree y).toLinearMap)).1
        (mfderiv_toSphereThree_injective y)⟩
  refine PreservesOrientationAt.of_isPreconnected (x := 0) isPreconnected_univ
    (fun y _ => hc y) (fun y _ => hb y) (mem_univ _) ?_ (mem_univ x)
  refine (preservesOrientationAt_or_neg (hb 0)).resolve_right fun hn => ?_
  have h3 := preservesOrientation_sphereNormalMap (toSphereThree 0)
  set D := differential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) toSphereThree 0
  have hm := (preservesOrientation_id realOrientation).prodMap
    (show PreservesOrientation D.toLinearMap (euclideanOrientation 3)
      (-sphereTangentOrientation (toSphereThree 0)) from hn)
  rw [prodOrientation_neg_right] at hm
  have h5 := hm.comp (preservesOrientation_neg_iff.2 h3)
  obtain ⟨h, h5⟩ := h5
  have hval : (toSphereThree 0).1 = -EuclideanSpace.single (3 : Fin 4) 1 := by
    ext i; fin_cases i <;> simp [toSphereThree, SphereThree.mk', sqLength]
  have hder : ∀ v, differential (𝓡 3) (𝓡 4) (Subtype.val : SphereThree → _) (toSphereThree 0)
    (D v) =
      !₂[2 * v 0, 2 * v 1, 2 * v 2, 0] := by
    intro v
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 4)
    have hcomp := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3))
      ((contMDiff_coe_sphere (m := ∞) (E := EuclideanSpace ℝ (Fin 4)) (n := 3)).mdifferentiableAt
        (x := toSphereThree 0) (by simp))
      ((hc 0).mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv,
      show (Subtype.val ∘ toSphereThree) = fun p => (toSphereThree p).1 from rfl,
      hasFDerivAt_coe_toSphereThree_zero.fderiv] at hcomp
    refine (DFunLike.congr_fun hcomp v).symm.trans ?_
    exact doubleInclusion_apply v
  let e3 := (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let u : Fin (finrank ℝ ℝ) → ℝ := fun _ => 1
  let w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) :=
    fun i => EuclideanSpace.single (Fin.cast e3 i) 1
  have hu : IsPositiveFrame realOrientation u := by
    convert isPositiveFrame_orientation_self ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)) using 1
    · rfl
    · funext i; simp [u]
  have hw : IsPositiveFrame (euclideanOrientation 3) w := by
    convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr e3.symm)) using 1
    all_goals first | rfl | (funext i; simp [w])
  have hpos := (h5 (prodFrame u w)).1
    ((isPositiveFrame_prodOrientation_iff _ _ _ _).2 (Or.inl ⟨hu, hw⟩))
  let v' : Fin 4 → EuclideanSpace ℝ (Fin 4) := ![-EuclideanSpace.single 3 1,
    EuclideanSpace.single 0 2, EuclideanSpace.single 1 2, EuclideanSpace.single 2 2]
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hv : IsPositiveFrame (euclideanOrientation 4)
      (v' ∘ Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))) := by
    rw [euclideanOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex]
    have hM : (b.det v') = 8 := by
      rw [Basis.det_apply, Matrix.det_succ_row_zero]
      simp [b, v', Fin.sum_univ_succ, Basis.toMatrix_apply, Matrix.det_fin_three,
        Matrix.submatrix_apply, EuclideanSpace.basisFun_repr, Fin.succAbove]
      norm_num
    convert (by rw [hM]; norm_num : 0 < b.det v') using 2
    funext i
    simp
  refine hpos.not_neg ?_
  have hnn : ∀ o : Orientation ℝ (EuclideanSpace ℝ (Fin (3 + 1)))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))))), -(-o) = o := fun o => by
    induction o using Module.Ray.ind with | h f hf => simp [neg_rayOfNeZero]
  rw [hnn]
  convert hv using 1
  funext j
  obtain ⟨k, hk⟩ := (prodFrameEquiv ℝ (EuclideanSpace ℝ (Fin 3))).surjective (Fin.cast h j)
  simp only [frameMap, Function.comp_apply, LinearMap.coe_comp, ← hk, prodFrame,
    Equiv.symm_apply_apply]
  have hval' := congrArg Fin.val hk
  simp only [prodFrameEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval'
  rcases k with a | c
  · have hj : Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) j = 0 := by
      have : (a : ℕ) < 1 := a.isLt.trans_eq (finrank_self ℝ)
      apply Fin.ext
      simp [finSumFinEquiv_apply_left] at hval'
      simp; omega
    rw [hj]
    show (sphereNormalMap (toSphereThree 0)) (u a, D 0) = _
    simp [sphereNormalMap, u, v', hval]
  · have hj : Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) j = (Fin.cast e3 c).succ := by
      apply Fin.ext
      simp [finSumFinEquiv_apply_right, finrank_self] at hval'
      simp; omega
    rw [hj]
    show (sphereNormalMap (toSphereThree 0)) (0, D (w c)) = _
    simp [sphereNormalMap, w, hder, v']
    generalize Fin.cast e3 c = d
    ext i
    fin_cases d <;> fin_cases i <;> simp

/-- A map of `ℝ³` that preserves orientations at a point takes the unit coordinate vectors there
to a positive frame. -/
theorem isPositiveFrame_differential_single {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J 1 M]
    {o : ManifoldOrientation J M} {f : EuclideanSpace ℝ (Fin 3) → M}
    {x : EuclideanSpace ℝ (Fin 3)} (h : PreservesOrientationAt (standardOrientation 3) o f x) :
    IsPositiveFrame (o.orient (f x)) fun i => differential (𝓡 3) J f x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
  obtain ⟨_, h⟩ := h
  refine (h fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_
  show IsPositiveFrame (euclideanOrientation 3) _
  convert isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) using 1
  all_goals first | rfl | (funext i; simp)

end Canon
