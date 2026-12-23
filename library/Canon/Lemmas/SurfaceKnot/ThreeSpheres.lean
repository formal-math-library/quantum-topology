/-
Three round spheres through one point, as a surface-knot.
-/
import Canon.SurfaceKnot.Projection
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Three round spheres through a point

The spheres of radius one about `-e₂`, `-e₁` and `-e₀` at the heights `0`, `1` and `2` form a
surface-knot whose projection has a triple point at the origin.

## Main definitions

* `SurfaceKnot.ThreeSpheres.threeSpheres`: the surface-knot, oriented outwards.
-/

noncomputable section

namespace SurfaceKnot

namespace ThreeSpheres

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold Module Filter

attribute [local instance] fact_finrank_euclideanSpace_succ

/-! ### Orientations of disjoint unions -/

section Sum

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']

/-- The chart at a point of the first summand. -/
theorem extChartAt_inl (x y : M) :
    extChartAt (𝓡 2) (Sum.inl x : M ⊕ M') (Sum.inl y) = extChartAt (𝓡 2) x y := by
  simp [extChartAt]

/-- The chart at a point of the second summand. -/
theorem extChartAt_inr (x y : M') :
    extChartAt (𝓡 2) (Sum.inr x : M ⊕ M') (Sum.inr y) = extChartAt (𝓡 2) x y := by
  simp [extChartAt]

/-- The inverse chart at a point of the first summand. -/
theorem extChartAt_symm_inl (x : M) (z : EuclideanSpace ℝ (Fin 2)) :
    (extChartAt (𝓡 2) (Sum.inl x : M ⊕ M')).symm z = Sum.inl ((extChartAt (𝓡 2) x).symm z) := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

/-- The inverse chart at a point of the second summand. -/
theorem extChartAt_symm_inr (x : M') (z : EuclideanSpace ℝ (Fin 2)) :
    (extChartAt (𝓡 2) (Sum.inr x : M ⊕ M')).symm z = Sum.inr ((extChartAt (𝓡 2) x).symm z) := by
  simp [extChartAt, ChartedSpace.sum_chartAt_inr]

variable [IsManifold (𝓡 2) 1 M] [IsManifold (𝓡 2) 1 M']

/-- The orientation of a disjoint union given by orientations of the two parts. -/
def sumOrientation (o : Manifold.Orientation (𝓡 2) M) (o' : Manifold.Orientation (𝓡 2) M') :
    Manifold.Orientation (𝓡 2) (M ⊕ M') where
  toFun
    | .inl x => o.toFun x
    | .inr x => o'.toFun x
  locally_const := by
    rintro (x₀ | x₀)
    · rw [nhds_inl]
      refine eventually_map.2 ?_
      filter_upwards [o.locally_const x₀] with x ⟨A, hA, h⟩
      refine ⟨A, fun v => ?_, h⟩
      refine (hA v).trans ?_
      rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_inl]
      refine congrArg (fun f => fderivWithin ℝ f (Set.range (𝓡 2)) _ v) (funext fun z => ?_)
      simp only [Function.comp_apply, extChartAt_symm_inl, extChartAt_inl]
    · rw [nhds_inr]
      refine eventually_map.2 ?_
      filter_upwards [o'.locally_const x₀] with x ⟨A, hA, h⟩
      refine ⟨A, fun v => ?_, h⟩
      refine (hA v).trans ?_
      rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_inr]
      refine congrArg (fun f => fderivWithin ℝ f (Set.range (𝓡 2)) _ v) (funext fun z => ?_)
      simp only [Function.comp_apply, extChartAt_symm_inr, extChartAt_inr]

end Sum

/-! ### Three spheres through the origin -/

/-- The unit sphere of three-space. -/
abbrev S : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Three spheres. -/
abbrev Three : Type := S ⊕ (S ⊕ S)

/-- The inclusion of three-space as the horizontal hyperplane of height `0`. -/
def incl : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

/-- The inclusion, written out. -/
theorem incl_apply (x : EuclideanSpace ℝ (Fin 3)) : incl x = !₂[x 0, x 1, x 2, 0] := rfl

/-- The inclusion is injective. -/
theorem incl_injective : Function.Injective incl := fun x y h => by
  have h' := fun i => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z i) h
  ext i
  fin_cases i
  · simpa [incl_apply] using h' 0
  · simpa [incl_apply] using h' 1
  · simpa [incl_apply] using h' 2

/-- The differential of the inclusion of the sphere, on coordinate vectors. -/
abbrev dIncl (a : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mvfderiv (𝓡 2) Subtype.val a

/-- The inclusion of three-space at a height, moved by a centre. -/
def placed (c : EuclideanSpace ℝ (Fin 3)) (h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  incl (c + p) + h • EuclideanSpace.single 3 1

/-- The coordinates of a placed point. -/
theorem placed_apply (c : EuclideanSpace ℝ (Fin 3)) (h : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    placed c h p = !₂[c 0 + p 0, c 1 + p 1, c 2 + p 2, h] := by
  ext i
  fin_cases i <;> simp [placed, incl_apply]

/-- The map of three-space that places it is smooth. -/
theorem contDiff_placed (c : EuclideanSpace ℝ (Fin 3)) (h : ℝ) : ContDiff ℝ ∞ (placed c h) :=
  (incl.contDiff.comp (contDiff_const.add contDiff_id)).add contDiff_const

/-- A sphere of radius one about a centre, at a height. -/
def offSphere (c : EuclideanSpace ℝ (Fin 3)) (h : ℝ) : SurfaceKnot S where
  orientation := sphereOrientation 2
  toFun a := placed c h a
  contMDiff := (contDiff_placed c h).contMDiff.comp contMDiff_coe_sphere
  injective a b e := Subtype.ext (add_left_cancel (incl_injective (add_right_cancel e)))
  mfderiv_injective a := by
    have e : fderiv ℝ (placed c h) a.1 = incl := by
      have : HasFDerivAt (placed c h) incl a.1 := by
        have h1 := incl.hasFDerivAt.comp a.1 ((hasFDerivAt_id a.1).const_add c)
        rw [ContinuousLinearMap.comp_id] at h1
        exact h1.add_const _
      exact this.fderiv
    rw [mfderiv_comp_coe_sphere (n := 2) (placed c h) a
      ((contDiff_placed c h).differentiable (by simp)).differentiableAt, e]
    exact incl_injective.comp (injective_mvfderiv_subtypeVal_sphere a)

/-- The centre of each sphere. -/
def centre : Three → EuclideanSpace ℝ (Fin 3)
  | .inl _ => -EuclideanSpace.single 2 1
  | .inr (.inl _) => -EuclideanSpace.single 1 1
  | .inr (.inr _) => -EuclideanSpace.single 0 1

/-- The height of each sphere. -/
def level : Three → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- The point of the unit sphere under a point of the three spheres. -/
def pt : Three → S
  | .inl a => a
  | .inr (.inl a) => a
  | .inr (.inr a) => a

/-- The three spheres: the bottom, middle and top ones have centres `-e₂`, `-e₁` and `-e₀`. -/
def threeSpheres : SurfaceKnot Three where
  orientation := sumOrientation (sphereOrientation 2)
    (sumOrientation (sphereOrientation 2) (sphereOrientation 2))
  toFun := Sum.elim (fun a => placed (-EuclideanSpace.single 2 1) 0 a)
    (Sum.elim (fun a => placed (-EuclideanSpace.single 1 1) 1 a)
      (fun a => placed (-EuclideanSpace.single 0 1) 2 a))
  contMDiff := (offSphere _ _).contMDiff.sumElim
    ((offSphere _ _).contMDiff.sumElim (offSphere _ _).contMDiff)
  injective := by
    have hl : ∀ c h p, (placed c h p) 3 = h := fun c h p => by rw [placed_apply]; rfl
    rintro (a | a | a) (b | b | b) e
    all_goals
      have e3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) e
      simp only [Sum.elim_inl, Sum.elim_inr, hl] at e3
    any_goals norm_num at e3
    · exact congrArg Sum.inl ((offSphere _ _).injective e)
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) ((offSphere _ _).injective e)
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) ((offSphere _ _).injective e)
  mfderiv_injective := by
    have h0 := (offSphere (-EuclideanSpace.single 2 1) 0).contMDiff
    have h1 := (offSphere (-EuclideanSpace.single 1 1) 1).contMDiff
    have h2 := (offSphere (-EuclideanSpace.single 0 1) 2).contMDiff
    have d := ((h0.sumElim (h1.sumElim h2)).mdifferentiable (by simp))
    have dl : ∀ b : S, MDifferentiableAt (𝓡 2) (𝓡 2) (Sum.inl : S → S ⊕ S) b :=
      (ContMDiff.inl (n := ∞)).mdifferentiable (by simp)
    have dr : ∀ b : S, MDifferentiableAt (𝓡 2) (𝓡 2) (Sum.inr : S → S ⊕ S) b :=
      (ContMDiff.inr (n := ∞)).mdifferentiable (by simp)
    have dl' : ∀ b : S, MDifferentiableAt (𝓡 2) (𝓡 2) (Sum.inl : S → Three) b :=
      (ContMDiff.inl (n := ∞)).mdifferentiable (by simp)
    have dr' : ∀ b : S ⊕ S, MDifferentiableAt (𝓡 2) (𝓡 2) (Sum.inr : S ⊕ S → Three) b :=
      (ContMDiff.inr (n := ∞)).mdifferentiable (by simp)
    rintro (a | a | a)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inl a)) (dl' a)
      rw [mfderiv_sumInl (p := (Sum.inl a : Three))] at e
      exact fun u w huw => (offSphere _ _).mfderiv_injective a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inr (Sum.inl a)))
        ((dr' _).comp a (dl a))
      rw [mfderiv_comp (I := 𝓡 2) a (dr' _) (dl a), mfderiv_sumInr, mfderiv_sumInl (p := (Sum.inl a : S ⊕ S))] at e
      exact fun u w huw => (offSphere _ _).mfderiv_injective a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)
    · have e := mfderiv_comp (I := 𝓡 2) a (d (Sum.inr (Sum.inr a)))
        ((dr' _).comp a (dr a))
      rw [mfderiv_comp (I := 𝓡 2) a (dr' _) (dr a), mfderiv_sumInr, mfderiv_sumInr] at e
      exact fun u w huw => (offSphere _ _).mfderiv_injective a
        (((DFunLike.congr_fun e u).trans huw).trans (DFunLike.congr_fun e w).symm)

/-- The projection of the three spheres. -/
theorem shadow_threeSpheres (a : Three) : threeSpheres.shadow a = centre a + (pt a).1 := by
  rw [shadow, show ∀ p : EuclideanSpace ℝ (Fin 4), projection p = !₂[p 0, p 1, p 2] from
    fun p => by ext i; fin_cases i <;> rfl]
  rcases a with a | a | a <;> ext i <;> fin_cases i <;>
    simp [threeSpheres, placed_apply, centre, pt]

/-- The heights of the three spheres. -/
theorem height_threeSpheres (a : Three) : threeSpheres.height a = level a := by
  rcases a with a | a | a <;> simp [height, threeSpheres, placed_apply, level]

/-- The differential of the projection of the three spheres. -/
theorem shadowDeriv_threeSpheres (a : Three) (v : EuclideanSpace ℝ (Fin 2)) :
    threeSpheres.shadowDeriv a v = dIncl (pt a) v := by
  have key : ∀ (c : EuclideanSpace ℝ (Fin 3)) (x : S) (z : EuclideanSpace ℝ (Fin 2)),
      z = extChartAt (𝓡 2) x x →
      fderiv ℝ (fun y => c + ((extChartAt (𝓡 2) x).symm y).1) z v = dIncl x v := by
    rintro c x z rfl
    rw [fderiv_const_add, show dIncl x = mvfderiv (𝓡 2) Subtype.val x from rfl,
      (mdifferentiableAt_coe_sphere (n := 2) x).mvfderiv]
    simp [writtenInExtChartAt, chartAt_self_eq, fderivWithin_univ, Function.comp_def]
  rcases a with a | a | a
  · have e : threeSpheres.localShadow (Sum.inl a) = fun y =>
        centre (Sum.inl a) + ((extChartAt (𝓡 2) a).symm y).1 := funext fun y => by
      show threeSpheres.shadow _ = _
      rw [extChartAt_symm_inl, shadow_threeSpheres]
      rfl
    rw [shadowDeriv, e]
    exact key _ _ _ (extChartAt_inl a a)
  · have e : threeSpheres.localShadow (Sum.inr (Sum.inl a)) = fun y =>
        centre (Sum.inr (Sum.inl a)) + ((extChartAt (𝓡 2) a).symm y).1 := funext fun y => by
      show threeSpheres.shadow _ = _
      rw [extChartAt_symm_inr, extChartAt_symm_inl, shadow_threeSpheres]
      rfl
    rw [shadowDeriv, e]
    exact key _ _ _ ((extChartAt_inr _ _).trans (extChartAt_inl a a))
  · have e : threeSpheres.localShadow (Sum.inr (Sum.inr a)) = fun y =>
        centre (Sum.inr (Sum.inr a)) + ((extChartAt (𝓡 2) a).symm y).1 := funext fun y => by
      show threeSpheres.shadow _ = _
      rw [extChartAt_symm_inr, extChartAt_symm_inr, shadow_threeSpheres]
      rfl
    rw [shadowDeriv, e]
    exact key _ _ _ ((extChartAt_inr _ _).trans (extChartAt_inr a a))

/-- The normals of the three spheres point outwards. -/
theorem inner_normal_pos (a : Three) : 0 < ⟪(pt a).1, threeSpheres.normal a⟫ := by
  let p := pt a
  let D : ℝ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![p.1, dIncl p (EuclideanSpace.single 0 1), dIncl p (EuclideanSpace.single 1 1)]
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) p) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ j : Fin 2, b (finCongr finrank_euclideanSpace_fin.symm j) =
      EuclideanSpace.single j (1 : ℝ) := fun j =>
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex_apply _ _).trans
      ((congrArg _ (Equiv.symm_apply_apply _ _)).trans (by simp))
  have hD : sphereForm 2 p b = D := by
    refine congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact congrArg (dIncl p) (hb 0)
    · exact congrArg (dIncl p) (hb 1)
  have hform := (sphereForm 2 p).eq_smul_basis_det b
  have hne : D ≠ 0 := fun e => sphereForm_ne_zero 2 p (by rw [hform, hD, e, zero_smul])
  have hinner : ⟪p.1, (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (crossProduct (⇑(dIncl p (EuclideanSpace.single 0 1)))
        (⇑(dIncl p (EuclideanSpace.single 1 1))))⟫ = D := by
    simp only [D]
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [PiLp.inner_apply, Fin.sum_univ_three, cross_apply, Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    ring
  have key : (_root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) p)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      ((sphereOrientation 2).toFun p) =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) ↔ 0 < D := by
    have hbo : b.orientation = (_root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) p)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))).symm
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation_reindex _
    refine ((Equiv.eq_symm_apply _).symm.trans (iff_of_eq (congrArg (_ = ·) hbo.symm))).trans ?_
    show rayOfNeZero ℝ (sphereForm 2 p) (sphereForm_ne_zero 2 p) = rayOfNeZero ℝ b.det _ ↔ _
    rw [ray_eq_iff]
    conv_lhs => rw [hform, hD]
    exact sameRay_smul_left_iff.trans
      ⟨fun h => (h.resolve_right b.det_ne_zero).lt_of_ne' hne, fun h => Or.inl h.le⟩
  show 0 < ⟪p.1, threeSpheres.normal a⟫
  unfold normal
  rw [shadowDeriv_threeSpheres, shadowDeriv_threeSpheres, real_inner_smul_right, hinner]
  have ho : threeSpheres.orientation.toFun a = (sphereOrientation 2).toFun p := by
    rcases a with a | a | a <;> rfl
  by_cases hp : 0 < D
  · rw [if_pos]
    · linarith
    · rw [ho]; exact key.2 hp
  · rw [if_neg]
    · have : D < 0 := lt_of_le_of_ne (not_lt.1 hp) hne
      linarith
    · rw [ho]; exact fun e => hp (key.1 e)

end ThreeSpheres

end SurfaceKnot

end
