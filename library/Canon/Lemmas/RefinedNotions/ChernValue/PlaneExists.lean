/-
Every vector field without zeros has a transverse field of planes that is a complex line bundle.
-/
import Canon.Lemmas.RefinedNotions.ChernValue.PlaneField

/-!
# The planes orthogonal to a vector field

In a frame of an oriented three-manifold the planes orthogonal to a vector field without zeros are
the pull-back of the tangent planes of the sphere by the direction of the field.

## Main results

* `RefinedNotions.isPlaneField_orthogonalPlane`.
-/

open ComparisonTheorems.FramingNumber Bundle ComplexConjugate Manifold Module Set
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

section Vector

variable (ε : ℤˣ) (n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The tangent vector of the sphere with a given coordinate. -/
def sphereVector : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun c := !₂[poleDistance ε n * c.re - n.1 0 * (n.1 0 * c.re + (ε : ℤ) * n.1 1 * c.im),
    (ε : ℤ) * poleDistance ε n * c.im - n.1 1 * (n.1 0 * c.re + (ε : ℤ) * n.1 1 * c.im),
    -(ε : ℤ) * poleDistance ε n * (n.1 0 * c.re + (ε : ℤ) * n.1 1 * c.im)]
  map_add' c d := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a c := by
    ext i
    fin_cases i <;> simp <;> ring

variable {ε n}

/-- The vector is orthogonal to the point. -/
theorem sum_mul_sphereVector (c : ℂ) : ∑ i, n.1 i * sphereVector ε n c i = 0 := by
  have h := sum_sq_sphere n
  obtain rfl | rfl := Int.units_eq_one_or ε <;>
    simp [sphereVector, poleDistance, Fin.sum_univ_three]
  · linear_combination (-(n.1 0 * c.re + n.1 1 * c.im)) * h
  · linear_combination (-(n.1 0 * c.re - n.1 1 * c.im)) * h

/-- The vector has the given coordinate. -/
theorem tangentCoord_sphereVector (h : poleDistance ε n ≠ 0) (c : ℂ) :
    tangentCoord ε n (sphereVector ε n c) = c := by
  have h1 := sum_mul_sphereVector (ε := ε) (n := n) c
  rw [Fin.sum_univ_three] at h1
  have h2 := congrArg Complex.ofReal h1
  push_cast at h2
  have hc : (poleDistance ε n : ℂ) ≠ 0 := by exact_mod_cast h
  rw [tangentCoord, h2, add_zero, div_eq_iff (pow_ne_zero 2 hc)]
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [sphereVector]
  · linear_combination (poleDistance 1 n : ℂ) ^ 2 * Complex.re_add_im c
  · linear_combination (poleDistance (-1) n : ℂ) ^ 2 * Complex.re_add_im c

/-- A tangent vector is determined by its coordinate. -/
theorem eq_zero_of_tangentCoord_eq_zero (h : poleDistance ε n ≠ 0) {w : EuclideanSpace ℝ (Fin 3)}
    (hw : ∑ i, n.1 i * w i = 0) (h0 : tangentCoord ε n w = 0) : w = 0 := by
  have hs := sum_sq_sphere n
  rw [Fin.sum_univ_three] at hw
  have h2 := congrArg Complex.ofReal hw
  push_cast at h2
  have hc : (poleDistance ε n : ℂ) ≠ 0 := by exact_mod_cast h
  rw [tangentCoord, h2, add_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hc)] at h0
  have h3 := congrArg Complex.re h0
  have h4 := congrArg Complex.im h0
  have h5 : w 2 = 0 := by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp at h3 h4 <;> rw [poleDistance] at h h3 h4 <;>
      simp at h h3 h4
    · refine (mul_eq_zero.1 (?_ : (1 + n.1 2) * w 2 = 0)).resolve_left h
      linear_combination (1 + n.1 2) * hw - n.1 0 * h3 - n.1 1 * h4 - w 2 * hs
    · refine (mul_eq_zero.1 (?_ : (1 + -n.1 2) * w 2 = 0)).resolve_left h
      linear_combination -(1 + -n.1 2) * hw + n.1 0 * h3 - n.1 1 * h4 - w 2 * hs
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [h5, h] at h3 h4 <;> ext i <;> fin_cases i <;>
    simp [h3, h4, h5]

/-- The tangent vector belongs to a vector of the bundle. -/
theorem sphereVector_coordChange {δ : ℤˣ} (h : poleDistance ε n ≠ 0) (h' : poleDistance δ n ≠ 0)
    (c : ℂ) : sphereVector δ n (sphereTangent.coordChange ε δ n c) = sphereVector ε n c := by
  change sphereVector δ n ((if ε = δ then (1 : ℂ) else -sphereCoord δ n ^ 2) • c) = _
  split_ifs with hε
  · rw [hε, one_smul]
  · obtain rfl : δ = -ε := Int.units_ne_iff_eq_neg.1 (Ne.symm hε)
    refine sub_eq_zero.1 (eq_zero_of_tangentCoord_eq_zero h' ?_ ?_)
    · simp only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib, sum_mul_sphereVector, sub_zero]
    · rw [sub_eq_add_neg, ← neg_one_smul ℝ (sphereVector ε n c), tangentCoord_add,
        tangentCoord_smul, tangentCoord_sphereVector h', tangentCoord_neg h h',
        tangentCoord_sphereVector h]
      simp

/-- The vectors of two coordinates that differ by a quarter turn are a positive basis. -/
theorem det_sphereVector (h : poleDistance ε n ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    0 < (Matrix.of ![n.1, sphereVector ε n c, sphereVector ε n (Complex.I • c)]).det := by
  have hs := sum_sq_sphere n
  refine (mul_pos (sq_pos_of_ne_zero h) (Complex.normSq_pos.2 hc)).trans_eq ?_
  rw [Matrix.det_fin_three, Complex.normSq_apply]
  obtain rfl | rfl := Int.units_eq_one_or ε <;> simp [sphereVector, poleDistance]
  · linear_combination -(1 + n.1 2) * (c.re * c.re + c.im * c.im) * hs
  · linear_combination -(1 - n.1 2) * (c.re * c.re + c.im * c.im) * hs

variable (ε) in
/-- The vector is continuous in the point and the coordinate. -/
theorem continuous_sphereVector_prod :
    Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℂ =>
      sphereVector ε q.1 q.2 := by
  have h := (continuous_poleDistance ε).comp
    (continuous_fst (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (Y := ℂ))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

end Vector

/-- The tangent vectors are continuous on a pulled back bundle. -/
theorem continuous_sphereVector {X : Type} [TopologicalSpace X]
    (n : C(X, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    Continuous fun v : TotalSpace ℂ ((n : X → _) *ᵖ sphereTangent.Fiber) =>
      sphereVector (sphereTangent.indexAt (n v.proj)) (n v.proj) v.snd := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  set ε := sphereTangent.indexAt (n v.proj)
  have hn : Continuous fun v : TotalSpace ℂ ((n : X → _) *ᵖ sphereTangent.Fiber) => n v.proj :=
    n.continuous.comp (FiberBundle.continuous_proj ℂ _)
  have hx : poleDistance ε (n v.proj) ≠ 0 := sphereTangent.mem_baseSet_at (n v.proj)
  have h1 : ContinuousAt (fun w : TotalSpace ℂ ((n : X → _) *ᵖ sphereTangent.Fiber) =>
      (sphereTangent.localTriv ε (Pullback.lift n w)).2) v :=
    (((sphereTangent.localTriv ε).continuousAt
      ((sphereTangent.localTriv ε).mem_source.2 (show (Pullback.lift n v).proj ∈ _ from hx))).comp
        (Pullback.continuous_lift ℂ _ n).continuousAt).snd
  refine ((continuous_sphereVector_prod ε).continuousAt.comp (hn.continuousAt.prodMk h1)).congr ?_
  filter_upwards [((continuous_poleDistance ε).comp hn).continuousAt.eventually_ne hx] with w hw
  exact sphereVector_coordChange (sphereTangent.mem_baseSet_at (n w.proj)) hw w.snd

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he in
/-- A combination of the fields of a frame is continuous. -/
theorem continuousAt_sum_frame {X : Type*} [TopologicalSpace X] {g : X → Y} {f : X → Fin 3 → ℝ}
    {x : X} (hg : ContinuousAt g x) (hf : ContinuousAt f x) :
    ContinuousAt (fun y => (⟨g y, ∑ i, f y i • e i (g y)⟩ : TangentBundle (𝓡 3) Y)) x := by
  refine (FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3)) _).2 ⟨hg, ?_⟩
  set t := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := Y)) (g x)
  have hx : g x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g x)
  have h1 : ∀ i, ContinuousAt (fun y => (t ⟨g y, e i (g y)⟩).2) x := fun i =>
    ((t.continuousAt (t.mem_source.2 hx)).comp (ContinuousAt.comp
      (g := fun y => (⟨y, e i y⟩ : TangentBundle (𝓡 3) Y))
        (continuousOn_univ.1 (he.contMDiffOn i).continuousOn).continuousAt hg)).snd
  have h2 : ContinuousAt (fun y => ∑ i, f y i • (t ⟨g y, e i (g y)⟩).2) x :=
    tendsto_finsetSum _ fun i _ => ((continuous_apply i).continuousAt.comp hf).smul (h1 i)
  refine h2.congr ?_
  filter_upwards [hg (t.open_baseSet.mem_nhds hx)] with y hy
  simp only [t.apply_eq_prod_continuousLinearEquivAt ℝ (g y) hy, map_sum, map_smul]

variable {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
  (hu0 : ∀ y, u y ≠ 0)

/-- The fibres of a pulled back bundle are groups. -/
local instance {M B : Type} (f : M → B) (E : B → Type) [∀ b, AddCommGroup (E b)] (x : M) :
    AddCommGroup ((f *ᵖ E) x) := inferInstanceAs (AddCommGroup (E (f x)))

/-- The plane orthogonal to a field in a frame. -/
def orthogonalPlane (y : Y) :
    ((directionMap he hu hu0 : Y → _) *ᵖ sphereTangent.Fiber) y →ₗ[ℝ] TangentSpace (𝓡 3) y :=
  (he.toBasisAt (mem_univ y)).equivFun.symm.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ∘ₗ
      sphereVector (sphereTangent.indexAt (directionMap he hu hu0 y)) (directionMap he hu hu0 y)

/-- The coordinates of the vectors of the plane. -/
theorem frameVector_orthogonalPlane (y : Y)
    (c : ((directionMap he hu hu0 : Y → _) *ᵖ sphereTangent.Fiber) y) :
    frameVector he y (orthogonalPlane he hu hu0 y c) = sphereVector
      (sphereTangent.indexAt (directionMap he hu hu0 y)) (directionMap he hu hu0 y) c :=
  congrArg (WithLp.toLp 2) (LinearEquiv.apply_symm_apply _ _)

/-- **Every field has a transverse field of planes**: the planes orthogonal to it in a frame. -/
theorem isPlaneField_orthogonalPlane {o : Manifold.Orientation (𝓡 3) Y}
    (ho : ∀ y, ((he.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun y) :
    IsPlaneField o u (orthogonalPlane he hu hu0) where
  continuous := continuous_iff_continuousAt.2 fun v =>
    (continuousAt_sum_frame he (FiberBundle.continuous_proj ℂ _).continuousAt
      ((PiLp.continuous_ofLp 2 _).comp
        (continuous_sphereVector (directionMap he hu hu0))).continuousAt).congr <|
          .of_forall fun v => congrArg (TotalSpace.mk v.proj) <| by
            refine Eq.trans ?_ ((he.toBasisAt (mem_univ v.proj)).equivFun_symm_apply _).symm
            simp only [IsLocalFrameOn.toBasisAt_coe]
            rfl
  exists_basis y c hc := by
    have h := det_sphereVector (sphereTangent.mem_baseSet_at (directionMap he hu hu0 y)) hc
    have h1 : 0 < (he.toBasisAt (mem_univ y)).det ![u y, orthogonalPlane he hu hu0 y c,
        orthogonalPlane he hu hu0 y (Complex.I • c)] := by
      rw [det_toBasisAt_pos_iff he hu hu0, frameVector_orthogonalPlane, frameVector_orthogonalPlane]
      exact h
    obtain ⟨h2, h3⟩ := (he.toBasisAt (mem_univ y)).is_basis_iff_det.2 h1.ne'.isUnit
    refine ⟨Basis.mk h2 h3.ge, Basis.coe_mk _ _, ?_⟩
    rw [← ho y, Basis.orientation_reindex, Basis.orientation_reindex,
      EmbeddingLike.apply_eq_iff_eq, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.coe_mk]
    exact h1

end RefinedNotions
