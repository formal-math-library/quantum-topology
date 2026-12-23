import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.BordismManifold
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FramedEmbedding

/-!
# The manifold of the point

The manifold underlying the point is the open unit cube in the time coordinates with the standard
framing, and its inscribed round disc is a framed embedding into it.

## Main definitions

* `Canon.pointDisc`: the inscribed disc.
-/

open CategoryTheory Set Canon.Bordism
open scoped ContDiff unitInterval

namespace Canon

variable {n l : ℕ}

/-- The manifold underlying the point is the open unit cube in the time coordinates. -/
theorem mem_thickenedManifold_point
    (hT : IsBordismFamily (unitGrid (fun _ : Fin n ↦ 0) (SimplexCategory.mk 0).len)
      (BordismFamily.point n (SimplexCategory.mk 0).len).total)
    (v : (Fin hT.ambientDim → ℝ) × (Fin n → ℝ)) :
    v ∈ (hT.thickenedManifold (Framing.standard n (SimplexCategory.mk 0))).carrier ↔
      v.1 = 0 ∧ ∀ i, v.2 i ∈ Ioo (0 : ℝ) 1 := by
  show (inclLinear n hT.ambientDim v, point₀) ∈ (BordismFamily.point n 0).total ↔ _
  refine (Set.ext_iff.1 BordismFamily.total_point _).trans ?_
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨funext fun j ↦ by simpa [inclLinear] using congrFun h₁ j, h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨funext fun j ↦ ?_, h₂⟩
    by_cases h : j < hT.ambientDim <;> simp [inclLinear, h, h₁]

/-- The manifold underlying the point is framed by the time coordinates. -/
theorem vec_thickenedManifold_point
    (hT : IsBordismFamily (unitGrid (fun _ : Fin n ↦ 0) (SimplexCategory.mk 0).len)
      (BordismFamily.point n (SimplexCategory.mk 0).len).total)
    (p : (hT.thickenedManifold (Framing.standard n (SimplexCategory.mk 0))).carrier) (b : Fin n) :
    (hT.thickenedManifold (Framing.standard n (SimplexCategory.mk 0))).vec p b =
      ((0, Pi.single b 1) : (Fin hT.ambientDim → ℝ) × (Fin n → ℝ)) :=
  Prod.ext (funext fun _ ↦ by
    show (projLinear n hT.ambientDim ((0, Pi.single b 1) : Ambient n)).1 _ = _
    simp [projLinear]) rfl

theorem half_add_mem_Ioo (x : Disc n) (i : Fin n) : (1 + x.1 i) / 2 ∈ Ioo (0 : ℝ) 1 := by
  have h := (PiLp.norm_apply_le (p := 2) x.1 i).trans_lt (mem_ball_zero_iff.1 x.2)
  rw [Real.norm_eq_abs, abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The round disc inscribed in the cube, as a framed embedding into the manifold of the point. -/
noncomputable def pointDisc
    (hT : IsBordismFamily (unitGrid (fun _ : Fin n ↦ 0) (SimplexCategory.mk 0).len)
      (BordismFamily.point n (SimplexCategory.mk 0).len).total) (l : ℕ) :
    FramedEmbeddingFamily (hT.thickenedManifold (Framing.standard n
        (SimplexCategory.mk 0))) 1 l where
  toFun _ x _ := ⟨(0, fun i ↦ (1 + x.1 i) / 2),
    (mem_thickenedManifold_point hT _).2 ⟨rfl, half_add_mem_Ioo x⟩⟩
  homotopy := ⟨fun q ↦ (2⁻¹ : ℝ) ^ (q.2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ),
    ((Continuous.rpow continuous_const (continuous_subtype_val.comp continuous_snd)
      fun _ ↦ Or.inl (by norm_num))).smul continuous_const⟩
  smooth _ := (IsSmoothAlongFibres.of_contDiff
    (g := fun e : EuclideanSpace ℝ (Fin n) ↦ ((0, fun _ ↦ 2⁻¹) + (2⁻¹ : ℝ) •
      ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin hT.ambientDim → ℝ)).prod
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap) e)) (by fun_prop)).congr
    (Metric.isOpen_ball.prod isOpen_univ) fun q hq ↦ by
      simp only [discExtend, dif_pos (show q.1 ∈ Metric.ball 0 1 from hq.1)]
      refine Prod.ext (by simp) (funext fun v ↦ ?_)
      simp
      ring
  injective _ a b h := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    have h' : (fun i ↦ (1 + x.1 i) / 2) = fun i ↦ (1 + y.1 i) / 2 :=
      congrArg (fun v : (hT.thickenedManifold (Framing.standard n (SimplexCategory.mk 0))).carrier ↦
        v.1.2) h
    exact Prod.ext (Subsingleton.elim i j) (Subtype.ext (PiLp.ext fun v ↦ by
      linarith [congrFun h' v]))
  det_ne_zero q := by simp [(Real.rpow_pos_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num) _).ne']
  homotopy_zero _ := by simp
  homotopy_one i x s a := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin hT.ambientDim → ℝ) × (Fin n → ℝ) :=
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin hT.ambientDim → ℝ)).prod
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
    have h : (fun e ↦ discExtend (fun (x : Disc n) (_ : TopologicalSimplex l) ↦
        ((0, fun i ↦ (1 + x.1 i) / 2) : (Fin hT.ambientDim → ℝ) × (Fin n → ℝ))) (e, s))
        =ᶠ[nhds x.1] fun e ↦ (0, fun _ ↦ 2⁻¹) + (2⁻¹ : ℝ) • L e :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds x.2) fun e he ↦ by
        simp only [discExtend, dif_pos he]
        refine Prod.ext (by simp [L]) (funext fun v ↦ ?_)
        simp [L]
        ring
    rw [fibreDeriv, (((L.hasFDerivAt.const_smul (2⁻¹ : ℝ)).const_add _).congr_of_eventuallyEq
      h).fderiv]
    simp only [vec_thickenedManifold_point]
    simp [Matrix.one_apply, L]
    exact funext fun v ↦ by simp [Pi.single_apply]

end Canon
