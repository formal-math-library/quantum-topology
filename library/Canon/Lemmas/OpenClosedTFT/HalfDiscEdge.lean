/-
Velocities along the edge of a half-disc chart of an oriented surface.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Skein.BoundaryDirection
import Canon.Manifold.SpinBoundary

/-!
# The edge of a half-disc chart

The edge of an orientation-preserving half-disc chart `ψ` of an oriented surface, traversed at
any nonzero constant speed `k` in the second coordinate, has a velocity which completes an
outward vector to a basis of the tangent plane.  The basis is positive when `k < 0` and
negative when `0 < k`.

## Main statements

* `OpenClosedTFT.exists_basis_halfDiscEdge`.
-/

open Set Module
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace OpenClosedTFT

open Skein Skein.HalfPlaneBoundary

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] {o : Manifold.Orientation (𝓡∂ 2) W}

/-- The curve `s ↦ ψ (0, c + k s)` is differentiable at `t`, and an outward vector followed by
its velocity is a basis, positive for `k < 0` and negative for `0 < k`. -/
theorem exists_basis_halfDiscEdge {ψ : EuclideanHalfSpace 2 → W} (hψ : IsOrientedHalfDisc o ψ)
    (c : ℝ) {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => ψ (bpt (c + k * s))) t ∧
      ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
          (TangentSpace (𝓡∂ 2) (ψ (bpt (c + k * t)))),
        b.orientation =
            (if k < 0 then o.toFun (ψ (bpt (c + k * t))) else -o.toFun (ψ (bpt (c + k * t)))) ∧
          Manifold.IsOutwardPointing (𝓡∂ 2) (ψ (bpt (c + k * t)))
            (b (Fin.cast finrank_euclideanSpace_fin.symm 0)) ∧
          b (Fin.cast finrank_euclideanSpace_fin.symm 1) =
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => ψ (bpt (c + k * s))) t (1 : ℝ) := by
  obtain ⟨D, hD, hc, h10, h00⟩ := BoundaryDirection.exists_mfderiv_boundary hψ (c + k * t)
  obtain ⟨A, hA, hAo⟩ := hψ.2.1 (bpt (c + k * t))
  have hbd : (𝓡∂ 2).IsBoundaryPoint (ψ (bpt (c + k * t))) := (hψ.2.2.2 _).2 (bpt_val_zero _)
  have hlin : HasDerivAt (fun s : ℝ => c + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add c
  have hcurve : HasDerivAt
      (fun s => extChartAt (𝓡∂ 2) (ψ (bpt (c + k * t))) (ψ (bpt (c + k * s))))
      (k • D (EuclideanSpace.single 1 1)) t := by
    refine (hc.hasFDerivAt.comp_hasDerivAt t hlin).congr_deriv ?_
    simp
  have hcont : ContinuousAt (fun s => ψ (bpt (c + k * s))) t := by
    have hb : Continuous bpt := by
      unfold bpt
      refine Continuous.subtype_mk ?_ _
      fun_prop
    exact (hψ.1.continuous.comp (hb.comp (by fun_prop))).continuousAt
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 2) t (fun s => ψ (bpt (c + k * s))) =
      fun s => extChartAt (𝓡∂ 2) (ψ (bpt (c + k * t))) (ψ (bpt (c + k * s))) := by
    funext s
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hmd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => ψ (bpt (c + k * s))) t
      (ContinuousLinearMap.toSpanSingleton ℝ (k • D (EuclideanSpace.single 1 1))) := by
    refine ⟨hcont, ?_⟩
    rw [hwr]
    exact hcurve.hasFDerivAt.hasFDerivWithinAt
  refine ⟨hmd.mdifferentiableAt, ?_⟩
  let n := finrank ℝ (EuclideanSpace ℝ (Fin 2))
  let σ : Fin n ≃ Fin 2 := finCongr finrank_euclideanSpace_fin
  let e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul
      (w := ![(-1 : ℝ), k]) fun i => by
        fin_cases i
        · exact isUnit_iff_ne_zero.2 (by norm_num)
        · exact isUnit_iff_ne_zero.2 hk).reindex σ.symm
  let σ₀ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n) :=
    halfPlaneOrientation.toFun (bpt (c + k * t))
  have he : e.orientation = if k < 0 then σ₀ else -σ₀ := by
    have hdet : ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
        fun i => ![(-1 : ℝ), k] i • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) = -k := by
      rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
      simp [Fin.prod_univ_two]
    have hσ₀ : σ₀ = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) σ.symm
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := rfl
    rw [hσ₀, Basis.orientation_reindex]
    split_ifs with hk'
    · congr 1
      rw [eq_comm, Basis.orientation_eq_iff_det_pos,
        show ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul _ : Fin 2 → _) = _ from
          funext fun i => Basis.isUnitSMul_apply _ i, hdet]
      linarith
    · rw [← _root_.Orientation.reindex_neg]
      congr 1
      refine (Basis.orientation_eq_or_eq_neg _ _).resolve_left fun h => hk' ?_
      rw [eq_comm, Basis.orientation_eq_iff_det_pos,
        show ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul _ : Fin 2 → _) = _ from
          funext fun i => Basis.isUnitSMul_apply _ i, hdet] at h
      linarith
  have hA' : ∀ v : EuclideanSpace ℝ (Fin 2),
      @id (EuclideanSpace ℝ (Fin 2)) (A v) = D v := fun v =>
    (hA v).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      hD)
  have hei : ∀ i : Fin 2, e (σ.symm i) = ![(-1 : ℝ), k] i • EuclideanSpace.single i 1 := by
    intro i
    simp [e, Basis.reindex_apply, Basis.isUnitSMul_apply]
  let B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have e1 : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2)) (finCongr B.finrank_eq)
      (_root_.Orientation.map (Fin n) B σ₀) = o.toFun (ψ (bpt (c + k * t))) := hAo
  simp only [n, finCongr_refl, _root_.Orientation.reindex_refl] at e1
  refine ⟨e.map B, ?_, ?_, ?_⟩
  · refine (Basis.orientation_map e B).trans ((congrArg _ he).trans ?_)
    split_ifs with hk'
    · exact e1
    · exact (Module.Ray.map_neg _ σ₀).trans (congrArg Neg.neg e1)
  · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hbd, ?_⟩
    show @id (EuclideanSpace ℝ (Fin 2)) (A (e (σ.symm 0))) 0 < 0
    rw [hei, hA']
    simp only [Matrix.cons_val_zero, neg_smul, one_smul, map_neg, PiLp.neg_apply, neg_lt_zero]
    refine h00.lt_of_ne fun h => ?_
    have hinj : Function.Injective D := fun v w hvw =>
      A.injective ((hA' v).trans (hvw.trans (hA' w).symm))
    let v := D (EuclideanSpace.single 1 1) 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      D (EuclideanSpace.single 0 1) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hv : D v = 0 := by
      ext i
      fin_cases i <;> simp [v, ← h, h10]
      ring
    have hv0 : v = 0 := hinj (hv.trans (map_zero D).symm)
    have h11 : D (EuclideanSpace.single 1 1) 1 = 0 := by
      simpa [v] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv0
    have hz : D (EuclideanSpace.single 1 1) = 0 := by
      ext i
      fin_cases i
      · exact h10
      · exact h11
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) (hinj (hz.trans (map_zero D).symm))
    simp at this
  · show @id (EuclideanSpace ℝ (Fin 2)) (A (e (σ.symm 1))) = _
    rw [hei, hA', hmd.mfderiv]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, map_smul]
    exact (one_smul ℝ _).symm

end OpenClosedTFT
