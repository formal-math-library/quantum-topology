/-
Lemmas only: curves with non-negative area density.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.SupportParametrization
import Canon.Lemmas.StatementNotions.CurveArea.PositiveIntegral

/-!
# Curves of positive area

A curve on which a two-form is nowhere negative has positive area for it, unless the form vanishes
along the curve (`StatementNotions.CurveArea.integral_pullback_pos`).
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.CurveArea

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {u : SkeinsOnBranes.NodalMap E X}

/-- The values of the area density on positive frames. -/
theorem pullback_nonneg {τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ} {p : u.carrier}
    (hp : 0 ≤ τ (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0])
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) p)) (hb : b.orientation = u.orientation.toFun p) :
    0 ≤ Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun τ p
      fun i => b (Fin.cast finrank_euclideanSpace_fin.symm i) := by
  set e : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    SkeinsOnBranes.halfPlaneFrame.reindex (finCongr finrank_euclideanSpace_fin) with he
  set b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    Module.Basis.reindex b (finCongr finrank_euclideanSpace_fin) with hb'
  have ho : e.orientation = b'.orientation := by
    rw [he, Module.Basis.orientation_reindex, ← u.orientation_eq p, ← hb]
    exact (Module.Basis.orientation_reindex b _).symm
  have hdet := (e.orientation_eq_iff_det_pos b').1 ho
  set α : (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
    (Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) u.toFun τ p).toAlternatingMap with hα
  have h1 : α b' = α e * e.det b' := DFunLike.congr_fun (α.eq_smul_basis_det e) (⇑b')
  have h2 : α e = τ (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] := by
    refine congrArg (τ (u.toFun p)) (funext fun i => ?_)
    fin_cases i
    · refine congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) ?_
      simp [he, SkeinsOnBranes.halfPlaneFrame]
      rfl
    · refine congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p) ?_
      simp [he, SkeinsOnBranes.halfPlaneFrame]
      rfl
  exact (mul_nonneg (h2 ▸ hp) hdet.le).trans_eq (h1.symm.trans
    (congrArg α (funext fun i => Module.Basis.reindex_apply b _ i)))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **A curve with non-negative area density that does not vanish has positive area.** -/
theorem integral_pullback_pos {τ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm 𝓘(ℝ, E) τ) (v : SkeinsOnBranes.NodalMap E X)
    (h0 : ∀ p, 0 ≤ τ (v.toFun p) ![v.partialDeriv p 1, v.partialDeriv p 0])
    (hpos : ∃ p, 0 < τ (v.toFun p) ![v.partialDeriv p 1, v.partialDeriv p 0]) :
    0 < Manifold.integral (𝓡∂ 2) v.orientation
      (Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) v.toFun τ) := by
  obtain ⟨p, hp⟩ := hpos
  have hk : 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
  set b := Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have hd := Manifold.formDensity_eq_abs v.orientation (by simp) hk
    (fun p b hb => pullback_nonneg (h0 p) b hb) b
  refine integral_pos v.orientation hk (hτ.pullback v.contMDiff_toFun).continuousInCharts
    (fun q => (hd q).symm ▸ abs_nonneg _) (p := p) fun h => hp.ne' ?_
  have h1 : Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) v.toFun τ p (b.reindex (finCongr hk.symm)) = 0 :=
    (congrArg _ (funext fun i => Module.Basis.reindex_apply b _ i)).trans
      (abs_eq_zero.1 ((hd p).symm.trans h))
  have h2 := DFunLike.congr_fun ((Manifold.pullback (𝓡∂ 2) 𝓘(ℝ, E) v.toFun τ
    p).toAlternatingMap.eq_smul_basis_det (b.reindex (finCongr hk.symm)))
    ![EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]
  refine Eq.trans (congrArg (τ (v.toFun p)) (funext fun i => ?_))
    (h2.trans ((congrArg (· * _) h1).trans (zero_mul _)))
  fin_cases i <;> rfl

end StatementNotions.CurveArea
