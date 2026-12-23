/-
The integrand of the changed Pontryagin form on parameters of the collar.
-/
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.CollarForm

/-!
# The integrand on parameters of the collar

The collar composed with a chart of the three-manifold parametrises a part of the bounding
manifold by the product of the half line and a part of three-space.  There the value of the
Pontryagin form of the changed connection on the coordinate frame, with its sign, is the product
of a function of the half-line coordinate and the integrand of the three-form of the change of
frame.

* `Manifold3.KKT.collarBasis`: the basis of the parameters.
* `Manifold3.KKT.collarParam`: the parametrisation.
* `Manifold3.KKT.frameSign_collarParam`: the sign of its frame.
* `Manifold3.KKT.integrand_collarParam`: the integrand.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- The standard basis of the line. -/
def lineBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)

/-- The standard basis of three-space. -/
def spaceBasis : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)

/-- The standard basis of the parameters, the half line first. -/
def collarBasis : Basis (Fin (finrank ℝ BoundingModel)) ℝ BoundingModel :=
  (lineBasis.prod spaceBasis).reindex
    (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3)))

/-- The first vector of the basis. -/
theorem collarBasis_zero (h : 4 = finrank ℝ BoundingModel) :
    collarBasis (Fin.cast h 0) = (EuclideanSpace.single 0 1, 0) := by
  rw [collarBasis, Basis.reindex_apply,
    show (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3))).symm (Fin.cast h 0) =
      Sum.inl (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 1)) from
      (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv]))]
  simp [lineBasis]

/-- The other vectors of the basis. -/
theorem collarBasis_succ (h : 4 = finrank ℝ BoundingModel) (k : Fin 3) :
    collarBasis (Fin.cast h k.succ) = (0, EuclideanSpace.single k 1) := by
  rw [collarBasis, Basis.reindex_apply,
    show (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3))).symm (Fin.cast h k.succ) =
      Sum.inr (Fin.cast finrank_euclideanSpace_fin.symm k) from
      (Equiv.symm_apply_eq _).2 (Fin.ext (by
        simp [_root_.Orientation.finSumFinrankEquiv, Nat.add_comm]))]
  simp [spaceBasis]

/-- The alternating sum of the collar form on a frame adapted to the product. -/
theorem altSum_productFrame {T : EndThree →L[ℝ] ℝ} (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 3) →L[ℝ] EndThree) (u : Fin 4 → BoundingModel)
    (h0 : (u 0).1 0 = 1) (hs : ∀ k : Fin 3, (u k.succ).1 0 = 0) :
    (altSum fun σ => s * (u (σ 0)).1 0 * T (a (u (σ 1)).2 * a (u (σ 2)).2 * a (u (σ 3)).2)) =
      s * ∑ e : Equiv.Perm (Fin 3), ((Equiv.Perm.sign e : ℤ) : ℝ) *
        T (a (u (e 0).succ).2 * a (u (e 1).succ).2 * a (u (e 2).succ).2) := by
  rw [altSum_fix_zero fun σ hσ => by
    obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 hσ
    rw [← hk, hs, mul_zero, zero_mul], Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : ∀ j : Fin 3, Equiv.Perm.decomposeFin.symm (0, e) j.succ = (e j).succ := fun j => by
    simp
  rw [Equiv.Perm.decomposeFin_symm_apply_zero, h0,
    show Equiv.Perm.decomposeFin.symm (0, e) (1 : Fin 4) = (e 0).succ from h 0,
    show Equiv.Perm.decomposeFin.symm (0, e) (2 : Fin 4) = (e 1).succ from h 1,
    show Equiv.Perm.decomposeFin.symm (0, e) (3 : Fin 4) = (e 2).succ from h 2]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)

/-- The collar composed with the chart at `c`. -/
def collarParam (c : M) (z : BoundingModel) : W.carrier :=
  W.collar ((𝓡∂ 1).symm z.1, (extChartAt (𝓡 3) c).symm z.2)

/-- The half-line coordinate of a parameter point is the parameter. -/
theorem collarParam_time {t : EuclideanSpace ℝ (Fin 1)} (ht : 0 ≤ t 0) :
    ((𝓡∂ 1).symm t).1 0 = t 0 := by
  have h : t ∈ range (𝓡∂ 1) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ht
  exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) ((𝓡∂ 1).right_inv h)

/-- The differential of the parametrisation. -/
theorem hasMFDerivAt_collarParam {c : M} {z : BoundingModel} (ht : 0 < z.1 0)
    (hy : z.2 ∈ (extChartAt (𝓡 3) c).target) :
    MDifferentiableAt 𝓘(ℝ, BoundingModel) boundingCorners (collarParam W c) z ∧
    ∀ v : BoundingModel, mfderiv 𝓘(ℝ, BoundingModel) boundingCorners (collarParam W c) z v =
      mfderiv boundingCorners boundingCorners W.collar
        ((𝓡∂ 1).symm z.1, (extChartAt (𝓡 3) c).symm z.2)
        ((v.1, tangentCoordChange (𝓡 3) c ((extChartAt (𝓡 3) c).symm z.2)
          ((extChartAt (𝓡 3) c).symm z.2) v.2) : BoundingModel) := by
  have hn : range (𝓡∂ 1) ∈ 𝓝 z.1 := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact mem_of_superset ((isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 1)).continuous).mem_nhds ht) fun v hv =>
        le_of_lt (show (0 : ℝ) < v 0 from hv)
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡∂ 1) (𝓡∂ 1).symm z.1
      (ContinuousLinearMap.id ℝ _) :=
    ((𝓡∂ 1).hasMFDerivWithinAt_symm (mem_of_mem_nhds hn)).hasMFDerivAt hn
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c).symm z.2 :=
    ((contMDiffOn_extChartAt_symm (n := ∞) c _ hy).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hy)).mdifferentiableAt (by simp)
  have hd := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (x₀ := c)
    (x := (extChartAt (𝓡 3) c).symm z.2)
    (by rw [← extChartAt_source (I := 𝓡 3)]; exact (extChartAt (𝓡 3) c).map_target hy)
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
    (extChartAt (𝓡 3) c).right_inv hy] at hd
  have h2 := hs.hasMFDerivAt
  rw [hd] at h2
  have hfst : HasMFDerivAt 𝓘(ℝ, BoundingModel) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (fun w : BoundingModel => w.1) z
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).hasMFDerivAt
  have hsnd : HasMFDerivAt 𝓘(ℝ, BoundingModel) (𝓡 3)
      (fun w : BoundingModel => w.2) z
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).hasMFDerivAt
  have hprod := (h1.comp z hfst).prodMk (h2.comp z hsnd)
  have hall := (W.isLocalDiffeomorph_collar.mdifferentiable (by simp)
    ((𝓡∂ 1).symm z.1, (extChartAt (𝓡 3) c).symm z.2)).hasMFDerivAt.comp z hprod
  refine ⟨hall.mdifferentiableAt, fun v => ?_⟩
  rw [show collarParam W c = W.collar ∘ fun w : BoundingModel =>
    ((𝓡∂ 1).symm w.1, (extChartAt (𝓡 3) c).symm w.2) from rfl]
  exact DFunLike.congr_fun hall.mfderiv v

/-- **The sign of the frame of the parametrisation.** -/
theorem frameSign_collarParam {c : M} {z : BoundingModel} (ht : 0 < z.1 0)
    (hy : z.2 ∈ (extChartAt (𝓡 3) c).target) :
    frameSign (W.orientation.toFun (collarParam W c z))
        (fun i => mfderiv 𝓘(ℝ, BoundingModel) boundingCorners (collarParam W c) z (collarBasis i)) =
      -frameSign (o.toFun ((extChartAt (𝓡 3) c).symm z.2)) (fun i => tangentCoordChange (𝓡 3) c
        ((extChartAt (𝓡 3) c).symm z.2) ((extChartAt (𝓡 3) c).symm z.2) (spaceBasis i)) := by
  set t := (𝓡∂ 1).symm z.1
  set x := (extChartAt (𝓡 3) c).symm z.2
  have hx : x ∈ (extChartAt (𝓡 3) c).source := (extChartAt (𝓡 3) c).map_target hy
  let T : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.equivOfDetNeZero (tangentCoordChange (𝓡 3) c x x :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (det_tangentCoordChange_ne_zero' (𝓡 3) hx (mem_extChartAt_source x))
  let b : Basis (Fin (finrank ℝ BoundingModel)) ℝ BoundingModel :=
    (lineBasis.prod (spaceBasis.map T)).reindex
      (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 3)))
  have hbv : ∀ i, b i = ((collarBasis i).1, tangentCoordChange (𝓡 3) c x x (collarBasis i).2) := by
    intro i
    simp only [b, collarBasis, Basis.reindex_apply]
    rcases (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 3))).symm i with j | j
    · simp [map_zero]
    · simp [T]
  obtain ⟨A, hA, hAo⟩ := W.reverses_collar (t, x)
  rw [show finCongr A.finrank_eq = Equiv.refl _ from Equiv.ext fun i => Fin.ext rfl] at hAo
  replace hAo : _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) A
      ((BordismB.halfLine.prod o).toFun (t, x)) = (-W.orientation).toFun (W.collar (t, x)) := by
    refine Eq.trans ?_ hAo
    exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl (R := ℝ)
      (M := TangentSpace boundingCorners (W.collar (t, x)))
      (ι := Fin (finrank ℝ BoundingModel))) _).symm
  have hvec : (fun i => mfderiv 𝓘(ℝ, BoundingModel) boundingCorners (collarParam W c) z
      (collarBasis i)) = ⇑(b.map (show BoundingModel ≃ₗ[ℝ] BoundingModel from A)) := by
    funext i
    rw [(hasMFDerivAt_collarParam W ht hy).2, Basis.map_apply, hbv]
    exact (hA _).symm
  rw [hvec]
  have h1 : frameSign (V := TangentSpace boundingCorners (W.collar (t, x)))
      ((-W.orientation).toFun (W.collar (t, x))) (⇑A ∘ ⇑b) =
      frameSign (V := TangentSpace boundingCorners (t, x))
        ((BordismB.halfLine.prod o).toFun (t, x)) (⇑b) := by
    rw [← hAo]
    exact frameSign_map A _ _
  have h2 : frameSign (V := TangentSpace boundingCorners (t, x))
      ((BordismB.halfLine.prod o).toFun (t, x)) (⇑b) =
      frameSign (o.toFun x) (fun i => tangentCoordChange (𝓡 3) c x x (spaceBasis i)) := by
    refine (frameSign_prod (V := EuclideanSpace ℝ (Fin 1)) (W := EuclideanSpace ℝ (Fin 3))
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from BordismB.halfLine.toFun t)
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) from o.toFun x)
      lineBasis (spaceBasis.map T)).trans ?_
    refine (congrArg₂ (· * ·) (frameSign_basis_of_eq ?_) ?_).trans (one_mul _)
    · rfl
    · rfl
  have h3 : frameSign (V := BoundingModel) (-(W.orientation.toFun (W.collar (t, x))))
      ⇑(b.map (show BoundingModel ≃ₗ[ℝ] BoundingModel from A)) =
      -frameSign (V := BoundingModel) (W.orientation.toFun (W.collar (t, x)))
        ⇑(b.map (show BoundingModel ≃ₗ[ℝ] BoundingModel from A)) :=
    frameSign_neg_basis _ _
  have h4 : frameSign (V := BoundingModel) (-(W.orientation.toFun (W.collar (t, x))))
      ⇑(b.map (show BoundingModel ≃ₗ[ℝ] BoundingModel from A)) =
      frameSign (o.toFun x) (fun i => tangentCoordChange (𝓡 3) c x x (spaceBasis i)) :=
    h1.trans h2
  rw [← h4, h3, neg_neg]
  rfl

variable {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g : M → EndThree}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

/-- **The value of the changed form on the frame of the parametrisation.** -/
theorem integrand_collarParam [CompactSpace M]
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (hgb : ∀ x, Function.Bijective (g x))
    {δ : ℝ} (hδ : 0 < δ)
    (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {c : M} {z : BoundingModel} (ht : 0 < z.1 0) (htδ : z.1 0 < δ)
    (hy : z.2 ∈ (extChartAt (𝓡 3) c).target) (h : 4 = finrank ℝ BoundingModel)
    (h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3))) :
    pontryaginForm (changedConnection W (frameMul τ g) cov δ) (collarParam W c z)
        (fun i => mfderiv 𝓘(ℝ, BoundingModel) boundingCorners (collarParam W c) z
          (collarBasis (Fin.cast h i))) =
      -(1 / (4 * Real.pi ^ 2)) * ((collarStep δ (z.1 0) ^ 2 - collarStep δ (z.1 0)) *
        deriv (collarStep δ) (z.1 0)) *
        cubeTraceForm g ((extChartAt (𝓡 3) c).symm z.2) (fun i => tangentCoordChange (𝓡 3) c
          ((extChartAt (𝓡 3) c).symm z.2) ((extChartAt (𝓡 3) c).symm z.2)
            (spaceBasis (Fin.cast h3 i))) := by
  set t := (𝓡∂ 1).symm z.1
  set x := (extChartAt (𝓡 3) c).symm z.2
  have htime : t.1 0 = z.1 0 := collarParam_time ht.le
  set u : Fin 4 → BoundingModel := fun i => ((collarBasis (Fin.cast h i)).1,
    tangentCoordChange (𝓡 3) c x x (collarBasis (Fin.cast h i)).2)
  refine Eq.trans (congrArg (pontryaginForm (changedConnection W (frameMul τ g) cov δ)
    (W.collar (t, x))) (funext fun i => (hasMFDerivAt_collarParam W ht hy).2 _)) ?_
  refine (pontryaginForm_changedConnection_collar hcov hτ hg hgb hδ hpar (p := (t, x))
    (by rw [htime]; exact htδ) u).trans ?_
  have h0 : (u 0).1 0 = 1 := by simp [u, collarBasis_zero h]
  have hs : ∀ k : Fin 3, (u k.succ).1 0 = 0 := fun k => by simp [u, collarBasis_succ h]
  have hv : ∀ k : Fin 3, (u k.succ).2 =
      tangentCoordChange (𝓡 3) c x x (spaceBasis (Fin.cast h3 k)) := fun k => by
    simp [u, collarBasis_succ h, spaceBasis]
  rw [altSum_productFrame _ _ _ h0 hs]
  refine Eq.trans ?_ (congrArg (_ * ·) (cubeTraceForm_apply g x _)).symm
  show -(1 / (4 * Real.pi ^ 2)) * (collarStep δ (t.1 0) ^ 2 - collarStep δ (t.1 0)) *
    (deriv (collarStep δ) (t.1 0) * _) = _
  simp only [htime, hv]
  ring

end Manifold3.KKT

end
