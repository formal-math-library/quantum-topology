/-
Closed four-manifolds as bounding manifolds of the manifold without points.
-/
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Pontryagin.Coframe
import Canon.Lemmas.Manifold.Pontryagin.DataConnection
import Canon.Geometry.Manifold.Bordism.Cobordism
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Manifold.Orientation.ModelChange

/-!
# Closed four-manifolds as fillings of the empty three-manifold

A closed oriented four-manifold, read over the model with corners of bounding manifolds, bounds
the manifold without points, and the connection of tangent data makes every framing of it
parallel.  So a framing of the manifold without points gets from it the number `∫ p₁ - 3 sign`.

## Main results

* `Manifold.exists_bounding_diffeomorph_of_isEmpty`.
* `Manifold.exists_bounding_of_isEmpty`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Four-space as an open subset of the model of bounding manifolds of three-manifolds. -/
def boundingInteriorModel : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) :=
  (EuclideanHalfSpace.expChart (3 + 1)).trans
    (halfSpaceProdHomeomorph 3).symm.toOpenPartialHomeomorph

theorem mem_source_boundingInteriorModel (v : EuclideanSpace ℝ (Fin 4)) :
    v ∈ boundingInteriorModel.source :=
  ⟨trivial, trivial⟩

theorem contMDiffOn_boundingInteriorModel :
    ContMDiffOn (𝓡 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ boundingInteriorModel boundingInteriorModel.source :=
  (contMDiffOn_halfSpaceProdHomeomorph_symm 3 ∞ univ).comp
    ((contMDiffOn_expChart (3 + 1) ∞).mono inter_subset_left) fun _ _ => trivial

theorem contMDiffOn_boundingInteriorModel_symm :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ boundingInteriorModel.symm
      boundingInteriorModel.target :=
  (contMDiffOn_expChart_symm (3 + 1) ∞).comp
    (contMDiffOn_halfSpaceProdHomeomorph 3 ∞ _) fun _ hx => hx.2

/-- **A closed oriented four-manifold bounds the manifold without points**: it is diffeomorphic to a
bounding manifold, with a smooth connection of the Pontryagin integral of given tangent data. -/
theorem exists_bounding_diffeomorph_of_isEmpty [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
    (o : Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (V : BordismB.ClosedOrientedManifold 4) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (D : TangentData (𝓡 4) V.carrier F) :
    ∃ (W : BordismB.Bounding (𝓡 3) M o) (d : V.carrier ≃ₘ^∞⟮𝓡 4, (𝓡∂ 1).prod (𝓡 3)⟯ W.carrier)
      (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
        (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)),
      V.orientation.Preserves W.orientation d ∧
      CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      IsParallelNearBoundary W τ cov ∧
      integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (pontryaginForm cov) =
        integral (𝓡 4) V.orientation D.form := by
  have hh : ∀ x : V.carrier,
      chartAt (EuclideanSpace ℝ (Fin 4)) x x ∈ boundingInteriorModel.source :=
    fun x => mem_source_boundingInteriorModel _
  let Q := ModelChange boundingInteriorModel V.carrier hh
  have : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ Q :=
    ModelChange.isManifold (𝓡 4) _ contMDiffOn_boundingInteriorModel
      contMDiffOn_boundingInteriorModel_symm _ _
  let d : V.carrier ≃ₘ^∞⟮𝓡 4, (𝓡∂ 1).prod (𝓡 3)⟯ Q :=
    ModelChange.diffeomorph _ _ contMDiffOn_boundingInteriorModel
      contMDiffOn_boundingInteriorModel_symm _ _
  let oQ := ModelChange.orientation (h := hh) (contMDiffOn_boundingInteriorModel.of_le (by simp))
    (contMDiffOn_boundingInteriorModel_symm.of_le (by simp)) V.orientation
  have hint : ∀ q : Q, ((𝓡∂ 1).prod (𝓡 3)).IsInteriorPoint q := fun q => by
    obtain ⟨x, rfl⟩ := d.surjective q
    exact ((d.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  let W : BordismB.Bounding (𝓡 3) M o :=
    { carrier := Q
      orientation := oQ
      collar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_collar := fun p => isEmptyElim p.2
      injective_collar := fun p => isEmptyElim p.2
      reverses_collar := fun p => isEmptyElim p.2
      boundary_eq := by
        ext q
        constructor
        · intro hq
          exact absurd (hint q) (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_right hq)
        · rintro ⟨p, -, -⟩
          exact isEmptyElim p.2 }
  -- the data, read over the model of bounding manifolds
  let D' : TangentData ((𝓡∂ 1).prod (𝓡 3)) Q _ :=
    { incl := fun x => (D.incl (d.symm x)).comp
        (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) d.symm x)
      proj := fun x => (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) d.symm x).inverse.comp (D.proj (d.symm x))
      proj_incl := fun x v => by
        show (show BoundingModel →L[ℝ] EuclideanSpace ℝ (Fin 4) from
            mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) d.symm x).inverse
          (D.proj (d.symm x) (D.incl (d.symm x) _)) = v
        rw [D.proj_incl]
        exact (isInvertible_mfderiv (d.symm.isLocalDiffeomorph x)).inverse_apply_self v
      smooth_incl := fun x => (show IsSmoothCoframeAt (𝓡 4) (fun y => D.incl y) (d.symm x) from
        D.smooth_incl _).comp_mfderiv d.symm.contMDiff.contMDiffAt
      smooth_proj := fun x => (show IsSmoothFrameAt (𝓡 4) (fun y => D.proj y) (d.symm x) from
        D.smooth_proj _).mfderiv_inverse_comp d.symm.contMDiff.contMDiffAt
          (.of_forall fun y => isInvertible_mfderiv (d.symm.isLocalDiffeomorph y)) }
  have hP : D'.projector = D.projector ∘ d.symm := funext fun x =>
    ContinuousLinearMap.ext fun w => congrArg (D.incl (d.symm x))
      ((isInvertible_mfderiv (d.symm.isLocalDiffeomorph x)).self_apply_inverse _)
  have hform : ∀ x, D'.form x = pullback ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) d.symm D.form x := fun x => by
    ext v
    show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace _) (D'.projector x)
        (fun i => mfderiv ((𝓡∂ 1).prod (𝓡 3)) _ D'.projector x (v i)) =
      -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace _) (D.projector (d.symm x))
        (fun i => mfderiv (𝓡 4) _ D.projector (d.symm x)
          (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) d.symm x (v i)))
    rw [hP, mfderiv_comp x ((D.contMDiff_projector _).mdifferentiableAt (by simp))
      (d.symm.mdifferentiable (by simp) x)]
    rfl
  refine ⟨W, d, D'.connection, ModelChange.preserves_equiv _ _ _,
    D'.contMDiffCovariantDerivative_connection, ⟨1, one_pos, fun _ _ _ p => isEmptyElim p.2⟩, ?_⟩
  rw [funext D'.pontryaginForm_connection]
  exact integral_eq_integral_of_injOn oQ V.orientation (U := univ) (K := univ)
    isOpen_univ isCompact_univ Subset.rfl (fun x _ => hint x) d.symm.contMDiff.contMDiffOn
    d.symm.injective.injOn (fun x _ => ModelChange.preserves_equiv_symm _ _ _ x)
    D.isSmoothForm_form (fun x _ => hform x) (fun x hx => absurd (mem_univ x) hx)
    fun y hy => absurd ⟨d y, mem_univ _, d.symm_apply_apply y⟩ hy

/-- A closed oriented four-manifold bounds the manifold without points, with its signature and a
smooth connection with the Pontryagin integral of given tangent data. -/
theorem exists_bounding_of_isEmpty [MeasurableSpace BoundingModel]
    [BorelSpace BoundingModel] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [IsEmpty M]
    (o : Orientation (𝓡 3) M)
    (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (V : BordismB.ClosedOrientedManifold 4) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (D : TangentData (𝓡 4) V.carrier F) {s : ℤ}
    (hs : IsSignature 1 V.orientation s) :
    ∃ (W : BordismB.Bounding (𝓡 3) M o)
      (cov : CovariantDerivative ((𝓡∂ 1).prod (𝓡 3)) BoundingModel
        (fun x : W.carrier => TangentSpace ((𝓡∂ 1).prod (𝓡 3)) x)),
      IsSignature 1 W.orientation s ∧ CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
      IsParallelNearBoundary W τ cov ∧
      integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation (pontryaginForm cov) =
        integral (𝓡 4) V.orientation D.form := by
  obtain ⟨W, d, cov, hd, hcov, hpar, hint⟩ := exists_bounding_diffeomorph_of_isEmpty o τ V D
  exact ⟨W, cov, hs.map_diffeomorph d hd (by simp), hcov, hpar, hint⟩

end Manifold

end
