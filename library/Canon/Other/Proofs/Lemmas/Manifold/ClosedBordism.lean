import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.ModelEmbedding
import Canon.Other.Proofs.TQFT.Bordism
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# A closed manifold as a bordism between empty manifolds

A closed oriented manifold of dimension `d + 1` is, up to an orientation preserving
diffeomorphism, the carrier of a bordism from the empty `d`-manifold to itself.
-/

noncomputable section

open Set Module Topology
open scoped Manifold ContDiff

namespace Canon

open Manifold

variable (d : ℕ)

/-- The last coordinate split off. -/
def splitLast : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) × ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- Euclidean space as the interior of the model of collared manifolds. -/
def interiorModel : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (d + 1)))
    (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) where
  toFun w := ((splitLast d w).1, halfLineMk (Real.exp (splitLast d w).2))
  invFun p := (splitLast d).symm (p.1, Real.log (halfLineCoord p.2))
  source := univ
  target := {p | 0 < halfLineCoord p.2}
  map_source' w _ := show 0 < halfLineCoord (halfLineMk _) by
    simp [(Real.exp_pos _).le, Real.exp_pos]
  map_target' _ _ := mem_univ _
  left_inv' w _ := by simp [(Real.exp_pos _).le]
  right_inv' p hp := by
    refine Prod.ext (by simp) ?_
    simp [Real.exp_log hp]
  open_source := isOpen_univ
  open_target := isOpen_Ioi.preimage (continuous_halfLineCoord.comp continuous_snd)
  continuousOn_toFun := (Continuous.prodMk (continuous_fst.comp (splitLast d).continuous)
    (continuous_halfLineMk.comp (Real.continuous_exp.comp
      (continuous_snd.comp (splitLast d).continuous)))).continuousOn
  continuousOn_invFun := (splitLast d).symm.continuous.comp_continuousOn
    (continuous_fst.continuousOn.prodMk (Real.continuousOn_log.comp
      (continuous_halfLineCoord.comp continuous_snd).continuousOn fun _ hp => ne_of_gt hp))

/-- The embedding of models is smooth. -/
theorem contMDiff_interiorModel :
    ContMDiff (𝓡 (d + 1)) (collarModel d) ∞ (interiorModel d) := by
  have hL := (splitLast d).contDiff (n := ∞)
  have h1 : ContMDiff (𝓡 (d + 1)) (𝓡 d) ∞ fun w => (splitLast d w).1 :=
    contMDiff_iff_contDiff.2 (contDiff_fst.comp hL)
  have h2 : ContMDiff (𝓡 (d + 1)) (𝓡∂ 1) ∞ fun w => halfLineMk (Real.exp (splitLast d w).2) :=
    contMDiffOn_halfLineMk.comp_contMDiff
      (contMDiff_iff_contDiff.2 (Real.contDiff_exp.comp (contDiff_snd.comp hL)))
      fun w => (Real.exp_pos _).le
  have h := h1.prodMk h2
  rw [chartedSpaceSelf_prod] at h
  exact h

/-- The embedding of models has a smooth inverse on its target. -/
theorem contMDiffOn_interiorModel_symm :
    ContMDiffOn (collarModel d) (𝓡 (d + 1)) ∞ (interiorModel d).symm (interiorModel d).target := by
  have h1 : ContMDiff (collarModel d) (𝓡 d) ∞
      (fun p : ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1) => p.1) := by
    have h := contMDiff_fst (I := 𝓡 d) (J := 𝓡∂ 1) (M := EuclideanSpace ℝ (Fin d))
      (N := EuclideanHalfSpace 1) (n := ∞)
    rw [chartedSpaceSelf_prod] at h
    exact h
  have h2 : ContMDiff (collarModel d) (𝓡∂ 1) ∞
      (fun p : ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1) => p.2) := by
    have h := contMDiff_snd (I := 𝓡 d) (J := 𝓡∂ 1) (M := EuclideanSpace ℝ (Fin d))
      (N := EuclideanHalfSpace 1) (n := ∞)
    rw [chartedSpaceSelf_prod] at h
    exact h
  refine ((splitLast d).symm.contDiff.contMDiff).comp_contMDiffOn ?_
  refine ContMDiffOn.prodMk_space h1.contMDiffOn ?_
  exact (contMDiffOn_iff_contDiffOn.2 Real.contDiffOn_log).comp
    (contMDiff_halfLineCoord.comp h2).contMDiffOn fun p hp => ne_of_gt hp

/-- A closed oriented manifold is diffeomorphic, with its orientation, to a bordism between empty
manifolds. -/
theorem exists_bordism_diffeomorph (X : ClosedOrientedManifold (d + 1)) :
    ∃ (W : Bordism (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d))
      (φ : X.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ W.carrier),
      IsOrientationPreserving X.orientation W.orientation φ := by
  have he : (interiorModel d).source = univ := rfl
  let := Remodelled.chartedSpace (M := X.carrier) he
  have := Remodelled.isManifold (M := X.carrier) he (contMDiff_interiorModel d)
    (contMDiffOn_interiorModel_symm d)
  obtain ⟨φ, -⟩ := Remodelled.exists_diffeomorph (M := X.carrier) he (contMDiff_interiorModel d)
    (contMDiffOn_interiorModel_symm d)
  have hbij : ∀ x, Function.Bijective (differential (collarModel d) (𝓡 (d + 1)) φ.symm x) :=
    fun x => (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  let o : ManifoldOrientation (collarModel d) (Remodelled X.carrier (interiorModel d)) :=
    X.orientation.comap φ.symm (φ.symm.contMDiff.of_le (by simp)) hbij
  have ho : IsOrientationPreserving o X.orientation φ.symm :=
    X.orientation.isOrientationPreserving_comap _ _ _
  have hint : (collarModel d).boundary (Remodelled X.carrier (interiorModel d)) = ∅ := by
    rw [← φ.image_boundary (by simp), ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]
  have : IsEmpty (ClosedOrientedManifold.empty d).carrier := inferInstance
  refine ⟨{
    carrier := Remodelled X.carrier (interiorModel d)
    orientation := o
    inCollar := fun p => isEmptyElim p.1
    outCollar := fun p => isEmptyElim p.1
    isOpenEmbedding_inCollar := .of_isEmpty _
    isOpenEmbedding_outCollar := .of_isEmpty _
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.1
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.1
    isOrientationPreserving_inCollar := fun p => isEmptyElim p.1
    isOrientationReversing_outCollar := fun p => isEmptyElim p.1
    disjoint_collars := disjoint_left.2 fun _ ⟨p, _⟩ => isEmptyElim p.1
    boundary_eq := by
      rw [hint, eq_comm, union_empty_iff]
      constructor <;> exact eq_empty_of_forall_notMem fun _ ⟨p, _⟩ => isEmptyElim p.1 }, φ, ?_⟩
  exact ho.symm_diffeomorph

/-- A bordism between empty manifolds on a closed oriented manifold. -/
def closedBordism (X : ClosedOrientedManifold (d + 1)) :
    Bordism (ClosedOrientedManifold.empty d) (ClosedOrientedManifold.empty d) :=
  (exists_bordism_diffeomorph d X).choose

/-- The identification of a closed oriented manifold with the bordism on it. -/
def closedBordismDiffeomorph (X : ClosedOrientedManifold (d + 1)) :
    X.carrier ≃ₘ^∞⟮𝓡 (d + 1), collarModel d⟯ (closedBordism d X).carrier :=
  (exists_bordism_diffeomorph d X).choose_spec.choose

theorem isOrientationPreserving_closedBordismDiffeomorph (X : ClosedOrientedManifold (d + 1)) :
    IsOrientationPreserving X.orientation (closedBordism d X).orientation
      (closedBordismDiffeomorph d X) :=
  (exists_bordism_diffeomorph d X).choose_spec.choose_spec

end Canon

end
