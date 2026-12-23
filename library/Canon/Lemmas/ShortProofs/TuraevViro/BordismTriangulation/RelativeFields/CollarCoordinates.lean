/-
Coordinates in a collar: the line times the plane.
-/
import Canon.Bordism.HalfLine
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Coordinates in a collar

The model of a collar of a surface is the line times the plane, the height first.  Turning it to
space, with the height last, keeps the standard orientations, and a positive height is an oriented
parametrisation of the half line.

## Main results

* `ShortProofs.TuraevViroExtended.preservesAt_iff_det_pos`: orientations and determinants there.
* `ShortProofs.TuraevViroExtended.preservesAt_spaceOfCollar`: the turn to space.
* `ShortProofs.TuraevViroExtended.preservesAt_heightPoint`: the height.
-/

open Filter Module
open scoped Manifold Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The line times the plane. -/
abbrev CollarModel : Type := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)

/-- The standard orientation of the line times the plane, the height first. -/
def collarModelOrientation : Manifold.Orientation ((𝓡 1).prod (𝓡 2)) CollarModel :=
  (Manifold.Orientation.euclidean 1).prod (Manifold.Orientation.euclidean 2)

/-- A differentiable map of the line times the plane is differentiable as a map of manifolds. -/
theorem hasMFDerivAt_of_hasFDerivAt {f : CollarModel → CollarModel}
    {A : CollarModel →L[ℝ] CollarModel} {p : CollarModel} (h : HasFDerivAt f A p) :
    HasMFDerivAt ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) f p A := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h.hasMFDerivAt

/-- A map of manifolds of the line times the plane is differentiable. -/
theorem differentiableAt_of_mdifferentiableAt {f : CollarModel → CollarModel} {p : CollarModel}
    (h : MDifferentiableAt ((𝓡 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2)) f p) :
    DifferentiableAt ℝ f p := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.differentiableAt

/-- A map with invertible derivative preserves the standard orientation exactly when the
determinant is positive. -/
theorem preservesAt_iff_det_pos {f : CollarModel → CollarModel}
    {A : CollarModel →L[ℝ] CollarModel} {p : CollarModel} (hf : HasFDerivAt f A p)
    (hA : A.det ≠ 0) :
    collarModelOrientation.PreservesAt collarModelOrientation f p ↔ 0 < A.det := by
  have hd := (hasMFDerivAt_of_hasFDerivAt hf).mfderiv
  let o : _root_.Orientation ℝ CollarModel (Fin (finrank ℝ CollarModel)) :=
    collarModelOrientation.toFun p
  constructor
  · rintro ⟨B, hB, hBo⟩
    let B' : CollarModel ≃ₗ[ℝ] CollarModel := B
    have hBA : (B' : CollarModel →ₗ[ℝ] CollarModel) = A :=
      LinearMap.ext fun v => (hB v).trans (DFunLike.congr_fun hd v)
    have h : _root_.Orientation.map _ B' o = o :=
      (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hBo
    have h' := (_root_.Orientation.map_eq_iff_det_pos o B' (Fintype.card_fin _)).1 h
    rwa [hBA] at h'
  · intro hpos
    refine ⟨(A.toContinuousLinearEquivOfDetNeZero hA).toLinearEquiv,
      fun v => (DFunLike.congr_fun hd v).symm, ?_⟩
    refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    exact (_root_.Orientation.map_eq_iff_det_pos o _ (Fintype.card_fin _)).2 hpos

/-- The point `(u, v, h)` of space over the point `(h, (u, v))` of the line times the plane. -/
def spaceOfCollar : CollarModel →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.2 0, p.2 1, p.1 0]
      map_add' := fun p q => PiLp.ext fun i => by fin_cases i <;> simp
      map_smul' := fun c p => PiLp.ext fun i => by fin_cases i <;> simp }

/-- The coordinates of `spaceOfCollar`. -/
theorem spaceOfCollar_apply (p : CollarModel) :
    spaceOfCollar p = !₂[p.2 0, p.2 1, p.1 0] :=
  rfl

/-- The turn to space is a bijection. -/
theorem bijective_spaceOfCollar : Function.Bijective spaceOfCollar := by
  refine ⟨fun p q h => ?_, fun y => ⟨(!₂[y 2], !₂[y 0, y 1]), PiLp.ext fun i => ?_⟩⟩
  · have h' : ∀ i, (spaceOfCollar p) i = (spaceOfCollar q) i := fun i => by rw [h]
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · fin_cases i
      exact h' 2
    · fin_cases i
      · exact h' 0
      · exact h' 1
  · fin_cases i <;> simp [spaceOfCollar_apply]

/-- The turn to space keeps the standard orientations. -/
theorem preservesAt_spaceOfCollar (p : CollarModel) :
    collarModelOrientation.PreservesAt (Manifold.Orientation.euclidean 3) spaceOfCollar p := by
  let e₁ : Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let e₂ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let e₃ : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h3 : finrank ℝ CollarModel = 3 := by simp
  have hm : HasMFDerivAt ((𝓡 1).prod (𝓡 2)) (𝓡 3) spaceOfCollar p spaceOfCollar := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact spaceOfCollar.hasFDerivAt.hasMFDerivAt
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) h3 finrank_euclideanSpace_fin
    ((e₁.prod e₂).reindex finSumFinEquiv) e₃ ?_ (Basis.orientation_reindex _ _).symm ?_
  · refine Eq.trans ?_ (Orientation.prod_reindex_orientation
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      e₁ e₂ h3.symm)
    rw [collarModelOrientation, Manifold.Orientation.prod_toFun]
    exact congrArg₂ _ (Basis.orientation_reindex _ _).symm (Basis.orientation_reindex _ _).symm
  · rw [hm.mfderiv]
    refine lt_of_lt_of_eq one_pos ?_
    have hfam : (fun i => spaceOfCollar (((e₁.prod e₂).reindex finSumFinEquiv) i)) =
        ![e₃ 2, e₃ 0, e₃ 1] := by
      funext i
      fin_cases i <;> refine PiLp.ext fun j => ?_ <;> fin_cases j <;>
        simp [spaceOfCollar_apply, e₁, e₂, e₃, finSumFinEquiv, Basis.prod_apply, Fin.addCases]
    show 1 = e₃.det fun i => spaceOfCollar (((e₁.prod e₂).reindex finSumFinEquiv) i)
    rw [hfam]
    simp [Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, e₃]

/-- The point of the half line at a height. -/
def heightPoint (h : EuclideanSpace ℝ (Fin 1)) : EuclideanHalfSpace 1 :=
  Manifold.halfLineMk (h 0)

/-- At a positive height the point of the half line is an oriented parametrisation. -/
theorem preservesAt_heightPoint {h : EuclideanSpace ℝ (Fin 1)} (hh : 0 < h 0) :
    (Manifold.Orientation.euclidean 1).PreservesAt BordismB.halfLine heightPoint h ∧
      MDifferentiableAt (𝓡 1) (𝓡∂ 1) heightPoint h := by
  have hc : Continuous heightPoint :=
    Manifold.continuous_halfLineMk.comp (PiLp.continuous_apply 2 _ 0)
  have hd : HasMFDerivAt (𝓡 1) (𝓡∂ 1) heightPoint h
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
    refine ⟨hc.continuousAt, ?_⟩
    simp only [mfld_simps, chartAt_self_eq]
    refine ((hasFDerivAt_id h).congr_of_eventuallyEq ?_).hasFDerivWithinAt
    filter_upwards [(PiLp.continuous_apply 2 _ 0).continuousAt.eventually
      (eventually_gt_nhds hh)] with y hy
    refine PiLp.ext fun i => ?_
    fin_cases i
    show (EuclideanSpace.single (0 : Fin 1) (max (y 0) 0) : EuclideanSpace ℝ (Fin 1)) 0 = y 0
    simp [max_eq_left hy.le]
  refine ⟨⟨LinearEquiv.refl ℝ _, fun v => (DFunLike.congr_fun hd.mfderiv v).symm, ?_⟩,
    hd.mdifferentiableAt⟩
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
  refine (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ)
    (M := EuclideanSpace ℝ (Fin 1)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) _).trans ?_
  exact (Basis.orientation_reindex _ _).symm

end ShortProofs.TuraevViroExtended
