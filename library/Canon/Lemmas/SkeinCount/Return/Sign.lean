/-
The sign of a crossing on the two sides of a bend.
-/
import Canon.Geometry.SkeinCount.Brane.LinkingForm
import Canon.Lemmas.SkeinCount.Return.Bend

/-!
# The sign of a crossing on both sides of a bend

A surface and its continuation beyond the boundary cross a submanifold with one sign, if they lie
at an angle invisible modulo its tangent space.

## Main results

* `Manifold.intersectionSign_bent`.
-/

open Set Function Module SkeinsOnBranes
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- A linear isomorphism with positive determinant keeps the orientations. -/
theorem congr_eq_of_det_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V ≃ₗ[ℝ] V) (hT : 0 < LinearMap.det (T : V →ₗ[ℝ] V))
    (o : _root_.Orientation ℝ V (Fin (finrank ℝ V))) : _root_.Orientation.congr T o = o := by
  show _root_.Orientation.reindex ℝ V (finCongr T.finrank_eq)
    (_root_.Orientation.map (Fin (finrank ℝ V)) T o) = o
  rw [Orientation.reindex_finCongr_self]
  exact (_root_.Orientation.map_eq_iff_det_pos o T (Fintype.card_fin _)).2 hT

/-- The coordinates of the collar preserve the orientation. -/
theorem congr_collarDeriv {r : ℝ} (hr : 0 < r) (T : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hT : ∀ z, T z = collarDeriv r z) (z : ℂ) :
    _root_.Orientation.congr T (show _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) from
      planeOrientation.toFun z) = halfPlaneFrame.orientation := by
  let c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := Complex.basisOneI.map T
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  have hB : halfPlaneFrame = B.reindex (finCongr finrank_euclideanSpace_fin.symm) :=
    Basis.eq_of_apply_eq fun i => by simp [halfPlaneFrame, B]
  have hc : ((Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).map T).reindex
      (finCongr T.finrank_eq) = c.reindex (finCongr finrank_euclideanSpace_fin.symm) :=
    Basis.eq_of_apply_eq fun i => by
      simp only [c, Basis.reindex_apply, Basis.map_apply]
      rfl
  show _root_.Orientation.congr T
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation = _
  rw [_root_.Orientation.congr_basis_orientation, hc, hB, Basis.orientation_reindex,
    Basis.orientation_reindex, (Basis.orientation_eq_iff_det_pos B c).2 ?_]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, c, B, hT, collarDeriv, hr]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

omit [FiniteDimensional ℝ EN] in
/-- **One sign on both sides of a bend.** -/
theorem intersectionSign_bent {u : S → N} {v : B → N} {P : ℂ → N} {p₀ : S} {b₀ : B} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (h₀ : u p₀ = v b₀) (hP : P z₀ = u p₀)
    (hbij : Bijective (sumDeriv (𝓡∂ 2) IB IN u v p₀ b₀)) {k : EB}
    (hk : ∀ z : ℂ, (show ℂ →L[ℝ] EN from mfderiv 𝓘(ℝ, ℂ) IN P z₀) z =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EN from mfderiv (𝓡∂ 2) IN u p₀) (collarDeriv r z) +
        z.re • (show EB →L[ℝ] EN from mfderiv IB IN v b₀) k)
    {oS : Orientation (𝓡∂ 2) S} (hoS : oS.toFun p₀ = halfPlaneFrame.orientation)
    (oB : Orientation IB B) (oN : Orientation IN N) :
    Bijective (sumDeriv 𝓘(ℝ, ℂ) IB IN P v z₀ b₀) ∧
      intersectionSign planeOrientation oB oN P v z₀ b₀ = intersectionSign oS oB oN u v p₀ b₀ := by
  classical
  set Du : EuclideanSpace ℝ (Fin 2) →L[ℝ] EN := mfderiv (𝓡∂ 2) IN u p₀ with hDu
  set Dv : EB →L[ℝ] EN := mfderiv IB IN v b₀ with hDv
  let T : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective (collarDeriv r).toLinearMap (bijective_collarDeriv hr)
  -- the shear
  let sl : ℝ → ℂ × EB →ₗ[ℝ] ℂ × EB := fun t => LinearMap.prod (LinearMap.fst ℝ ℂ EB)
    (LinearMap.snd ℝ ℂ EB + ((t • Complex.reLm).comp (LinearMap.fst ℝ ℂ EB)).smulRight k)
  have hsl : ∀ t x, sl t x = (x.1, x.2 + (t * x.1.re) • k) := fun t x => rfl
  have hinv : ∀ t x, sl (-t) (sl t x) = x := fun t x => by
    rw [hsl, hsl]
    refine Prod.ext rfl ?_
    simp
  let Sh : ℝ → (ℂ × EB) ≃ₗ[ℝ] ℂ × EB := fun t => LinearEquiv.ofLinearMap (sl t) (sl (-t))
    (LinearMap.ext fun x => by have := hinv (-t) x; rwa [neg_neg] at this)
    (LinearMap.ext fun x => hinv t x)
  have hSh : 0 < LinearMap.det (Sh 1 : ℂ × EB →ₗ[ℝ] ℂ × EB) := by
    have : (Sh 1 : ℂ × EB →ₗ[ℝ] ℂ × EB) =
        (Sh (1 / 2) : ℂ × EB →ₗ[ℝ] ℂ × EB) ∘ₗ (Sh (1 / 2) : ℂ × EB →ₗ[ℝ] ℂ × EB) := by
      refine LinearMap.ext fun x => ?_
      show sl 1 x = sl (1 / 2) (sl (1 / 2) x)
      rw [hsl, hsl, hsl]
      refine Prod.ext rfl ?_
      show x.2 + (1 * x.1.re) • k = x.2 + (1 / 2 * x.1.re) • k + (1 / 2 * x.1.re) • k
      rw [add_assoc, ← add_smul]
      congr 2
      ring
    rw [this, LinearMap.det_comp]
    exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero
  set e := LinearEquiv.ofBijective _ hbij with he
  have hcomm : ∀ x, sumDeriv 𝓘(ℝ, ℂ) IB IN P v z₀ b₀ x =
      e ((T.prodCongr (LinearEquiv.refl ℝ EB)) (Sh 1 x)) := fun x => by
    show (show ℂ →L[ℝ] EN from mfderiv 𝓘(ℝ, ℂ) IN P z₀) x.1 + Dv x.2 =
      Du (collarDeriv r x.1) + Dv (x.2 + (1 * x.1.re) • k)
    rw [hk, map_add, map_smul, one_mul]
    abel
  have hb : Bijective (sumDeriv 𝓘(ℝ, ℂ) IB IN P v z₀ b₀) := by
    rw [show ⇑(sumDeriv 𝓘(ℝ, ℂ) IB IN P v z₀ b₀) =
      ((Sh 1).trans ((T.prodCongr (LinearEquiv.refl ℝ EB)).trans e)) from funext hcomm]
    exact LinearEquiv.bijective _
  refine ⟨hb, ?_⟩
  have s1 := (intersectionSign_eq_of_frames (oA := planeOrientation) (oB := oB) (oN := oN)
    (hP.trans h₀) hb (LinearEquiv.refl ℝ ℂ) (LinearEquiv.refl ℝ EB) (LinearEquiv.refl ℝ EN)
    (fun w => rfl)).2
  have s2 := (intersectionSign_eq_of_frames (oA := oS) (oB := oB) (oN := oN)
    h₀ hbij (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ EB) (LinearEquiv.refl ℝ EN)
    (fun w => rfl)).2
  simp only [_root_.Orientation.map_refl] at s1 s2
  rw [s1, s2]
  have heq : LinearEquiv.ofBijective _ hb =
      (Sh 1).trans ((T.prodCongr (LinearEquiv.refl ℝ EB)).trans e) := LinearEquiv.ext hcomm
  refine if_congr (iff_of_eq (congrArg₂ Eq ?_ ?_)) rfl rfl
  · rw [heq, _root_.Orientation.congr_trans_apply, congr_eq_of_det_pos _ hSh,
      _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod]
    refine congrArg _ (congrArg₂ (fun (o : _root_.Orientation ℝ _ (Fin (finrank ℝ _)))
      (o' : _root_.Orientation ℝ EB (Fin (finrank ℝ EB))) => o.prod o') ?_ ?_)
    · exact (congr_collarDeriv hr T (fun z => rfl) z₀).trans hoS.symm
    · exact congr_eq_of_det_pos (LinearEquiv.refl ℝ EB) (by simp) _
  · exact congrArg (fun y => (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun y)) hP

end Manifold
