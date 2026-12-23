/-
Smooth positively oriented parametrisations of faces and their affine reparametrisations.
-/
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# Smooth positive faces

An ideal triangulation of an oriented surface is smooth (`Surface.IdealTriangulation.IsSmooth`)
when each of its face maps, read in the plane, is smooth up to the sides, immersed and positively
oriented.  This file isolates the condition on one map of the ideal triangle and shows that it is
kept by the affine reparametrisations of the triangle that preserve the orientation of the plane,
and by the restriction of the target to an open subset.  A triangulation whose faces are affine
sub-triangles of the faces of a smooth triangulation, with the same orientation, is therefore
smooth.

## Main definitions and statements

* `Surface.IsPositiveFace o h φ`: the map `φ` from the ideal triangle is smooth up to the sides,
  immersed and positively oriented for the orientation `o`.
* `Surface.planeAffine M c`: the affine map `p ↦ c + M p` of the plane.
* `Surface.IsPositiveFace.comp_planeAffine`: a smooth positive face composed with an affine map
  of positive determinant is a smooth positive face.
* `Surface.IsPositiveFace.of_subtypeVal`: a map into an open subset which is a smooth positive
  face of the surface is one of the open subset.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

noncomputable section

namespace Surface

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A map `φ` from the ideal triangle to a surface with the orientation `o` is a *smooth positive
face* when, read in the plane through `Surface.planeToTriangle`, it is the restriction of a map
from the plane that is smooth on the plane triangle minus its vertices, sides included, and whose
differential there sends the standard basis of the plane to a basis of the tangent space which
defines the orientation `o`.  This is what `Surface.IdealTriangulation.IsSmooth` asks of every
face map. -/
def IsPositiveFace (o : Manifold.Orientation I S) (h : finrank ℝ E' = 2)
    (φ : idealTriangle → S) : Prop :=
  ∃ g : EuclideanSpace ℝ (Fin 2) → S,
    (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g p = φ ⟨planeToTriangle p, hp⟩) ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g (planeToTriangle ⁻¹' idealTriangle) ∧
    ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
      ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
        (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
          (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
        (b.reindex (finCongr h.symm)).orientation = o.toFun (g p)

/-! ### Affine maps of the plane -/

/-- The affine map `p ↦ c + M p` of the plane, for a matrix `M` and a point `c`. -/
def planeAffine (M : Matrix (Fin 2) (Fin 2) ℝ) (c p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  c + Matrix.toEuclideanLin M p

/-- The first coordinate of the image of a point under an affine map of the plane. -/
theorem planeAffine_apply_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (c p : EuclideanSpace ℝ (Fin 2)) :
    planeAffine M c p 0 = c 0 + (M 0 0 * p 0 + M 0 1 * p 1) := by
  simp [planeAffine, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The second coordinate of the image of a point under an affine map of the plane. -/
theorem planeAffine_apply_one (M : Matrix (Fin 2) (Fin 2) ℝ) (c p : EuclideanSpace ℝ (Fin 2)) :
    planeAffine M c p 1 = c 1 + (M 1 0 * p 0 + M 1 1 * p 1) := by
  simp [planeAffine, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The differential of an affine map of the plane is its linear part. -/
theorem hasFDerivAt_planeAffine (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (planeAffine M c) (Matrix.toEuclideanLin M).toContinuousLinearMap p :=
  ((Matrix.toEuclideanLin M).toContinuousLinearMap.hasFDerivAt).const_add c

/-- An affine map of the plane is smooth. -/
theorem contDiff_planeAffine (M : Matrix (Fin 2) (Fin 2) ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (planeAffine M c) :=
  contDiff_const.add (Matrix.toEuclideanLin M).toContinuousLinearMap.contDiff

/-- The image of a vector of the standard basis of the plane under the linear map with the
matrix `M` is the combination of the standard basis with the coefficients of a column of `M`. -/
theorem toEuclideanLin_single (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    Matrix.toEuclideanLin M (EuclideanSpace.single i (1 : ℝ)) =
      ∑ j, M j i • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two]

/-! ### Reparametrisations of a smooth positive face -/

/-- **An affine reparametrisation of a smooth positive face.**  Let `φ` be a smooth positive
face and let `p ↦ c + M p` be an affine map of the plane with positive determinant which maps
the plane triangle minus its vertices into itself.  A map `φ'` of the ideal triangle which is
`φ` composed with this affine map, read in barycentric coordinates, is a smooth positive
face. -/
theorem IsPositiveFace.comp_planeAffine {o : Manifold.Orientation I S} {h : finrank ℝ E' = 2}
    {φ φ' : idealTriangle → S} (hφ : IsPositiveFace o h φ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (hM : 0 < M.det)
    (hc : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      ∃ hq : planeToTriangle (planeAffine M c p) ∈ idealTriangle,
        φ' ⟨planeToTriangle p, hp⟩ = φ ⟨planeToTriangle (planeAffine M c p), hq⟩) :
    IsPositiveFace o h φ' := by
  obtain ⟨g, hgf, hgs, hgb⟩ := hφ
  have hmaps : Set.MapsTo (planeAffine M c) (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => (hc p hp).1
  refine ⟨fun p => g (planeAffine M c p), fun p hp => ?_, ?_, fun p hp => ?_⟩
  · obtain ⟨hq, e⟩ := hc p hp
    rw [e]
    exact hgf _ hq
  · exact hgs.comp (contDiff_planeAffine M c).contMDiff.contMDiffOn hmaps
  · obtain ⟨b, hb, hbo⟩ := hgb (planeAffine M c p) (hmaps hp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (planeToTriangle ⁻¹' idealTriangle) p :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) (planeAffine M c p) :=
      (hgs _ (hmaps hp)).mdifferentiableWithinAt (by simp)
    have hτd : DifferentiableAt ℝ (planeAffine M c) p :=
      (hasFDerivAt_planeAffine M c p).differentiableAt
    have hτ : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (planeAffine M c) (planeToTriangle ⁻¹' idealTriangle) p =
        (Matrix.toEuclideanLin M).toContinuousLinearMap := by
      rw [mfderivWithin_eq_fderivWithin, hτd.fderivWithin (uniqueDiffOn_planeTriangle p hp),
        (hasFDerivAt_planeAffine M c p).fderiv]
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I
        (fun p => g (planeAffine M c p)) (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
          (planeAffine M c p)).comp (Matrix.toEuclideanLin M).toContinuousLinearMap := by
      rw [← hτ]
      exact mfderivWithin_comp p hgd hτd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu
    let L : TangentSpace I (g (planeAffine M c p)) ≃ₗ[ℝ] TangentSpace I (g (planeAffine M c p)) :=
      Matrix.toLinearEquiv b M (isUnit_iff_ne_zero.2 hM.ne')
    have hL : ∀ i, L (b i) = ∑ j, M j i • b j := fun i => Matrix.toLin_self b b M i
    have key : ∀ (Φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] TangentSpace I (g (planeAffine M c p)))
        (i : Fin 2), Φ (Matrix.toEuclideanLin M (EuclideanSpace.single i (1 : ℝ))) =
          ∑ j, M j i • Φ (EuclideanSpace.single j (1 : ℝ)) := fun Φ i => by
      rw [toEuclideanLin_single, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul Φ _ _
    refine ⟨b.map L, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hL, hchain]
      exact (Finset.sum_congr rfl fun j _ => congrArg (fun v => M j i • v) (hb j)).trans
        (key _ i).symm
    · have e : (b.map L).reindex (finCongr h.symm) = (b.reindex (finCongr h.symm)).map L :=
        Basis.eq_of_apply_eq fun i => by simp
      rw [e, Basis.orientation_map, hbo]
      have : FiniteDimensional ℝ (TangentSpace I (g (planeAffine M c p))) :=
        Module.Finite.of_basis b
      refine (_root_.Orientation.map_eq_iff_det_pos _ L (Fintype.card_fin _)).2 ?_
      change 0 < LinearMap.det (Matrix.toLin b b M)
      rw [LinearMap.det_toLin]
      exact hM

/-- **A smooth positive face in an open subset.**  A map from the ideal triangle into an open
subset of a surface which is a smooth positive face of the surface is a smooth positive face of
the open subset, for the restricted orientation. -/
theorem IsPositiveFace.of_subtypeVal {o : Manifold.Orientation I S} {h : finrank ℝ E' = 2}
    {U : Opens S} {φ₀ : idealTriangle → U} (hφ : IsPositiveFace o h fun x => (φ₀ x : S)) :
    IsPositiveFace (o.restrictOpens U) h φ₀ := by
  obtain ⟨g, hg, hsm, hb⟩ := hφ
  classical
  let g₀ : EuclideanSpace ℝ (Fin 2) → U := fun p =>
    if hp : planeToTriangle p ∈ idealTriangle then φ₀ ⟨planeToTriangle p, hp⟩
    else φ₀ IdealRealization.centre
  have hg₀ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g₀ p = φ₀ ⟨planeToTriangle p, hp⟩ := fun p hp => dif_pos hp
  have hval : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, (Subtype.val ∘ g₀) p = g p :=
    fun p hp => by rw [Function.comp_apply, hg₀ p hp, hg p hp]
  have hsm₀ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g₀
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U g₀ _ p).1
      ((hsm p hp).congr (fun q hq => hval q hq) (hval p hp))
  refine ⟨g₀, hg₀, hsm₀, fun p hp => ?_⟩
  obtain ⟨β, hβ1, hβ2⟩ := hb p hp
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ g₀)
      (planeToTriangle ⁻¹' idealTriangle) p =
      (mfderiv I I (Subtype.val : U → S) (g₀ p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g₀
          (planeToTriangle ⁻¹' idealTriangle) p) :=
    mfderiv_comp_mfderivWithin p
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hsm₀ p hp).mdifferentiableWithinAt (by simp)) huniq
  have hcongr : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ g₀)
      (planeToTriangle ⁻¹' idealTriangle) p =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) p :=
    mfderivWithin_congr (fun q hq => hval q hq) (hval p hp)
  let A : TangentSpace I (g p) ≃ₗ[ℝ] TangentSpace I (g₀ p) := LinearEquiv.refl ℝ E'
  refine ⟨β.map A, fun i => ?_, ?_⟩
  · have h1 := DFunLike.congr_fun (hcongr.symm.trans hchain)
      (EuclideanSpace.single i (1 : ℝ))
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact (Basis.map_apply β A i).trans ((hβ1 i).trans h1)
  · have e1 : ((β.map A).reindex (finCongr h.symm)).orientation =
        Orientation.map (Fin (finrank ℝ E')) A
          (β.reindex (finCongr h.symm)).orientation := by
      rw [← Basis.orientation_map]
      rfl
    have e2 : Orientation.map (Fin (finrank ℝ E')) A
        (β.reindex (finCongr h.symm)).orientation =
        (β.reindex (finCongr h.symm)).orientation :=
      Manifold.Orientation.map_refl_apply _
    have e3 : (o.toFun (g p) : Orientation ℝ E' (Fin (finrank ℝ E'))) =
        o.toFun ((Subtype.val ∘ g₀) p) := by
      rw [hval p hp]
    exact e1.trans (e2.trans (hβ2.trans e3))

end Surface
