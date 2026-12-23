/-
The mirror image of a smooth ideal triangulation is smooth for the reversed orientation.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Smooth
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The mirror image of a smooth ideal triangulation

The mirror image of an ideal triangulation parametrises every face through the reflection of the
triangle that exchanges the vertices `0` and `1`, so that the sides of every face are read in the
opposite order.  Read in the plane through `Surface.planeToTriangle`, this reflection is the
affine involution `(s, t) ↦ (1 - s - t, t)`, whose linear part has determinant `-1`.  Hence the
mirror image of a triangulation that is smooth for an orientation `o` is smooth for the reversed
orientation `-o`, and conversely: the counterclockwise order of the sides of the faces is the
orientation.

## Main definitions and statements

* `Surface.planeMirror`: the reflection `(s, t) ↦ (1 - s - t, t)` of the plane.
* `Surface.IdealTriangulation.IsSmooth.of_mirror`: a triangulation whose face maps are the
  mirror images of those of a smooth triangulation is smooth for the reversed orientation.
* `Surface.IdealTriangulation.IsSmooth.mirrored`,
  `Surface.IdealTriangulation.isSmooth_mirrored_iff`: the mirror image of `T` is smooth for `-o`
  exactly when `T` is smooth for `o`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

/-- The reflection of the plane that corresponds, through `Surface.planeToTriangle`, to the
exchange of the vertices `0` and `1` of the triangle: `(s, t) ↦ (1 - s - t, t)`. -/
def planeMirror (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - p 0 - p 1, p 1]

/-- The reflection of the plane exchanges the barycentric coordinates `0` and `1`. -/
theorem planeToTriangle_planeMirror (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    planeToTriangle (planeMirror p) i = planeToTriangle p (Equiv.swap 0 1 i) := by
  fin_cases i <;> simp [planeMirror, planeToTriangle, Equiv.swap_apply_of_ne_of_ne]
  ring

/-- The reflection of the plane preserves the plane triangle minus its vertices. -/
theorem planeMirror_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeToTriangle (planeMirror p) ∈ idealTriangle := by
  have h := (IdealTriangulation.mirror ⟨planeToTriangle p, hp⟩).2
  have e : planeToTriangle (planeMirror p) =
      (IdealTriangulation.mirror ⟨planeToTriangle p, hp⟩ : Fin 3 → ℝ) := by
    funext i
    rw [planeToTriangle_planeMirror, IdealTriangulation.mirror_apply]
  rw [e]
  exact h

/-- The linear part of the reflection of the plane: `(s, t) ↦ (-s - t, t)`. -/
def planeMirrorLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0 - v 1, v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
    ring

/-- The reflection of the plane is affine, with linear part `Surface.planeMirrorLinear`. -/
theorem planeMirror_eq (p : EuclideanSpace ℝ (Fin 2)) :
    planeMirror p = !₂[1, 0] + planeMirrorLinear.toContinuousLinearMap p := by
  ext i
  fin_cases i <;> simp [planeMirror, planeMirrorLinear]
  ring

/-- The differential of the reflection of the plane is its linear part. -/
theorem hasFDerivAt_planeMirror (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt planeMirror planeMirrorLinear.toContinuousLinearMap p := by
  have h : planeMirror = fun p => !₂[1, 0] + planeMirrorLinear.toContinuousLinearMap p :=
    funext planeMirror_eq
  rw [h]
  exact (planeMirrorLinear.toContinuousLinearMap.hasFDerivAt).const_add _

/-- The reflection of the plane is smooth. -/
theorem contDiff_planeMirror : ContDiff ℝ ∞ planeMirror := by
  have h : planeMirror = fun p => !₂[1, 0] + planeMirrorLinear.toContinuousLinearMap p :=
    funext planeMirror_eq
  rw [h]
  exact contDiff_const.add planeMirrorLinear.toContinuousLinearMap.contDiff

namespace IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Mirror images reverse the orientation.**  Let `T` be an ideal triangulation that is smooth
for the orientation `o`.  An ideal triangulation `T'` whose face maps are those of `T` composed
with the reflection of the triangle that exchanges the vertices `0` and `1` is smooth for every
orientation `o'` that is opposite to `o` at every point. -/
theorem IsSmooth.of_mirror {o o' : Manifold.Orientation I S} {T T' : IdealTriangulation S F E}
    (hT : ∀ f x, T'.faceMap f x = T.faceMap f (mirror x)) (ho : ∀ x, o'.toFun x = -o.toFun x)
    (h : T.IsSmooth I o) : T'.IsSmooth I o' := by
  obtain ⟨hfin, hg⟩ := h
  refine ⟨hfin, fun f => ?_⟩
  obtain ⟨g, hgf, hgs, hgb⟩ := hg f
  have hmaps : Set.MapsTo planeMirror (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => planeMirror_mem hp
  refine ⟨fun p => g (planeMirror p), fun p hp => ?_, ?_, fun p hp => ?_⟩
  · change g (planeMirror p) = _
    rw [hgf (planeMirror p) (planeMirror_mem hp), hT]
    congr 1
    apply Subtype.ext
    funext i
    rw [mirror_apply]
    exact planeToTriangle_planeMirror p i
  · exact hgs.comp contDiff_planeMirror.contMDiff.contMDiffOn hmaps
  · obtain ⟨b, hb, hbo⟩ := hgb (planeMirror p) (hmaps hp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (planeToTriangle ⁻¹' idealTriangle) p :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) (planeMirror p) :=
      (hgs _ (hmaps hp)).mdifferentiableWithinAt (by simp)
    have hτd : DifferentiableAt ℝ planeMirror p := (hasFDerivAt_planeMirror p).differentiableAt
    have hτ : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        planeMirror (planeToTriangle ⁻¹' idealTriangle) p =
        planeMirrorLinear.toContinuousLinearMap := by
      rw [mfderivWithin_eq_fderivWithin, hτd.fderivWithin (uniqueDiffOn_planeTriangle p hp),
        (hasFDerivAt_planeMirror p).fderiv]
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun p => g (planeMirror p))
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
          (planeMirror p)).comp planeMirrorLinear.toContinuousLinearMap := by
      rw [← hτ]
      exact mfderivWithin_comp p hgd hτd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 0, 1]
    have hM : M.det = -1 := by simp [M, Matrix.det_fin_two_of]
    let L : TangentSpace I (g (planeMirror p)) ≃ₗ[ℝ] TangentSpace I (g (planeMirror p)) :=
      Matrix.toLinearEquiv b M (by rw [hM]; exact isUnit_one.neg)
    have hL : ∀ i, L (b i) = ∑ j, M j i • b j := fun i => Matrix.toLin_self b b M i
    have e0 : planeMirrorLinear (EuclideanSpace.single 0 (1 : ℝ)) =
        -EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [planeMirrorLinear]
    have e1 : planeMirrorLinear (EuclideanSpace.single 1 (1 : ℝ)) =
        -EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [planeMirrorLinear]
    have key : ∀ Φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] TangentSpace I (g (planeMirror p)),
        Φ (planeMirrorLinear (EuclideanSpace.single 0 (1 : ℝ))) =
          -Φ (EuclideanSpace.single 0 (1 : ℝ)) ∧
        Φ (planeMirrorLinear (EuclideanSpace.single 1 (1 : ℝ))) =
          -Φ (EuclideanSpace.single 0 (1 : ℝ)) + Φ (EuclideanSpace.single 1 (1 : ℝ)) :=
      fun Φ => ⟨by rw [e0, map_neg], by rw [e1, map_add, map_neg]⟩
    obtain ⟨k0, k1⟩ := key (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
      (planeToTriangle ⁻¹' idealTriangle) (planeMirror p))
    refine ⟨b.map L, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hL, hchain, Fin.sum_univ_two]
      fin_cases i
      · have h0 : M 0 0 • b 0 + M 1 0 • b 1 = -b 0 := by simp [M]
        exact h0.trans ((congrArg Neg.neg (hb 0)).trans k0.symm)
      · have h1 : M 0 1 • b 0 + M 1 1 • b 1 = -b 0 + b 1 := by simp [M]
        exact h1.trans ((congrArg₂ (fun u v => -u + v) (hb 0) (hb 1)).trans k1.symm)
    · have e : (b.map L).reindex (finCongr hfin.symm) =
          (b.reindex (finCongr hfin.symm)).map L :=
        Basis.eq_of_apply_eq fun i => by simp
      rw [e, Basis.orientation_map, hbo, ho]
      refine (_root_.Orientation.map_eq_neg_iff_det_neg _ L (Fintype.card_fin _)).2 ?_
      change LinearMap.det (Matrix.toLin b b M) < 0
      rw [LinearMap.det_toLin, hM]
      norm_num

/-- The mirror image of an ideal triangulation that is smooth for the orientation `o` is smooth
for the reversed orientation `-o`: reading the sides of every face in the opposite order
reverses the orientation. -/
theorem IsSmooth.mirrored {o : Manifold.Orientation I S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth I o) : T.mirrored.IsSmooth I (-o) :=
  h.of_mirror (fun _ _ => rfl) fun _ => rfl

/-- The mirror image of an ideal triangulation is smooth for the reversed orientation `-o`
exactly when the triangulation is smooth for `o`: the counterclockwise order of the sides of the
faces is the orientation. -/
theorem isSmooth_mirrored_iff {o : Manifold.Orientation I S} {T : IdealTriangulation S F E} :
    T.mirrored.IsSmooth I (-o) ↔ T.IsSmooth I o :=
  ⟨fun h => h.of_mirror (fun f x => by rw [mirrored_faceMap, mirror_mirror])
    fun x => (neg_neg (o.toFun x)).symm, IsSmooth.mirrored⟩

end IdealTriangulation

end Surface
