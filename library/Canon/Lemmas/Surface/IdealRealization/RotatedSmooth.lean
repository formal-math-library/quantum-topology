/-
Rotating the faces of a smooth ideal triangulation keeps it smooth for the same orientation.
-/
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth

/-!
# Rotating the faces of an ideal triangulation

An ideal triangulation numbers the sides of each face `0, 1, 2`.  Only the cyclic order of the
sides has a meaning: the rotation of the triangle that sends the vertex `k` to the vertex `k + 1`
gives another parametrisation of every face, with the side `k + 1` of the old one as its side
`k`, and with the same edges.  Read in the plane through `Surface.planeToTriangle`, this rotation
is the affine map `(s, t) ↦ (1 - s - t, s)`, whose linear part has determinant `1`.  Hence the
rotated triangulation is smooth for an orientation exactly when the triangulation is: which
vertex of a face is called `0` does not matter.

## Main definitions and statements

* `Surface.IdealTriangulation.rotate`: the rotation of the ideal triangle, `x ↦ x ∘ (· + 2)`.
* `Surface.IdealTriangulation.rotated`: the triangulation with every face parametrised through
  the rotation.
* `Surface.planeRotate`: the affine map `(s, t) ↦ (1 - s - t, s)` of the plane.
* `Surface.IdealTriangulation.IsSmooth.of_rotate`,
  `Surface.IdealTriangulation.isSmooth_rotated_iff`: rotating the faces keeps smoothness and
  the orientation.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The rotation of the ideal triangle which sends the vertex `k` to the vertex `k + 1`, and so
the side `k` to the side `k + 1`: the point with coordinates `(x 0, x 1, x 2)` goes to the point
with coordinates `(x 2, x 0, x 1)`. -/
def rotate : idealTriangle ≃ₜ idealTriangle where
  toFun x := ⟨fun i => (x : Fin 3 → ℝ) (i + 2), by
    obtain ⟨⟨h0, hs⟩, h1⟩ := x.2
    refine ⟨⟨fun i => h0 _, ?_⟩, fun i => h1 _⟩
    rw [← hs]
    exact Equiv.sum_comp (Equiv.addRight (2 : Fin 3)) (x : Fin 3 → ℝ)⟩
  invFun x := ⟨fun i => (x : Fin 3 → ℝ) (i + 1), by
    obtain ⟨⟨h0, hs⟩, h1⟩ := x.2
    refine ⟨⟨fun i => h0 _, ?_⟩, fun i => h1 _⟩
    rw [← hs]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (x : Fin 3 → ℝ)⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change (x : Fin 3 → ℝ) (i + 1 + 2) = (x : Fin 3 → ℝ) i
    have e : i + 1 + 2 = i := by fin_cases i <;> rfl
    rw [e]
  right_inv x := by
    apply Subtype.ext
    funext i
    change (x : Fin 3 → ℝ) (i + 2 + 1) = (x : Fin 3 → ℝ) i
    have e : i + 2 + 1 = i := by fin_cases i <;> rfl
    rw [e]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply _).comp continuous_subtype_val

/-- The coordinates of the image of a point under the rotation. -/
@[simp]
theorem rotate_apply (x : idealTriangle) (i : Fin 3) :
    (rotate x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (i + 2) :=
  rfl

/-- The coordinates of the image of a point under the inverse rotation. -/
@[simp]
theorem rotate_symm_apply (x : idealTriangle) (i : Fin 3) :
    (rotate.symm x : Fin 3 → ℝ) i = (x : Fin 3 → ℝ) (i + 1) :=
  rfl

/-- The rotation has order three. -/
theorem rotate_rotate_rotate (x : idealTriangle) : rotate (rotate (rotate x)) = x := by
  apply Subtype.ext
  funext i
  change (x : Fin 3 → ℝ) (i + 2 + 2 + 2) = (x : Fin 3 → ℝ) i
  have e : i + 2 + 2 + 2 = i := by fin_cases i <;> rfl
  rw [e]

/-- Points glued for the labelling with the sides of every triangle shifted by one are sent by
the rotation to points glued for the labelling itself. -/
theorem _root_.Surface.SideGlued.shiftSides_rotate {side : F → Fin 3 → E}
    {p q : (_ : F) × idealTriangle} (h : SideGlued (fun f k => side f (k + 1)) p q) :
    SideGlued side ⟨p.1, rotate p.2⟩ ⟨q.1, rotate q.2⟩ := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  have e1 : ∀ k : Fin 3, k + 1 + 2 + 2 = k + 2 := by decide
  have e2 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have e3 : ∀ k : Fin 3, k + 1 + 1 + 2 = k + 1 := by decide
  refine ⟨k + 1, l + 1, fun e => hne ?_, hs, ?_, ?_, ?_, ?_⟩
  · simp only [Prod.mk.injEq, add_left_inj] at e ⊢
    exact e
  · show (rotate p.2 : Fin 3 → ℝ) (k + 1 + 2) = 0
    rw [rotate_apply, e1]
    exact hp
  · show (rotate q.2 : Fin 3 → ℝ) (l + 1 + 2) = 0
    rw [rotate_apply, e1]
    exact hq
  · show (rotate q.2 : Fin 3 → ℝ) (l + 1) = (rotate p.2 : Fin 3 → ℝ) (k + 1 + 1)
    rw [rotate_apply, rotate_apply, e2, e3]
    exact h1
  · show (rotate q.2 : Fin 3 → ℝ) (l + 1 + 1) = (rotate p.2 : Fin 3 → ℝ) (k + 1)
    rw [rotate_apply, rotate_apply, e3, e2]
    exact h2

/-- Points glued for a labelling are sent by the inverse rotation to points glued for the
labelling with the sides of every triangle shifted by one. -/
theorem _root_.Surface.SideGlued.rotate_symm_shiftSides {side : F → Fin 3 → E}
    {p q : (_ : F) × idealTriangle} (h : SideGlued side p q) :
    SideGlued (fun f k => side f (k + 1)) ⟨p.1, rotate.symm p.2⟩ ⟨q.1, rotate.symm q.2⟩ := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  have e0 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have e1 : ∀ k : Fin 3, k + 2 + 2 + 1 = k + 2 := by decide
  have e3 : ∀ k : Fin 3, k + 2 + 1 + 1 = k + 1 := by decide
  refine ⟨k + 2, l + 2, fun e => hne ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Prod.mk.injEq, add_left_inj] at e ⊢
    exact e
  · show side p.1 (k + 2 + 1) = side q.1 (l + 2 + 1)
    rw [e0, e0]
    exact hs
  · show (rotate.symm p.2 : Fin 3 → ℝ) (k + 2 + 2) = 0
    rw [rotate_symm_apply, e1]
    exact hp
  · show (rotate.symm q.2 : Fin 3 → ℝ) (l + 2 + 2) = 0
    rw [rotate_symm_apply, e1]
    exact hq
  · show (rotate.symm q.2 : Fin 3 → ℝ) (l + 2) = (rotate.symm p.2 : Fin 3 → ℝ) (k + 2 + 1)
    rw [rotate_symm_apply, rotate_symm_apply, e0, e3]
    exact h1
  · show (rotate.symm q.2 : Fin 3 → ℝ) (l + 2 + 1) = (rotate.symm p.2 : Fin 3 → ℝ) (k + 2)
    rw [rotate_symm_apply, rotate_symm_apply, e3, e0]
    exact h2

/-- Shifting the numbering of the sides of every triangle by one does not change the glued
space: the point `x` of the triangle `f` goes to the image of `x` under the rotation, in the
triangle `f`. -/
def _root_.Surface.IdealRealization.shiftSidesHomeomorph (side : F → Fin 3 → E) :
    IdealRealization (fun f k => side f (k + 1)) ≃ₜ IdealRealization side where
  toFun := IdealRealization.lift (fun f x => IdealRealization.mk side f (rotate x))
    fun _ _ h => Quot.sound h.shiftSides_rotate
  invFun := IdealRealization.lift
    (fun f x => IdealRealization.mk (fun f k => side f (k + 1)) f (rotate.symm x))
    fun _ _ h => Quot.sound h.rotate_symm_shiftSides
  left_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk _ f (rotate.symm (rotate x)) = IdealRealization.mk _ f x
    rw [Homeomorph.symm_apply_apply]
  right_inv := by
    rintro ⟨f, x⟩
    change IdealRealization.mk _ f (rotate (rotate.symm x)) = IdealRealization.mk _ f x
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk side f).comp rotate.continuous
  continuous_invFun := IdealRealization.continuous_lift _ fun f =>
    (IdealRealization.continuous_mk _ f).comp rotate.symm.continuous

/-- The ideal triangulation with every face parametrised through the rotation of the triangle:
its side `k` of a face is the side `k + 1` of that face of `T`.  The faces and the edges are the
same subsets of the surface, and the cyclic order of the sides of every face is the same. -/
def rotated : IdealTriangulation S F E where
  side f k := T.side f (k + 1)
  finite_faces := T.finite_faces
  side_surjective e := by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    refine ⟨f, k + 2, ?_⟩
    have e0 : k + 2 + 1 = k := by fin_cases k <;> rfl
    rw [e0]
    exact h
  side_le_two p q r hpq hqr := by
    have key : ∀ a b : F × Fin 3, ((a.1, a.2 + 1) : F × Fin 3) = (b.1, b.2 + 1) → a = b := by
      intro a b hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      exact Prod.ext h1 (add_right_cancel h2)
    exact (T.side_le_two (p.1, p.2 + 1) (q.1, q.2 + 1) (r.1, r.2 + 1) hpq hqr).imp (key p q)
      (Or.imp (key q r) (key p r))
  toHomeomorph := (IdealRealization.shiftSidesHomeomorph T.side).trans T.toHomeomorph

/-- The sides of the rotated triangulation. -/
@[simp]
theorem rotated_side (f : F) (k : Fin 3) : T.rotated.side f k = T.side f (k + 1) :=
  rfl

/-- The face maps of the rotated triangulation. -/
@[simp]
theorem rotated_faceMap (f : F) (x : idealTriangle) :
    T.rotated.faceMap f x = T.faceMap f (rotate x) :=
  rfl

/-- The rotated triangulation has the same faces, as subsets of the surface. -/
theorem rotated_faceSet (f : F) : T.rotated.faceSet f = T.faceSet f := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rotate x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨rotate.symm x, by rw [rotated_faceMap, Homeomorph.apply_symm_apply]⟩

/-- The rotated triangulation has the same edges, as subsets of the surface. -/
theorem rotated_edgeSet (e : E) : T.rotated.edgeSet e = T.edgeSet e := by
  have e0 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have e1 : ∀ k : Fin 3, k + 1 + 2 + 2 = k + 2 := by decide
  have e2 : ∀ k : Fin 3, k + 2 + 2 + 1 = k + 2 := by decide
  ext s
  constructor
  · rintro ⟨f, k, x, he, hx, rfl⟩
    exact ⟨f, k + 1, rotate x, he, by rw [rotate_apply, e1]; exact hx, rfl⟩
  · rintro ⟨f, k, x, he, hx, rfl⟩
    refine ⟨f, k + 2, rotate.symm x, by rw [rotated_side, e0]; exact he, ?_, ?_⟩
    · rw [rotate_symm_apply, e2]
      exact hx
    · rw [rotated_faceMap, Homeomorph.apply_symm_apply]

end IdealTriangulation

/-- The affine map of the plane that corresponds, through `Surface.planeToTriangle`, to the
rotation of the triangle sending the vertex `k` to the vertex `k + 1`:
`(s, t) ↦ (1 - s - t, s)`. -/
def planeRotate (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - p 0 - p 1, p 0]

/-- The map `Surface.planeRotate` shifts the barycentric coordinates by two places. -/
theorem planeToTriangle_planeRotate (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    planeToTriangle (planeRotate p) i = planeToTriangle p (i + 2) := by
  fin_cases i <;> simp [planeRotate, planeToTriangle]
  ring

/-- The map `Surface.planeRotate` preserves the plane triangle minus its vertices. -/
theorem planeRotate_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    planeToTriangle (planeRotate p) ∈ idealTriangle := by
  have h := (IdealTriangulation.rotate ⟨planeToTriangle p, hp⟩).2
  have e : planeToTriangle (planeRotate p) =
      (IdealTriangulation.rotate ⟨planeToTriangle p, hp⟩ : Fin 3 → ℝ) := by
    funext i
    rw [planeToTriangle_planeRotate, IdealTriangulation.rotate_apply]
  rw [e]
  exact h

/-- The linear part of `Surface.planeRotate`: `(s, t) ↦ (-s - t, s)`. -/
def planeRotateLinear : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0 - v 1, v 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp
    ring

/-- The map `Surface.planeRotate` is affine, with linear part `Surface.planeRotateLinear`. -/
theorem planeRotate_eq (p : EuclideanSpace ℝ (Fin 2)) :
    planeRotate p = !₂[1, 0] + planeRotateLinear.toContinuousLinearMap p := by
  ext i
  fin_cases i <;> simp [planeRotate, planeRotateLinear]
  ring

/-- The differential of `Surface.planeRotate` is its linear part. -/
theorem hasFDerivAt_planeRotate (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt planeRotate planeRotateLinear.toContinuousLinearMap p := by
  have h : planeRotate = fun p => !₂[1, 0] + planeRotateLinear.toContinuousLinearMap p :=
    funext planeRotate_eq
  rw [h]
  exact (planeRotateLinear.toContinuousLinearMap.hasFDerivAt).const_add _

/-- The map `Surface.planeRotate` is smooth. -/
theorem contDiff_planeRotate : ContDiff ℝ ∞ planeRotate := by
  have h : planeRotate = fun p => !₂[1, 0] + planeRotateLinear.toContinuousLinearMap p :=
    funext planeRotate_eq
  rw [h]
  exact contDiff_const.add planeRotateLinear.toContinuousLinearMap.contDiff

namespace IdealTriangulation

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Rotating the faces keeps the orientation.**  Let `T` be an ideal triangulation that is
smooth for the orientation `o`.  An ideal triangulation `T'` whose face maps are those of `T`
composed with the rotation of the triangle that sends the vertex `k` to the vertex `k + 1` is
smooth for the same orientation. -/
theorem IsSmooth.of_rotate {o : Manifold.Orientation I S} {T T' : IdealTriangulation S F E}
    (hT : ∀ f x, T'.faceMap f x = T.faceMap f (rotate x)) (h : T.IsSmooth I o) :
    T'.IsSmooth I o := by
  obtain ⟨hfin, hg⟩ := h
  refine ⟨hfin, fun f => ?_⟩
  obtain ⟨g, hgf, hgs, hgb⟩ := hg f
  have hmaps : Set.MapsTo planeRotate (planeToTriangle ⁻¹' idealTriangle)
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp => planeRotate_mem hp
  refine ⟨fun p => g (planeRotate p), fun p hp => ?_, ?_, fun p hp => ?_⟩
  · change g (planeRotate p) = _
    rw [hgf (planeRotate p) (planeRotate_mem hp), hT]
    congr 1
    apply Subtype.ext
    funext i
    rw [rotate_apply]
    exact planeToTriangle_planeRotate p i
  · exact hgs.comp contDiff_planeRotate.contMDiff.contMDiffOn hmaps
  · obtain ⟨b, hb, hbo⟩ := hgb (planeRotate p) (hmaps hp)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (planeToTriangle ⁻¹' idealTriangle) p :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
    have hgd : MDifferentiableWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) (planeRotate p) :=
      (hgs _ (hmaps hp)).mdifferentiableWithinAt (by simp)
    have hτd : DifferentiableAt ℝ planeRotate p := (hasFDerivAt_planeRotate p).differentiableAt
    have hτ : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        planeRotate (planeToTriangle ⁻¹' idealTriangle) p =
        planeRotateLinear.toContinuousLinearMap := by
      rw [mfderivWithin_eq_fderivWithin, hτd.fderivWithin (uniqueDiffOn_planeTriangle p hp),
        (hasFDerivAt_planeRotate p).fderiv]
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (fun p => g (planeRotate p))
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle)
          (planeRotate p)).comp planeRotateLinear.toContinuousLinearMap := by
      rw [← hτ]
      exact mfderivWithin_comp p hgd hτd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; 1, 0]
    have hM : M.det = 1 := by simp [M, Matrix.det_fin_two_of]
    let L : TangentSpace I (g (planeRotate p)) ≃ₗ[ℝ] TangentSpace I (g (planeRotate p)) :=
      Matrix.toLinearEquiv b M (by rw [hM]; exact isUnit_one)
    have hL : ∀ i, L (b i) = ∑ j, M j i • b j := fun i => Matrix.toLin_self b b M i
    have e0 : planeRotateLinear (EuclideanSpace.single 0 (1 : ℝ)) =
        -EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [planeRotateLinear]
    have e1 : planeRotateLinear (EuclideanSpace.single 1 (1 : ℝ)) =
        -EuclideanSpace.single 0 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [planeRotateLinear]
    have key : ∀ Φ : EuclideanSpace ℝ (Fin 2) →L[ℝ] TangentSpace I (g (planeRotate p)),
        Φ (planeRotateLinear (EuclideanSpace.single 0 (1 : ℝ))) =
          -Φ (EuclideanSpace.single 0 (1 : ℝ)) + Φ (EuclideanSpace.single 1 (1 : ℝ)) ∧
        Φ (planeRotateLinear (EuclideanSpace.single 1 (1 : ℝ))) =
          -Φ (EuclideanSpace.single 0 (1 : ℝ)) :=
      fun Φ => ⟨by rw [e0, map_add, map_neg], by rw [e1, map_neg]⟩
    obtain ⟨k0, k1⟩ := key (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
      (planeToTriangle ⁻¹' idealTriangle) (planeRotate p))
    refine ⟨b.map L, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hL, hchain, Fin.sum_univ_two]
      fin_cases i
      · have h0 : M 0 0 • b 0 + M 1 0 • b 1 = -b 0 + b 1 := by simp [M]
        exact h0.trans ((congrArg₂ (fun u v => -u + v) (hb 0) (hb 1)).trans k0.symm)
      · have h1 : M 0 1 • b 0 + M 1 1 • b 1 = -b 0 := by simp [M]
        exact h1.trans ((congrArg Neg.neg (hb 0)).trans k1.symm)
    · have e : (b.map L).reindex (finCongr hfin.symm) =
          (b.reindex (finCongr hfin.symm)).map L :=
        Basis.eq_of_apply_eq fun i => by simp
      rw [e, Basis.orientation_map, hbo]
      have : FiniteDimensional ℝ (TangentSpace I (g (planeRotate p))) := Module.Finite.of_basis b
      refine (_root_.Orientation.map_eq_iff_det_pos _ L (Fintype.card_fin _)).2 ?_
      change 0 < LinearMap.det (Matrix.toLin b b M)
      rw [LinearMap.det_toLin, hM]
      norm_num

/-- The rotated triangulation of an ideal triangulation that is smooth for the orientation `o`
is smooth for `o`. -/
theorem IsSmooth.rotated {o : Manifold.Orientation I S} {T : IdealTriangulation S F E}
    (h : T.IsSmooth I o) : T.rotated.IsSmooth I o :=
  h.of_rotate fun _ _ => rfl

/-- The rotated triangulation is smooth for an orientation exactly when the triangulation is:
the choice of the vertex numbered `0` in each face does not matter. -/
theorem isSmooth_rotated_iff {o : Manifold.Orientation I S} {T : IdealTriangulation S F E} :
    T.rotated.IsSmooth I o ↔ T.IsSmooth I o := by
  refine ⟨fun h => ?_, IsSmooth.rotated⟩
  have h2 : T.rotated.rotated.IsSmooth I o := h.rotated
  exact h2.of_rotate fun f x => by
    change T.faceMap f x = T.faceMap f (rotate (rotate (rotate x)))
    rw [rotate_rotate_rotate]

end IdealTriangulation

end Surface
