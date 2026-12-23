/-
The disc with three marked points as a smooth ideal triangle.
-/
import Canon.Bridge.Proofs.Manifold.PuncturedOrientation
import Canon.Lemmas.Links5.Proofs.QuantumTrace.Assembly
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons

/-!
# The disc with three marked points as a smooth ideal triangle

## Main results

* `Links5.contMDiffWithinAt_clamp`: smooth maps of the plane with values in the disc.
* `Links5.exists_isSmooth_trianglePoints`: the ideal triangle.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Canon Canon.SmoothDisc

/-- A map into the disc given by a smooth map of the plane with values in the disc on a set is
smooth within this set. -/
theorem contMDiffWithinAt_clamp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {φ : X → EuclideanSpace ℝ (Fin 2)} {s : Set X} {x : X} (hx : x ∈ s)
    (hφ : ContDiffAt ℝ ∞ φ x) (hle : ∀ y ∈ s, ‖φ y‖ ≤ 1) :
    ContMDiffWithinAt 𝓘(ℝ, X) (𝓡∂ 2) ∞ (fun y => clamp (φ y)) s x ∧
      HasMFDerivWithinAt 𝓘(ℝ, X) (𝓡∂ 2) (fun y => clamp (φ y)) s x
        ((chartJac (clamp (φ x))).comp (fderiv ℝ φ x)) := by
  have hv : ∀ y ∈ s, (clamp (φ y)).val = φ y := fun y hy => val_clamp (hle y hy)
  have hc : ContinuousWithinAt (fun y => clamp (φ y)) s x :=
    (continuous_clamp.continuousAt.comp hφ.continuousAt).continuousWithinAt
  have he : extChartAt (𝓡∂ 2) (clamp (φ x)) ∘ (fun y => clamp (φ y)) =ᶠ[𝓝[s] x]
      chartFun (chartIndex (clamp (φ x))) ∘ φ := by
    filter_upwards [(continuous_val.continuousAt.comp_continuousWithinAt
        hc).preimage_mem_nhdsWithin
        ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex (clamp (φ x)))),
      self_mem_nhdsWithin] with u hu hu'
    exact (coe_extChartAt hu).trans (congrArg _ (hv u hu'))
  have hJ : ContDiffAt ℝ ∞ (chartFun (chartIndex (clamp (φ x)))) (φ x) := by
    have h := contDiffAt_chartFun (n := ∞) (mem_chartDomain_chartIndex (clamp (φ x)))
    rwa [hv x hx] at h
  refine ⟨contMDiffWithinAt_iff_target.2 ⟨hc, ?_⟩, hc, ?_⟩
  · exact ((hJ.comp x hφ).contMDiffAt.contMDiffWithinAt).congr_of_eventuallyEq he
      (he.self_of_nhdsWithin hx)
  · have hJ' : HasFDerivAt (chartFun (chartIndex (clamp (φ x)))) (chartJac (clamp (φ x)))
        (φ x) := by
      rw [chartJac, hv x hx]
      exact (hJ.differentiableAt (by simp)).hasFDerivAt
    have h := (hJ'.comp x (hφ.differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt (s := s)
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
      Function.comp_id, id_eq]
    exact h.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)

/-- Bounds for the coordinates of a point of the plane triangle off its vertices. -/
theorem facePath_bounds {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Surface.planeToTriangle v ∈ Surface.idealTriangle) :
    faceX v ^ 2 < 1 ∧ 0 < v 1 + 4 * v 0 * (1 - v 0 - v 1) ∧
      0 < 2 * v 1 * (1 - v 1) + 4 * v 0 * (1 - v 0 - v 1) := by
  have h0 := Surface.idealTriangle_nonneg hv 0
  have h1 := Surface.idealTriangle_nonneg hv 1
  have h2 := Surface.idealTriangle_nonneg hv 2
  have l0 := Surface.idealTriangle_lt_one hv 0
  have l1 := Surface.idealTriangle_lt_one hv 1
  have l2 := Surface.idealTriangle_lt_one hv 2
  simp only [Surface.planeToTriangle_apply_zero, Surface.planeToTriangle_apply_one,
    Surface.planeToTriangle_apply_two] at h0 h1 h2 l0 l1 l2
  have hp : 0 ≤ v 0 * (1 - v 0 - v 1) := mul_nonneg h1 h0
  have key : 0 < v 1 ∨ 0 < v 0 * (1 - v 0 - v 1) := by
    rcases h2.eq_or_lt with h | h
    · exact .inr (mul_pos (by linarith) (by linarith))
    · exact .inl h
  refine ⟨?_, ?_, ?_⟩
  · rw [faceX]
    rcases key with h | h
    · nlinarith [mul_pos h (show 0 < 2 - v 1 by linarith)]
    · nlinarith [mul_nonneg h2 (show 0 ≤ 2 - v 1 by linarith)]
  · rcases key with h | h <;> linarith
  · rcases key with h | h
    · nlinarith [mul_pos h (show 0 < 1 - v 1 by linarith)]
    · nlinarith [mul_nonneg h2 (show 0 ≤ 1 - v 1 by linarith)]

/-- The characteristic map of the disc with three marked points is smooth up to the sides, with
positive Jacobian. -/
theorem facePath_smooth {v : EuclideanSpace ℝ (Fin 2)}
    (hv : Surface.planeToTriangle v ∈ Surface.idealTriangle) :
    ContDiffAt ℝ ∞ (facePath 0 2 (-1)) v ∧
      0 < cross (fderiv ℝ (facePath 0 2 (-1)) v (EuclideanSpace.single 0 1))
        (fderiv ℝ (facePath 0 2 (-1)) v (EuclideanSpace.single 1 1)) := by
  obtain ⟨hX, hD, hN⟩ := facePath_bounds hv
  set D : ℝ := v 1 + 4 * v 0 * (1 - v 0 - v 1) with hDdef
  set C : ℝ := √(1 - faceX v ^ 2) with hC
  have hCpos : 0 < C := Real.sqrt_pos.2 (by linarith)
  have h₀ : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  have hturn : ∀ w, turn 0 w = w := fun w => plane_ext
    (by simp [turn, planeTurn_apply, turnCos, turnSin])
    (by simp [turn, planeTurn_apply, turnCos, turnSin])
  have hpath : facePath 0 2 (-1) = fun w => planePoint (faceX w)
      (√(1 - faceX w ^ 2) * (2 * faceParam w + -1)) := funext fun w => hturn _
  have hsm : ContDiffAt ℝ ∞ (facePath 0 2 (-1)) v := by
    rw [hpath]
    have hXs : ContDiffAt ℝ ∞ faceX v := ((contDiffAt_const.mul h₀).add h₁).sub contDiffAt_const
    exact contDiffAt_planePoint hXs (((contDiffAt_const.sub (hXs.pow 2)).sqrt
      (by linarith)).mul ((contDiffAt_const.mul (h₁.div (h₁.add ((contDiffAt_const.mul h₀).mul
        ((contDiffAt_const.sub h₀).sub h₁))) hD.ne')).add contDiffAt_const))
  refine ⟨hsm, ?_⟩
  set L := fderiv ℝ (facePath 0 2 (-1)) v
  have hL := (hsm.differentiableAt (by simp)).hasFDerivAt
  -- the first coordinate is linear
  have p₀ : ∀ w, L w 0 = 2 * w 0 + w 1 := fun w => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v hL).unique
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul 2).add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).sub_const 1 |>.congr_of_eventuallyEq
        (.of_forall fun w => by simp [hpath, faceX]))
    simpa using DFunLike.congr_fun h w
  -- the second coordinate grows on the lines on which the first is constant
  set d : EuclideanSpace ℝ (Fin 2) := planePoint (-1 / 2) 1
  have hline : HasDerivAt (fun t : ℝ => v + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add v
  have hL' : HasFDerivAt (facePath 0 2 (-1)) L (v + (0 : ℝ) • d) := by simpa using hL
  have hder := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hL'.comp_hasDerivAt (0 : ℝ) hline)
  have hfun : ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ∘ facePath 0 2 (-1) ∘
      fun t : ℝ => v + t • d) = fun t : ℝ => C * (2 * ((v 1 + t) / ((v 1 + t) +
        4 * (v 0 - t / 2) * (1 - v 0 - v 1 - t / 2))) + -1) := by
    funext t
    have hXt : faceX (v + t • d) = faceX v := by
      simp [faceX, d]
      ring
    simp only [hpath, Function.comp_apply, PiLp.proj_apply, planePoint_one, hXt, ← hC, faceParam]
    simp [d]
    ring_nf
    simp
  have hb : HasDerivAt (fun t : ℝ => v 1 + t) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add (v 1)
  have hq : HasDerivAt (fun t : ℝ => (v 1 + t) + 4 * (v 0 - t / 2) * (1 - v 0 - v 1 - t / 2))
      (2 * v 1 - 1) 0 := by
    have ht : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := (hasDerivAt_id' (0 : ℝ)).div_const 2
    refine (hb.add (((ht.const_sub (v 0)).const_mul 4).mul
      (ht.const_sub (1 - v 0 - v 1)))).congr_deriv ?_
    simp
    ring
  have hval : v 1 + 0 + 4 * (v 0 - 0 / 2) * (1 - v 0 - v 1 - 0 / 2) = D := by
    rw [hDdef]; ring
  have hu := ((((hb.div hq (hval ▸ hD.ne')).const_mul 2).add_const (-1)).const_mul C)
  rw [hfun] at hder
  have hd₁ : L d 1 = C * (2 * ((2 * v 1 * (1 - v 1) + 4 * v 0 * (1 - v 0 - v 1)) / D ^ 2)) := by
    refine (hder.unique hu).trans ?_
    rw [hval, hDdef]
    ring
  have hpos : 0 < L d 1 := by
    rw [hd₁]
    positivity
  have he : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) =
      d + (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := plane_ext (by simp [d]; norm_num) (by simp [d])
  rw [he, map_add, map_smul]
  simp [cross, p₀, d] at hpos ⊢
  linarith

/-- The images of the standard basis under a linear map of positive determinant are a positive
basis. -/
theorem exists_basis_of_cross_pos {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : 0 < cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))) :
    ∃ b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, b i = L (EuclideanSpace.single i 1)) ∧
      (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
        euclideanOrientation 2 := by
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    fun h => by
      have := cross_map (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      rw [h, zero_mul] at this
      exact hL.ne' this
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (LinearMap.equivOfDetNeZero _ hdet)
  have hb : ∀ i, b i = L (EuclideanSpace.single i 1) := fun i => by simp [b]
  refine ⟨b, hb, ((isPositiveFrame_basis_iff _ _).1 ?_).symm⟩
  convert (isPositiveFrame_euclideanOrientation _ _).2 hL using 1
  funext i
  rw [Basis.reindex_apply, hb]
  simp only [finCongr_symm, finCongr_apply]
  generalize Fin.cast _ i = j
  fin_cases j <;> rfl

/-- The characteristic map of the disc with three marked points is smooth up to the sides, immersed
and positively oriented. -/
theorem isPositiveFace_trianglePoints :
    Surface.IsPositiveFace (Manifold.Orientation.ofOther (discSurface trianglePoints).orientation)
      finrank_euclideanSpace_fin
      fun x => (clamp (facePath 0 2 (-1) (Surface.triangleToPlane x)) :
        (discSurface trianglePoints).carrier) := by
  have hle : ∀ p ∈ Surface.planeToTriangle ⁻¹' Surface.idealTriangle,
      ‖facePath 0 2 (-1) p‖ ≤ 1 := fun p hp =>
    norm_facePath_le two_pos le_rfl (by norm_num) (Surface.mem_stdTriangle_of_mem hp)
  refine ⟨fun p => clamp (facePath 0 2 (-1) p), fun p hp => congrArg (fun v =>
    clamp (facePath 0 2 (-1) v)) (Surface.triangleToPlane_planeToTriangle p).symm, fun p hp => ?_,
    fun p hp => ?_⟩
  · exact (contMDiffWithinAt_clamp hp (facePath_smooth hp).1 hle).1
  · have hd := (contMDiffWithinAt_clamp hp (facePath_smooth hp).1 hle).2
    obtain ⟨b, hb, hbo⟩ := exists_basis_of_cross_pos
      (L := (chartJac (clamp (facePath 0 2 (-1) p))).comp (fderiv ℝ (facePath 0 2 (-1)) p)) (by
        simp only [ContinuousLinearMap.comp_apply, cross_chartJac]
        exact (facePath_smooth hp).2)
    exact ⟨b, fun i => (hb i).trans (DFunLike.congr_fun (hd.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (Surface.uniqueDiffOn_planeTriangle p hp))).symm
      _), hbo⟩

/-- The disc without the three marked points is a smooth ideal triangle. -/
theorem exists_isSmooth_trianglePoints :
    ∃ D : Surface.IdealTriangulation (discSurface trianglePoints).punctured
        (Fin triangleTriangulation.numFaces) (Fin triangleTriangulation.numEdges),
      D.IsSmooth (𝓡∂ 2)
        (Manifold.Orientation.ofOther (discSurface trianglePoints).puncturedOrientation) ∧
      (∀ f k, D.side f k = k) ∧
      (∀ f (x : Surface.idealTriangle), (D.faceMap f x : (discSurface trianglePoints).carrier) =
        triangleTriangulation.face f (Surface.triangleToPlane x)) ∧
      ∀ e, Subtype.val '' D.edgeSet e = (triangleEdge e).inner := by
  obtain ⟨D, h1, h2, h3⟩ := exists_idealTriangulation_of_closedFace (T := triangleTriangulation)
    (d := 0) (φ := triangleTriangulation.face) triangleTriangulation.face_continuousOn
    (fun f z hz => triangleTriangulation.face_mem_marked_iff hz)
    (fun f => ⟨fun z hz => mem_image_of_mem _ hz, triangleTriangulation.face_injOn f, subset_rfl⟩)
    (fun f k => by simpa using triangleTriangulation.face_side f k)
    fun f k g l hkl (he : k + 0 = l + 0) =>
      absurd (Prod.ext (Subsingleton.elim (α := Fin 1) f g) (add_right_cancel he)) hkl
  refine ⟨D, ⟨finrank_euclideanSpace_fin, fun f => ?_⟩, fun f k => (h1 f k).trans ?_, h2, h3⟩
  · rw [← (discSurface trianglePoints).restrictOpens_punctured]
    refine Surface.IsPositiveFace.of_subtypeVal (U := (discSurface trianglePoints).punctured)
      (o := Manifold.Orientation.ofOther (discSurface trianglePoints).orientation)
      (φ₀ := D.faceMap f) (h := finrank_euclideanSpace_fin) ?_
    rw [funext (h2 f)]
    obtain rfl : f = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact isPositiveFace_trianglePoints
  · exact add_zero k

end Links5
