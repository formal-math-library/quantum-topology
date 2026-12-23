/-
Smooth skein triples show the pictures of the topological skein triples.
-/
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Ribbons
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.LinkingSign.DiscTransport
import Canon.Lemmas.Skein.SkeinRelatedBall
import Canon.Lemmas.Skein.Relative.Directed

/-!
# The two notions of a skein triple

A skein triple of relative framed links (`Skein.Directed.IsRelSkeinTriple`) consists of smooth
bands, which inside a smoothly embedded ball are the standard pictures.  Three topological framed
links with the same ribbons are isotopic to links which inside a topologically embedded cube are a
crossing ribbon and its two smoothings, and which coincide outside the cube, as in
`KauffmanSkein.IsSkeinRelated`.

## Main results

* `SharedLemmasB.SkeinPictures.isOrientedBall_comp_cubeChart`: the oriented balls.
* `SharedLemmasB.SkeinPictures.exists_ribbons_of_isRelSkeinTriple`: the skein triples.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SkeinPictures

/-! ### Orientations -/

/-- The coordinates of `ℝ × ℝ × ℝ` as those of Euclidean space. -/
def coords : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x.1, x.2.1, x.2.2]
      invFun := fun p => (p 0, p 1, p 2)
      map_add' := fun x y => by ext k; fin_cases k <;> simp
      map_smul' := fun c x => by ext k; fin_cases k <;> simp
      left_inv := fun x => rfl
      right_inv := fun p => by ext k; fin_cases k <;> rfl }

theorem coords_apply (x : ℝ × ℝ × ℝ) : coords x = !₂[x.1, x.2.1, x.2.2] := rfl

/-- The place of the cube in the standard ball is a linear map of positive determinant. -/
theorem isOrientationPreservingAt_cubeChart (p : EuclideanSpace ℝ (Fin 3)) :
    IsOrientationPreservingAt (cubeChart ∘ coords.symm) p := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin b b !![1, 2, 0; -1, 2, 0; 0, 0, 2])
  have e : cubeChart ∘ coords.symm = A := by
    funext p
    change !₂[p 0 + 2 * p 1, 2 * p 1 - p 0, 2 * p 2] = Matrix.toLin b b _ p
    rw [Matrix.toLin_apply]
    ext k
    fin_cases k <;> simp [b, Fin.sum_univ_three, Matrix.mulVec, dotProduct]
    ring
  rw [e, A.isOrientationPreservingAt_iff_det_pos]
  change 0 < LinearMap.det (Matrix.toLin b b _)
  rw [LinearMap.det_toLin]
  simp [Matrix.det_fin_three]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M]

/-- An oriented coordinate ball of a manifold whose charts have positive coordinates contains an
oriented ball in the topological sense. -/
theorem isOrientedBall_comp_cubeChart [HasGroupoid M KauffmanSkein.IsSkeinRelated.orientedGroupoid]
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M}
    (ho : ∀ x : M, o.PreservesAt (Manifold.Orientation.euclidean 3)
      (coords ∘ chartAt (ℝ × ℝ × ℝ) x) x)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Skein.IsOrientedBall o φ) :
    KauffmanSkein.IsSkeinRelated.IsOrientedBall (φ ∘ cubeChart) := by
  have hc : Continuous cubeChart := by
    unfold cubeChart
    fun_prop
  refine KauffmanSkein.IsSkeinRelated.isOrientedBall_iff_chartAt.2 ⟨?_, fun p _ => ?_⟩
  · have : CompactSpace (Icc (-1 : ℝ × ℝ × ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
    refine (Continuous.isClosedEmbedding ((hφ.1.continuous.comp hc).comp continuous_subtype_val)
      fun x y h => ?_).isEmbedding
    exact Subtype.ext (cubeChart_injective
      (hφ.2.2 (cubeChart_mem_ball x.2) (cubeChart_mem_ball y.2) h))
  · set w := cubeChart p with hw
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (coords ∘ chartAt (ℝ × ℝ × ℝ) (φ w)) (φ w) :=
      coords.differentiableAt.mdifferentiableAt.comp (φ w)
        (mdifferentiableAt_atlas (chart_mem_atlas _ _) (mem_chart_source _ _))
    have hφd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) φ w := (hφ.1 w).mdifferentiableAt (by simp)
    have h := Manifold.Orientation.det_pos_of_preservesAt_euclidean
      ((ho (φ w)).comp (hφ.2.1 w) hd hφd)
    have h1 : IsOrientationPreservingAt ((coords ∘ chartAt (ℝ × ℝ × ℝ) (φ w)) ∘ φ) w := by
      refine isOrientationPreservingAt_of_hasFDerivAt
        (mdifferentiableAt_iff_differentiableAt.1 (hd.comp w hφd)).hasFDerivAt ?_ h
      have h2 := hφ.1.continuous.continuousAt.preimage_mem_nhds
        ((chartAt (ℝ × ℝ × ℝ) (φ w)).open_source.mem_nhds (mem_chart_source _ _))
      filter_upwards [h2] with y hy
      exact (coords.continuous.continuousAt.comp
        ((chartAt (ℝ × ℝ × ℝ) (φ w)).continuousAt hy)).comp hφ.1.continuous.continuousAt
    have h2 := isOrientationPreservingAt_cubeChart (coords p)
    exact (isOrientationPreservingAt_conj_iff coords).1 (h1.comp (x := coords p) h2)

/-! ### The links -/

section AmbientIsotopic

variable {X : Type*} [TopologicalSpace X]

/-- Ambient isotopy is symmetric: the stages are run through backwards. -/
theorem ambientIsotopic_symm {B S T : Set X} (h : Canon.Skein.AmbientIsotopic X B S T) :
    Canon.Skein.AmbientIsotopic X B T S := by
  obtain ⟨f, ⟨H⟩, rfl⟩ := h
  obtain ⟨⟨e, he⟩, hB⟩ := H.prop' 1
  have he' : ∀ x, e x = f x := fun x => (congrFun he x).trans (H.apply_one x)
  have heB : ∀ x ∈ B, e.symm x = x := fun x hx => by
    rw [e.symm_apply_eq, he]
    exact (hB x hx).symm
  refine ⟨(e.symm : C(X, X)), ⟨⟨⟨⟨fun q => H (unitInterval.symm q.1, e.symm q.2), by fun_prop⟩,
    fun x => ?_, fun x => ?_⟩, fun t => ?_⟩⟩, ?_⟩
  · change H (unitInterval.symm 0, e.symm x) = x
    rw [unitInterval.symm_zero, H.apply_one, ← he', e.apply_symm_apply]
  · change H (unitInterval.symm 1, e.symm x) = e.symm x
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  · obtain ⟨⟨k, hk⟩, hkB⟩ := H.prop' (unitInterval.symm t)
    refine ⟨⟨e.symm.trans k, funext fun x => congrFun hk (e.symm x)⟩, fun x hx => ?_⟩
    change H (unitInterval.symm t, e.symm x) = x
    rw [heB x hx]
    exact hkB x hx
  · rw [← image_comp]
    refine (image_congr fun x _ => ?_).trans (image_id S)
    change e.symm (f x) = x
    rw [← he', e.symm_apply_apply]

end AmbientIsotopic

/-- A framed link that shows a picture in an oriented coordinate ball is isotopic to one that shows
the ribbon in the cube inside this ball, with the arms outside. -/
theorem IsPictureMove.exists_image {S : Set (EuclideanSpace ℝ (Fin 3))} {R : Set (ℝ × ℝ × ℝ)}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : IsPictureMove S R f)
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : Skein.IsOrientedBall o φ) {K : Canon.Skein.FramedLink M ∅}
    (hK : K.ribbon ∩ φ '' Skein.standardBall = φ '' (S ∩ Skein.standardBall)) :
    ∃ K' : Canon.Skein.FramedLink M ∅, K'.Isotopic K ∧
      Icc (-1) 1 ∩ (φ ∘ cubeChart) ⁻¹' K'.ribbon = R ∧
      K'.ribbon \ (φ ∘ cubeChart) '' Icc (-1) 1 =
        K.ribbon \ φ '' Skein.standardBall ∪ φ '' (outerArms ∩ Skein.standardBall) := by
  obtain ⟨h, ⟨H⟩, h1, h2⟩ := hf.isMoveIn.exists_extend isCompact_ball hφ.1.continuous.continuousOn
    hφ.2.2 (hφ.isOpenMap _ isOpen_interior)
  obtain ⟨e, he⟩ : ∃ e : M ≃ₜ M, ⇑e = ⇑h :=
    (H.prop' 1).imp fun e he => he.trans (funext H.apply_one)
  have hin : ∀ w ∈ Skein.standardBall, φ w ∈ e '' K.ribbon ↔ w ∈ f '' S := fun w hw => by
    constructor
    · rintro ⟨x, hx, hxw⟩
      rw [he] at hxw
      obtain ⟨p, hp, rfl⟩ : x ∈ φ '' Skein.standardBall := by
        by_contra hn
        rw [h1 x hn] at hxw
        exact hn ⟨w, hw, hxw.symm⟩
      obtain ⟨q, ⟨hqS, hq⟩, hqp⟩ := hK.le ⟨hx, p, hp, rfl⟩
      exact ⟨p, hφ.2.2 hq hp hqp ▸ hqS, hφ.2.2 (hf.isMoveIn.mem_iff.2 hp) hw (h2 p hp ▸ hxw)⟩
    · rintro ⟨p, hpS, rfl⟩
      have hp := hf.isMoveIn.mem_iff.1 hw
      exact ⟨φ p, (hK.ge ⟨p, ⟨hpS, hp⟩, rfl⟩).1, by rw [he, h2 p hp]⟩
  have hout : ∀ x ∉ φ '' Skein.standardBall, x ∈ e '' K.ribbon ↔ x ∈ K.ribbon := fun x hx => by
    rw [← h1 x hx, ← he, e.injective.mem_set_image, he, h1 x hx]
  refine ⟨K.image e, ambientIsotopic_symm ⟨h, ⟨⟨H.toHomotopy, fun t => ⟨H.prop' t,
    fun x hx => hx.elim⟩⟩⟩, ?_⟩, ?_, ?_⟩
  · rw [K.ribbon_image, he]
  · rw [← hf.inside, K.ribbon_image]
    exact ext fun x => and_congr_right fun hx => hin _ (cubeChart_mem_ball hx)
  · rw [K.ribbon_image, image_comp]
    ext y
    by_cases hy : y ∈ φ '' Skein.standardBall
    · obtain ⟨w, hw, rfl⟩ := hy
      have h3 : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T ⊆ Skein.standardBall →
          (φ w ∈ φ '' T ↔ w ∈ T) := fun T hT => hφ.2.2.mem_image_iff hT hw
      rw [mem_sdiff, hin w hw, h3 _ (image_subset_iff.2 fun x => cubeChart_mem_ball), ← mem_sdiff,
        hf.outside, mem_union, h3 _ inter_subset_right, mem_sdiff]
      exact ⟨fun h => .inr ⟨h, hw⟩, fun h => (h.resolve_left fun h => h.2 ⟨w, hw, rfl⟩).1⟩
    · have h3 : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T ⊆ Skein.standardBall → y ∉ φ '' T :=
        fun T hT h => hy (image_mono hT h)
      rw [mem_sdiff, hout y hy, mem_union, mem_sdiff]
      exact ⟨fun h => .inl ⟨h.1, hy⟩, fun h => ⟨(h.resolve_right (h3 _ inter_subset_right)).1,
        h3 _ (image_subset_iff.2 fun x => cubeChart_mem_ball)⟩⟩

open KauffmanSkein.IsSkeinRelated in
/-- **Smooth skein triples show the topological pictures.**  Let `M` be an oriented 3-manifold whose
charts have positive coordinates.  If the ribbons of three framed links form a skein triple of
relative framed links, then the links are isotopic to links which coincide outside an oriented ball
and are in it a crossing ribbon and its two smoothings. -/
theorem exists_ribbons_of_isRelSkeinTriple
    [HasGroupoid M orientedGroupoid]
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M}
    (ho : ∀ x : M, o.PreservesAt (Manifold.Orientation.euclidean 3)
      (coords ∘ chartAt (ℝ × ℝ × ℝ) x) x)
    {N : Set M} {k : ℕ} {ξ : Fin k → ℝ → M} {K K₀ Ki : Canon.Skein.FramedLink M ∅}
    (h : Skein.Directed.IsRelSkeinTriple o N ξ K.ribbon K₀.ribbon Ki.ribbon) :
    ∃ K' K₀' Ki' : Canon.Skein.FramedLink M ∅, K'.Isotopic K ∧ K₀'.Isotopic K₀ ∧ Ki'.Isotopic Ki ∧
      ∃ φ : ℝ × ℝ × ℝ → M, IsOrientedBall φ ∧
        K'.ribbon \ φ '' Icc (-1) 1 = K₀'.ribbon \ φ '' Icc (-1) 1 ∧
        K'.ribbon \ φ '' Icc (-1) 1 = Ki'.ribbon \ φ '' Icc (-1) 1 ∧
        Icc (-1) 1 ∩ φ ⁻¹' K'.ribbon = crossingRibbon ∧
        Icc (-1) 1 ∩ φ ⁻¹' K₀'.ribbon = aSmoothingRibbon ∧
        Icc (-1) 1 ∩ φ ⁻¹' Ki'.ribbon = bSmoothingRibbon := by
  obtain ⟨-, -, φ, hφ, -, -, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨f, hf, -, -⟩ := exists_isPictureMove_crossing
  obtain ⟨f₀, hf₀⟩ := exists_isPictureMove_zero
  obtain ⟨fi, hfi⟩ := exists_isPictureMove_infty
  obtain ⟨K', hK, hK1, hK2⟩ := hf.exists_image hφ h1
  obtain ⟨K₀', hK₀, hK₀1, hK₀2⟩ := hf₀.exists_image hφ h2
  obtain ⟨Ki', hKi, hKi1, hKi2⟩ := hfi.exists_image hφ h3
  exact ⟨K', K₀', Ki', hK, hK₀, hKi, φ ∘ cubeChart, isOrientedBall_comp_cubeChart ho hφ,
    by rw [hK2, hK₀2, h4], by rw [hK2, hKi2, h5], hK1, hK₀1, hKi1⟩

end SharedLemmasB.SkeinPictures

end
