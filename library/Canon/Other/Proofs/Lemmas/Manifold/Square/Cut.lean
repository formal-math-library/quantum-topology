import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Map
import Canon.Other.Proofs.Manifold.Surface.Cutting
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons

/-!
# A square glued from two triangles

The map that halves the height of the disc above its lower semicircle carries the punctured
triangle onto the upper half of the punctured square, its bottom side onto the horizontal diameter.
The same map followed by the half turn gives the lower half.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

namespace SmoothDisc

/-- The sign of a half of the square: the upper half is `1`, the lower `-1`. -/
def halfSign : Fin 2 → ℝ := ![1, -1]

lemma halfSign_sq (k : Fin 2) : halfSign k ^ 2 = 1 := by fin_cases k <;> simp [halfSign]

lemma halfSign_mul_self (k : Fin 2) : halfSign k * halfSign k = 1 := by
  rw [← sq, halfSign_sq]

/-- The plane map onto a half of the disc. -/
def halfPath (k : Fin 2) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (halfSign k * v 0) (halfSign k * ((v 1 + √(1 - v 0 ^ 2)) / 2))

lemma height_mem (z : SmoothDisc) :
    -√(1 - z.val 0 ^ 2) ≤ z.val 1 ∧ z.val 1 ≤ √(1 - z.val 0 ^ 2) := by
  refine abs_le.1 (Real.le_sqrt_of_sq_le ?_)
  rw [sq_abs]
  linarith [z.sq_add_sq_le]

lemma halfPath_height (z : SmoothDisc) : 0 ≤ (z.val 1 + √(1 - z.val 0 ^ 2)) / 2 ∧
    ((z.val 1 + √(1 - z.val 0 ^ 2)) / 2) ^ 2 ≤ 1 - z.val 0 ^ 2 := by
  obtain ⟨h₁, h₂⟩ := height_mem z
  refine ⟨by linarith, ?_⟩
  have h0 : 0 ≤ 1 - z.val 0 ^ 2 := by nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 1)]
  calc ((z.val 1 + √(1 - z.val 0 ^ 2)) / 2) ^ 2 ≤ √(1 - z.val 0 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = _ := Real.sq_sqrt h0

lemma norm_halfPath_le (k : Fin 2) (z : SmoothDisc) : ‖halfPath k z.val‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
  simp only [halfPath, planePoint_zero, planePoint_one, mul_pow, halfSign_sq, one_mul]
  linarith [(halfPath_height z).2]

/-- The map onto a half of the disc. -/
def halfMap (k : Fin 2) (z : SmoothDisc) : SmoothDisc := clamp (halfPath k z.val)

lemma val_halfMap (k : Fin 2) (z : SmoothDisc) : (halfMap k z).val = halfPath k z.val :=
  val_clamp (norm_halfPath_le k z)

lemma halfMap_zero_coord (k : Fin 2) (z : SmoothDisc) :
    halfSign k * (halfMap k z).val 0 = z.val 0 := by
  simp [val_halfMap, halfPath, ← mul_assoc, halfSign_mul_self]

lemma halfMap_one_coord (k : Fin 2) (z : SmoothDisc) :
    halfSign k * (halfMap k z).val 1 = (z.val 1 + √(1 - z.val 0 ^ 2)) / 2 := by
  simp [val_halfMap, halfPath, ← mul_assoc, halfSign_mul_self]

lemma continuous_halfMap (k : Fin 2) : Continuous (halfMap k) := by
  have h₀ : Continuous fun z : SmoothDisc => z.val 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_val
  have h₁ : Continuous fun z : SmoothDisc => z.val 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_val
  exact continuous_clamp.comp (continuous_planePoint (continuous_const.mul h₀)
    (continuous_const.mul ((h₁.add (continuous_const.sub (h₀.pow 2)).sqrt).div_const 2)))

lemma halfMap_injective (k : Fin 2) : Function.Injective (halfMap k) := fun z w h => by
  have h₀ : z.val 0 = w.val 0 := by rw [← halfMap_zero_coord k z, ← halfMap_zero_coord k w, h]
  refine val_injective (plane_ext h₀ ?_)
  have h₁ := (halfMap_one_coord k z).symm.trans ((by rw [h]) : _ = halfSign k * _)
  rw [halfMap_one_coord k w, h₀] at h₁
  linarith

/-- The two halves cover the disc. -/
lemma exists_halfMap_eq (w : SmoothDisc) (k : Fin 2) (hk : 0 ≤ halfSign k * w.val 1) :
    ∃ z, halfMap k z = w := by
  have hs := halfSign_mul_self k
  have hw := w.sq_add_sq_le
  have hle : halfSign k * w.val 1 ≤ √(1 - w.val 0 ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, halfSign_sq, one_mul]
    linarith
  set u := planePoint (halfSign k * w.val 0) (2 * (halfSign k * w.val 1) - √(1 - w.val 0 ^ 2))
  have hu : ‖u‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
    simp only [u, planePoint_zero, planePoint_one, mul_pow, halfSign_sq, one_mul]
    have h0 : 0 ≤ 1 - w.val 0 ^ 2 := by nlinarith [sq_nonneg (w.val 1)]
    nlinarith [Real.sq_sqrt h0, mul_nonneg hk (sub_nonneg.2 hle)]
  refine ⟨clamp u, val_injective ?_⟩
  rw [val_halfMap, val_clamp hu]
  refine plane_ext ?_ ?_
  · simp [halfPath, u, ← mul_assoc, hs]
  · simp only [halfPath, u, planePoint_zero, planePoint_one, mul_pow, halfSign_sq, one_mul]
    linear_combination (w.val 1) * hs

/-- The marked points of the triangle are the points that a half carries to marked points of
the square. -/
lemma halfMap_mem_squarePoints_iff (k : Fin 2) (z : SmoothDisc) :
    halfMap k z ∈ squarePoints ↔ z ∈ trianglePoints := by
  have h₀ := halfMap_zero_coord k z
  have h₁ := halfMap_one_coord k z
  obtain ⟨hl, hu⟩ := height_mem z
  constructor
  · intro h
    rcases mem_squarePoints.1 h with e | e | e | e <;> rw [e] at h₀ h₁ <;>
      simp at h₀ h₁ <;> fin_cases k <;> simp [halfSign] at h₀ h₁ <;>
      rw [← h₀] at h₁ hl hu <;> norm_num at h₁ hl hu <;>
      refine mem_trianglePoints.2 ?_ <;>
      first
        | exact absurd h₁ (by linarith)
        | exact .inl (plane_ext h₀.symm (by simp; linarith))
        | exact .inr (.inl (plane_ext h₀.symm (by simp; linarith)))
        | exact .inr (.inr (plane_ext h₀.symm (by simp; linarith)))
  · intro h
    refine mem_squarePoints.2 ?_
    rcases mem_trianglePoints.1 h with e | e | e <;> fin_cases k <;>
      simp [val_halfMap, halfPath, e, halfSign, ← (WithLp.ofLp_injective 2).eq_iff, funext_iff,
        Fin.forall_fin_two]

lemma sq_lt_one_of_notMem {z : SmoothDisc} (h : z ∉ trianglePoints) : z.val 0 ^ 2 < 1 := by
  have hz := z.sq_add_sq_le
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg (z.val 1)]) fun e => h (mem_trianglePoints.2 ?_)
  have hy : z.val 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (z.val 1)])
  rcases sq_eq_one_iff.1 e with hx | hx
  · exact .inr (.inl (plane_ext hx hy))
  · exact .inl (plane_ext hx hy)

lemma contDiffAt_halfPath {n : ℕ∞ω} (k : Fin 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v 0 ^ 2 < 1) : ContDiffAt ℝ n (halfPath k) v := by
  have h₀ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h₁ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  exact contDiffAt_planePoint (contDiffAt_const.mul h₀) (contDiffAt_const.mul
    ((h₁.add ((contDiffAt_const.sub (h₀.pow 2)).sqrt (by linarith))).div_const 2))

lemma det_fderiv_halfPath (k : Fin 2) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 ^ 2 < 1) :
    0 < LinearMap.det (fderiv ℝ (halfPath k) v :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd : DifferentiableAt ℝ (halfPath k) v :=
    (contDiffAt_halfPath (n := 1) k hv).differentiableAt one_ne_zero
  have h₀ : ∀ w, fderiv ℝ (halfPath k) v w 0 = halfSign k * w 0 := fun w => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v
      hd.hasFDerivAt).unique
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (halfSign k))
    simpa using DFunLike.congr_fun h w
  have h₁ : fderiv ℝ (halfPath k) v (planePoint 0 1) 1 = halfSign k * (1 / 2) := by
    have hline : HasDerivAt (fun t : ℝ => v + t • planePoint 0 1) (planePoint 0 1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (planePoint 0 1)).const_add v
    have hv' : HasFDerivAt (halfPath k) (fderiv ℝ (halfPath k) v)
        (v + (0 : ℝ) • planePoint 0 1) := by
      simpa using hd.hasFDerivAt
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hv'.comp_hasDerivAt (0 : ℝ) hline)
    refine h.unique ?_
    have e := (((hasDerivAt_id' (0 : ℝ)).const_add (v 1 + √(1 - v 0 ^ 2))).div_const 2).const_mul
      (halfSign k)
    refine e.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp [halfPath]
    left
    ring
  rw [det_plane]
  simp only [ContinuousLinearMap.coe_coe, h₀, h₁]
  simp only [planePoint_zero, mul_one, mul_zero, zero_mul, sub_zero, ← mul_assoc,
    halfSign_mul_self]
  norm_num

end SmoothDisc

open SmoothDisc

/-- The projection of a triangle onto a half of the square, marked points left out. -/
def squareProj (k : Fin 2) (z : (discSurface trianglePoints).punctured) :
    (discSurface squarePoints).punctured :=
  ⟨halfMap k z.1, fun h => z.2 ((halfMap_mem_squarePoints_iff k _).1 h)⟩

/-- The map onto a half, between the marked discs. -/
def surfaceHalfMap (k : Fin 2) (z : (discSurface trianglePoints).carrier) :
    (discSurface squarePoints).carrier :=
  halfMap k z

lemma contMDiffAt_surfaceHalfMap (k : Fin 2) {z : (discSurface trianglePoints).carrier}
    (hz : z ∉ (discSurface trianglePoints).marked) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (surfaceHalfMap k) z :=
  (SmoothDisc.contMDiffAt_of_map (f := halfMap k) (φ := halfPath k)
    (Eventually.of_forall (val_halfMap k))
    (contDiffAt_halfPath k (sq_lt_one_of_notMem hz))).1

lemma preservesOrientationAt_surfaceHalfMap (k : Fin 2) {z : (discSurface trianglePoints).carrier}
    (hz : z ∉ (discSurface trianglePoints).marked) :
    PreservesOrientationAt (discSurface trianglePoints).orientation
      (discSurface squarePoints).orientation (surfaceHalfMap k) z :=
  (SmoothDisc.preservesOrientation_of_map (f := halfMap k) (φ := halfPath k)
    (Eventually.of_forall (val_halfMap k))
    (contDiffAt_halfPath k (sq_lt_one_of_notMem hz))).2
    (det_fderiv_halfPath k (sq_lt_one_of_notMem hz))

lemma contMDiff_squareProj (k : Fin 2) : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (squareProj k) :=
  MarkedSurface.contMDiff_puncturedMap (halfMap_mem_squarePoints_iff k) fun _ hz =>
    contMDiffAt_surfaceHalfMap k hz

lemma isOrientationPreserving_squareProj (k : Fin 2) :
    IsOrientationPreserving (discSurface trianglePoints).puncturedOrientation
      (discSurface squarePoints).puncturedOrientation (squareProj k) :=
  MarkedSurface.isOrientationPreserving_puncturedMap (halfMap_mem_squarePoints_iff k)
    (fun _ hz => contMDiffAt_surfaceHalfMap k hz)
    fun _ hz => preservesOrientationAt_surfaceHalfMap k hz

lemma isClosedMap_squareProj (k : Fin 2) : IsClosedMap (squareProj k) :=
  MarkedSurface.isClosedMap_puncturedMap (S := discSurface trianglePoints)
    (T := discSurface squarePoints) (f := surfaceHalfMap k) (halfMap_mem_squarePoints_iff k)
    (continuous_halfMap k)

/-- The square as two triangles glued along the horizontal diameter. -/
def squareGluing : SurfaceGluing (discSurface squarePoints) where
  numPieces := 2
  piece _ := discSurface trianglePoints
  numCuts := 1
  cutArc _ := squareDiagonal
  cutArc_isInterior _ := squareDiagonal_isInterior
  cutArc_disjoint c d h := absurd (Subsingleton.elim c d) h
  proj := squareProj
  proj_contMDiff := contMDiff_squareProj
  proj_orientation := isOrientationPreserving_squareProj
  isQuotientMap := by
    have hclosed : IsClosedMap
        fun z : (Σ _ : Fin 2, (discSurface trianglePoints).punctured) => squareProj z.1 z.2 :=
      fun C hC => by
        rw [show (fun z : (Σ _ : Fin 2, (discSurface trianglePoints).punctured) =>
            squareProj z.1 z.2) '' C = ⋃ k, squareProj k '' ((fun z => ⟨k, z⟩) ⁻¹' C) by
          ext y; simp [Sigma.exists]]
        exact isClosed_iUnion_of_finite fun k =>
          isClosedMap_squareProj k _ (hC.preimage continuous_sigmaMk)
    refine hclosed.isQuotientMap
      (continuous_sigma fun k => (contMDiff_squareProj k).continuous) fun y => ?_
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, 0 ≤ halfSign k * (SmoothDisc.val y.1) 1 := by
      rcases le_total 0 ((SmoothDisc.val y.1) 1) with h | h
      · exact ⟨0, by simpa [halfSign] using h⟩
      · exact ⟨1, by simpa [halfSign] using h⟩
    obtain ⟨z, hz⟩ := exists_halfMap_eq y.1 k hk
    exact ⟨⟨k, z, fun h => y.2 (hz ▸ (halfMap_mem_squarePoints_iff k z).2 h)⟩, Subtype.ext hz⟩
  injective_off_cut := by
    rintro ⟨k, z⟩ ⟨l, w⟩ h hc
    have e : halfMap k z.1 = halfMap l w.1 := congrArg Subtype.val h
    rcases eq_or_ne k l with rfl | hkl
    · exact congrArg _ (Subtype.ext (halfMap_injective k e))
    exfalso
    have hneg : halfSign l = -halfSign k := by
      fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | simp [halfSign]
    have h₁ := halfMap_one_coord k z.1
    have h₂ := halfMap_one_coord l w.1
    rw [← e, hneg] at h₂
    have hy : halfSign k * (halfMap k z.1).val 1 = 0 := by
      linarith [(halfPath_height z.1).1, (halfPath_height w.1).1]
    have hy' : (halfMap k z.1).val 1 = 0 :=
      (mul_eq_zero.1 hy).resolve_left fun h => by simpa [h] using halfSign_mul_self k
    have hx : (halfMap k z.1).val 0 ^ 2 = z.1.val 0 ^ 2 := by
      rw [← halfMap_zero_coord k z.1, mul_pow, halfSign_sq, one_mul]
    have hlt := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1
      (hx.trans_lt (sq_lt_one_of_notMem z.2)))
    refine hc 0 ((inner_squareEdge 0).symm.subset ?_)
    exact ⟨hy', hlt.1, hlt.2⟩
  fibre_cut := by
    rintro y ⟨c, hy⟩
    obtain ⟨hy₁, hy₂, hy₃⟩ := (inner_squareEdge 0).subset hy
    have hpre : ∀ k : Fin 2, ∃ z : (discSurface trianglePoints).punctured, squareProj k z = y :=
      fun k => by
        obtain ⟨z, hz⟩ := exists_halfMap_eq y.1 k (by rw [hy₁, mul_zero])
        exact ⟨⟨z, fun h => y.2 (hz ▸ (halfMap_mem_squarePoints_iff k z).2 h)⟩, Subtype.ext hz⟩
    choose p hp using hpre
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Set.ncard_eq_two]
      refine ⟨⟨0, p 0⟩, ⟨1, p 1⟩, fun h => by simpa using congrArg Sigma.fst h, Set.ext ?_⟩
      rintro ⟨k, z⟩
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro h
        have hz : z = p k := Subtype.ext (halfMap_injective k
          (congrArg Subtype.val (h.trans (hp k).symm)))
        subst hz
        fin_cases k <;> simp
      · rintro (h | h) <;> cases h
        exacts [hp 0, hp 1]
    · obtain ⟨k, z⟩ := x
      have e : halfMap k z.1 = y.1 := congrArg Subtype.val hx
      have h₁ := halfMap_one_coord k z.1
      rw [e, hy₁, mul_zero] at h₁
      refine discSurface.mem_boundary_iff.2 ((norm_eq_one_iff _).2 ?_)
      have h0 : 0 ≤ 1 - z.1.val 0 ^ 2 := by linarith [sq_lt_one_of_notMem z.2]
      rw [show z.1.val 1 = -√(1 - z.1.val 0 ^ 2) by linarith, neg_sq, Real.sq_sqrt h0]
      ring

end Canon

end
