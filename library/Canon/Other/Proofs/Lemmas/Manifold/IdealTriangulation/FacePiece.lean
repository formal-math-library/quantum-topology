import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NormalisedFace
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Map
import Canon.Other.Proofs.Lemmas.Skein.DiscWrithe

/-!
# A face as a projection of the disc with three marked points

A face with half bands along its three sides is covered by a map of the disc with three marked
points: smooth and orientation preserving off the marked points, it carries the open disc onto the
open face and each side onto the edge on the corresponding side of the face.

## Main results

* `Canon.IdealTriangulation.exists_facePiece`
-/

noncomputable section

open Set Filter Metric Function Complex Module
open scoped Topology ContDiff Manifold

namespace Canon

open SmoothDisc

/-- The corners of the example triangle as complex numbers, anticlockwise. -/
def discTriangleCorner : Fin 3 → ℂ := ![-1, 1, I]

/-- The coordinates of a point of the disc form a point of the closed unit disc of `ℂ`. -/
lemma norm_planeToComplex (v : EuclideanPlane) : ‖planeToComplex v‖ = ‖v‖ :=
  Complex.orthonormalBasisOneI.repr.symm.norm_map v

/-- The marked points of the triangle are the three corners. -/
lemma mem_trianglePoints_iff_corner {z : SmoothDisc} :
    z ∈ trianglePoints ↔ ∃ k, planeToComplex z.val = discTriangleCorner k := by
  have h : ∀ a b : ℝ, planeToComplex (planePoint a b) = a + b * I := fun a b => by
    simp [planeToComplex_apply]
  rw [mem_trianglePoints, ← planeToComplex.injective.eq_iff (b := planePoint (-1) 0),
    ← planeToComplex.injective.eq_iff (b := planePoint 1 0),
    ← planeToComplex.injective.eq_iff (b := planePoint 0 1), h, h, h]
  simp [Fin.exists_fin_succ, discTriangleCorner]

/-- Each side of the triangle runs between its two corners. -/
lemma triangleEdge_ends (k : Fin 3) :
    planeToComplex (SmoothDisc.val (triangleEdge k 0)) = discTriangleCorner k ∧
      planeToComplex (SmoothDisc.val (triangleEdge k 1)) = discTriangleCorner (k + 1) := by
  fin_cases k <;>
    simp [triangleEdge, triangleBottom, triangleRight, triangleLeft, discArc, graphPath, turn,
      planeTurn_apply, turnCos, turnSin, discTriangleCorner, planeToComplex_apply, Fin.add_def] <;>
    constructor <;> rw [val_clamp] <;>
    norm_num [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]

/-- A point of the circle is a corner or lies on a side. -/
lemma exists_mem_triangleSide {z : SmoothDisc} (hz : ‖z.val‖ = 1) (hm : z ∉ trianglePoints) :
    ∃ k, z ∈ triangleSide k := by
  have h : z.val 0 ^ 2 + z.val 1 ^ 2 = 1 := (norm_eq_one_iff z).1 hz
  rcases lt_trichotomy (z.val 1) 0 with hy | hy | hy
  · exact ⟨0, h, hy⟩
  · refine absurd (mem_trianglePoints.2 ?_) hm
    have : z.val 0 = 1 ∨ z.val 0 = -1 := by rw [← sq_eq_one_iff]; simpa [hy] using h
    exact this.elim (fun e => .inr (.inl (plane_ext e hy))) fun e => .inl (plane_ext e hy)
  · rcases lt_trichotomy (z.val 0) 0 with hx | hx | hx
    · exact ⟨2, h, hx, hy⟩
    · refine absurd (mem_trianglePoints.2 (.inr (.inr (plane_ext hx ?_)))) hm
      rw [planePoint_one]
      nlinarith
    · exact ⟨1, h, hx, hy⟩

/-- A path through the sides of the standard triangle from one corner to the next stays on the
side between them. -/
lemma mapsTo_stdTriangleSide_of_ends {g : ℝ → EuclideanPlane} {k : Fin 3}
    (hg : ContinuousOn g (Icc 0 1)) (hs : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ j, g t ∈ stdTriangleSide j)
    (h0 : g 0 = stdTriangleVertex k) (h1 : g 1 = stdTriangleVertex (k + 1)) :
    MapsTo g (Ioo 0 1) (stdTriangleSide k) := by
  have hcoord : ∀ {w : EuclideanPlane} {j : Fin 3}, w ∈ stdTriangleSide j →
      0 < stdTriangleCoord j w ∧ 0 < stdTriangleCoord (j + 1) w ∧
        stdTriangleCoord (j + 2) w = 0 := fun {w j} hw => by
    rw [← sidePath_image] at hw
    obtain ⟨θ, ⟨h₀, h₁⟩, rfl⟩ := hw
    simp only [stdTriangleCoord_sidePath]
    fin_cases j <;> simp [Fin.add_def, h₀, h₁]
  have huniq : ∀ {w : EuclideanPlane} {i j : Fin 3}, w ∈ stdTriangleSide i →
      0 < stdTriangleCoord j w → 0 < stdTriangleCoord (j + 1) w → i = j :=
    fun {w i j} hw ha hb => by
    obtain ⟨-, -, hz⟩ := hcoord hw
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.add_def] at ha hb hz; linarith)
  choose! J hJ using hs
  have hJc : ContinuousOn J (Ioo 0 1) := fun t ht => by
    obtain ⟨ha, hb, -⟩ := hcoord (hJ t ht)
    have hev : ∀ᶠ u in 𝓝[Ioo 0 1] t, J u = J t := by
      have hgt := (hg t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
      filter_upwards [self_mem_nhdsWithin,
        ((continuous_stdTriangleCoord (J t)).continuousAt.comp_continuousWithinAt
          hgt).eventually (lt_mem_nhds ha),
        ((continuous_stdTriangleCoord (J t + 1)).continuousAt.comp_continuousWithinAt
          hgt).eventually (lt_mem_nhds hb)] with u hu h₁ h₂
      exact huniq (hJ u hu) h₁ h₂
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, J t = J (1 / 2) := fun t ht =>
    isPreconnected_Ioo.constant hJc ht (by norm_num)
  set j := J (1 / 2)
  have hzero : EqOn (fun t => stdTriangleCoord (j + 2) (g t)) 0 (Icc 0 1) :=
    EqOn.of_subset_closure (fun t ht => by
      have := (hcoord (hJ t ht)).2.2
      rwa [hconst t ht] at this) ((continuous_stdTriangleCoord _).comp_continuousOn hg)
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hj : j = k := by
    have a := hzero (left_mem_Icc.2 zero_le_one)
    have b := hzero (right_mem_Icc.2 zero_le_one)
    simp only [h0, h1, Pi.zero_apply] at a b
    generalize j = i at a b ⊢
    fin_cases i <;> fin_cases k <;>
      simp [stdTriangleCoord, stdTriangleVertex, Fin.add_def] at a b ⊢
  exact fun t ht => hj ▸ hconst t ht ▸ hJ t ht

/-- A map of the disc given near an interior point by a map of the plane with a positive frame
there is smooth and preserves orientation at the point. -/
lemma preservesOrientationAt_of_plane_map {S : MarkedSurface} {P : Finset SmoothDisc}
    {z : SmoothDisc} (hz : ‖z.val‖ < 1) {h : EuclideanPlane → S.carrier}
    (hh : ContMDiffAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ h z.val)
    (hpos : MarkedSurface.IsPositiveFrame (h z.val)
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) h z.val (planePoint 1 0))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) h z.val (planePoint 0 1))) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun w : (discSurface P).carrier => h (SmoothDisc.val w)) z ∧
      PreservesOrientationAt (discSurface P).orientation S.orientation
        (fun w : (discSurface P).carrier => h (SmoothDisc.val w)) z := by
  have hπ : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (h ∘ SmoothDisc.val) z :=
    hh.comp z (SmoothDisc.contMDiff_val z)
  refine ⟨hπ, ?_⟩
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡∂ 2) (𝓡∂ 2) (h ∘ SmoothDisc.val) z
  have hev : ∀ᶠ u in 𝓝 z.val, SmoothDisc.val (clamp u) = u :=
    eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
      fun u hu => val_clamp (le_of_lt hu)
  have hfd : fderiv ℝ (SmoothDisc.val ∘ clamp) z.val = ContinuousLinearMap.id ℝ EuclideanPlane :=
    (EventuallyEq.fderiv_eq (f := id) hev).trans fderiv_id
  have h₂ : HasMFDerivAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) clamp z.val (chartJac z) := by
    have e := ((SmoothDisc.contMDiffAt_of_plane ((contDiffAt_id (n := ∞)).congr_of_eventuallyEq
      hev)).mdifferentiableAt (by simp)).hasMFDerivAt
    rwa [SmoothDisc.mfderiv_of_plane (differentiableAt_id.congr_of_eventuallyEq hev),
      clamp_val, hfd, ContinuousLinearMap.comp_id] at e
  have h₃ : HasMFDerivAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (h ∘ SmoothDisc.val ∘ clamp) z.val
      (L.comp (chartJac z)) := by
    refine HasMFDerivAt.comp (g := h ∘ SmoothDisc.val) (f := clamp) z.val ?_ h₂
    rw [clamp_val]
    exact (hπ.mdifferentiableAt (by simp)).hasMFDerivAt
  set D : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) h z.val
  have hL : ∀ w, L (chartJac z w) = D w := DFunLike.congr_fun
    (hasMFDerivAt_unique h₃ ((hh.mdifferentiableAt (by simp)).hasMFDerivAt.congr_of_eventuallyEq
      (hev.mono fun u hu => congrArg h hu)))
  have hpos' : MarkedSurface.IsPositiveFrame (h z.val) (L (chartJac z (planePoint 1 0)))
      (L (chartJac z (planePoint 0 1))) := by
    rw [hL, hL]
    exact hpos
  have hLi : Injective L := by
    refine MarkedSurface.injective_of_isPositiveFrame (A := L.toLinearMap)
      (u := chartJac z (planePoint 1 0)) (v := chartJac z (planePoint 0 1)) (fun w => ?_) hpos'
    have hker : LinearMap.ker (chartJac z : EuclideanPlane →ₗ[ℝ] EuclideanPlane) = ⊥ :=
      by_contra fun hk => by
        have := LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk
        rw [det_chartJac] at this
        exact one_ne_zero this
    obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective (LinearMap.ker_eq_bot.1 hker) w
    refine ⟨u 0, u 1, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ← map_smul, ← map_smul, ← map_add]
    exact congrArg (chartJac z) (plane_ext (by simp) (by simp))
  refine preservesOrientation_of_isPositiveFrame
    ⟨hLi, LinearMap.surjective_of_injective (f := L.toLinearMap) hLi⟩
    (v := fun i => ![chartJac z (planePoint 1 0), chartJac z (planePoint 0 1)]
      (Fin.cast finrank_euclideanSpace_fin i)) ?_ rfl ?_
  · refine (isPositiveFrame_euclideanOrientation _ _).2 ?_
    rw [cross_chartJac]
    simp [cross]
  · refine (iff_of_eq (congrArg (IsPositiveFrame _) (funext fun i => ?_))).2 hpos'
    simp only [frameMap, Fin.cast_eq_self]
    generalize Fin.cast _ i = n
    fin_cases n <;> rfl

/-- A map of the disc that preserves orientation inside and is given near a point of the circle by
a map into the closed half plane with injective differential, followed by a smooth map with
injective differentials, is smooth and preserves orientation at the point. -/
lemma preservesOrientationAt_of_halfPlane_map {S : MarkedSurface} {P : Finset SmoothDisc}
    {π : (discSurface P).carrier → S.carrier} {z : (discSurface P).carrier}
    (hz : ‖SmoothDisc.val z‖ = 1)
    {b : ℝ × ℝ → S.carrier} {G : ℂ → ℝ × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ b {u | 0 ≤ u.2})
    (hbi : ∀ u : ℝ × ℝ, 0 ≤ u.2 →
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b {u | 0 ≤ u.2} u))
    (hG : ContDiffAt ℝ ∞ G (planeToComplex (SmoothDisc.val z)))
    (hGi : Injective (fderiv ℝ G (planeToComplex (SmoothDisc.val z))))
    (hev : ∀ᶠ w in 𝓝 z, 0 ≤ (G (planeToComplex (SmoothDisc.val w))).2 ∧
      π w = b (G (planeToComplex (SmoothDisc.val w))))
    (hin : ∀ w : SmoothDisc, ‖w.val‖ < 1 →
      PreservesOrientationAt (discSurface P).orientation S.orientation π w) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z ∧
      PreservesOrientationAt (discSurface P).orientation S.orientation π z := by
  set H : Set (ℝ × ℝ) := {u | 0 ≤ u.2}
  set val' : (discSurface P).carrier → EuclideanPlane := SmoothDisc.val
  set g : (discSurface P).carrier → ℝ × ℝ := fun w => G (planeToComplex (SmoothDisc.val w))
  have hgH : g ⁻¹' H ∈ 𝓝 z := hev.mono fun w hw => hw.1
  have hgz : g z ∈ H := show z ∈ g ⁻¹' H from mem_of_mem_nhds hgH
  have hιd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (planeToComplex ∘ val') z :=
    planeToComplex.contDiff.contMDiff.contMDiffAt.comp z (SmoothDisc.contMDiff_val z)
  have hgd : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ g z :=
    ContMDiffAt.comp (g := G) (f := planeToComplex ∘ val') z hG.contMDiffAt hιd
  have hbg : ContMDiffWithinAt (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ g) (g ⁻¹' H) z :=
    (hb _ hgz).comp z hgd.contMDiffWithinAt (mapsTo_preimage g H)
  have he : π =ᶠ[𝓝 z] b ∘ g := hev.mono fun w hw => hw.2
  have hπ : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z :=
    (hbg.contMDiffAt hgH).congr_of_eventuallyEq he
  set V : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanPlane :=
    mfderiv (𝓡∂ 2) (𝓡 2) val' z
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (g z)
  set K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (fderiv ℝ G (planeToComplex (SmoothDisc.val z))).comp
    ((planeToComplex : EuclideanPlane →L[ℝ] ℂ).comp V)
  have hV : HasMFDerivAt (𝓡∂ 2) (𝓡 2) val' z V :=
    ((SmoothDisc.contMDiff_val z).mdifferentiableAt (by simp)).hasMFDerivAt
  have hιV : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (planeToComplex ∘ val') z
      ((planeToComplex : EuclideanPlane →L[ℝ] ℂ).comp V) :=
    HasMFDerivAt.comp (g := planeToComplex) (f := val') z
      planeToComplex.hasFDerivAt.hasMFDerivAt hV
  have hg' : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) g z K :=
    HasMFDerivAt.comp (g := G) (f := planeToComplex ∘ val') z
      (hG.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt hιV
  have hbW : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b H (g z) A :=
    ((hb _ hgz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hgW : HasMFDerivWithinAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) g (g ⁻¹' H)
      z K := hg'.hasMFDerivWithinAt
  have hder : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) π z (A.comp K) :=
    ((hbW.comp (f := g) z hgW subset_rfl).hasMFDerivAt
      hgH).congr_of_eventuallyEq he
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡∂ 2) (𝓡∂ 2) π z
  have hLe : L = A.comp K := hder.mfderiv
  have hLi : Injective L := by
    rw [hLe]
    exact (hbi _ hgz).comp (hGi.comp
      (planeToComplex.injective.comp (Skein.DiscWrithe.injective_mfderiv_val z)))
  refine ⟨hπ, PreservesOrientationAt.of_frequently (hπ.of_le (by simp))
    ⟨hLi, LinearMap.surjective_of_injective (f := L.toLinearMap) hLi⟩ ?_⟩
  have htend : Tendsto (fun r : ℝ => (clamp (r • val' z) : (discSurface P).carrier)) (𝓝[<] 1)
      (𝓝 z) :=
    (Continuous.tendsto' (f := fun r : ℝ => (clamp (r • val' z) : (discSurface P).carrier))
      (continuous_clamp.comp (by fun_prop)) 1 z
      (by simp only [one_smul]; exact clamp_val z)).mono_left nhdsWithin_le_nhds
  refine htend.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
  refine hin _ ?_
  have hn : ‖r • val' z‖ = r := by simp [norm_smul, hz, abs_of_pos hr.1]
  show ‖SmoothDisc.val (clamp (r • val' z))‖ < 1
  rw [val_clamp (hn.trans_le hr.2.le), hn]
  exact hr.2

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A face with half bands along its sides is covered by a map of the disc with three marked
points: smooth and orientation preserving off the marked points, the open disc goes bijectively
onto the open face and each side onto the edge on that side of the face. -/
theorem exists_facePiece (f : Fin T.numFaces) (B : ∀ m : Fin 3, T.HalfBand (f, m)) :
    ∃ π : (discSurface trianglePoints).carrier → S.carrier, Continuous π ∧
      range π = T.face f '' stdTriangle ∧
      (∀ z, π z ∈ S.marked ↔ z ∈ (discSurface trianglePoints).marked) ∧
      (∀ z, z ∉ (discSurface trianglePoints).marked → ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z ∧
        PreservesOrientationAt (discSurface trianglePoints).orientation S.orientation π z) ∧
      BijOn π (discSurface trianglePoints).interior (T.openFace f) ∧
      ∀ k, BijOn π (triangleEdge k).inner (T.edge (T.side f k)).inner := by
  obtain ⟨F, hc, hi, him, hcl, h0, h1, h2, hd, hdet, hG⟩ := T.exists_normalisedFace f B
  set P := discSurface trianglePoints
  set ι : P.carrier → ℂ := fun z => planeToComplex (SmoothDisc.val z)
  set π : P.carrier → S.carrier := fun z => T.face f (F (ι z))
  have hιc : Continuous ι := planeToComplex.continuous.comp SmoothDisc.continuous_val
  have hιi : Injective ι := planeToComplex.injective.comp SmoothDisc.val_injective
  have hιn : ∀ z, ι z ∈ closedBall (0 : ℂ) 1 := fun z => mem_closedBall_zero_iff.2
    ((norm_planeToComplex _).trans_le (SmoothDisc.norm_val_le z))
  have hιs : SurjOn ι univ (closedBall 0 1) := fun ζ hζ => by
    have hn : ‖planeToComplex.symm ζ‖ ≤ 1 := by
      rw [← norm_planeToComplex, planeToComplex.apply_symm_apply]
      exact mem_closedBall_zero_iff.1 hζ
    exact ⟨clamp (planeToComplex.symm ζ), mem_univ _, by
      simp only [ι]; rw [val_clamp hn, planeToComplex.apply_symm_apply]⟩
  have hFt : ∀ z, F (ι z) ∈ stdTriangle := fun z => hcl ▸ mem_image_of_mem _ (hιn z)
  have hFinj : Injective fun z => F (ι z) := fun z w h => hιi (hi (hιn z) (hιn w) h)
  have hint : ∀ z, z ∈ P.interior ↔ F (ι z) ∈ stdTriangleInterior := fun z => by
    rw [discSurface.mem_interior_iff, ← norm_planeToComplex, ← him]
    refine ⟨fun h => mem_image_of_mem _ (mem_ball_zero_iff.2 h), ?_⟩
    rintro ⟨w, hw, e⟩
    have e' : w = ι z := hi (ball_subset_closedBall hw) (hιn z) e
    simpa only [e'] using mem_ball_zero_iff.1 hw
  have hcorner : ∀ k, F (discTriangleCorner k) = stdTriangleVertex k := fun k => by
    fin_cases k
    exacts [h0, h1, h2]
  have hmk : ∀ z, π z ∈ S.marked ↔ z ∈ P.marked := fun z => by
    rw [T.face_mem_marked_iff (hFt z)]
    refine Iff.trans ?_ mem_trianglePoints_iff_corner.symm
    refine ⟨fun ⟨k, hk⟩ => ⟨k, hi (hιn z) ?_ (hk.symm.trans (hcorner k).symm)⟩,
      fun ⟨k, hk⟩ => ⟨k, by rw [← hcorner k, ← hk]⟩⟩
    fin_cases k <;> simp [discTriangleCorner]
  have hπc : Continuous π :=
    (T.face_continuousOn f).comp_continuous (hc.comp_continuous hιc hιn) hFt
  have hside : ∀ k, MapsTo (fun z => F (ι z)) (triangleEdge k).inner (stdTriangleSide k) := by
    intro k
    obtain ⟨e0, e1⟩ := triangleEdge_ends k
    rintro _ ⟨t, ht, rfl⟩
    refine mapsTo_stdTriangleSide_of_ends (g := fun t => F (ι (triangleEdge k t)))
      ((hc.comp_continuous hιc hιn).comp_continuousOn (triangleEdge k).continuousOn)
      (fun u hu => ?_) (by simp only [ι, e0, hcorner]) (by simp only [ι, e1, hcorner]) ht
    rcases mem_stdTriangle_cases (hFt (triangleEdge k u)) with h | h | ⟨j, hj⟩
    · exact ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left ((hint _).2 h)
        (triangleEdge_isBoundary k (mem_image_of_mem _ hu))).elim
    · exact h
    · exact ((triangleEdge k).notMem_marked u hu ((hmk _).1 (by
        simp only [π, hj]
        exact T.face_vertex_mem_marked f j))).elim
  have hsurj : ∀ k, SurjOn (fun z => F (ι z)) (triangleEdge k).inner (stdTriangleSide k) := by
    intro k y hy
    obtain ⟨ζ, hζ, rfl⟩ := hcl.superset (stdTriangleSide_subset k hy)
    obtain ⟨z, -, rfl⟩ := hιs hζ
    have hzi : z ∉ P.interior := fun h =>
      (stdTriangleSide_subset_boundary k hy).2 ((hint z).1 h)
    have hzm : z ∉ P.marked := fun h => by
      obtain ⟨j, hj⟩ := (T.face_mem_marked_iff (hFt z)).1 ((hmk z).2 h)
      exact stdTriangleVertex_notMem_side k j (hj ▸ hy)
    obtain ⟨j, hj⟩ := exists_mem_triangleSide
      ((SmoothDisc.norm_val_le z).eq_of_not_lt (discSurface.mem_interior_iff.not.1 hzi)) hzm
    rw [← inner_triangleEdge] at hj
    obtain rfl : j = k := eq_of_mem_side_of_mem_closedSector (hside j hj) (by
      rw [← sidePath_image] at hy
      obtain ⟨θ, ⟨a, b⟩, e⟩ := hy
      refine ⟨hFt z, ?_, ?_⟩ <;> simp only [← e, stdTriangleCoord_sidePath] <;>
        fin_cases k <;> simp [Fin.add_def] <;> linarith)
    exact ⟨z, hj, rfl⟩
  -- inside
  have hinside : ∀ z ∈ P.interior, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z ∧
      PreservesOrientationAt P.orientation S.orientation π z := by
    intro z hz
    set v := SmoothDisc.val z
    have hv : ‖v‖ < 1 := discSurface.mem_interior_iff.1 hz
    have hzb : planeToComplex v ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 ((norm_planeToComplex v).trans_lt hv)
    have hy : F (planeToComplex v) ∈ stdTriangleInterior := (hint z).1 hz
    have hFs : ContDiffAt ℝ ∞ (fun w => F (planeToComplex w)) v :=
      (hd.contDiffAt (isOpen_ball.mem_nhds hzb)).comp v planeToComplex.contDiff.contDiffAt
    have hf : ContMDiffAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ (T.face f) (F (planeToComplex v)) :=
      (T.face_contMDiffOn f).contMDiffAt (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds hy)
    set D : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (T.face f) (F (planeToComplex v))
    have hD : ∀ u, D u = u 0 • D (EuclideanSpace.single 0 1) +
        u 1 • D (EuclideanSpace.single 1 1) := fun u => by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg D (plane_ext (by simp) (by simp))
    refine preservesOrientationAt_of_plane_map (P := trianglePoints) hv
      (h := fun w => T.face f (F (planeToComplex w))) (hf.comp v hFs.contMDiffAt) ?_
    have hchain : HasMFDerivAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2)
        (fun w => T.face f (F (planeToComplex w))) v
        (D.comp ((fderiv ℝ F (planeToComplex v)).comp
          (planeToComplex : EuclideanPlane →L[ℝ] ℂ))) :=
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp v
        ((((hd.contDiffAt (isOpen_ball.mem_nhds hzb)).differentiableAt
          (by simp)).hasFDerivAt.comp v planeToComplex.hasFDerivAt).hasMFDerivAt)
    set A : ℂ →L[ℝ] EuclideanPlane := fderiv ℝ F (planeToComplex v)
    set L : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (fun w => T.face f (F (planeToComplex w))) v
    have hL : L = D.comp (A.comp (planeToComplex : EuclideanPlane →L[ℝ] ℂ)) := hchain.mfderiv
    have he : planeToComplex (planePoint 1 0) = 1 ∧ planeToComplex (planePoint 0 1) = I := by
      simp [planeToComplex_apply]
    show MarkedSurface.IsPositiveFrame _ (L (planePoint 1 0)) (L (planePoint 0 1))
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he.1, he.2,
      hD (A 1), hD (A I)]
    obtain ⟨κ, -, hiff⟩ := MarkedSurface.exists_isPositiveFrame_iff
      (T.face f (F (planeToComplex v)))
    refine (hiff _ _).2 ?_
    have h₀ := (hiff _ _).1 (T.face_positive f _ hy)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination mul_pos (hdet _ hzb).2 h₀
  -- along the sides
  have hrim : ∀ z, z ∉ P.interior → z ∉ P.marked → ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ π z ∧
      PreservesOrientationAt P.orientation S.orientation π z := by
    intro z hzi hzm
    have hz1 : ‖SmoothDisc.val z‖ = 1 :=
      (SmoothDisc.norm_val_le z).eq_of_not_lt (discSurface.mem_interior_iff.not.1 hzi)
    obtain ⟨k, hk⟩ := exists_mem_triangleSide hz1 hzm
    have hmem : π z ∈ (T.edge (T.side f k)).inner :=
      (T.face_side f k).mapsTo (hside k ((inner_triangleEdge k).symm ▸ hk))
    obtain ⟨s, hs : (B k).toFun (s, 0) = π z⟩ := (B k).range_line.symm ▸ hmem
    have hFl : F (ι z) = (B k).lift (s, 0) :=
      (T.face_side f k).injOn (hside k ((inner_triangleEdge k).symm ▸ hk)) ((B k).lift_mem_side s)
        (hs.symm.trans ((B k).face_lift (z := (s, 0)) le_rfl).symm)
    obtain ⟨G, hGs, hGz, hGb, hev⟩ := hG k s (ι z) ((norm_planeToComplex _).trans hz1) hFl
    refine preservesOrientationAt_of_halfPlane_map hz1 (B k).contMDiffOn
      (B k).injective_mfderivWithin hGs hGb.1 ?_ fun w hw =>
        (hinside w (discSurface.mem_interior_iff.2 hw)).2
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hιc.tendsto z,
      Eventually.of_forall hιn⟩).eventually hev] with w ⟨hw, hl⟩
    exact ⟨hw, by show T.face f (F (ι w)) = _; rw [← hl]; exact (B k).face_lift hw⟩
  refine ⟨π, hπc, ?_, hmk, fun z hz => ?_, ⟨fun z hz => mem_image_of_mem _ ((hint z).1 hz),
    fun z hz w hw h => hFinj (T.face_injOn f ((hint z).1 hz) ((hint w).1 hw) h),
    fun x hx => ?_⟩, fun k => ⟨fun z hz => (T.face_side f k).mapsTo (hside k hz),
    fun z hz w hw h => hFinj ((T.face_side f k).injOn (hside k hz) (hside k hw) h),
    fun x hx => ?_⟩⟩
  · refine subset_antisymm (range_subset_iff.2 fun z => mem_image_of_mem _ (hFt z)) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨ζ, hζ, rfl⟩ := hcl.superset hy
    obtain ⟨z, -, rfl⟩ := hιs hζ
    exact mem_range_self z
  · by_cases hzi : z ∈ P.interior
    exacts [hinside z hzi, hrim z hzi hz]
  · obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨ζ, hζ, rfl⟩ := him.superset hy
    obtain ⟨z, -, rfl⟩ := hιs (ball_subset_closedBall hζ)
    exact ⟨z, (hint z).2 hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := (T.face_side f k).surjOn hx
    obtain ⟨z, hz, rfl⟩ := hsurj k hy
    exact ⟨z, hz, rfl⟩

end IdealTriangulation

end Canon

end
