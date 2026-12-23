/-
Images of bands under maps of surfaces, and the directions of their ends.
-/
import Canon.Bridge.Proofs.Skein.Marked.Flatten
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Lemmas.Manifold.Orientation.BoundaryCurve
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Images of bands under maps of surfaces

A smooth injective map of surfaces with bijective differentials which keeps interior points in the
interior carries rectangles over its source to rectangles over its target, and untwisted ones to
untwisted ones.  When it preserves the orientation it keeps the direction in which an end of a
rectangle runs along the boundary.

## Main results

* `MixedLemmas.Skein.isRectBand_map`, `MixedLemmas.Skein.isUntwistedBand_map`: images of rectangles.
* `MixedLemmas.Skein.exists_pos_chartSign_mul_differential`: directions along the boundary.
-/

open Set Filter Function Manifold Skein Skein.MarkedBridge Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace MixedLemmas.Skein

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] (oX : Canon.ManifoldOrientation (𝓡∂ 2) X)
  (oY : Canon.ManifoldOrientation (𝓡∂ 2) Y)

/-- A linear map between tangent planes which preserves the orientations has a determinant with
the sign of their product in the charts. -/
theorem chartSign_mul_chartSign_mul_det_pos {x : X} {y : Y}
    {T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h : Canon.PreservesOrientation T (oX.orient x) (oY.orient y)) :
    0 < chartSign oX x * chartSign oY y * LinearMap.det T := by
  classical
  rcases (oX.orient x).eq_or_eq_neg (oY.orient y) (Fintype.card_fin _) with e | e
  · rw [show chartSign oX x = chartSign oY y by unfold chartSign; rw [e], chartSign_mul_self,
      one_mul]
    exact (Canon.preservesOrientation_self_iff_det_pos T _).1 (e ▸ h)
  · have hs : chartSign oX x = -chartSign oY y := by
      unfold chartSign
      rw [e]
      generalize oY.orient y = b
      induction b using Module.Ray.ind with | h f hf =>
      have hne : f stdFrame ≠ 0 := by
        have hb : ⇑((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) = stdFrame := by
          funext i
          simp [stdFrame]
        rw [← hb]
        exact (f.map_basis_ne_zero_iff _).2 hf
      rw [Canon.isPositiveFrame_neg_rayOfNeZero, Canon.isPositiveFrame_rayOfNeZero]
      rcases hne.lt_or_gt with h | h <;> simp [h, h.not_gt]
    have hd : LinearMap.det T ≠ 0 := (LinearEquiv.ofBijective T h.bijective).isUnit_det'.ne_zero
    have hn : ¬ 0 < LinearMap.det T := fun hp =>
      h.not_neg (e ▸ (Canon.preservesOrientation_self_iff_det_pos T _).2 hp)
    rw [hs, neg_mul, chartSign_mul_self, neg_one_mul, neg_pos]
    exact (not_lt.1 hn).lt_of_ne hd

/-- A map between oriented surfaces which preserves the orientation, at a boundary point with a
boundary point as image, keeps the direction along the boundary. -/
theorem exists_pos_chartSign_mul_differential {f : X → Y} {x : X}
    (hf : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) f x) (hx : (𝓡∂ 2).IsBoundaryPoint x)
    (hy : (𝓡∂ 2).IsBoundaryPoint (f x))
    (ho : Canon.PreservesOrientation (Canon.differential (𝓡∂ 2) (𝓡∂ 2) f x).toLinearMap
      (oX.orient x) (oY.orient (f x))) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 →
      chartSign oY (f x) * Canon.differential (𝓡∂ 2) (𝓡∂ 2) f x v 1 =
        c * (chartSign oX x * v 1) := by
  set D := Canon.differential (𝓡∂ 2) (𝓡∂ 2) f x
  have hneg : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 < 0 → D v 0 < 0 := fun v hv =>
    ((isOutwardPointing_iff_apply_zero_neg _ _).1 (IsOutwardPointing.map_mfderiv hf ho.bijective hy
      ((isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hx, hv⟩))).2
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have ha : 0 < D e₀ 0 := by
    have := hneg (-e₀) (by simp [e₀])
    rwa [map_neg, PiLp.neg_apply, neg_lt_zero] at this
  have hb : D e₁ 0 = 0 := by
    have key : ∀ r : ℝ, r * D e₁ 0 ≤ 0 := fun r => by
      by_contra! h
      have := hneg (r • e₁ - (r * D e₁ 0 / D e₀ 0) • e₀) (by
        simpa [e₀, e₁] using div_pos h ha)
      simp [div_mul_cancel₀ _ ha.ne'] at this
    linarith [key 1, key (-1)]
  have hdet := chartSign_mul_chartSign_mul_det_pos oX oY ho
  change 0 < _ * D.det at hdet
  rw [det_plane_eq_mul_of_apply_single_one_zero D hb] at hdet
  refine ⟨chartSign oX x * chartSign oY (f x) * D e₁ 1, ?_, fun v hv => ?_⟩
  · have : 0 < D e₀ 0 * (chartSign oX x * chartSign oY (f x) * D e₁ 1) := by
      convert hdet using 1
      ring
    exact (mul_pos_iff_of_pos_left ha).1 this
  · have hv' : v = v 1 • e₁ := by
      ext i
      fin_cases i <;> simp [hv, e₁]
    have e : D v 1 = v 1 * D e₁ 1 := by
      conv_lhs => rw [hv', map_smul, PiLp.smul_apply, smul_eq_mul]
    rw [e]
    linear_combination (-(chartSign oY (f x) * v 1 * D e₁ 1)) * chartSign_mul_self oX x

/-! ### Images of bands -/

section Map

variable {f : X → Y} {g : ℝ × ℝ → X × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ Y] in
/-- The image of a rectangle under an embedding of surfaces, which may send boundary points to
interior points but not at the ends of the rectangle. -/
theorem isRectBand_map (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    (hint : ∀ x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (f x))
    (hg : IsRectBand (𝓡∂ 2) g)
    (he : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (𝓡∂ 2).IsBoundaryPoint (f (g p).1)) :
    IsRectBand (𝓡∂ 2) (Prod.map f (id : ℝ → ℝ) ∘ g) := by
  have hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    hf.prodMap contMDiff_id
  refine ⟨hΦ.comp_contMDiffOn hg.smooth, fun p hp => ?_,
    (hinj.prodMap injective_id).comp_injOn hg.injOn, fun p hp => ?_⟩
  · rw [mfderiv_comp_mfderivWithin p (hΦ.mdifferentiableAt (by simp))
      ((hg.smooth.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (injective_mfderiv_prodMap_id_real (hf.mdifferentiableAt (by simp)) (hd _)).comp
      (hg.immersion p hp)
  · refine ⟨fun hb => ?_, fun h => TangleStack.mem_boundary_prod_real_iff.2 (he p hp h)⟩
    by_contra h
    have hi : (𝓡∂ 2).IsInteriorPoint (g p).1 :=
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb' =>
        h ((hg.boundary_iff p hp).1 (TangleStack.mem_boundary_prod_real_iff.2 hb'))
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hi)
      (TangleStack.mem_boundary_prod_real_iff.1 hb)

omit [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ Y] in
/-- Such images of untwisted rectangles are untwisted. -/
theorem isUntwistedBand_map (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    (hint : ∀ x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (f x))
    (hg : IsUntwistedBand (𝓡∂ 2) g)
    (he : ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (𝓡∂ 2).IsBoundaryPoint (f (g p).1)) :
    IsUntwistedBand (𝓡∂ 2) (Prod.map f (id : ℝ → ℝ) ∘ g) := by
  obtain ⟨G, hG, hsys, hends, hzero, hflat⟩ := hg
  have hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    hf.prodMap contMDiff_id
  refine ⟨fun u l => Prod.map f (id : ℝ → ℝ) ∘ G u l, ⟨fun i => i.elim0,
    fun l => hΦ.comp_contMDiffOn (hG.2 l)⟩, fun u hu => ?_,
    fun u hu p hp hp' => congrArg (Prod.map f (id : ℝ → ℝ)) (hends u hu p hp hp'),
    fun p hp => congrArg (Prod.map f (id : ℝ → ℝ)) (hzero p hp), fun p hp => ?_⟩
  · refine isBandSystem_single_iff.2 (isRectBand_map hf hinj hd hint
      (isBandSystem_single_iff.1 (hsys u hu)) fun p hp hpe => ?_)
    rw [hends u hu p hp hpe]
    exact he p hp hpe
  · have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => (G 1 0 q).1) bandRect :=
      contMDiff_fst.comp_contMDiffOn ((hsys 1 ⟨zero_le_one, le_rfl⟩).2.1 0)
    show Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (f ∘ fun q => (G 1 0 q).1) bandRect p)
    rw [mfderiv_comp_mfderivWithin p (hf.mdifferentiableAt (by simp))
      ((hsm.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (hd _).comp (hflat p hp)

omit [IsManifold (𝓡∂ 2) ∞ X] [IsManifold (𝓡∂ 2) ∞ Y] in
/-- The velocity across the image of a rectangle. -/
theorem bandAcross_map (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hg : IsRectBand (𝓡∂ 2) g) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : (bandAcross (Prod.map f (id : ℝ → ℝ) ∘ g) p).1 =
      Canon.differential (𝓡∂ 2) (𝓡∂ 2) f (g p).1 (bandAcross g p).1 := by
  have hΦ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map f (id : ℝ → ℝ)) :=
    hf.prodMap contMDiff_id
  have hc := mfderiv_comp_mfderivWithin p (hΦ.mdifferentiableAt (x := g p) (by simp))
    ((hg.smooth.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)
  rw [mfderiv_prodMap (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id] at hc
  exact congrArg Prod.fst (DFunLike.congr_fun hc ((0 : ℝ), (1 : ℝ)))

end Map

end MixedLemmas.Skein
