/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.SkeinStructure.StateSurface.LowerRegions
import Canon.Lemmas.Topology.CircleMaps

/-!
# The complement of a state surface is connected

The open upper half space less an all-`A` state surface is connected, and so is the open lower
half space less the bands, in which the interiors of the discs are the rest of the surface.  Each
disc has a point of its rim outside every box, and round this point both of its sides reach the
upper half space.

## Main results

* `SkeinStructure.StateSurface.LowerSystem.isConnected_compl_surface`
* `SkeinStructure.StateSurface.isPathConnected_compl_stereoInv_surface`
-/

noncomputable section

open Set Metric Topology Diagram Diagram.PlaneDiagram
open scoped Manifold ContDiff

namespace SkeinStructure.StateSurface

/-- An embedded circle in the plane lies on no family of finitely many disjoint arcs. -/
theorem not_image_rim_subset_arcs {κ : Type*} [Finite κ]
    {f : closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    (hinj : InjOn f {z | ‖(z : ℂ)‖ = 1}) {g : κ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hg : ∀ k, Continuous (g k)) (hgi : ∀ k, InjOn (g k) (Icc 0 1))
    (hdis : Pairwise fun k l => Disjoint (g k '' Icc 0 1) (g l '' Icc 0 1)) :
    ¬ f '' {z | ‖(z : ℂ)‖ = 1} ⊆ ⋃ k, g k '' Icc 0 1 := by
  intro h
  set ι : Circle → closedBall (0 : ℂ) 1 := fun w =>
    ⟨(w : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩
  have hmaps : ∀ w, f (ι w) ∈ f '' {z | ‖(z : ℂ)‖ = 1} := fun w =>
    mem_image_of_mem f (show ‖(ι w : ℂ)‖ = 1 from Circle.norm_coe w)
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h (hmaps 1))
  have hmem : ∀ w, f (ι w) ∈ g i '' Icc 0 1 := fun w => by
    have hclosed : ∀ k, IsClosed (g k '' Icc 0 1) := fun k =>
      (isCompact_Icc.image (hg k)).isClosed
    by_contra hw
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h (hmaps w))
    have hki : k ≠ i := fun e => hw (e ▸ hk)
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (isPreconnected_range (hf.comp hι))
      _ (⋃ l : {l // l ≠ i}, g l '' Icc 0 1) (hclosed i)
      (isClosed_iUnion_of_finite fun l => hclosed l)
      (by
        rintro _ ⟨v, rfl⟩
        obtain ⟨l, hl⟩ := mem_iUnion.1 (h (hmaps v))
        by_cases hli : l = i
        · exact Or.inl (hli ▸ hl)
        · exact Or.inr (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩))
      ⟨_, ⟨1, rfl⟩, hi⟩ ⟨_, ⟨w, rfl⟩, mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩⟩
    obtain ⟨⟨l, hl⟩, hy'⟩ := mem_iUnion.1 hy'
    exact disjoint_left.1 (hdis hl) hy' hy
  choose r hr hrw using hmem
  have hemb : IsEmbedding ((Icc (0 : ℝ) 1).domRestrict (g i)) :=
    ((hg i).continuousOn.domRestrict.isClosedEmbedding (injOn_iff_injective.1 (hgi i))).isEmbedding
  have hrc : Continuous fun w => (⟨r w, hr w⟩ : Icc (0 : ℝ) 1) := by
    refine hemb.continuous_iff.2 ?_
    convert hf.comp hι using 1
    exact funext fun w => hrw w
  refine Circle.not_injective_of_continuous (continuous_subtype_val.comp hrc) fun w w' e => ?_
  have e' : r w = r w' := e
  have := hinj (Circle.norm_coe w) (Circle.norm_coe w') ((hrw w).symm.trans (e' ▸ hrw w'))
  exact Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) this)

namespace LowerSystem

variable {ι : Type*} {m : ℕ} (S : LowerSystem ι m)

/-- The surface is compact. -/
theorem isCompact_surface [Finite ι] : IsCompact S.surface :=
  (isCompact_iUnion fun j => isCompact_range (S.isEmbedding j).continuous).union
    (isCompact_iUnion fun x => (S.box x).isCompact_band)

/-- A rim that runs in the plane outside the boxes and on the corner segments in them has a point
outside all the boxes. -/
theorem exists_rim_notMem_box [Finite ι] (j : Fin m)
    (hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → vertProj (S.Δ j z) ∉
      (⋃ x, S.φ x '' square) \ ⋃ x, S.φ x '' cornerSegments) :
    ∃ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ∧ ∀ x, vertProj (S.Δ j z) ∉ S.φ x '' square := by
  by_contra! hno
  let w : Bool → ℝ → ℝ × ℝ := fun c u =>
    ((1 - u) * cond c 1 (-1), -(u * cond c 1 (-1)))
  have hw : ∀ c u, u ∈ Icc (0 : ℝ) 1 → w c u ∈ square := fun c u hu =>
    model_mem_square (by cases c <;> simp) hu
  refine not_image_rim_subset_arcs (f := fun z => vertProj (S.Δ j z))
    (g := fun i : ι × Bool => fun u => S.φ i.1 (w i.2 u))
    (continuous_vertProj.comp (S.isEmbedding j).continuous) ?_
    (fun i => (S.box i.1).contDiff.continuous.comp (by fun_prop)) ?_ ?_ ?_
  · intro z hz v hv e
    refine (S.isEmbedding j).injective ?_
    ext k
    fin_cases k
    · exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) e
    · exact congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) e
    · exact ((S.rim j z).2.2 hz).trans ((S.rim j v).2.2 hv).symm
  · rintro ⟨x, c⟩ u hu v hv e
    have h := Prod.ext_iff.1 ((S.box x).injOn (hw c u hu) (hw c v hv) e)
    cases c <;> simp [w] at h <;> linarith
  · rintro ⟨x, c⟩ ⟨y, d⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    obtain rfl : x = y := by
      by_contra hxy
      exact disjoint_left.1 (S.disjoint_box hxy) (mem_image_of_mem _ (hw c u hu))
        ⟨_, hw d v hv, e⟩
    have h := Prod.ext_iff.1 ((S.box x).injOn (hw d v hv) (hw c u hu) e)
    cases c <;> cases d <;> simp [w] at h hne <;> linarith [h.1, h.2, hu.1, hu.2, hv.1, hv.2]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := hno z hz
    obtain ⟨y, hy⟩ := mem_iUnion.1 (by_contra fun h => hrim z hz ⟨mem_iUnion.2 ⟨x, hx⟩, h⟩)
    obtain ⟨_, ⟨s, u, hs, hu, rfl⟩, hq⟩ := hy
    rcases hs with rfl | rfl
    · exact mem_iUnion.2 ⟨(y, true), u, hu, hq⟩
    · exact mem_iUnion.2 ⟨(y, false), u, hu, hq⟩

/-- If one component of the complement of the surface holds the upper half space, then near an
interior point of a disc with a rim point outside the boxes there is only that component and the
disc itself: both sides reach the upper half space round the free point of the rim. -/
theorem eventually_mem_component_or_disc [Finite ι] {p₀ : EuclideanSpace ℝ (Fin 3)}
    (hup : {r : EuclideanSpace ℝ (Fin 3) | 0 < r 2} \ S.surface ⊆
      connectedComponentIn S.surfaceᶜ p₀)
    {j : Fin m} {q : closedBall (0 : ℂ) 1} (hq : ‖(q : ℂ)‖ = 1)
    (hqbox : ∀ x, vertProj (S.Δ j q) ∉ S.φ x '' square)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ < 1) :
    ∀ᶠ p in 𝓝 (S.Δ j z), p ∈ connectedComponentIn S.surfaceᶜ p₀ ∨ p ∈ range (S.Δ j) := by
  obtain ⟨e, he, heΔ⟩ := S.flat j
  set W : Set (EuclideanSpace ℝ (Fin 3)) :=
    ((⋃ k ∈ {k | k ≠ j}, range (S.Δ k)) ∪ ⋃ x, band (S.φ x) (S.a x) (S.b x))ᶜ
  have hW : IsOpen W := (((toFinite _).isClosed_biUnion fun k _ =>
    (isCompact_range (S.isEmbedding k).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun x => (S.box x).isCompact_band.isClosed)).isOpen_compl
  -- the segment from `z` to `q` in the chart meets nothing but the disc
  have hseg : ∀ w ∈ segment ℝ (z : ℂ) q, ‖w‖ ≤ 1 ∧ (‖w‖ = 1 → w = q) := by
    rintro w ⟨s, t, hs, ht, hst, rfl⟩
    rw [Complex.real_smul, Complex.real_smul]
    have hle : ‖(s : ℂ) * z + (t : ℂ) * q‖ ≤ s * ‖(z : ℂ)‖ + t := by
      refine (norm_add_le _ _).trans ?_
      simp [abs_of_nonneg hs, abs_of_nonneg ht, hq]
    refine ⟨by nlinarith, fun h1 => ?_⟩
    obtain rfl : s = 0 := by nlinarith
    obtain rfl : t = 1 := by linarith
    simp
  have hKW : segment ℝ (z : ℂ) q ×ˢ {(0 : ℝ)} ⊆ e ⁻¹' W := by
    rintro ⟨w, t⟩ ⟨hw, rfl : t = 0⟩
    obtain ⟨hw1, hwq⟩ := hseg w hw
    rw [mem_preimage, heΔ ⟨w, mem_closedBall_zero_iff.2 hw1⟩]
    rintro (hbad | hbad)
    · obtain ⟨k, hk, hkr⟩ := mem_iUnion₂.1 hbad
      exact disjoint_left.1 (S.disjoint_disc hk) hkr (mem_range_self _)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hbad
      have h2 : S.Δ j ⟨w, mem_closedBall_zero_iff.2 hw1⟩ 2 = 0 :=
        S.meet j x ⟨mem_range_self _, hx⟩
      obtain rfl := hwq ((S.rim j _).2.1 h2)
      obtain ⟨s, hs, u, hu, hp⟩ := hx
      exact hqbox x ⟨_, model_mem_square hs hu, by rw [hp, vertProj_lift]⟩
  have hKc : IsCompact (segment ℝ (z : ℂ) q ×ˢ {(0 : ℝ)}) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).prod isCompact_singleton
  obtain ⟨δ, hδ, hδW⟩ := hKc.exists_thickening_subset_open (hW.preimage he.continuous) hKW
  set T : Set ℂ := thickening δ (segment ℝ (z : ℂ) q)
  have hT : ∀ w ∈ T, ∀ t ∈ Ioo (-δ) δ, e (w, t) ∈ W := fun w hw t ht => by
    obtain ⟨v, hv, hwv⟩ := mem_thickening_iff.1 hw
    refine hδW (mem_thickening_iff.2 ⟨(v, 0), ⟨hv, rfl⟩, ?_⟩)
    rw [Prod.dist_eq]
    simpa [Real.dist_eq] using max_lt hwv (abs_lt.2 ht)
  have hqT : ball (q : ℂ) δ ⊆ T := fun w hw =>
    mem_thickening_iff.2 ⟨q, right_mem_segment ℝ _ _, hw⟩
  have hoff : ∀ w ∈ T, ∀ t ∈ Ioo (-δ) δ, t ≠ 0 ∨ 1 < ‖w‖ → e (w, t) ∈ S.surfaceᶜ := by
    rintro w hw t ht hne (hd | hb)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hd
      by_cases hkj : k = j
      · subst hkj
        obtain ⟨v, hv⟩ := hk
        rw [← heΔ v] at hv
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he.injective hv)
        rcases hne with hne | hne
        · exact hne h2.symm
        · have := mem_closedBall_zero_iff.1 v.2
          rw [show (v : ℂ) = w from h1] at this
          linarith
      · exact hT w hw t ht (Or.inl (mem_biUnion hkj hk))
    · exact hT w hw t ht (Or.inr hb)
  -- the chart less the disc round the segment is connected
  set M : Set (ℂ × ℝ) :=
    (ball (q : ℂ) δ ∩ {w | 1 < (starRingEnd ℂ (q : ℂ) * w).re}) ×ˢ Ioo (-δ) δ
  set N : Set (ℂ × ℝ) := T ×ˢ Ioo 0 δ ∪ M ∪ T ×ˢ Ioo (-δ) 0
  have hNsub : e '' N ⊆ S.surfaceᶜ := by
    rintro _ ⟨⟨w, t⟩, (⟨hw, ht⟩ | ⟨⟨hw, hre⟩, ht⟩) | ⟨hw, ht⟩, rfl⟩
    · exact hoff w hw t ⟨by linarith [ht.1], ht.2⟩ (Or.inl ht.1.ne')
    · refine hoff w (hqT hw) t ht (Or.inr ?_)
      have := (Complex.re_le_norm _).trans_eq (norm_mul (starRingEnd ℂ (q : ℂ)) w)
      rw [RCLike.norm_conj, hq, one_mul] at this
      exact lt_of_lt_of_le hre this
    · exact hoff w hw t ⟨ht.1, by linarith [ht.2]⟩ (Or.inl ht.2.ne)
  have hNc : IsPreconnected N := by
    have hTc : IsPreconnected T := ((convex_segment (z : ℂ) q).thickening δ).isPreconnected
    have hMc : IsPreconnected M := by
      refine (Convex.isPreconnected ((convex_ball _ _).inter ?_)).prod isPreconnected_Ioo
      exact convex_halfSpace_gt ((Complex.reCLM.comp
        (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (q : ℂ)))).toLinearMap.isLinear) 1
    set v : ℂ := ((1 + δ / 2 : ℝ) : ℂ) * q
    have hv : v ∈ ball (q : ℂ) δ := by
      rw [mem_ball, dist_eq_norm,
        show v - q = ((δ / 2 : ℝ) : ℂ) * q by simp only [v]; push_cast; ring, norm_mul, hq,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    have hvre : 1 < (starRingEnd ℂ (q : ℂ) * v).re := by
      simp only [v]
      rw [mul_left_comm, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hq]
      simp
      linarith
    refine IsPreconnected.union (v, -(δ / 2)) ?_ ?_ (IsPreconnected.union (v, δ / 2) ?_ ?_
      (hTc.prod isPreconnected_Ioo) hMc) (hTc.prod isPreconnected_Ioo)
    · exact Or.inr ⟨⟨hv, hvre⟩, by constructor <;> linarith⟩
    · exact ⟨hqT hv, by constructor <;> linarith⟩
    · exact ⟨hqT hv, by constructor <;> linarith⟩
    · exact ⟨⟨hv, hvre⟩, by constructor <;> linarith⟩
  -- it has a point above the plane
  have hNC : e '' N ⊆ connectedComponentIn S.surfaceᶜ p₀ := by
    have hO : IsOpen (ball (q : ℂ) δ ×ˢ Ioo (-δ) δ ∩ (fun p => e p 2) ⁻¹' Ioi 0) :=
      (isOpen_ball.prod isOpen_Ioo).inter
        (isOpen_Ioi.preimage ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
          p 2).comp
          he.continuous))
    have hne : (ball (q : ℂ) δ ×ˢ Ioo (-δ) δ ∩ (fun p => e p 2) ⁻¹' Ioi 0).Nonempty := by
      obtain ⟨ε, hε, hεimg⟩ := Metric.mem_nhds_iff.1 ((heΔ q) ▸ he.isOpenMap.image_mem_nhds
        (prod_mem_nhds (ball_mem_nhds (q : ℂ) hδ) (Ioo_mem_nhds (by linarith) hδ)) :
        e '' (ball (q : ℂ) δ ×ˢ Ioo (-δ) δ) ∈ 𝓝 (S.Δ j q))
      obtain ⟨p, hp, hpe⟩ := hεimg (a := S.Δ j q + (ε / 2) • up) (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, EuclideanSpace.norm_eq]
        simp [up, Fin.sum_univ_three, abs_of_pos hε, hε])
      refine ⟨p, hp, ?_⟩
      rw [mem_preimage, hpe, mem_Ioi, add_smul_up_two, (S.rim j q).2.2 hq]
      linarith
    have hdense : Dense {p : ℂ × ℝ | p.2 ≠ 0} :=
      (dense_compl_singleton (0 : ℝ)).preimage isOpenMap_snd
    obtain ⟨⟨w, t⟩, ⟨⟨hw, ht⟩, ht2⟩, ht0⟩ := hdense.inter_open_nonempty _ hO hne
    have hwN : (w, t) ∈ N := by
      rcases lt_or_gt_of_ne ht0 with h | h
      · exact Or.inr ⟨hqT hw, ht.1, h⟩
      · exact Or.inl (Or.inl ⟨hqT hw, h, ht.2⟩)
    have hwC := hup ⟨ht2, hNsub (mem_image_of_mem e hwN)⟩
    rw [connectedComponentIn_eq hwC]
    exact (hNc.image _ he.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem e hwN) hNsub
  have hn : e '' (ball (z : ℂ) (min δ (1 - ‖(z : ℂ)‖)) ×ˢ Ioo (-δ) δ) ∈ 𝓝 (S.Δ j z) := by
    rw [← heΔ z]
    exact he.isOpenMap.image_mem_nhds (prod_mem_nhds (ball_mem_nhds _ (lt_min hδ (by linarith)))
      (Ioo_mem_nhds (by linarith) hδ))
  filter_upwards [hn] with _ ⟨⟨w, t⟩, ⟨hw, ht⟩, hwt⟩
  rw [← hwt]
  rw [mem_ball] at hw
  have hwT : w ∈ T := mem_thickening_iff.2
    ⟨z, left_mem_segment ℝ _ _, hw.trans_le (min_le_left _ _)⟩
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact Or.inl (hNC (mem_image_of_mem e (Or.inr ⟨hwT, ht.1, h⟩)))
  · refine Or.inr ⟨⟨w, mem_closedBall_zero_iff.2 ?_⟩, (heΔ _).symm⟩
    have := norm_le_norm_add_norm_sub' w (z : ℂ)
    rw [← dist_eq_norm] at this
    linarith [min_le_right δ (1 - ‖(z : ℂ)‖)]
  · exact Or.inl (hNC (mem_image_of_mem e (Or.inl (Or.inl ⟨hwT, h, ht.2⟩))))

/-- **Off the surface space is connected**, if the upper half space less the surface is connected
and each disc has a rim point outside the boxes. -/
theorem isConnected_compl_surface [Finite ι]
    (hupper : IsPathConnected ({r : EuclideanSpace ℝ (Fin 3) | 0 < r 2} \ S.surface))
    (hfree : ∀ j, ∃ z : closedBall (0 : ℂ) 1,
      ‖(z : ℂ)‖ = 1 ∧ ∀ x, vertProj (S.Δ j z) ∉ S.φ x '' square) :
    IsConnected S.surfaceᶜ := by
  have hK := S.isCompact_surface
  have hopen : IsOpen S.surfaceᶜ := hK.isClosed.isOpen_compl
  obtain ⟨p₁, hp₁, hp₁F⟩ := hupper.nonempty
  set C := connectedComponentIn S.surfaceᶜ p₁ with hC
  have hup : {r : EuclideanSpace ℝ (Fin 3) | 0 < r 2} \ S.surface ⊆ C :=
    hupper.isConnected.isPreconnected.subset_connectedComponentIn ⟨hp₁, hp₁F⟩ fun r hr => hr.2
  -- the points of the plane off the surface
  have hplane : ∀ q, q ∉ S.surface → q 2 = 0 → q ∈ C := by
    intro q hq hq2
    obtain ⟨ε, hε, hεF⟩ := Metric.isOpen_iff.1 hopen q hq
    have hmem : q + (ε / 2) • up ∈ ball q ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, EuclideanSpace.norm_eq]
      simp [up, Fin.sum_univ_three, abs_of_pos hε, hε]
    have hC' := hup ⟨show 0 < (q + (ε / 2) • up) 2 by rw [add_smul_up_two, hq2]; linarith,
      hεF hmem⟩
    rw [hC, connectedComponentIn_eq hC']
    exact (convex_ball q ε).isPreconnected.subset_connectedComponentIn hmem hεF
      (mem_ball_self hε)
  -- the lower half space
  set X : Set (EuclideanSpace ℝ (Fin 3)) :=
    {q | q 2 < 0} \ ⋃ x, band (S.φ x) (S.a x) (S.b x)
  have hXc : IsPreconnected X :=
    (isSimplyConnected_neg_diff_bands S.box
      S.disjoint_box).isPathConnected.isConnected.isPreconnected
  have hXo : IsOpen X := (isOpen_lt (by fun_prop) continuous_const).sdiff
    (isClosed_iUnion_of_finite fun x => (S.box x).isCompact_band.isClosed)
  have hAo : IsOpen (X ∩ (C ∪ ⋃ j, range (S.Δ j))) := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨hpX, hp | hp⟩
    · exact Filter.mem_of_superset ((hXo.inter hopen.connectedComponentIn).mem_nhds ⟨hpX, hp⟩)
        fun q hq => ⟨hq.1, Or.inl hq.2⟩
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, hqbox⟩ := hfree j
      have hz : ‖(z : ℂ)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h =>
        (ne_of_lt hpX.1) ((S.rim j z).2.2 h)
      filter_upwards [S.eventually_mem_component_or_disc hup hq hqbox hz, hXo.mem_nhds hpX]
        with r hr hrX
      exact ⟨hrX, hr.imp id fun h => mem_iUnion.2 ⟨j, h⟩⟩
  have hXA : X ⊆ X ∩ (C ∪ ⋃ j, range (S.Δ j)) := by
    refine hXc.subset_left_of_subset_union hAo
      (isOpen_biUnion fun q (_ : q ∈ S.surfaceᶜ \ C) => hopen.connectedComponentIn
        (x := q)) ?_ ?_ ?_
    · refine disjoint_left.2 ?_
      rintro q ⟨hqX, hq⟩ hq'
      obtain ⟨r, ⟨hr, hrC⟩, hqr⟩ := mem_iUnion₂.1 hq'
      rcases hq with hq | hq
      · refine hrC ?_
        rw [hC, connectedComponentIn_eq hq, ← connectedComponentIn_eq hqr]
        exact mem_connectedComponentIn hr
      · exact connectedComponentIn_subset _ _ hqr (Or.inl hq)
    · intro q hq
      by_cases hqF : q ∈ S.surface
      · exact Or.inl ⟨hq, Or.inr (hqF.resolve_right hq.2)⟩
      by_cases hqC : q ∈ C
      · exact Or.inl ⟨hq, Or.inl hqC⟩
      · exact Or.inr (mem_biUnion (x := q) ⟨hqF, hqC⟩ (mem_connectedComponentIn hqF))
    · obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
      set p₀ : EuclideanSpace ℝ (Fin 3) := lift !₂[|B| + 3, 0] 0 with hp₀
      have hball : ball p₀ 2 ⊆ S.surfaceᶜ := fun p hp hpF => by
        have h1 := hB p hpF
        have h2 := norm_sub_norm_le p₀ p
        have h3 : |B| + 3 ≤ ‖p₀‖ := by
          simpa [hp₀, lift, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |B| + 3)] using
            PiLp.norm_apply_le p₀ 0
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hp
        linarith [le_abs_self B]
      have hmem : lift !₂[|B| + 3, 0] (-1) ∈ ball p₀ 2 := by
        rw [mem_ball, dist_eq_norm, hp₀, EuclideanSpace.norm_eq]
        simp [lift, Fin.sum_univ_three]
      have h0 := hplane p₀ (hball (mem_ball_self two_pos)) (by simp [hp₀, lift])
      have hlC : lift !₂[|B| + 3, 0] (-1) ∈ C := by
        rw [hC, connectedComponentIn_eq h0]
        exact (convex_ball p₀ 2).isPreconnected.subset_connectedComponentIn
          (mem_ball_self two_pos) hball hmem
      have hlX : lift !₂[|B| + 3, 0] (-1) ∈ X :=
        ⟨by simp [lift], fun h => hball hmem (Or.inr h)⟩
      exact ⟨_, hlX, hlX, Or.inl hlC⟩
  have hall : S.surfaceᶜ ⊆ C := fun q hq => by
    rcases lt_trichotomy (q 2) 0 with h | h | h
    · exact (hXA ⟨h, fun hb => hq (Or.inr hb)⟩).2.resolve_right fun hd => hq (Or.inl hd)
    · exact hplane q hq h
    · exact hup ⟨h, hq⟩
  refine ⟨⟨p₁, hp₁F⟩, ?_⟩
  rw [← Subset.antisymm (connectedComponentIn_subset _ _) hall]
  exact isPreconnected_connectedComponentIn

end LowerSystem

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- Off an all-`A` state surface space is connected. -/
theorem isConnected_compl_surface (h : D.IsAllAStateSurface L F) : IsConnected Fᶜ := by
  have hupper := (isSimplyConnected_setOf_pos_diff h).isPathConnected
  obtain ⟨m, S, rfl, -, hcirc⟩ := exists_lowerSystem h
  have : Finite D.crossings := D.finite_crossings.to_subtype
  refine S.isConnected_compl_surface hupper fun j => S.exists_rim_notMem_box j fun z hz hbad => ?_
  obtain ⟨q, hq, hqe⟩ := hcirc.subset (mem_iUnion.2 ⟨j, z, hz, rfl⟩)
  rw [← hqe, vertProj_lift] at hbad
  rcases hq with ⟨-, hq⟩ | hq
  · exact hq hbad.1
  · exact hbad.2 hq

/-- The complement in the sphere of an all-`A` state surface is path connected. -/
theorem isPathConnected_compl_stereoInv_surface (h : D.IsAllAStateSurface L F) :
    IsPathConnected (Knot.stereoInv '' F)ᶜ := by
  have hconn := isConnected_compl_surface h
  obtain ⟨m, S, rfl, -, -⟩ := exists_lowerSystem h
  have : Finite D.crossings := D.finite_crossings.to_subtype
  have hU : IsOpen (Knot.stereoInv '' S.surface)ᶜ :=
    (S.isCompact_surface.image Knot.continuous_stereoInv).isClosed.isOpen_compl
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  refine hU.isConnected_iff_isPathConnected.1 ?_
  refine (hconn.image _ Knot.continuous_stereoInv.continuousOn).subset_closure
    (by rw [image_compl_eq_range_sdiff_image Knot.stereoInv_injective]; exact fun p hp => hp.2)
    fun p hp => ?_
  by_cases hr : p ∈ range Knot.stereoInv
  · obtain ⟨q, rfl⟩ := hr
    exact subset_closure (mem_image_of_mem _ fun hq => hp (mem_image_of_mem _ hq))
  rw [_root_.mem_closure_iff]
  intro N hN hpN
  -- the pole is no isolated point of the sphere
  by_contra hemp
  have hp' : p = Knot.spherePole := by
    simpa [Knot.range_stereoInv_eq_compl_pole] using hr
  have heq : N ∩ (Knot.stereoInv '' S.surface)ᶜ = {p} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hpN, hp⟩)
    by_contra hne
    obtain ⟨q, rfl⟩ : y ∈ range Knot.stereoInv := by
      simpa [Knot.range_stereoInv_eq_compl_pole, ← hp'] using hne
    exact hemp ⟨_, hy.1, mem_image_of_mem _ fun hq => hy.2 (mem_image_of_mem _ hq)⟩
  have hop : IsOpen ({p} : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := heq ▸ hN.inter hU
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 1)
  have huniv := IsClopen.eq_univ ⟨isClosed_singleton, hop⟩ (singleton_nonempty p)
  have := huniv.symm.subset (mem_univ (Knot.stereoInv 0))
  exact hr ⟨0, this⟩

end SkeinStructure.StateSurface
