/-
The region between two smooth spheres of space.
-/
import Canon.Bridge.Proofs.KneserMilnor.Balls
import Canon.Lemmas.FloerLinks.BallCoordinates.DiscTheorem
import Canon.Lemmas.Manifold.CutCap
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Cell
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Innermost
import Canon.Published3.Manifold3.ProductRegion

/-!
# The region between two spheres

A compact connected set of three-space whose frontier consists of two disjoint smooth spheres is a
product region between them.

Route: a smooth sphere is round up to a diffeomorphism, and by the disc theorem a second one inside
it is then concentric with it up to another diffeomorphism.  Two spheres outside each other do not
bound a compact connected set.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_homeomorph_sphere`: smooth spheres are round.
* `ComparisonTheorems.RegularNeighbourhood.exists_homeomorph_concentric`: nested spheres are concentric.
* `ComparisonTheorems.RegularNeighbourhood.isProductRegion_of_spheres`: the region between two spheres.
-/

open Function Metric Module FurtherNotions Published3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Smooth spheres of three-space are round up to a diffeomorphism. -/
theorem exists_homeomorph_sphere {S : Set E3} (hc : IsCompact S) (hS : IsHypersurface S)
    (h0 : Surface.IsOfType S 0 0 0) :
    ∃ f : E3 ≃ₜ E3, ContDiff ℝ ∞ f ∧ (∀ x, Bijective (fderiv ℝ f x)) ∧
      0 < (fderiv ℝ f 0).det ∧ f '' sphere 0 1 = S := by
  have hfin : finrank ℝ (WithLp 2 (ℂ × ℝ)) = 3 := by
    rw [(AnnularCobordism.euclidean.toLinearEquiv).finrank_eq]
    simp
  let κ : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℝ) :=
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℂ × ℝ))).reindex (finCongr hfin)).repr.symm
  let L : E3 ≃L[ℝ] ℂ × ℝ := κ.toContinuousLinearEquiv.trans AnnularCobordism.euclidean
  have hL (x : E3) : L x ∈ AnnularCobordism.sphere ↔ x ∈ sphere (0 : E3) 1 := by
    show ‖(L x).1‖ ^ 2 + (L x).2 ^ 2 = 1 ↔ _
    rw [← AnnularCobordism.norm_euclidean_symm, mem_sphere_zero_iff_norm,
      show AnnularCobordism.euclidean.symm (L x) = κ x from
        AnnularCobordism.euclidean.symm_apply_apply _, κ.norm_map,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  have hT : L '' S = L.symm ⁻¹' S := L.toEquiv.image_eq_preimage_symm S
  obtain ⟨e, he, hes, heS⟩ := AnnularCobordism.exists_window_sphere (S := L '' S)
    (hc.image L.continuous)
    (hT ▸ hS.preimage L.symm.contDiff fun x => by
      rw [L.symm.fderiv]
      exact L.symm.surjective)
    (h0.of_homeomorph (L.toHomeomorph.image S))
  let f : E3 ≃ₜ E3 := L.toHomeomorph.trans
    ((he.isOpenEmbedding.toHomeomorphOfSurjective hes).trans L.symm.toHomeomorph)
  have hf : ContDiff ℝ ∞ f := L.symm.contDiff.comp (he.contDiff.comp L.contDiff)
  have hfd (x : E3) : Bijective (fderiv ℝ f x) := by
    have h := L.symm.hasFDerivAt.comp x
      ((he.contDiff.differentiable (by simp) _).hasFDerivAt.comp x L.hasFDerivAt)
    rw [show fderiv ℝ f x = _ from h.fderiv]
    exact L.symm.bijective.comp ((he.bijective_fderiv _).comp L.bijective)
  have hfS : f '' sphere 0 1 = S := by
    rw [show sphere (0 : E3) 1 = f ⁻¹' S from Set.ext fun x => ?_, image_preimage_eq _ f.surjective]
    rw [← hL, ← heS, mem_preimage, hT]
    rfl
  have hdet : (fderiv ℝ f 0).det ≠ 0 :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap (hfd 0)).isUnit_det'.ne_zero
  rcases hdet.lt_or_gt with h | h
  · have hn (x : E3) : fderiv ℝ ((Homeomorph.neg E3).trans f) x = (-1 : ℝ) • fderiv ℝ f (-x) := by
      have h := ((hf.differentiable (by simp)) (-x)).hasFDerivAt.comp x (hasFDerivAt_id x).neg
      rw [show fderiv ℝ ((Homeomorph.neg E3).trans f) x = _ from h.fderiv]
      ext v
      simp
    refine ⟨(Homeomorph.neg E3).trans f, hf.comp contDiff_neg, fun x => ?_, ?_, ?_⟩
    · rw [hn]
      exact (MulAction.bijective (-1 : ℝˣ)).comp (hfd (-x))
    · rw [hn, neg_zero, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
        LinearMap.det_smul, finrank_euclideanSpace_fin]
      exact mul_pos_of_neg_of_neg (by norm_num) h
    · rw [← hfS]
      exact (image_comp f Neg.neg _).trans (by rw [image_neg_eq_neg, neg_sphere, neg_zero])
  · exact ⟨f, hf, hfd, h, hfS⟩

/-- A smooth sphere in the open unit ball is concentric with the unit sphere up to a homeomorphism
which keeps the outside of the ball. -/
theorem exists_homeomorph_concentric {T : Set E3} (hc : IsCompact T) (hT : IsHypersurface T)
    (h0 : Surface.IsOfType T 0 0 0) (hb : T ⊆ ball 0 1) :
    ∃ (h : E3 ≃ₜ E3) (r : ℝ), r ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, 1 ≤ ‖x‖ → h x = x) ∧
      h '' sphere 0 r = T := by
  -- the space as the open unit ball
  set u : OpenPartialHomeomorph E3 E3 := OpenPartialHomeomorph.univBall 0 1 with hu
  have hus : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hud : ∀ x, Bijective (fderiv ℝ u x) := (bijective_fderiv_univBall 0 one_pos).1
  have hui : Injective u := fun x y h => u.injOn (by simp [hu]) (by simp [hu]) h
  have hur : range u = ball 0 1 := by
    rw [← OpenPartialHomeomorph.univBall_target 0 one_pos, ← u.image_source_eq_target,
      OpenPartialHomeomorph.univBall_source, image_univ]
  have hul := FloerLinks.Ball.isLocalDiffeomorph_of_bijective_fderiv hus hud
  have huo : IsOpenEmbedding u :=
    .of_continuous_injective_isOpenMap hus.continuous hui hul.isOpenMap
  have hu1 : u '' sphere 0 1 = sphere 0 (√2)⁻¹ := by
    have h (x : E3) (hx : x ∈ sphere (0 : E3) 1) : u x = (√2)⁻¹ • x := by
      rw [hu, OpenPartialHomeomorph.univBall, dif_pos one_pos]
      show OpenPartialHomeomorph.unitBallBall (0 : E3) 1 one_pos
        (OpenPartialHomeomorph.univUnitBall x) = _
      simp [OpenPartialHomeomorph.univUnitBall_apply, mem_sphere_zero_iff_norm.1 hx,
        one_add_one_eq_two]
    rw [image_congr h, image_smul, _root_.smul_sphere _ _ zero_le_one, smul_zero, mul_one,
      Real.norm_of_nonneg (by positivity)]
  obtain ⟨f, hf, hfd, hdet, hfT⟩ := exists_homeomorph_sphere (S := u ⁻¹' T)
    ((huo.isInducing.isCompact_preimage_iff (hb.trans hur.superset)).2 hc)
    (hT.preimage hus fun x => (hud x).2)
    (h0.of_homeomorph ((huo.restrictPreimage T).toHomeomorphOfSurjective fun ⟨y, hy⟩ => by
      obtain ⟨x, rfl⟩ := hur.superset (hb hy)
      exact ⟨⟨x, hy⟩, rfl⟩).symm)
  obtain ⟨g, C, hC, hgC, hgf⟩ := Manifold.exists_compactlySupported_diffeomorph_eqOn_ball
    isOpen_univ (subset_univ _) hf.contDiffOn f.injective.injOn (fun x _ => hfd x) hdet
  obtain ⟨G, -, hGu, hG⟩ := Manifold.exists_diffeomorph_extend_ball hul hui g hC hgC
  refine ⟨G.toHomeomorph, (√2)⁻¹, ⟨by positivity, inv_lt_one_of_one_lt₀ ?_⟩,
    fun x hx => hG x ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rintro ⟨y, -, rfl⟩
    exact (mem_ball_zero_iff.1 (hur.subset (mem_range_self y))).not_ge hx
  · calc G '' sphere 0 (√2)⁻¹ = u '' (g '' sphere 0 1) := by
          rw [← hu1, image_image, image_image]
          exact image_congr fun x _ => hGu x
      _ = u '' (u ⁻¹' T) := by
          rw [← hfT, image_congr fun x hx => hgf x (sphere_subset_closedBall hx)]
      _ = T := by rw [image_preimage_eq_inter_range, hur, inter_eq_left.2 hb]

/-- A product region may be parametrised by any copy of its ends. -/
private theorem isProductRegion_of_isEmbedding {F M : Type*} [TopologicalSpace F]
    [TopologicalSpace M] {W S T : Set M} {g : F × unitInterval → M} (hg : IsEmbedding g)
    (h0 : range (fun x => g (x, 0)) = S) (h1 : range (fun x => g (x, 1)) = T) (hW : range g = W) :
    IsProductRegion W S T := by
  subst h0 h1 hW
  let e := (hg.comp (.of_comp (by fun_prop) continuous_fst .id) :
    IsEmbedding fun x => g (x, 0)).toHomeomorph
  exact ⟨fun p => g (e.symm p.1, p.2), hg.comp (e.symm.prodCongr (.refl _)).isEmbedding,
    fun s => congrArg Subtype.val (e.apply_symm_apply s),
    e.symm.surjective.range_comp fun x => g (x, 1),
    (e.symm.prodCongr (.refl unitInterval)).surjective.range_comp g⟩

/-- The closed shell between two concentric spheres is a product. -/
private theorem exists_shell {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ g : sphere (0 : E3) 1 × unitInterval → E3, IsEmbedding g ∧
      range (fun x => g (x, 0)) = sphere 0 1 ∧ range (fun x => g (x, 1)) = sphere 0 r ∧
      range g = {x | ‖x‖ ∈ Icc r 1} := by
  let g : sphere (0 : E3) 1 × unitInterval → E3 := fun p => (1 - (1 - r) * p.2) • (p.1 : E3)
  have h0 (t : unitInterval) : 0 < 1 - (1 - r) * t := by nlinarith [t.2.1, t.2.2, hr.1, hr.2]
  have hn (p) : ‖g p‖ = 1 - (1 - r) * p.2 := by simp [g, norm_smul, abs_of_pos (h0 p.2)]
  have hi : Injective g := fun p q h => by
    have ht : p.2 = q.2 := Subtype.ext (mul_left_cancel₀ (sub_pos.2 hr.2).ne'
      (sub_right_injective ((hn p).symm.trans ((congrArg norm h).trans (hn q)))))
    refine Prod.ext (Subtype.ext (smul_right_injective _ (h0 p.2).ne' ?_)) ht
    simpa only [g, ← ht] using h
  have hrange (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (y : E3) (hy : ‖y‖ = 1 - (1 - r) * a) :
      ∃ x : sphere (0 : E3) 1, g (x, ⟨a, ha⟩) = y := by
    have hy0 : ‖y‖ ≠ 0 := hy ▸ (h0 ⟨a, ha⟩).ne'
    exact ⟨⟨‖y‖⁻¹ • y, by simp [norm_smul, hy0]⟩, by simp [g, ← hy, smul_smul, hy0]⟩
  refine ⟨g, (Continuous.isClosedEmbedding (by fun_prop) hi).isEmbedding,
    (congrArg range (funext fun x => by simp [g])).trans Subtype.range_coe, ?_, ?_⟩
  · ext y
    rw [mem_sphere_zero_iff_norm]
    refine ⟨?_, fun hy => hrange 1 ⟨zero_le_one, le_rfl⟩ y (by rw [hy]; ring)⟩
    rintro ⟨x, rfl⟩
    rw [hn]
    simp
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      rw [mem_ofPred_eq, hn]
      constructor <;> nlinarith [x.2.2.1, x.2.2.2, hr.1, hr.2]
    · have h1 := sub_pos.2 hr.2
      obtain ⟨x, hx⟩ := hrange ((1 - ‖y‖) / (1 - r))
        ⟨div_nonneg (sub_nonneg.2 hy.2) h1.le, (div_le_one h1).2 (by linarith [hy.1])⟩ y
        (by rw [mul_div_cancel₀ _ h1.ne']; ring)
      exact ⟨_, hx⟩

/-- A connected set which meets another set, but not its frontier, lies in its interior. -/
theorem subset_interior_of_disjoint_frontier {X : Type*} [TopologicalSpace X] {A C : Set X}
    (hA : IsPreconnected A) (hd : Disjoint A (frontier C)) (hne : (A ∩ C).Nonempty) :
    A ⊆ interior C := by
  have h {x} (hx : x ∈ A) (hxC : x ∈ closure C) : x ∈ interior C :=
    by_contra fun h => disjoint_left.1 hd hx ⟨hxC, h⟩
  obtain ⟨x, hx, hxC⟩ := hne
  exact hA.subset_of_closure_inter_subset isOpen_interior ⟨x, hx, h hx (subset_closure hxC)⟩
    fun y hy => h hy.2 (closure_mono interior_subset hy.1)

/-- A compact connected set whose frontier consists of two concentric spheres is the shell between
them. -/
theorem eq_shell {C : Set E3} (hC : IsCompact C) (hc : IsPreconnected C) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hfr : frontier C = sphere 0 1 ∪ sphere 0 r) :
    C = {x | ‖x‖ ∈ Icc r 1} := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hmem (x : E3) : x ∈ frontier C ↔ ‖x‖ = 1 ∨ ‖x‖ = r := by simp [hfr]
  have hsub : frontier C ⊆ C := hC.isClosed.frontier_subset
  have hpt (t : ℝ) (ht : 0 ≤ t) : ∃ x : E3, ‖x‖ = t := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 ht
    exact ⟨x, mem_sphere_zero_iff_norm.1 hx⟩
  have hout (x : E3) (hx : x ∈ C) : ‖x‖ ≤ 1 := by
    by_contra! h
    have h1 := subset_interior_of_disjoint_frontier
      (Schoenflies.isPreconnected_norm_gt hrank zero_le_one)
      (disjoint_left.2 fun y (hy : 1 < ‖y‖) hyf => ((hmem y).1 hyf).elim (fun h => hy.ne' h)
        fun h => (hr.2.trans hy).ne' h) ⟨x, h, hx⟩
    obtain ⟨R, hR⟩ := hC.isBounded.exists_norm_le
    obtain ⟨y, hy⟩ := hpt (|R| + 2) (by positivity)
    have h2 := hR y (interior_subset (h1 (show 1 < ‖y‖ by rw [hy]; linarith [abs_nonneg R])))
    linarith [le_abs_self R]
  have hmid : {x : E3 | r < ‖x - 0‖ ∧ ‖x - 0‖ < 1} ⊆ interior C := by
    obtain ⟨x, hx⟩ := hpt r hr.1.le
    obtain ⟨y, hy⟩ := hpt 1 zero_le_one
    obtain ⟨z, hz, hz'⟩ := (hc.image norm continuous_norm.continuousOn).Icc_subset
      ⟨x, hsub ((hmem x).2 (.inr hx)), hx⟩ ⟨y, hsub ((hmem y).2 (.inl hy)), hy⟩
      (show (r + 1) / 2 ∈ Icc r 1 by constructor <;> linarith [hr.2])
    refine subset_interior_of_disjoint_frontier
      (Manifold.isPreconnected_norm_sub_mem_Ioo hrank 0 hr.1.le)
      (disjoint_left.2 fun w hw hwf => ?_) ⟨z, ?_, hz⟩
    · rw [mem_ofPred_eq, sub_zero] at hw
      exact ((hmem w).1 hwf).elim hw.2.ne hw.1.ne'
    · rw [mem_ofPred_eq, sub_zero, hz']
      constructor <;> linarith [hr.2]
  have hin (x : E3) (hx : x ∈ C) : r ≤ ‖x‖ := by
    by_contra! h
    have h1 := subset_interior_of_disjoint_frontier (convex_ball (0 : E3) r).isPreconnected
      (disjoint_left.2 fun y hy hyf => ((hmem y).1 hyf).elim
        (fun h => ((mem_ball_zero_iff.1 hy).trans hr.2).ne h) (mem_ball_zero_iff.1 hy).ne)
      ⟨x, mem_ball_zero_iff.2 h, hx⟩
    have h2 : ball (0 : E3) 1 ⊆ interior C := interior_maximal (fun y hy => by
      rcases lt_trichotomy ‖y‖ r with h | h | h
      · exact interior_subset (h1 (mem_ball_zero_iff.2 h))
      · exact hsub ((hmem y).2 (.inr h))
      · exact interior_subset (hmid (by simpa using ⟨h, mem_ball_zero_iff.1 hy⟩))) isOpen_ball
    obtain ⟨y, hy⟩ := hpt r hr.1.le
    exact ((hmem y).2 (.inr hy)).2 (h2 (mem_ball_zero_iff.2 (hy ▸ hr.2)))
  refine Subset.antisymm (fun x hx => ⟨hin x hx, hout x hx⟩) fun x hx => ?_
  by_cases h : x ∈ frontier C
  · exact hsub h
  · have h' := mt (hmem x).2 h
    push Not at h'
    exact interior_subset (hmid (by simpa using ⟨hx.1.lt_of_ne' h'.2, hx.2.lt_of_ne h'.1⟩))

/-- The region between two spheres of which the second lies inside the first. -/
private theorem exists_embedding_of_inside {C S T : Set E3} (hC : IsCompact C)
    (hc : IsPreconnected C) (hfr : frontier C = S ∪ T) (hTc : IsCompact T) (hT : IsHypersurface T)
    (hT0 : Surface.IsOfType T 0 0 0) {f : E3 ≃ₜ E3} (hf : ContDiff ℝ ∞ f)
    (hfd : ∀ x, Bijective (fderiv ℝ f x)) (hS : f '' sphere 0 1 = S) (hST : T ⊆ f '' ball 0 1) :
    ∃ g : sphere (0 : E3) 1 × unitInterval → E3, IsEmbedding g ∧
      range (fun x => g (x, 0)) = S ∧ range (fun x => g (x, 1)) = T ∧ range g = C := by
  obtain ⟨h, r, hr, hfix, hT'⟩ := exists_homeomorph_concentric (f.isCompact_preimage.2 hTc)
    (hT.preimage hf fun x => (hfd x).2)
    (hT0.of_homeomorph (f.sets (s := f ⁻¹' T) (t := T) rfl).symm)
    (preimage_subset_iff.2 fun x hx => (f.injective.mem_set_image).1 (hST hx))
  have h1 : (h.trans f) '' sphere 0 1 = S := by
    rw [← hS]
    exact image_congr fun x hx => congrArg f (hfix x (mem_sphere_zero_iff_norm.1 hx).ge)
  have h2 : (h.trans f) '' sphere 0 r = T := by
    rw [← image_preimage_eq T f.surjective, ← hT', image_image]
    rfl
  have h3 := eq_shell ((h.trans f).isCompact_preimage.2 hC)
    ((h.trans f).isPreconnected_preimage.2 hc) hr (by
      rw [← Homeomorph.preimage_frontier, hfr, ← h1, ← h2, ← image_union,
        preimage_image_eq _ (h.trans f).injective])
  obtain ⟨g, hg, hg0, hg1, hgr⟩ := exists_shell hr
  refine ⟨h.trans f ∘ g, (h.trans f).isEmbedding.comp hg, ?_, ?_, ?_⟩
  · exact (range_comp _ _).trans ((congrArg _ hg0).trans h1)
  · exact (range_comp _ _).trans ((congrArg _ hg1).trans h2)
  · rw [range_comp, hgr, ← h3, image_preimage_eq _ (h.trans f).surjective]

/-- A connected set off a sphere lies on one side of it. -/
private theorem subset_side (f : E3 ≃ₜ E3) {A : Set E3} (hA : IsPreconnected A)
    (hd : Disjoint A (f '' sphere 0 1)) : A ⊆ f '' ball 0 1 ∨ A ⊆ (f '' closedBall 0 1)ᶜ := by
  refine IsPreconnected.subset_or_subset (f.isOpenMap _ isOpen_ball)
    ((isCompact_closedBall 0 1).image f.continuous).isClosed.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_mono ball_subset_closedBall)) (fun x hx => ?_) hA
  by_contra! h
  rw [← ball_union_sphere, image_union, mem_union, mem_compl_iff, not_or, not_not] at h
  exact disjoint_left.1 hd hx (h.2.resolve_left h.1)

/-- Two spheres which lie outside each other are not the frontier of a compact connected set. -/
private theorem not_frontier_eq_of_outside {C : Set E3} (hC : IsCompact C) (hc : IsPreconnected C)
    {f g : E3 ≃ₜ E3} (hfr : frontier C = f '' sphere 0 1 ∪ g '' sphere 0 1)
    (hfg : Disjoint (f '' closedBall 0 1) (g '' closedBall 0 1)) : False := by
  have hfc : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image f.continuous).isClosed
  have hgc : IsClosed (g '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image g.continuous).isClosed
  have hU : IsPreconnected (f '' closedBall 0 1)ᶜ := by
    rw [← image_compl_eq f.bijective,
      show (closedBall (0 : E3) 1)ᶜ = {x | 1 < ‖x‖} from Set.ext fun x => by simp]
    exact (Schoenflies.isPreconnected_norm_gt KneserMilnor.one_lt_rank_space zero_le_one).image _
      f.continuous.continuousOn
  -- outside the two balls there are no points of the set
  have hsub : C ⊆ f '' closedBall 0 1 ∪ g '' closedBall 0 1 := by
    intro x hx
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : E3) 1).exists_cthickening_subset_open
      ((hfc.isOpen_compl.sdiff isClosed_singleton).preimage g.continuous)
      (show closedBall 0 1 ⊆ g ⁻¹' ((f '' closedBall 0 1)ᶜ \ {x}) from fun y hy =>
        ⟨fun hy' => disjoint_left.1 hfg hy' ⟨y, hy, rfl⟩, fun hyx => h.2 ⟨y, hy, hyx⟩⟩)
    rw [cthickening_closedBall hδ.le zero_le_one] at hδU
    have h1 := subset_interior_of_disjoint_frontier (C := C)
      (KneserMilnor.isPreconnected_diff_image_ball g.isOpenEmbedding hU (R := δ + 1)
        (image_subset_iff.2 fun y hy => (hδU hy).1))
      (disjoint_left.2 fun y hy hyf => (hfr.subset hyf).elim
        (fun h => hy.1 (image_mono sphere_subset_closedBall h))
        fun h => hy.2 (image_mono (sphere_subset_closedBall.trans
          (closedBall_subset_ball (by linarith))) h))
      ⟨x, ⟨h.1, fun ⟨y, hy, hyx⟩ => (hδU (ball_subset_closedBall hy)).2 hyx⟩, hx⟩
    refine noncompact_univ E3 ((((isCompact_closedBall 0 1).image f.continuous).union
      ((isCompact_closedBall 0 (δ + 1)).image g.continuous)).union hC |>.of_isClosed_subset
        isClosed_univ fun y _ => ?_)
    by_contra hy
    simp only [mem_union, not_or] at hy
    exact hy.2 (interior_subset
      (h1 ⟨hy.1.1, fun h => hy.1.2 (image_mono ball_subset_closedBall h)⟩))
  have hne (h : E3 ≃ₜ E3) (hh : h '' sphere 0 1 ⊆ C) : (C ∩ h '' closedBall 0 1).Nonempty := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 zero_le_one
    exact ⟨h x, hh ⟨x, hx, rfl⟩, x, sphere_subset_closedBall hx, rfl⟩
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 hc _ _ hfc hgc hsub
    (hne f (subset_union_left.trans (hfr ▸ hC.isClosed.frontier_subset)))
    (hne g (subset_union_right.trans (hfr ▸ hC.isClosed.frontier_subset)))
  exact disjoint_left.1 hfg hx.1 hx.2

/-- **The region between two spheres.** A compact connected set of three-space whose frontier
consists of two disjoint smooth spheres is a product region between them. -/
theorem isProductRegion_of_spheres {C S T : Set E3} (hC : IsCompact C) (hc : IsPreconnected C)
    (hfr : frontier C = S ∪ T) (hd : Disjoint S T) (hSc : IsCompact S) (hS : IsHypersurface S)
    (hS0 : Surface.IsOfType S 0 0 0) (hTc : IsCompact T) (hT : IsHypersurface T)
    (hT0 : Surface.IsOfType T 0 0 0) : IsProductRegion C S T := by
  obtain ⟨f, hf, hfd, -, hfS⟩ := exists_homeomorph_sphere hSc hS hS0
  obtain ⟨g, hg, hgd, -, hgT⟩ := exists_homeomorph_sphere hTc hT hT0
  have hconn (h : E3 ≃ₜ E3) : IsPreconnected (h '' sphere 0 1) :=
    (isPreconnected_sphere KneserMilnor.one_lt_rank_space 0 1).image _ h.continuous.continuousOn
  rcases subset_side f (hgT ▸ hconn g) (hfS ▸ hd.symm) with h1 | h1
  · obtain ⟨u, hu, hu0, hu1, hur⟩ := exists_embedding_of_inside hC hc hfr hTc hT hT0 hf hfd hfS h1
    exact isProductRegion_of_isEmbedding hu hu0 hu1 hur
  rcases subset_side g (hfS ▸ hconn f) (hgT ▸ hd) with h2 | h2
  · obtain ⟨u, hu, hu0, hu1, hur⟩ :=
      exists_embedding_of_inside hC hc (hfr.trans (union_comm S T)) hSc hS hS0 hg hgd hgT h2
    let σ := (Homeomorph.refl (sphere (0 : E3) 1)).prodCongr unitInterval.symmHomeomorph
    exact isProductRegion_of_isEmbedding (hu.comp σ.isEmbedding) (by simpa [σ] using hu1)
      (by simpa [σ] using hu0) ((σ.surjective.range_comp u).trans hur)
  have h3 := subset_side g (((convex_closedBall (0 : E3) 1).isPreconnected).image f
    f.continuous.continuousOn) (hgT ▸ (subset_compl_iff_disjoint_right.1 h1).symm)
  refine (not_frontier_eq_of_outside hC hc (f := f) (g := g) (by rw [hfS, hgT, hfr])
    (subset_compl_iff_disjoint_right.1 (h3.resolve_left fun h => ?_))).elim
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E3))).2 zero_le_one
  exact h2 (hfS ▸ ⟨x, hx, rfl⟩)
    (image_mono ball_subset_closedBall (h ⟨x, sphere_subset_closedBall hx, rfl⟩))

end ComparisonTheorems.RegularNeighbourhood
