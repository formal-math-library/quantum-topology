import Canon.Other.Proofs.Lemmas.Manifold.Bicollar
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Manifold
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Segment

/-!
# A parallel copy of the boundary

The boundary of a compact smooth 3-manifold is pushed to the middle level of a collar by an
embedding of the manifold into itself that is homotopic to the identity. The copy is a two-sided
properly embedded surface without boundary, π₁-injective when the boundary is.

## Main results

* `Canon.exists_push`: the embedding and the properties of the image of the boundary.
* `Canon.exists_push_level`: the same with a smooth function that cuts out the image.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The height to which the push moves a point of height `t`. -/
def pushHeight (t : ℝ) : ℝ := max t (1 / 2 + t / 3)

/-- Heights up to three quarters are pushed to such heights. -/
lemma pushHeight_le {t : ℝ} (h : t ≤ 3 / 4) : pushHeight t ≤ 3 / 4 := by
  simp only [pushHeight, max_le_iff]; constructor <;> linarith

/-- The push fixes the heights from three quarters on. -/
lemma pushHeight_eq {t : ℝ} (h : 3 / 4 ≤ t) : pushHeight t = t :=
  max_eq_left (by linarith)

/-- The push is increasing. -/
lemma pushHeight_strictMono : StrictMono pushHeight := fun s t h => by
  exact max_lt (lt_max_of_lt_left h) (lt_max_of_lt_right (by linarith))

variable {M : Type} [TopologicalSpace M]

/-- A self-map of the manifold given by a change of heights in a collar, the identity where the
height is at least `3 / 4`. -/
def collarShift (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (s : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1)
    (x : M) : M := by
  classical
  exact if h : x ∈ range c then c (h.choose.1, s h.choose.2) else x

/-- The shift in collar coordinates. -/
lemma collarShift_apply {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} (hc : Injective c)
    (s : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
    collarShift c s (c p) = c (p.1, s p.2) := by
  have h : c p ∈ range c := ⟨p, rfl⟩
  have := hc h.choose_spec
  simp [collarShift, this]

/-- The shift fixes the points outside the collar. -/
lemma collarShift_of_notMem {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M}
    (s : Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1) {x : M} (h : x ∉ range c) : collarShift c s x = x := by
  unfold collarShift
  exact dif_neg h

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The height of a collar has no critical point: the differential of the projection takes values
tangent to the boundary, so it kills a vector, which the height does not kill. -/
theorem IsSurfaceCollar.exists_mfderiv_height_ne_zero {S : Set M}
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}
    (hc : IsSurfaceCollar S c ρ τ) {z : M} (hz : z ∈ range c) :
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ z v ≠ (0 : ℝ) := by
  have hd : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) ρ z (mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z) :=
    ((hc.smooth_proj.contMDiffAt (hc.isOpenEmbedding.isOpen_range.mem_nhds hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z
  have hcoord : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp D = 0 := by
    set q := extChartAt (𝓡∂ 3) z z
    have hev : ∀ᶠ u in 𝓝[range (𝓡∂ 3)] q,
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
          (writtenInExtChartAt (𝓡∂ 3) (𝓡∂ 3) z ρ u) = 0 := by
      set U := range c ∩ ρ ⁻¹' (chartAt (EuclideanHalfSpace 3) (ρ z)).source
      have hU : IsOpen U := hc.smooth_proj.continuousOn.isOpen_inter_preimage
        hc.isOpenEmbedding.isOpen_range (chartAt _ (ρ z)).open_source
      have hUz : U ∈ 𝓝[univ] z := by
        rw [nhdsWithin_univ]; exact hU.mem_nhds ⟨hz, mem_chart_source _ (ρ z)⟩
      have hq : (extChartAt (𝓡∂ 3) z).symm ⁻¹' U ∈ 𝓝[range (𝓡∂ 3)] q := by
        simpa [q] using show (extChartAt (𝓡∂ 3) z).symm ⁻¹' U ∈ _ from
          extChartAt_preimage_mem_nhdsWithin hUz
      filter_upwards [hq] with u ⟨⟨p, hp⟩, hu⟩
      have hb : ρ ((extChartAt (𝓡∂ 3) z).symm u) ∈ manifoldBoundary 3 M := by
        rw [← hp, hc.proj_apply]
        exact p.1.2
      rw [manifoldBoundary_eq_boundary, mem_boundary_iff_chart_zero _ hu] at hb
      exact hb
    exact (uniqueDiffWithinAt_extChartAt_target z).eq
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).comp_hasFDerivWithinAt q
        hd.2).mono (extChartAt_target_subset_range z))
      (((hasFDerivWithinAt_const (0 : ℝ) q (range (𝓡∂ 3))).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (mem_range_self _))).mono (extChartAt_target_subset_range z))
  obtain ⟨v, hv, hv0⟩ : ∃ v, D v = 0 ∧ v ≠ 0 := by
    by_contra! h
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1
      ((injective_iff_map_eq_zero D.toLinearMap).2 h) (EuclideanSpace.single 0 1)
    have h0 := DFunLike.congr_fun hcoord w
    simp [show D w = EuclideanSpace.single 0 1 from hw] at h0
  exact ⟨v, fun h => hv0 (hc.injective_mfderiv z hz v hv h)⟩

/-- A compact 3-manifold has an embedding into itself, homotopic to the identity, which moves the
boundary into the interior, onto a two-sided properly embedded surface without boundary; a point
off the image can be joined to the boundary by a path that misses the surface. A smooth function
is non-negative exactly on the image and has the surface as its regular zero set. -/
theorem exists_push_level [T2Space M] [CompactSpace M] :
    ∃ (push : C(M, M)) (H : M → ℝ), IsEmbedding push ∧ (ContinuousMap.id M).Homotopic push ∧
      IsTwoSided (push '' manifoldBoundary 3 M) ∧
      IsProperlyEmbeddedSurface (push '' manifoldBoundary 3 M) ∧
      manifoldBoundary 2 (push '' manifoldBoundary 3 M : Set M) = ∅ ∧
      range push ⊆ manifoldInterior 3 M ∧
      (∀ x ∉ range push, ∃ a ∈ manifoldBoundary 3 M, ∃ γ : Path a x,
        ∀ t, γ t ∉ range push) ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, 0 ≤ H x ↔ x ∈ range push) ∧
      (∀ x, H x = 0 ↔ x ∈ push '' manifoldBoundary 3 M) ∧
      ∀ x, H x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := by
  classical
  obtain ⟨c, ρ, τ, -, hcol, hsub, -⟩ := IsSmoothTwoSidedSurface.exists_boundaryCollar (M := M)
    (S := (∅ : Set M)) (U := ∅) (f := fun _ => 0) isClosed_empty isOpen_empty
    contMDiffOn_const (by simp) (by simp)
  have hc := hcol.isOpenEmbedding
  have := isCompact_iff_compactSpace.1 (isClosed_manifoldBoundary (n := 3) (M := M)).isCompact
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hbd : ∀ p, c p ∈ manifoldBoundary 3 M → (p.2 : ℝ) = 0 := fun p hp => by
    have := hc.injective (a₁ := p) (a₂ := (⟨c p, hp⟩, ⟨0, by norm_num⟩))
      (hcol.apply_zero ⟨c p, hp⟩).symm
    exact congrArg (fun q => (q.2 : ℝ)) this
  -- heights
  let s : I → Ico (0 : ℝ) 1 → Ico (0 : ℝ) 1 := fun r t =>
    ⟨(1 - (r : ℝ)) * t + r * pushHeight t, by
      have h0 : 0 ≤ pushHeight t := le_max_of_le_left t.2.1
      exact add_nonneg (mul_nonneg (by linarith [r.2.2]) t.2.1) (mul_nonneg r.2.1 h0), by
      rcases le_total (t : ℝ) (3 / 4) with h | h
      · have := pushHeight_le h
        nlinarith [r.2.1, r.2.2, t.2.1]
      · rw [pushHeight_eq h]; linarith [t.2.2]⟩
  have hlow : IsCompact (c '' {p | (p.2 : ℝ) ≤ 3 / 4}) := by
    refine IsCompact.image ?_ hc.continuous
    rw [show {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ 3 / 4} =
      univ ×ˢ ((Subtype.val : Ico (0 : ℝ) 1 → ℝ) ⁻¹' Icc (0 : ℝ) (3 / 4)) by
        ext p; exact ⟨fun h => ⟨trivial, p.2.2.1, h⟩, fun h => h.2.2⟩]
    refine isCompact_univ.prod (IsEmbedding.subtypeVal.isCompact_iff.2 ?_)
    rw [Subtype.image_preimage_coe, inter_eq_right.2
      (show Icc (0 : ℝ) (3 / 4) ⊆ Ico 0 1 from fun t ht => ⟨ht.1, by linarith [ht.2]⟩)]
    exact isCompact_Icc
  have hfix : ∀ r, ∀ x ∉ c '' {p | (p.2 : ℝ) ≤ 3 / 4}, collarShift c (s r) x = x := fun r x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [collarShift_apply hc.injective]
      refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
      have hp : 3 / 4 ≤ (p.2 : ℝ) := le_of_lt (not_le.1 fun hle => hx ⟨p, hle, rfl⟩)
      simp only [s, pushHeight_eq hp]
      ring
    · exact collarShift_of_notMem _ h
  have hcont : Continuous fun q : I × M => collarShift c (s q.1) q.2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases h : q.2 ∈ c '' {p | (p.2 : ℝ) ≤ 3 / 4}
    · have hq : q.2 ∈ range c := image_subset_range _ _ h
      obtain ⟨p, hp⟩ := hq
      have hsc : Continuous fun z : I × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) =>
          c (z.2.1, s z.1 z.2.2) := by
        simp only [s, pushHeight]
        fun_prop
      have he := (IsOpenEmbedding.id (X := I)).prodMap hc
      have hq' : q = Prod.map id c (q.1, p) := Prod.ext rfl hp.symm
      rw [hq']
      refine (he.continuousAt_iff (g := fun q : I × M => collarShift c (s q.1) q.2)).1 ?_
      refine hsc.continuousAt.congr (Filter.Eventually.of_forall fun z => ?_)
      simp [collarShift_apply hc.injective]
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(hlow.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds h] with z hz
      exact (hfix z.1 z.2 hz).symm
  let F : C(I × M, M) := ⟨_, hcont⟩
  let push : C(M, M) := F.comp ((ContinuousMap.const M (1 : I)).prodMk (ContinuousMap.id M))
  have hpush : ∀ p, push (c p) = c (p.1, s 1 p.2) := fun p => collarShift_apply hc.injective _ _
  have hs1 : ∀ t, (s 1 t : ℝ) = pushHeight t := fun t => by simp [s]
  have hcases : ∀ x, (∃ p, c p = x ∧ (p.2 : ℝ) ≤ 3 / 4 ∧ push x = c (p.1, s 1 p.2)) ∨
      x ∉ c '' {p | (p.2 : ℝ) ≤ 3 / 4} ∧ push x = x := fun x => by
    by_cases h : x ∈ c '' {p | (p.2 : ℝ) ≤ 3 / 4}
    · obtain ⟨p, hp, rfl⟩ := h
      exact .inl ⟨p, rfl, hp, hpush p⟩
    · exact .inr ⟨h, hfix 1 x h⟩
  have hinj : Injective push := fun x y hxy => by
    rcases hcases x with ⟨p, rfl, hp, hpx⟩ | ⟨hx, hpx⟩ <;>
      rcases hcases y with ⟨q, rfl, hq, hqy⟩ | ⟨hy, hqy⟩ <;> rw [hpx, hqy] at hxy
    · have h := hc.injective hxy
      refine congrArg c (Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_))
      have h2 := congrArg (fun z => (z.2 : ℝ)) h
      simp only [hs1] at h2
      exact pushHeight_strictMono.injective h2
    · exact absurd ⟨_, show ((p.1, s 1 p.2).2 : ℝ) ≤ 3 / 4 from (hs1 _).trans_le (pushHeight_le hp),
        hxy⟩ hy
    · exact absurd ⟨_, show ((q.1, s 1 q.2).2 : ℝ) ≤ 3 / 4 from (hs1 _).trans_le (pushHeight_le hq),
        hxy.symm⟩ hx
    · exact hxy
  let mid : Ico (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hbdy : ∀ a : manifoldBoundary 3 M, push a = c (a, mid) := fun a => by
    conv_lhs => rw [← hcol.apply_zero a]
    rw [hpush]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by rw [hs1]; norm_num [pushHeight, mid])))
  have hemb : IsEmbedding push := (push.continuous.isClosedEmbedding hinj).isEmbedding
  let S := push '' manifoldBoundary 3 M
  let e : manifoldBoundary 3 M ≃ₜ S := hemb.homeomorphImage _
  have he : ∀ a, (e a : M) = c (a, mid) := hbdy
  have h2 : IsTwoSided S := by
    let j : Ioo (-1 : ℝ) 1 → Ico (0 : ℝ) 1 := fun t =>
      ⟨(1 + (t : ℝ)) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
    have hj : IsOpenEmbedding j := by
      let a : ℝ ≃ₜ ℝ := (Homeomorph.addLeft (1 : ℝ)).trans
        (Homeomorph.mulRight₀ (1 / 2 : ℝ) (by norm_num))
      have hja : (Subtype.val ∘ j) = a ∘ Subtype.val := funext fun t => by
        simp [j, a, div_eq_mul_inv]
      refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        (hja ▸ a.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
      rw [show range j = Subtype.val ⁻¹' Ioo (0 : ℝ) 1 from ?_]
      · exact isOpen_Ioo.preimage continuous_subtype_val
      ext u
      refine ⟨?_, fun hu => ⟨⟨2 * (u : ℝ) - 1, by linarith [hu.1], by linarith [hu.2]⟩,
        Subtype.ext (by simp [j])⟩⟩
      rintro ⟨t, rfl⟩
      exact ⟨by simp only [j]; linarith [t.2.1], by simp only [j]; linarith [t.2.2]⟩
    refine ⟨fun z => c (e.symm z.1, j z.2),
      hc.comp (e.symm.isOpenEmbedding.prodMap hj), fun x => ?_⟩
    show c (e.symm x, j _) = x
    rw [show j ⟨0, by simp⟩ = mid from Subtype.ext (by simp [j, mid]), ← he, e.apply_symm_apply]
  have hb2 : manifoldInterior 2 S = univ := by
    rw [← image_manifoldInterior e, hM.manifoldInterior_boundary_eq_univ, image_univ, e.range_coe]
  have hrange : range push ⊆ manifoldInterior 3 M := by
    rintro _ ⟨x, rfl⟩
    by_contra h
    rcases hcases x with ⟨p, rfl, -, hpx⟩ | ⟨hx, hpx⟩ <;> rw [hpx] at h
    · have := hbd _ h
      rw [show ((p.1, s 1 p.2).2 : ℝ) = pushHeight p.2 from hs1 _] at this
      linarith [show (1 / 2 : ℝ) + p.2 / 3 ≤ pushHeight p.2 from le_max_right _ _, p.2.2.1]
    · exact hx ⟨(⟨x, h⟩, ⟨0, by norm_num⟩), show (0 : ℝ) ≤ 3 / 4 by norm_num,
        hcol.apply_zero ⟨x, h⟩⟩
  -- the function: the height less `1 / 2`, flattened to one towards the end of the collar
  let φ : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  let g : ℝ → ℝ := fun t => φ t * (t - 1 / 2) + (1 - φ t)
  have hg : ContDiff ℝ ∞ g :=
    (φ.contDiff.mul (contDiff_id.sub contDiff_const)).add (contDiff_const.sub φ.contDiff)
  have hgid : ∀ t, |t| ≤ 5 / 8 → g t = t - 1 / 2 := fun t ht => by
    have h : φ t = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact ht)
    simp [g, h]
  have hgone : ∀ t, 3 / 4 ≤ t → g t = 1 := fun t ht => by
    have h : φ t = 0 := φ.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact le_trans ht (le_abs_self t))
    simp [g, h]
  have hgpos : ∀ t, 1 / 2 < t → 0 < g t := fun t ht => by
    show 0 < φ t * (t - 1 / 2) + (1 - φ t)
    rcases (φ.nonneg (x := t)).eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [φ.le_one (x := t)]
  have hgsign : ∀ t : Ico (0 : ℝ) 1,
      (0 ≤ g t ↔ 1 / 2 ≤ (t : ℝ)) ∧ (g t = 0 ↔ (t : ℝ) = 1 / 2) := fun t => by
    rcases le_or_gt (t : ℝ) (1 / 2) with h | h
    · rw [hgid t (by rw [abs_of_nonneg t.2.1]; linarith)]
      exact ⟨sub_nonneg, sub_eq_zero⟩
    · exact ⟨iff_of_true (hgpos _ h).le h.le, iff_of_false (hgpos _ h).ne' h.ne'⟩
  let H : M → ℝ := fun x => if x ∈ range c then g (τ x) else 1
  have hHc : ∀ p, H (c p) = g p.2 := fun p => by
    show (if c p ∈ range c then g (τ (c p)) else 1) = _
    rw [if_pos (mem_range_self p), hcol.height_apply]
  have hHev : ∀ p, H =ᶠ[𝓝 (c p)] fun x => g (τ x) := fun p =>
    Filter.eventuallyEq_of_mem (hc.isOpen_range.mem_nhds (mem_range_self p)) fun x hx => if_pos hx
  have hout : ∀ x ∉ c '' {p | (p.2 : ℝ) ≤ 3 / 4}, H x = 1 := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      exact (hHc p).trans (hgone _ (not_le.1 fun h => hx ⟨p, h, rfl⟩).le)
    · exact if_neg h
  have hH : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ H := fun x => by
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      exact (hg.contDiffAt.comp_contMDiffAt (hcol.smooth_height.contMDiffAt
        (hc.isOpen_range.mem_nhds (mem_range_self p)))).congr_of_eventuallyEq (hHev p)
    · exact (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (hlow.isClosed.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')) hout)
  have hHnonneg : ∀ x, 0 ≤ H x ↔ x ∈ range push := fun x => by
    rcases hcases x with ⟨p, rfl, hp, -⟩ | ⟨hx, hpx⟩
    · rw [hHc, (hgsign _).1]
      refine ⟨fun h => ⟨c (p.1, ⟨3 * ((p.2 : ℝ) - 1 / 2), by linarith, by linarith⟩),
        (hpush _).trans (congrArg c (Prod.ext rfl (Subtype.ext ?_)))⟩, fun ⟨y, hy⟩ => ?_⟩
      · rw [hs1]
        show max (3 * ((p.2 : ℝ) - 1 / 2)) (1 / 2 + 3 * ((p.2 : ℝ) - 1 / 2) / 3) = _
        rw [max_eq_right (by linarith)]
        ring
      · rcases hcases y with ⟨q, rfl, -, hqy⟩ | ⟨hy', hqy⟩
        · have := congrArg (fun z => (z.2 : ℝ)) (hc.injective (hqy.symm.trans hy))
          simp only [hs1] at this
          linarith [show (1 / 2 : ℝ) + q.2 / 3 ≤ pushHeight q.2 from le_max_right _ _, q.2.2.1]
        · exact absurd ⟨p, hp, (hqy.symm.trans hy).symm⟩ hy'
    · exact iff_of_true (by rw [hout x hx]; exact zero_le_one) ⟨x, hpx⟩
  have hHzero : ∀ x, H x = 0 ↔ x ∈ push '' manifoldBoundary 3 M := fun x => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ : x ∈ c '' {p | (p.2 : ℝ) ≤ 3 / 4} :=
        by_contra fun hx => one_ne_zero ((hout x hx).symm.trans h)
      rw [hHc, (hgsign _).2] at h
      exact ⟨p.1, p.1.2, (hbdy p.1).trans (congrArg c (Prod.ext rfl (Subtype.ext h.symm)))⟩
    · rintro ⟨a, ha, rfl⟩
      rw [hbdy ⟨a, ha⟩, hHc, (hgsign _).2]
  have hHreg : ∀ x, H x = 0 →
      ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := fun x h => by
    obtain ⟨a, ha, rfl⟩ := (hHzero x).1 h
    have hm : push a = c (⟨a, ha⟩, mid) := hbdy ⟨a, ha⟩
    obtain ⟨v, hv⟩ := hcol.exists_mfderiv_height_ne_zero (mem_range_self (⟨a, ha⟩, mid))
    have hdτ := ((hcol.smooth_height.contMDiffAt (hc.isOpen_range.mem_nhds
      (mem_range_self (⟨a, ha⟩, mid)))).mdifferentiableAt (by simp))
    have hev : H =ᶠ[𝓝 (c (⟨a, ha⟩, mid))] fun x => τ x - 1 / 2 := by
      have hτ : ∀ᶠ y in 𝓝 (c (⟨a, ha⟩, mid)), τ y ∈ Ioo (0 : ℝ) (5 / 8) :=
        hdτ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
          (by rw [hcol.height_apply]; norm_num [mid]) (by rw [hcol.height_apply]; norm_num [mid]))
      filter_upwards [hHev _, hτ] with y hy ht
      rw [hy, hgid _ (by rw [abs_of_pos ht.1]; exact ht.2.le)]
    refine ⟨v, fun h0 => hv ?_⟩
    have hd := ((hdτ.hasMFDerivAt.sub (hasMFDerivAt_const (1 / 2 : ℝ) _)).congr_of_eventuallyEq
      hev).mfderiv
    rw [hm] at h0
    have h1 := (DFunLike.congr_fun hd v).symm.trans h0
    exact (sub_zero _).symm.trans h1
  refine ⟨push, H, hemb, ⟨⟨F, fun x => ?_, fun x => rfl⟩⟩, h2,
    ⟨?_, ?_, ?_, h2.isLocallyBicollared⟩,
    manifoldBoundary_eq_empty_iff.2 hb2, hrange, fun x hx => ?_, hH, hHnonneg, hHzero, hHreg⟩
  · show collarShift c (s 0) x = x
    by_cases h : x ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [collarShift_apply hc.injective]
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp [s])))
    · exact collarShift_of_notMem _ h
  · exact (isClosed_manifoldBoundary.isCompact.image push.continuous).isClosed
  · have : CompactSpace S := e.compactSpace
    have : SecondCountableTopology S := inferInstance
    exact isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hb2
  · rw [manifoldBoundary_eq_empty_iff.2 hb2, image_empty]
    refine (eq_empty_of_forall_notMem ?_).symm
    rintro _ ⟨⟨a, ha, rfl⟩, h⟩
    exact h (hrange ⟨a, rfl⟩)
  · obtain ⟨p, rfl⟩ : x ∈ range c := by
      by_contra h
      exact hx ⟨x, hfix 1 x fun h' => h (image_subset_range _ _ h')⟩
    have hp : (p.2 : ℝ) < 1 / 2 := by
      by_contra h
      push Not at h
      rcases le_total (p.2 : ℝ) (3 / 4) with h' | h'
      · refine hx ⟨c (p.1, ⟨3 * ((p.2 : ℝ) - 1 / 2), by linarith, by linarith⟩),
          (hpush _).trans (congrArg c (Prod.ext rfl (Subtype.ext ?_)))⟩
        rw [hs1]
        show max (3 * ((p.2 : ℝ) - 1 / 2)) (1 / 2 + 3 * ((p.2 : ℝ) - 1 / 2) / 3) = _
        rw [max_eq_right (by linarith)]
        ring
      · refine hx ⟨c p, (hpush p).trans (congrArg c (Prod.ext rfl (Subtype.ext ?_)))⟩
        rw [hs1, pushHeight_eq h']
    refine ⟨p.1, p.1.2, ⟨⟨fun t => c (p.1, ⟨(t : ℝ) * p.2, mul_nonneg t.2.1 p.2.2.1,
      by nlinarith [t.2.1, t.2.2, p.2.2.1, p.2.2.2]⟩), by fun_prop⟩, ?_, ?_⟩, ?_⟩
    · show c (p.1, _) = _
      rw [← hcol.apply_zero p.1]
      exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
    · exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
    · rintro t ⟨y, hy⟩
      have h' : (t : ℝ) * p.2 < 1 / 2 := by nlinarith [t.2.2, p.2.2.1]
      rcases hcases y with ⟨q, rfl, -, hqy⟩ | ⟨hy', hqy⟩
      · have := congrArg (fun z => (z.2 : ℝ)) (hc.injective (hqy.symm.trans hy))
        simp only [hs1] at this
        linarith [show (1 / 2 : ℝ) + q.2 / 3 ≤ pushHeight q.2 from le_max_right _ _, q.2.2.1]
      · exact hy' ⟨_, show (t : ℝ) * p.2 ≤ 3 / 4 by linarith, (hy.symm.trans hqy)⟩

/-- A compact 3-manifold has an embedding into itself, homotopic to the identity, which moves the
boundary into the interior, onto a two-sided properly embedded surface without boundary; a point
off the image can be joined to the boundary by a path that misses the surface. -/
theorem exists_push [T2Space M] [CompactSpace M] :
    ∃ push : C(M, M), IsEmbedding push ∧ (ContinuousMap.id M).Homotopic push ∧
      IsTwoSided (push '' manifoldBoundary 3 M) ∧
      IsProperlyEmbeddedSurface (push '' manifoldBoundary 3 M) ∧
      manifoldBoundary 2 (push '' manifoldBoundary 3 M : Set M) = ∅ ∧
      range push ⊆ manifoldInterior 3 M ∧
      ∀ x ∉ range push, ∃ a ∈ manifoldBoundary 3 M, ∃ γ : Path a x,
        ∀ t, γ t ∉ range push := by
  obtain ⟨push, -, h1, h2, h3, h4, h5, h6, h7, -⟩ := exists_push_level (M := M)
  exact ⟨push, h1, h2, h3, h4, h5, h6, h7⟩

/-- The image of a π₁-injective set under a map homotopic to the identity and injective on it is
π₁-injective. -/
theorem IsPi1Injective.image_of_homotopic {X : Type*} [TopologicalSpace X] {A : Set X}
    (h : IsPi1Injective A) {g : C(X, X)} (hg : IsEmbedding g)
    (hid : (ContinuousMap.id X).Homotopic g) : IsPi1Injective (g '' A) := by
  let e : A ≃ₜ (g '' A : Set X) := hg.homeomorphImage A
  let i : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : C(↥(g '' A), X) := ⟨Subtype.val, continuous_subtype_val⟩
  intro y
  obtain ⟨a, rfl⟩ := e.surjective y
  have h1 : Function.Injective (FundamentalGroup.map (g.comp i) a) :=
    fundamentalGroup_map_injective_of_homotopic
      (by simpa using hid.comp (ContinuousMap.Homotopic.refl i)) (h a)
  rw [fundamentalGroup_map_injective_iff] at h1 ⊢
  intro q hq
  induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
  let δ : Path a a := (γ.map e.symm.continuous).cast (e.symm_apply_apply a).symm
    (e.symm_apply_apply a).symm
  have hj : ∀ t, g (i (δ t)) = j (γ t) := fun t =>
    congrArg Subtype.val (e.apply_symm_apply (γ t))
  have h2 : Path.Homotopic.Quotient.mk (δ.map (g.comp i).continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (j (e a))) := by
    rw [show δ.map (g.comp i).continuous = γ.map j.continuous from Path.ext (funext hj)]
    exact hq
  obtain ⟨H⟩ := Path.Homotopic.Quotient.exact (h1 (Path.Homotopic.Quotient.mk δ) h2)
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => e (H z)
    continuous_toFun := e.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congrArg e (H.apply_zero t)).trans (e.apply_symm_apply (γ t))
    map_one_left := fun t => congrArg e (H.apply_one t)
    prop' := fun u t ht => (congrArg e (H.prop' u t ht)).trans (e.apply_symm_apply (γ t)) }⟩

end Canon
