/-
A bounding manifold with corners along two walls, between two levels of a height function.
-/
import Canon.Lemmas.Supplements.FilledBordism.BoundingSide
import Canon.Lemmas.Supplements.FilledBordism.CornerPush

/-!
# A bounding manifold with two walls

Let a bounding manifold be one side of its boundary `K` in a closed manifold, and let two walls cut
`K` into three parts.  The first and the last part are pushed into the bounding manifold, to levels
of a height function.  The bounding manifold becomes the part between these levels.

## Main results

* `Supplements.IsCornerHeight.lower_eq`, `Supplements.IsCornerHeight.upper_eq`: the first and
  the last part of `K` become levels of the height.
* `Supplements.IsCornerHeight.side_eq`: the middle part of `K` stays.
* `Supplements.IsSide.exists_cornered`: the bounding manifold becomes the part between the levels.
-/

open Set Function Topology BordismB
open Manifold (halfLineMk halfLineCoord_mk_of_nonneg)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Levels

variable {K N : Type*} {κ : ℝ × K → N} {f u : N → ℝ} {w₀ w₁ : K → ℝ}

/-- On the positive side of the hypersurface the level `-3/2` of the height is the graph of `-w₀`
over the part where `w₀` is not positive. -/
theorem IsCornerHeight.lower_eq (h : IsCornerHeight κ w₀ w₁ u)
    (hf : ∀ p, f (κ p) = clampStep p.1) :
    (fun x => κ (-w₀ x, x)) '' {x | w₀ x ≤ 0} = {y | 0 ≤ f y ∧ u y = -(3 / 2)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx : w₀ x ≤ 0 := hx
    have h1 : foldStep (-w₀ x) = -w₀ x := foldStep_of_ge (by linarith)
    refine ⟨(clampStep_nonneg_iff.2 (neg_nonneg.2 hx)).trans_eq (hf (-w₀ x, x)).symm, ?_⟩
    have h2 := h.eq₀ (-w₀ x, x) (by simp only [h1]; linarith)
    simp only [h1] at h2
    linarith
  · rintro y ⟨hy, hu⟩
    obtain ⟨p, rfl⟩ : y ∈ range κ := by
      by_contra h1
      rw [h.eq_zero y h1] at hu
      linarith
    have hp : 0 ≤ p.1 := clampStep_nonneg_iff.1 (hy.trans_eq (hf p))
    have h1 := foldStep_of_ge (h := p.1) (by linarith)
    have h₀ := h.eq₀ p
    have h₁ := h.eq₁ p
    have h₂ := h.abs_apply_le p
    rw [h1] at h₀ h₁ h₂
    have h3 : w₀ p.2 + p.1 < 3 / 4 := by
      by_contra! h3
      rcases lt_or_ge (w₁ p.2 + p.1) (3 / 4) with h4 | h4
      · linarith [h₁ h4]
      · linarith [(abs_le.1 (h₂ h3 h4)).1]
    have h4 := h₀ h3
    have h5 : p.1 = -w₀ p.2 := by linarith
    exact ⟨p.2, show w₀ p.2 ≤ 0 by linarith, congrArg κ (Prod.ext h5.symm rfl)⟩

/-- On the positive side of the hypersurface the level `3/2` of the height is the graph of `-w₁`
over the part where `w₁` is not positive. -/
theorem IsCornerHeight.upper_eq (h : IsCornerHeight κ w₀ w₁ u)
    (hf : ∀ p, f (κ p) = clampStep p.1) :
    (fun x => κ (-w₁ x, x)) '' {x | w₁ x ≤ 0} = {y | 0 ≤ f y ∧ u y = 3 / 2} :=
  (h.neg.lower_eq hf).trans (Set.ext fun _ => and_congr_right fun _ => neg_inj)

/-- The part of the hypersurface between the two levels of the height is the part where neither
`w₀` nor `w₁` is negative. -/
theorem IsCornerHeight.side_eq (h : IsCornerHeight κ w₀ w₁ u) (hf : ∀ p, f (κ p) = clampStep p.1)
    (hmem : ∀ y, f y = 0 → y ∈ range κ) : (fun x => κ (0, x)) '' {x | 0 ≤ w₀ x ∧ 0 ≤ w₁ x} =
      {y | f y = 0 ∧ u y ∈ Icc (-(3 / 2)) (3 / 2)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hx₀, hx₁⟩, rfl⟩
    exact ⟨(hf _).trans (clampStep_eq_zero_iff.2 rfl),
      (h.le_apply_iff (p := (0, x)) le_rfl).2 ((add_zero (w₀ x)).symm ▸ hx₀),
      (h.apply_le_iff (p := (0, x)) le_rfl).2 ((add_zero (w₁ x)).symm ▸ hx₁)⟩
  · rintro y ⟨hy, hu₀, hu₁⟩
    obtain ⟨⟨t, x⟩, rfl⟩ := hmem y hy
    obtain rfl : t = 0 := clampStep_eq_zero_iff.1 ((hf (t, x)).symm.trans hy)
    exact ⟨x, ⟨((h.le_apply_iff (p := (0, x)) le_rfl).1 hu₀).trans_eq (add_zero _),
      ((h.apply_le_iff (p := (0, x)) le_rfl).1 hu₁).trans_eq (add_zero _)⟩, rfl⟩

end Levels

section Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I ∞ P] {o : Manifold.Orientation I P} {W : Bounding I P o}
  {V : Type} [TopologicalSpace V] [T2Space V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V} {k : W.carrier → V} {κ : ℝ × P → V} {f u : V → ℝ}
  {w₀ w₁ : P → ℝ}

/-- **A bounding manifold with two walls becomes the part between two levels**, by a homeomorphism
that is smooth away from the walls and keeps the orientation. -/
theorem IsSide.exists_cornered (h : IsSide W oV k κ f) (hw : IsSidePair I w₀ w₁)
    (hu : IsCornerHeight κ w₀ w₁ u) :
    ∃ e : W.carrier → V, Continuous e ∧ Injective e ∧
      range e = {y | 0 ≤ f y ∧ u y ∈ Icc (-(3 / 2)) (3 / 2)} ∧
      (∀ x, (∀ p, w₀ p = 0 ∨ w₁ p = 0 → W.collar (halfLineMk 0, p) ≠ x) →
        ContMDiffAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ e x ∧ W.orientation.PreservesAt oV e x) ∧
      (∀ p, w₀ p ≤ 0 → e (W.collar (halfLineMk 0, p)) = κ (-w₀ p, p)) ∧
      (∀ p, 0 ≤ w₀ p → 0 ≤ w₁ p → e (W.collar (halfLineMk 0, p)) = κ (0, p)) ∧
      ∀ p, w₁ p ≤ 0 → e (W.collar (halfLineMk 0, p)) = κ (-w₁ p, p) := by
  have : CompactSpace P := W.compactSpace_boundary
  obtain ⟨θ, hθ⟩ := exists_isBend
  have hd := h.isLocalDiffeomorph_collar
  have hi := h.injective_collar
  -- the wall function that is small at both walls
  let w : P → ℝ := fun p => w₀ p + w₁ p - 2
  have hwc : ContMDiff I 𝓘(ℝ, ℝ) ∞ w := (hw.contMDiff₀.add hw.contMDiff₁).sub contMDiff_const
  have hw0 : ∀ p, w₀ p = 2 ∧ w p = w₁ p ∨ w₁ p = 2 ∧ w p = w₀ p := fun p =>
    (hw.eq_two p).imp (fun h1 => ⟨h1, by simp only [w]; linarith⟩)
      fun h1 => ⟨h1, by simp only [w]; linarith⟩
  have hw2 : ∀ p, |w p| ≤ 2 := fun p => by
    rcases hw0 p with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    exacts [hw.abs_le₁ p, hw.abs_le₀ p]
  have hpos : ∀ p, κ p ∈ range k → 0 ≤ p.1 := fun p hp =>
    clampStep_nonneg_iff.1 ((h.range_eq.subset hp).trans_eq (h.height_collar p))
  have hzero : ∀ p, κ (0, p) = k (W.collar (halfLineMk 0, p)) := fun p => by
    rw [← h.collar_apply, halfLineCoord_mk_of_nonneg le_rfl]
  have hbd : ∀ p, cornerPush κ θ w (k (W.collar (halfLineMk 0, p))) = κ (max (-w p) 0, p) :=
    fun p => by rw [← hzero, cornerPush_apply hi (p := (0, p)) le_rfl, hθ.apply_zero]
  have hfar : ∀ x, k x ∉ range κ → cornerPush κ θ w =ᶠ[𝓝 (k x)] id := fun x hx =>
    cornerPush_eventuallyEq hd.contMDiff.continuous hi hθ hw2 fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
  refine ⟨cornerPush κ θ w ∘ k, continuous_iff_continuousAt.2 fun x => ?_, ?_, ?_, fun x hx => ?_,
    fun p hp => ?_, fun p hp₀ hp₁ => ?_, fun p hp => ?_⟩
  · refine ContinuousAt.comp ?_ h.contMDiff.continuous.continuousAt
    by_cases hx : k x ∈ range κ
    · obtain ⟨p, hp⟩ := hx
      rw [← hp]
      exact continuousAt_cornerPush hd hi hθ hwc.continuous (hpos p ⟨x, hp.symm⟩)
    · exact continuousAt_id.congr (hfar x hx).symm
  · exact fun x y hxy => h.injective (injOn_cornerPush hi hθ hw2
      (fun p hp => hpos p ⟨x, hp.symm⟩) (fun p hp => hpos p ⟨y, hp.symm⟩) hxy)
  · have hiff : ∀ p : ℝ × P, 0 ≤ p.1 →
        (u (κ p) ∈ Icc (-(3 / 2)) (3 / 2) ↔ max (-w p.2) 0 ≤ p.1) := fun p hp => by
      rw [mem_Icc, hu.le_apply_iff hp, hu.apply_le_iff hp, max_le_iff]
      rcases hw0 p.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact ⟨fun h3 => ⟨by linarith [h3.2], hp⟩, fun h3 => ⟨by linarith, by linarith [h3.1]⟩⟩
      · exact ⟨fun h3 => ⟨by linarith [h3.1], hp⟩, fun h3 => ⟨by linarith [h3.1], by linarith⟩⟩
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      by_cases hx : k x ∈ range κ
      · obtain ⟨p, hp⟩ := hx
        have hp0 := hpos p ⟨x, hp.symm⟩
        have h1 := (hθ.image_Ici (hw2 p.2)).subset ⟨p.1, hp0, rfl⟩
        have h2 : 0 ≤ θ (p.1, w p.2) := (le_max_right _ _).trans h1
        rw [comp_apply, ← hp, cornerPush_apply hi hp0]
        exact ⟨(clampStep_nonneg_iff.2 h2).trans_eq (h.height_collar (_, p.2)).symm,
          (hiff (_, p.2) h2).2 h1⟩
      · rw [comp_apply, cornerPush_of_notMem hx]
        refine ⟨h.range_eq.subset ⟨x, rfl⟩, ?_⟩
        rw [hu.eq_zero _ hx]
        norm_num
    · obtain ⟨x, rfl⟩ := h.range_eq.ge hy.1
      by_cases hx : k x ∈ range κ
      · obtain ⟨p, hp⟩ := hx
        have hp0 := hpos p ⟨x, hp.symm⟩
        obtain ⟨t, ht, htp⟩ := (hθ.image_Ici (hw2 p.2)).ge ((hiff p hp0).1 (hp ▸ hy.2))
        refine ⟨W.collar (halfLineMk t, p.2), ?_⟩
        rw [comp_apply, ← h.collar_apply, halfLineCoord_mk_of_nonneg ht,
          cornerPush_apply hi (p := (t, p.2)) ht, ← hp]
        exact congrArg κ (Prod.ext htp rfl)
      · exact ⟨x, cornerPush_of_notMem hx⟩
  · have key : ContMDiffAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (cornerPush κ θ w) (k x) ∧
        oV.PreservesAt oV (cornerPush κ θ w) (k x) := by
      by_cases hx' : k x ∈ range κ
      · obtain ⟨p, hp⟩ := hx'
        have hp0 := hpos p ⟨x, hp.symm⟩
        have hne : (p.1, w p.2) ≠ 0 := fun h0 => by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h0
          refine hx p.2 ?_ (h.injective ((hzero p.2).symm.trans (Eq.trans ?_ hp)))
          · rcases hw0 p.2 with ⟨-, h3⟩ | ⟨-, h3⟩
            exacts [.inr (h3.symm.trans h2), .inl (h3.symm.trans h2)]
          · exact congrArg κ (Prod.ext h1.symm rfl)
        rw [← hp]
        exact ⟨contMDiffAt_cornerPush hd hi hθ hwc hp0 (hw2 _) hne,
          preservesAt_cornerPush hd hi hθ hwc hp0 hne oV hw2⟩
      · exact ⟨contMDiffAt_id.congr_of_eventuallyEq (hfar x hx'),
          (oV.preservesAt_id _).congr_of_eventuallyEq (hfar x hx').symm⟩
    exact ⟨key.1.comp x (h.contMDiff x), Manifold.Orientation.PreservesAt.comp key.2 (h.preserves x)
      (key.1.mdifferentiableAt (by simp)) (h.contMDiff.mdifferentiableAt (by simp))⟩
  · refine (hbd p).trans (congrArg (fun t => κ (t, p)) ?_)
    rcases hw0 p with ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · rw [h1, max_eq_left (neg_nonneg.2 hp)]
  · refine (hbd p).trans (congrArg (fun t => κ (t, p)) (max_eq_right (neg_nonpos.2 ?_)))
    rcases hw0 p with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> assumption
  · refine (hbd p).trans (congrArg (fun t => κ (t, p)) ?_)
    rcases hw0 p with ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [h1, max_eq_left (neg_nonneg.2 hp)]
    · linarith

omit [T2Space V] in
/-- The boundary of the bounding manifold becomes the two levels and the middle part of the
hypersurface. -/
theorem IsSide.mem_boundary_iff (h : IsSide W oV k κ f) (hu : IsCornerHeight κ w₀ w₁ u)
    {e : W.carrier → V} (hi : Injective e)
    (hr : range e = {y | 0 ≤ f y ∧ u y ∈ Icc (-(3 / 2)) (3 / 2)})
    (h₀ : ∀ p, w₀ p ≤ 0 → e (W.collar (halfLineMk 0, p)) = κ (-w₀ p, p))
    (hm : ∀ p, 0 ≤ w₀ p → 0 ≤ w₁ p → e (W.collar (halfLineMk 0, p)) = κ (0, p))
    (h₁ : ∀ p, w₁ p ≤ 0 → e (W.collar (halfLineMk 0, p)) = κ (-w₁ p, p)) {x : W.carrier} :
    x ∈ ((𝓡∂ 1).prod I).boundary W.carrier ↔
      f (e x) = 0 ∨ u (e x) = -(3 / 2) ∨ u (e x) = 3 / 2 := by
  have hlow := hu.lower_eq h.height_collar
  have hup := hu.upper_eq h.height_collar
  have hside := hu.side_eq h.height_collar h.mem_range_collar
  rw [W.boundary_eq]
  constructor
  · rintro ⟨⟨t, p⟩, ht, rfl⟩
    obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    rcases le_total (w₀ p) 0 with hp₀ | hp₀
    · exact .inr (.inl ((congrArg u (h₀ p hp₀)).trans (hlow.subset ⟨p, hp₀, rfl⟩).2))
    rcases le_total (w₁ p) 0 with hp₁ | hp₁
    · exact .inr (.inr ((congrArg u (h₁ p hp₁)).trans (hup.subset ⟨p, hp₁, rfl⟩).2))
    · exact .inl ((congrArg f (hm p hp₀ hp₁)).trans (hside.subset ⟨p, ⟨hp₀, hp₁⟩, rfl⟩).1)
  · have hmem : ∀ p, e (W.collar (halfLineMk 0, p)) = e x → x ∈ W.collar '' {p | p.1.1 0 = 0} :=
      fun p hp => ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, hi hp⟩
    obtain ⟨hf, hux⟩ := hr.subset ⟨x, rfl⟩
    rintro (h2 | h2 | h2)
    · obtain ⟨p, hp, hpx⟩ := hside.ge ⟨h2, hux⟩
      exact hmem p ((hm p hp.1 hp.2).trans hpx)
    · obtain ⟨p, hp, hpx⟩ := hlow.ge ⟨hf, h2⟩
      exact hmem p ((h₀ p hp).trans hpx)
    · obtain ⟨p, hp, hpx⟩ := hup.ge ⟨hf, h2⟩
      exact hmem p ((h₁ p hp).trans hpx)

end Bounding

end Supplements

end
