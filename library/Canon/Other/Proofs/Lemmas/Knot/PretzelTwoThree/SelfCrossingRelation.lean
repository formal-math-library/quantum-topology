import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.SelfCrossing
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# The skein relation at a self-crossing in straight coordinates

The knot, its turn back, and the shortcut with the loop cut off agree outside the box of the
crossing and are the crossing and its two smoothings inside it. So they satisfy the Kauffman
relation beside every link that misses the box.

## Main results

* `Canon.PretzelTwoThree.IsSelfCrossing.mk_union_eq`
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

variable {s : ℝ} {M : ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ} {δ ρ t₀ t₁ : ℝ} {K J : ℤ}
  (h : IsSelfCrossing M x δ s ρ t₀ t₁ K J)
include h

/-! ### The skein relation -/

omit h in
/-- A curve in straight coordinates with a multiple of the field is a band on the same points as
the straight band, framed by the multiple. -/
lemma exists_scaledBand {n : ℤ} {c : ℝ → ℝ × ℝ × ℝ} (hc : IsStraightKnot c) (ha : AvoidsSides c)
    (hδ : δ ≠ 0) {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hν : IsStraightBand n ν c) :
    ∃ ν' : FramedLink (𝓡 3) (modelKnot n).sphereComplement,
      (modelKnot n).IsSpaceBand ν' (fun t => straightPoint n (c t))
          (fun t => δ • straightField n (c t)) ∧
        ν'.image = ν.image ∧
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ν'.support = straightFrames n δ (range c) := by
  have hk := hc.isSpaceKnot (n := n)
  obtain ⟨ν', hν'⟩ := (modelKnot n).exists_isSpaceBand (P := fun t => straightPoint n (c t))
    (W := fun t => δ • straightField n (c t))
    { smooth := hk.smooth
      smooth_framing := hk.smooth_framing.const_smul δ
      periodic := fun t => ⟨(hk.periodic t).1, congrArg (δ • ·) (hk.periodic t).2⟩
      injective := hk.injective
      independent := fun t => LinearIndependent.pair_iff.2 fun a b e => by
        rw [smul_smul] at e
        obtain ⟨e1, e2⟩ := LinearIndependent.pair_iff.1 (hk.independent t) a _ e
        exact ⟨e1, (mul_eq_zero.1 e2).resolve_right hδ⟩ }
    fun t => straightPoint_notMem ha (hc.time_mem t)
  refine ⟨ν', hν', Subtype.val_injective.image_injective (hν'.image_val.trans hν.image_val.symm),
    ?_⟩
  rw [hν'.image_support, straightFrames, ← range_comp]
  rfl

omit h in
lemma mem_periodShifts_self {X : Set (ℝ × ℝ × ℝ)} {y : ℝ × ℝ × ℝ} (hy : y ∈ X) :
    y ∈ periodShifts X :=
  ⟨0, 0, by simpa [Prod.mk_zero_zero] using hy⟩

omit h in
lemma periodShifts_union (X X' : Set (ℝ × ℝ × ℝ)) :
    periodShifts (X ∪ X') = periodShifts X ∪ periodShifts X' := by
  ext y
  simp only [periodShifts, mem_union, mem_ofPred_eq, exists_or]

omit h in
lemma periodShifts_eq_of_subset {X X' : Set (ℝ × ℝ × ℝ)} (h₁ : X ⊆ periodShifts X')
    (h₂ : X' ⊆ periodShifts X) : periodShifts X = periodShifts X' := by
  have key : ∀ {Z Z' : Set (ℝ × ℝ × ℝ)}, Z ⊆ periodShifts Z' →
      periodShifts Z ⊆ periodShifts Z' := by
    rintro Z Z' hZ y ⟨k, l, hy⟩
    obtain ⟨k', l', hy'⟩ := hZ hy
    refine ⟨k + k', l + l', ?_⟩
    convert hy' using 1
    ext <;> simp <;> ring
  exact (key h₁).antisymm (key h₂)

omit h in
lemma image_affine_Ico (f : ℝ → ℝ × ℝ × ℝ) (c : ℝ) {P : ℝ} (hP : 0 < P) :
    (fun t => f (c + P * t)) '' Ico 0 1 = f '' Ico c (c + P) := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨by linarith [mul_nonneg hP.le ht.1],
      by linarith [mul_lt_of_lt_one_right hP ht.2]⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(z - c) / P, ⟨div_nonneg (by linarith [hz.1]) hP.le,
      (div_lt_one hP).2 (by linarith [hz.2])⟩, ?_⟩
    simp only [mul_div_cancel₀ _ hP.ne', add_sub_cancel]

/-- The knot is its far points and the crossing in the box. -/
lemma IsSelfCrossing.periodShifts_range_knot :
    periodShifts (range M) = periodShifts (M '' farTimes s ρ t₀ t₁) ∪
      periodShifts (windowPoint x (-1) s δ '' (Skein.crossingModel ∩ Skein.modelBox)) := by
  have hs := h.pos
  rw [← periodShifts_union]
  refine periodShifts_eq_of_subset ?_ (union_subset ?_ ?_)
  · rintro _ ⟨t, rfl⟩
    set m := ⌊t - (t₀ - ρ)⌋
    obtain ⟨z, hz, hzt⟩ : ∃ z ∈ Ico (t₀ - ρ) (t₀ - ρ + 1), t = z + m :=
      ⟨t - m, ⟨by linarith [Int.floor_le (t - (t₀ - ρ))],
        by linarith [Int.lt_floor_add_one (t - (t₀ - ρ))]⟩, by ring⟩
    refine ⟨-(m * K), -(m * J), ?_⟩
    have e : M t + (((-(m * K) : ℤ) : ℝ), ((-(m * J) : ℤ) : ℝ), 0) = M z := by
      rw [hzt, h.add_int]
      ext <;> simp
    rw [e]
    by_cases h0 : |z - t₀| < s
    · refine .inr ⟨EuclideanSpace.single 1 ((z - t₀) / s), ⟨.inr (by simp), fun i => ?_⟩, ?_⟩
      · fin_cases i <;> simp [abs_div, abs_of_pos hs, div_lt_one hs, h0]
      · rw [h.vertical z (by linarith [h.scale])]
        simp [windowPoint, mul_div_cancel₀ _ hs.ne']
    by_cases h1 : |z - t₁| < s
    · refine .inr ⟨EuclideanSpace.single 0 (-((z - t₁) / s)) +
        EuclideanSpace.single 2 (Skein.bend (((z - t₁) / s) ^ 2)),
        ⟨.inl ⟨by simp, by simp⟩, fun i => ?_⟩, ?_⟩
      · fin_cases i <;> simp [abs_div, abs_of_pos hs, div_lt_one hs, h1,
          abs_of_nonneg (Skein.bend_nonneg _)]
        linarith [Skein.bend_le (((z - t₁) / s) ^ 2)]
      · rw [h.level z (by linarith [h.scale])]
        simp [windowPoint, mul_div_cancel₀ _ hs.ne']
    exact .inl ⟨z, ⟨hz, not_lt.1 h0, not_lt.1 h1⟩, rfl⟩
  · exact (image_subset_range _ _).trans fun y => mem_periodShifts_self
  · rintro _ ⟨q, ⟨hq, hbox⟩, rfl⟩
    refine mem_periodShifts_self ?_
    rcases hq with ⟨q1, q2⟩ | ⟨q0, q2⟩
    · have hb : |s * q 0| < s := by
        rw [abs_mul, abs_of_pos hs]; exact mul_lt_of_lt_one_right hs (hbox 0)
      refine ⟨t₁ - s * q 0, ?_⟩
      rw [h.level _ (by rw [sub_sub_cancel_left, abs_neg]; linarith [h.scale])]
      simp [windowPoint, q1, q2, hs.ne', neg_div, mul_div_cancel_left₀]
    · have hb : |s * q 1| < s := by
        rw [abs_mul, abs_of_pos hs]; exact mul_lt_of_lt_one_right hs (hbox 1)
      refine ⟨t₀ + s * q 1, ?_⟩
      rw [h.vertical _ (by rw [add_sub_cancel_left]; linarith [h.scale])]
      simp [windowPoint, q0, q2]

/-- A corner is a point of a smoothing in the box. -/
lemma IsSelfCrossing.corner_mem_image {a b e q : ℝ} (ha : a * a = 1) (hb : b * b = 1)
    (he : e * e = 1) (hq : |q| < s) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
      p 0 * p 1 = a * b * Skein.bend ((p 0 - a * b * p 1) ^ 2) → p ∈ S) :
    x + cornerPoint s a b e q ∈ windowPoint x (-1) s δ '' (S ∩ Skein.modelBox) := by
  have hs := h.pos
  obtain ⟨hu, hw, hlin, hprod⟩ := cornerPoint_mem hs ha hb he hq
  set u := (cornerPoint s a b e q).1
  set w := (cornerPoint s a b e q).2.1
  refine ⟨EuclideanSpace.single 0 (-(u / s)) + EuclideanSpace.single 1 (w / s),
    ⟨hS _ (by simp) ?_, fun i => ?_⟩, ?_⟩
  · simp only [PiLp.add_apply, PiLp.single_apply]
    norm_num
    rw [show (-(u / s) - a * b * (w / s)) ^ 2 = (q / s) ^ 2 by
      rw [← hlin]; field_simp; linear_combination (b * b * w ^ 2 - u ^ 2) * ha]
    rw [show u / s * (w / s) = u * w / s ^ 2 by field_simp, hprod]
    field_simp
  · fin_cases i <;> simp [abs_div, abs_of_pos hs, div_lt_one hs, hu, hw]
  · simp [windowPoint, mul_div_cancel₀ _ hs.ne', cornerPoint, u, w]

omit h in
/-- A point of a smoothing in the box is on one of its two corners. -/
lemma exists_corner_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hs : 0 < s) {a b : ℝ} (ha : a * a = 1)
    (hb : b * b = 1) (hp : p ∈ Skein.modelBox) (h2 : p 2 = 0)
    (heq : p 0 * p 1 = a * b * Skein.bend ((p 0 - a * b * p 1) ^ 2)) :
    ∃ q, |q| < s ∧ (windowPoint x (-1) s δ p = x + cornerPoint s a b 1 q ∨
      windowPoint x (-1) s δ p = x + cornerPoint s a b (-1) q) := by
  have h0 : |-1 * s * p 0| < s := by
    rw [neg_one_mul, neg_mul, abs_neg, abs_mul, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (hp 0)
  have h1 : |s * p 1| < s := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (hp 1)
  obtain ⟨hq, hc⟩ := exists_cornerPoint_eq hs ha hb h0 h1 (by
    rw [show ((a * (-1 * s * p 0) + b * (s * p 1)) / s) ^ 2 = (p 0 - a * b * p 1) ^ 2 by
      field_simp
      linear_combination (p 0 ^ 2 - b * b * p 1 ^ 2) * ha]
    linear_combination -s ^ 2 * heq)
  refine ⟨_, hq, hc.imp (fun e => ?_) fun e => ?_⟩ <;> rw [← e] <;> simp [windowPoint, h2]

/-- The turn back is the far points and the smoothing that joins the quadrants of opposite
signs. -/
lemma IsSelfCrossing.periodShifts_range_backKnot :
    periodShifts (range h.backKnot) = periodShifts (M '' farTimes s ρ t₀ t₁) ∪
      periodShifts (windowPoint x (-1) s δ '' (Skein.smoothingModelA ∩ Skein.modelBox)) := by
  have hs := h.pos
  have hA : ∀ {a b : ℝ}, a * b = -1 → ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
      p 0 * p 1 = a * b * Skein.bend ((p 0 - a * b * p 1) ^ 2) → p ∈ Skein.smoothingModelA :=
    fun hab p h2 e => ⟨by simpa [hab] using e, h2⟩
  have hm : (-1 : ℝ) * 1 = -1 := mul_one _
  have hm' : (1 : ℝ) * -1 = -1 := one_mul _
  rw [IsSelfCrossing.backKnot, periodShifts_range_unitRepeat, image_affine_Ico _ _ one_pos,
    ← periodShifts_union]
  refine periodShifts_eq_of_subset ?_ (union_subset ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_periodShifts_self ?_
    rcases h.turnBack_cases hz with ⟨τ, hτ, e, -⟩ | ⟨b, e⟩ | ⟨b, e⟩ <;> rw [e]
    · exact .inl ⟨τ, hτ, rfl⟩
    · exact .inr (h.corner_mem_image neg_one_mul_self (one_mul 1) (one_mul 1) b (hA hm))
    · exact .inr (h.corner_mem_image (one_mul 1) neg_one_mul_self (one_mul 1) b (hA hm'))
  · rintro _ ⟨τ, ⟨hτ, f0, f1⟩, rfl⟩
    refine mem_periodShifts_self ?_
    have h12 : t₀ + s < t₁ - s := by linarith [h.le₁, h.scale]
    by_cases hc : τ ∈ Icc (t₀ + s) (t₁ - s)
    · refine ⟨t₀ + t₁ - τ, ⟨by linarith [hc.2, h.scale], by linarith [hc.1, h.lt₂, h.scale]⟩, ?_⟩
      rw [turnBack, switchPath_of_ge (by linarith) (by linarith [hc.2]),
        switchPath_of_le (by linarith [hc.1]), sub_sub_cancel]
    · refine ⟨τ, hτ, ?_⟩
      rcases le_abs.1 f0 with c0 | c0
      · rcases le_abs.1 f1 with c1 | c1
        · rw [turnBack, switchPath_of_ge (by linarith) (by linarith),
            switchPath_of_ge (by linarith) (by linarith)]
        · exact absurd ⟨by linarith, by linarith⟩ hc
      · rw [turnBack, switchPath_of_le (by linarith)]
  · rintro _ ⟨p, ⟨⟨hp, h2⟩, hbox⟩, rfl⟩
    refine mem_periodShifts_self ?_
    obtain ⟨q, hq, e | e⟩ := exists_corner_of_mem (x := x) (δ := δ) hs neg_one_mul_self (one_mul 1)
      hbox h2 (by simpa using hp)
    all_goals obtain ⟨q1, q2⟩ := abs_lt.1 hq
    · refine ⟨t₀ + q, ⟨by linarith [h.scale], by linarith [h.scale, h.radius]⟩, ?_⟩
      rw [e, turnBack, switchPath_of_mem ⟨by linarith, by linarith⟩, add_sub_cancel_left]
    · refine ⟨t₁ - q, ⟨by linarith [h.scale, h.le₁], by linarith [h.scale, h.lt₂]⟩, ?_⟩
      rw [e, turnBack, switchPath_of_ge (by linarith) (by linarith [h.scale, h.le₁]),
        switchPath_of_mem ⟨by linarith, by linarith⟩]
      have : cornerPoint s 1 (-1) 1 (-q) = cornerPoint s (-1) 1 (-1) q := by
        simp only [cornerPoint, roundedDist_neg]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring
      rw [show t₁ - q - t₁ = -q by ring, this]

/-- The shortcut and the loop are the far points and the smoothing that joins the quadrants of
equal signs. -/
lemma IsSelfCrossing.periodShifts_range_shortKnot_union :
    periodShifts (range h.loopKnot ∪ range h.shortKnot) =
      periodShifts (M '' farTimes s ρ t₀ t₁) ∪
        periodShifts (windowPoint x (-1) s δ '' (Skein.smoothingModelB ∩ Skein.modelBox)) := by
  have hs := h.pos
  have hP : 0 < 1 - (t₁ - t₀) := by linarith [h.lt₂, h.scale]
  have hP' : 0 < t₁ - t₀ := by linarith [h.le₁, h.scale]
  have hB : ∀ p : EuclideanSpace ℝ (Fin 3), p 2 = 0 →
      p 0 * p 1 = 1 * 1 * Skein.bend ((p 0 - 1 * 1 * p 1) ^ 2) → p ∈ Skein.smoothingModelB :=
    fun p h2 e => ⟨by simpa using e, h2⟩
  rw [periodShifts_union, IsSelfCrossing.shortKnot, IsSelfCrossing.loopKnot,
    periodShifts_range_unitRepeat, periodShifts_range_unitRepeat, image_affine_Ico _ _ hP,
    image_affine_Ico _ _ hP', ← periodShifts_union, ← periodShifts_union]
  refine periodShifts_eq_of_subset (union_subset ?_ ?_) (union_subset ?_ ?_)
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_periodShifts_self ?_
    rcases h.cutLoop_cases ⟨hz.1, by linarith [hz.2]⟩ with ⟨τ, hτ, e, -⟩ | ⟨b, e⟩ <;> rw [e]
    · exact .inl ⟨τ, hτ, rfl⟩
    · exact .inr (h.corner_mem_image (one_mul 1) (one_mul 1) neg_one_mul_self b hB)
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_periodShifts_self ?_
    rcases h.shortcut_cases ⟨hz.1, by linarith [hz.2, h.le₁, h.scale]⟩ hz.2 with
      ⟨τ, hτ, e, -⟩ | ⟨b, e⟩ <;> rw [e]
    · exact .inl ⟨τ, hτ, rfl⟩
    · exact .inr (h.corner_mem_image (one_mul 1) (one_mul 1) (one_mul 1) b hB)
  · rintro _ ⟨τ, ⟨hτ, f0, f1⟩, rfl⟩
    refine mem_periodShifts_self ?_
    rcases le_abs.1 f1 with c1 | c1
    · refine .inr ⟨τ - (t₁ - t₀), ⟨by linarith [h.scale], by linarith [hτ.2]⟩, ?_⟩
      rw [shortcut, switchPath_of_ge (by linarith) (by linarith), sub_add_cancel]
    rcases le_abs.1 f0 with c0 | c0
    · rcases lt_or_ge τ (t₀ + ρ) with c | c
      · refine .inl ⟨τ + (t₁ - t₀), ⟨by linarith [h.le₁, h.scale], by linarith⟩, ?_⟩
        rw [cutLoop, switchPath_of_ge (by linarith) (by linarith), add_sub_cancel_right]
      · refine .inl ⟨τ, ⟨c, by linarith [h.scale]⟩, ?_⟩
        rw [cutLoop, switchPath_of_le (by linarith)]
    · refine .inr ⟨τ, ⟨hτ.1, by linarith [h.lt₂, h.scale]⟩, ?_⟩
      rw [shortcut, switchPath_of_le (by linarith)]
  · rintro _ ⟨p, ⟨⟨hp, h2⟩, hbox⟩, rfl⟩
    refine mem_periodShifts_self ?_
    obtain ⟨q, hq, e | e⟩ := exists_corner_of_mem (x := x) (δ := δ) hs (one_mul 1) (one_mul 1)
      hbox h2 (by simpa using hp)
    all_goals obtain ⟨q1, q2⟩ := abs_lt.1 hq
    · refine .inr ⟨t₀ + q, ⟨by linarith [h.scale], by linarith [h.scale, h.lt₂]⟩, ?_⟩
      rw [e, shortcut, switchPath_of_mem ⟨by linarith, by linarith⟩, add_sub_cancel_left]
    · refine .inl ⟨t₁ + q, ⟨by linarith [h.scale, h.le₁], by linarith [h.scale]⟩, ?_⟩
      rw [e, cutLoop, switchPath_of_mem ⟨by linarith, by linarith⟩, add_sub_cancel_left]

/-- A knot that crosses itself once with the bump up the time axis is, beside every link that
misses the box, `A` times the turn back and `A⁻¹` times the shortcut beside the loop cut off. -/
theorem IsSelfCrossing.mk_union_eq {n : ℤ}
    {L ν νB νc νG : FramedLink (𝓡 3) (modelKnot n).sphereComplement} (hν : IsStraightBand n ν M)
    (hB : IsStraightBand n νB h.backKnot) (hc : IsStraightBand n νc h.loopKnot)
    (hG : IsStraightBand n νG h.shortKnot)
    (hbox : ∀ p ∈ L.image, ∀ q ∈ Skein.modelBox,
      toSphereThree (straightPoint n (windowPoint x (-1) s δ q)) ≠ p.1)
    (hd : Disjoint L.image ν.image) (hdB : Disjoint L.image νB.image)
    (hdc : Disjoint L.image νc.image) (hdG : Disjoint (L.union νc hdc).image νG.image)
    {R : Type*} [CommRing R] (A : Rˣ) :
    SkeinModule.mk (modelKnot n).complementOrientation R A (L.union ν hd) =
      (A : R) • SkeinModule.mk (modelKnot n).complementOrientation R A (L.union νB hdB) +
        (↑A⁻¹ : R) • SkeinModule.mk (modelKnot n).complementOrientation R A
          ((L.union νc hdc).union νG hdG) := by
  have hδ : δ ≠ 0 := right_ne_zero_of_mul h.window.positive.ne
  obtain ⟨hkB, haB⟩ := h.isStraightKnot_backKnot
  obtain ⟨hkc, hac⟩ := h.isStraightKnot_loopKnot
  obtain ⟨hkG, haG⟩ := h.isStraightKnot_shortKnot
  obtain ⟨μ, hμ, iμ, sμ⟩ := exists_scaledBand h.knot h.avoids hδ hν
  obtain ⟨μB, hμB, iμB, sμB⟩ := exists_scaledBand hkB haB hδ hB
  obtain ⟨μc, hμc, iμc, sμc⟩ := exists_scaledBand hkc hac hδ hc
  obtain ⟨μG, hμG, iμG, sμG⟩ := exists_scaledBand hkG haG hδ hG
  have hcG : Disjoint νc.image νG.image := by
    rw [FramedLink.image_union] at hdG
    exact hdG.mono_left subset_union_right
  have hLG : Disjoint L.image νG.image := by
    rw [FramedLink.image_union] at hdG
    exact hdG.mono_left subset_union_left
  have hcG' : Disjoint μc.image μG.image := by rwa [iμc, iμG]
  have hY : Disjoint (periodShifts (M '' farTimes s ρ t₀ t₁))
      (periodShifts (windowPoint x (-1) s δ '' Skein.modelBox)) := by
    refine disjoint_left.2 ?_
    rintro y ⟨k, l, τ, hτ, e⟩ ⟨k', l', q, hq, e'⟩
    refine h.not_mem_box hτ (k' - k) (l' - l) ?_
    have e1 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) (e'.trans rfl)
    have e2 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) (e'.trans rfl)
    simp only [windowPoint, Prod.fst_add, Prod.snd_add] at e1 e2
    rw [e]
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_sub]
    constructor
    · rw [show y.1 + (k : ℝ) + ((k' : ℝ) - k) - x.1 = -(s * q 0) by linarith, abs_neg, abs_mul,
        abs_of_pos h.pos]
      exact mul_lt_of_lt_one_right h.pos (hq 0)
    · rw [show y.2.1 + (l : ℝ) + ((l' : ℝ) - l) - x.2.1 = s * q 1 by linarith, abs_mul,
        abs_of_pos h.pos]
      exact mul_lt_of_lt_one_right h.pos (hq 1)
  have hsupp : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' (μc.union μG hcG').support =
      straightFrames n δ (range h.loopKnot ∪ range h.shortKnot) := by
    rw [FramedLink.support_union, image_union, sμc, sμG, straightFrames, straightFrames,
      straightFrames, image_union]
  have hd' : Disjoint L.image (μc.union μG hcG').image := by
    rw [FramedLink.image_union, iμc, iμG]
    exact disjoint_union_right.2 ⟨hdc, hLG⟩
  have hLGc : Disjoint (L.union νG hLG).image νc.image := by
    rw [FramedLink.image_union]
    exact disjoint_union_left.2 ⟨hdc, hcG.symm⟩
  have hLGc' : Disjoint (L.union νG hLG).image μc.image := by rwa [iμc]
  have hdc' : Disjoint L.image μc.image := by rwa [iμc]
  have hdG' : Disjoint (L.union μc hdc').image νG.image := by
    rwa [FramedLink.image_union, iμc, ← FramedLink.image_union L νc hdc]
  have hdG'' : Disjoint (L.union μc hdc').image μG.image := by rwa [iμG]
  have eM := SkeinModule.mk_eq_mk_of_isIsotopic (o := (modelKnot n).complementOrientation) (R := R)
    (A := A) (isIsotopic_union_scaledField h.knot h.avoids hδ hμ hν (hd := by rwa [iμ]) hd)
  have eB := SkeinModule.mk_eq_mk_of_isIsotopic (o := (modelKnot n).complementOrientation) (R := R)
    (A := A) (isIsotopic_union_scaledField hkB haB hδ hμB hB (hd := by rwa [iμB]) hdB)
  have eC : SkeinModule.mk (modelKnot n).complementOrientation R A
      (L.union (μc.union μG hcG') hd') = SkeinModule.mk (modelKnot n).complementOrientation R A
      ((L.union νc hdc).union νG hdG) := by
    refine SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ ((L.union μc hdc').union μG hdG'') _
      (FramedLink.isIsotopic_of_support_eq (by simp only [FramedLink.support_union, union_assoc]))
      (.trans _ ((L.union μc hdc').union νG hdG') _
        (isIsotopic_union_scaledField hkG haG hδ hμG hG hdG'' hdG')
        (.trans _ ((L.union νG hLG).union μc hLGc') _
          (FramedLink.isIsotopic_of_support_eq (by
            simp only [FramedLink.support_union]; exact union_right_comm _ _ _))
          (.trans _ ((L.union νG hLG).union νc hLGc) _
            (isIsotopic_union_scaledField hkc hac hδ hμc hc hLGc' hLGc)
            (FramedLink.isIsotopic_of_support_eq (by
              simp only [FramedLink.support_union]; exact union_right_comm _ _ _))))))
  rw [← eM, ← eB, ← eC]
  exact h.window.mk_union_eq _ _ _ (periodShifts (M '' farTimes s ρ t₀ t₁)) sμ sμB hsupp
    h.periodShifts_range_knot h.periodShifts_range_backKnot h.periodShifts_range_shortKnot_union hY
    (fun y ⟨k, l, τ, _, e⟩ => by
      have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) e
      simp only [Prod.snd_add, add_zero] at this
      rw [← this]
      exact h.knot.time_mem τ)
    hbox _ _ hd' A

end Canon.PretzelTwoThree

end
