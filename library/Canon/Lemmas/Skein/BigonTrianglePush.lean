/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.BigonTriangleFill

/-!
# Push functions of the model triangle and separated sets

The model triangle is the strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge.  Its
right edge has two parts, the lower right edge `y < 1/2` and the upper right edge `y > 1/2`,
which are two boundary edges of the triangle and lie on one boundary edge of the strip.  A
stated tangle of the triangle is *separated* when all its ends on the upper right edge are
higher than all its ends on the lower right edge.

Every stated tangle of the triangle is made separated by shifting the heights by `d * g`, where
`g` is a *push function*: a smooth function on the triangle equal to `1` on the upper right
edge and to `0` on the two other edges.  The heights of a smooth family of boundary tangles are
bounded, so one shift separates a whole isotopy.

## Main definitions and statements

* `Skein.IsSmoothBandDeformation.exists_forall_abs_snd_le`: the heights of a smooth family of
  boundary tangles are bounded.
* `Skein.BigonTriangle.IsSeparatedBy`: a set of the thickened triangle whose points over the
  upper right edge, raised by a margin, are higher than its points over the lower right edge;
  `Skein.BigonTriangle.isSeparatedBy_of_forall_abs_le`: bounded heights give a margin.
* `Skein.BigonTriangle.isMarkedEmbedding_val`: the inclusion of the triangle in the strip.
* `Skein.BigonTriangle.IsPush`, `Skein.BigonTriangle.exists_isPush`: push functions.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Heights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ}

/-- **The heights of a smooth family of boundary tangles are bounded.** -/
theorem IsSmoothBandDeformation.exists_forall_abs_snd_le {c : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsSmoothBandDeformation (I.prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (c u) (a u)) :
    ∃ M : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet (c u) (a u), |p.2| ≤ M := by
  have hc : ∀ i, ∃ M : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, |t| ≤ 1 →
      |(c u i (s, t)).2| ≤ M := by
    intro i
    have hcont : Continuous fun q : ℝ × ℝ × ℝ => (c q.1 i q.2).2 :=
      continuous_snd.comp (h.1 i).continuous
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) hcont.continuousOn
    refine ⟨M, fun u hu s t ht => ?_⟩
    have hper : Function.Periodic (fun s => c u i (s, t)) 1 := fun s =>
      (hpar u hu).1.1.2.1 i s t
    have h1 := (hper.int_mul ⌊s⌋) (Int.fract s)
    rw [mul_one, Int.fract_add_floor] at h1
    have h2 : c u i (s, t) = c u i (Int.fract s, t) := h1
    rw [h2, ← Real.norm_eq_abs]
    exact hM (u, Int.fract s, t)
      ⟨hu, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩
  have ha : ∀ j, ∃ M : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, |(a u j p).2| ≤ M := by
    intro j
    have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ => (a q.1 j q.2).2) (univ ×ˢ bandRect) :=
      continuous_snd.comp_continuousOn (h.2 j).continuousOn
    obtain ⟨M, hM⟩ :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (hcont.mono fun q hq => ⟨mem_univ _, hq.2⟩)
    refine ⟨M, fun u hu p hp => ?_⟩
    rw [← Real.norm_eq_abs]
    exact hM (u, p) ⟨hu, hp⟩
  choose Mc hMc using hc
  choose Ma hMa using ha
  refine ⟨∑ i, |Mc i| + ∑ j, |Ma j|, fun u hu p hp => ?_⟩
  rcases hp with ⟨i, s, t, ht, rfl⟩ | hp
  · calc |(c u i (s, t)).2| ≤ Mc i := hMc i u hu s t ht
      _ ≤ |Mc i| := le_abs_self _
      _ ≤ ∑ i, |Mc i| :=
        Finset.single_le_sum (f := fun i => |Mc i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ ≤ _ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    calc |(a u j q).2| ≤ Ma j := hMa j u hu q hq
      _ ≤ |Ma j| := le_abs_self _
      _ ≤ ∑ j, |Ma j| :=
        Finset.single_le_sum (f := fun j => |Ma j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)

end Heights

namespace BigonTriangle

/-- The points of the set `B` of the thickened triangle over the upper right edge, raised by
`d`, are higher than its points over the lower right edge. -/
def IsSeparatedBy (B : Set (surface × ℝ)) (d : ℝ) : Prop :=
  ∀ p ∈ B, ∀ p' ∈ B, ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
    ((p'.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 → (p.1 : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 →
    1 / 2 < (p'.1 : Icc (0 : ℝ) 1 × ℝ).2 → p.2 < p'.2 + d

/-- A stated tangle is separated when its set of points is separated with the margin `0`. -/
theorem isSeparated_iff (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface) :
    IsSeparated T ↔ IsSeparatedBy T.1.1 0 := by
  simp only [IsSeparated, IsSeparatedBy, add_zero]

/-- The inclusion of the triangle in the strip is an embedding of marked surfaces, for the empty
sets of marked points. -/
theorem isMarkedEmbedding_val :
    IsMarkedEmbedding orientation Bigon.orientation (∅ : Set surface) ∅
      (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) where
  contMDiff := contMDiff_subtype_val
  injective := Subtype.val_injective
  preserves := Bigon.orientation.restrictOpens_preserves surface
  boundary := fun x hx => (mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx)
  mapsTo := fun _ hx => hx.elim
  component := fun _ hx => hx.elim

/-! ### Pushing the upper right edge up -/

/-- The function `g` on the triangle is a *push function*: it is smooth, equal to `1` on the
upper right edge, and to `0` on the lower right edge and on the left edge.  The shift
`(x, z) ↦ (x, z + d * g x)` of the thickened triangle raises the ends of a tangle on the upper
right edge by `d` and does not move the other ends. -/
structure IsPush (g : surface → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g
  /-- It is `1` on the upper right edge. -/
  apply_upper : ∀ z : surface, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
    1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2 → g z = 1
  /-- It is `0` on the lower right edge. -/
  apply_lower : ∀ z : surface, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 →
    (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2 → g z = 0
  /-- It is `0` on the left edge. -/
  apply_left : ∀ z : surface, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 → g z = 0

/-- The multiples of a push function are smooth. -/
theorem IsPush.contMDiff_mul {g : surface → ℝ} (hg : IsPush g) (d : ℝ) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun x => d * g x :=
  contMDiff_const.mul hg.contMDiff

/-- **Push functions exist**, with the value `0` on a given closed set without points on the
upper right edge and the value `1` on a given closed set without points on the two other
edges, if these sets are disjoint. -/
theorem exists_isPush {K₀ K₁ : Set surface} (h₀ : IsClosed K₀) (h₁ : IsClosed K₁)
    (h01 : Disjoint K₀ K₁)
    (hK₀ : ∀ z ∈ K₀, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 → (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2)
    (hK₁ : ∀ z ∈ K₁, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ≠ 0 ∧
      (((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 → 1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2)) :
    ∃ g : surface → ℝ, IsPush g ∧ (∀ z ∈ K₀, g z = 0) ∧ ∀ z ∈ K₁, g z = 1 := by
  have hf : Continuous fun z : surface => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hs : Continuous fun z : surface => (z : Icc (0 : ℝ) 1 × ℝ).2 :=
    continuous_snd.comp continuous_subtype_val
  -- the three edges are closed in the triangle
  set AU : Set surface := {z | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
    1 / 2 < (z : Icc (0 : ℝ) 1 × ℝ).2} with hAU
  set AD : Set surface := {z | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 ∧
    (z : Icc (0 : ℝ) 1 × ℝ).2 < 1 / 2} with hAD
  set AL : Set surface := {z | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0} with hAL
  have hAUc : IsClosed AU := by
    have e : AU = {z : surface | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1} ∩
        {z : surface | 1 / 2 ≤ (z : Icc (0 : ℝ) 1 × ℝ).2} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2.le⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, lt_of_le_of_ne h2 (Ne.symm ((mem_surface_iff _).1 z.2 h1))⟩
    rw [e]
    exact (isClosed_eq hf continuous_const).inter (isClosed_le continuous_const hs)
  have hADc : IsClosed AD := by
    have e : AD = {z : surface | ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1} ∩
        {z : surface | (z : Icc (0 : ℝ) 1 × ℝ).2 ≤ 1 / 2} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2.le⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, lt_of_le_of_ne h2 ((mem_surface_iff _).1 z.2 h1)⟩
    rw [e]
    exact (isClosed_eq hf continuous_const).inter (isClosed_le hs continuous_const)
  have hALc : IsClosed AL := isClosed_eq hf continuous_const
  have hdisj : Disjoint (K₀ ∪ AD ∪ AL) (K₁ ∪ AU) := by
    rw [Set.disjoint_left]
    rintro z ((hz | ⟨hz1, hz2⟩) | hz) (hz' | ⟨hz1', hz2'⟩)
    · exact Set.disjoint_left.1 h01 hz hz'
    · exact absurd (hK₀ z hz hz1') (not_lt.2 hz2'.le)
    · exact absurd ((hK₁ z hz').2 hz1) (not_lt.2 hz2.le)
    · exact absurd hz2' (not_lt.2 hz2.le)
    · exact (hK₁ z hz').1 hz
    · have hz0 : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 := hz
      rw [hz0] at hz1'
      exact zero_ne_one hz1'
  have : LocallyCompactSpace surface := surface.2.locallyCompactSpace
  have : SigmaCompactSpace surface := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((h₀.union hADc).union hALc) (h₁.union hAUc) hdisj
  refine ⟨f, ⟨f.contMDiff, fun z h1 h2 => hf1 (Or.inr ⟨h1, h2⟩),
    fun z h1 h2 => hf0 (Or.inl (Or.inr ⟨h1, h2⟩)), fun z h1 => hf0 (Or.inr h1)⟩,
    fun z hz => hf0 (Or.inl (Or.inl hz)), fun z hz => hf1 (Or.inl hz)⟩

/-- A set of bounded heights is separated with some margin. -/
theorem isSeparatedBy_of_forall_abs_le {B : Set (surface × ℝ)} {M : ℝ}
    (h : ∀ p ∈ B, |p.2| ≤ M) : IsSeparatedBy B (2 * M + 1) := fun p hp p' hp' _ _ _ _ => by
  have h1 := (abs_le.1 (h p hp)).2
  have h2 := (abs_le.1 (h p' hp')).1
  linarith

end BigonTriangle

end Skein
