/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.TangleLift
import Canon.Lemmas.Skein.Cut.StraightDefs
import Canon.Lemmas.Skein.Cut.FamilyDivide
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.Wall.AmbientFinite
import Canon.Lemmas.Skein.Wall.EndHeight
import Canon.Lemmas.Skein.Wall.TangentShearSegment
import Canon.Lemmas.Skein.Wall.WallBoxes

/-!
# A straight tangle is made transverse to the wall by an interior diffeotopy

A tangle parametrisation *crosses the wall straight* if its bands meet `W × ℝ` in vertical
segments across the bands, at which the curves along the bands pass from one side of the wall to
the other; these curves may be tangent to the wall.  This file makes such a parametrisation
transverse to the wall by an interior diffeotopy which fixes the points of the tangle over the
wall and creates no new ones.

The diffeotopy for one segment over the wall is
`Skein.exists_isInteriorDiffeotopy_of_isStraightCrossing`.  Here the segments are counted and
separated: the parameters over the wall of the curve along a band are isolated, because the
curve crosses the wall there, so there are finitely many segments; each has a neighbourhood in
which the tangle is one piece of band, these neighbourhoods being pairwise disjoint; and the
diffeotopies of the segments compose
(`Skein.exists_isInteriorDiffeotopy_of_pairwise_disjoint`).

## Main results

* `Skein.IsCrossingAtB.eventually_notMem`: a curve which crosses a set at a parameter does not
  meet it at the other parameters near this one.
* `Skein.IsTangleParam.exists_isInteriorDiffeotopy_band`,
  `Skein.IsTangleParam.exists_isInteriorDiffeotopy_arc`: the diffeotopy for one segment over the
  wall of a closed band, or of a rectangle, with support in a given neighbourhood of the
  segment.
* `Skein.exists_isInteriorDiffeotopy_isTransverseAtB`: the diffeotopy which makes the tangle
  transverse to the wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

universe u

namespace Skein

/-! ### The parameters over the wall are isolated -/

section Isolated

variable {X : Type*} [TopologicalSpace X]

/-- A curve which crosses a set at a parameter, and is continuous there, does not meet the set
at the other parameters near this one. -/
theorem IsCrossingAtB.eventually_notMem {W : Set X} {γ : ℝ → X} {t : ℝ}
    (h : IsCrossingAtB W γ t) (hγ : ContinuousAt γ t) : ∀ᶠ τ in 𝓝[≠] t, γ τ ∉ W := by
  obtain ⟨U, hU, φ, -, hWU, hsign⟩ := h
  have hmem : ∀ᶠ τ in 𝓝[≠] t, γ τ ∈ U := nhdsWithin_le_nhds (hγ hU)
  have hne : ∀ᶠ τ in 𝓝[≠] t, φ (γ τ) ≠ 0 := by
    rw [← nhdsLT_sup_nhdsGT, Filter.eventually_sup]
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.mono fun τ hτ => hτ.ne, h2.mono fun τ hτ => hτ.ne'⟩
    · exact ⟨h1.mono fun τ hτ => hτ.ne', h2.mono fun τ hτ => hτ.ne⟩
  filter_upwards [hmem, hne] with τ h1 h2 hτW
  have h3 : γ τ ∈ W ∩ U := ⟨hτW, h1⟩
  rw [hWU] at h3
  exact h2 h3.2

/-- A curve which is continuous on `[0, 1]` meets a closed set at finitely many parameters of
`[0, 1]` only, if it does not meet the set at the other parameters near each of them. -/
theorem finite_setOf_mem_Icc_of_forall_eventually_notMem {W : Set X} (hW : IsClosed W)
    {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1))
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W → ∀ᶠ τ in 𝓝[≠] t, γ τ ∉ W) :
    {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ W}.Finite := by
  have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' W) := hγ.preimage_isClosed_of_isClosed isClosed_Icc hW
  have hc : IsCompact {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∈ W} :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  refine hc.finite (IsDiscrete.of_nhdsWithin fun t ht => Filter.le_pure_iff.2 ?_)
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [eventually_nhdsWithin_iff.1 (hiso t ht.1 ht.2)] with τ hτ hτA
  by_contra hne
  exact hτ hne hτA.2

end Isolated

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {W : Set S} {n m : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A parameter of a rectangle of a tangle over a wall curve is not an end of the rectangle. -/
theorem IsTangleParam.mem_Ioo_of_mem_wall (hW : IsWallCurve (𝓡∂ 2) W)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a) (k : Fin m) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hW₀ : (a k (t₀, 0)).1 ∈ W) : t₀ ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), t₀ ≠ t := by
    rintro t ht rfl
    exact Set.disjoint_left.1 hW.disjoint_boundary hW₀ (h.2.1 k t₀ ht 0 h0).1
  exact ⟨lt_of_le_of_ne ht₀.1 (hend 0 (by simp)).symm, lt_of_le_of_ne ht₀.2 (hend 1 (by simp))⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curves along a rectangle of a tangle are continuous at the parameters which are not
ends. -/
theorem IsTangleParam.continuousAt_arc (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (k : Fin m) {t₀ s : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    ContinuousAt (fun t => a k (t, s)) t₀ := by
  have h1 : ContinuousOn (fun t : ℝ => a k (t, s)) (Icc 0 1) :=
    (h.1.2.1 k).continuousOn.comp (by fun_prop) fun t ht => ⟨ht, hs⟩
  exact h1.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)

/-! ### One segment over the wall -/

/-- **The diffeotopy for one segment of a closed band over the wall.**  Let the closed bands of
a tangle cross the wall straight, and let `V` be an open neighbourhood of the segment `t = t₀`
of the band `cl i`, which lies over the wall.  Then there is an interior diffeotopy with support
in `V` which fixes the points of the tangle over the wall, sends no other point of the tangle
over the wall at the times of `[0, 1]`, and makes the curves along the band transverse to the
wall on the segment at the time `1`. -/
theorem IsTangleParam.exists_isInteriorDiffeotopy_band [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hW : IsWallCurve (𝓡∂ 2) W)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsStraightCrossing W (cl i) p)
    (i : Fin n) {t₀ : ℝ} (ht₀ : (cl i (t₀, 0)).1 ∈ W) {V : Set (S × ℝ)} (hV : IsOpen V)
    (hVs : ∀ s ∈ Icc (-1 : ℝ) 1, cl i (t₀, s) ∈ V) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u y, y ∉ V → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ bandSystemSet cl a, y.1 ∈ W → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ bandSystemSet cl a, (Φ u y).1 ∈ W → y.1 ∈ W) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (cl i (t, s))).1) t₀ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbs := h.1
  have hbf := hbs.1
  have hstr0 := hcl i (t₀, 0) h0 ht₀
  have hstr : ∀ s ∈ Icc (-1 : ℝ) 1, IsStraightCrossing W (cl i) (t₀, s) := fun s hs => by
    have e : (cl i (t₀, s)).1 = (cl i (t₀, 0)).1 := hstr0.1 s hs
    exact hcl i (t₀, s) hs (e ▸ ht₀)
  -- the parameters of the core over the wall are isolated
  have hγ : Continuous fun t : ℝ => (cl i (t, 0)).1 :=
    continuous_fst.comp ((hbf.continuous i).comp (by fun_prop))
  obtain ⟨ε, hε, hiso⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hstr0.2.2.eventually_notMem hγ.continuousAt))
  set τ₁ : ℝ := min (ε / 2) (1 / 4) with hτdef
  have hτ₁ : 0 < τ₁ := lt_min (half_pos hε) (by norm_num)
  have hτε : τ₁ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hτ4 : τ₁ ≤ 1 / 4 := min_le_right _ _
  have hoff : ∀ p ∈ Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1, (cl i p).1 ∈ W → p.1 = t₀ := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩ hpW
    dsimp only at ht hs ⊢
    by_contra hne
    have h1 : (cl i (t, 0)).1 = (cl i (t, s)).1 := (hcl i (t, s) hs hpW).1 0 h0
    refine hiso (y := t) ?_ hne (h1 ▸ hpW)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- the rest of the tangle
  set C : Set (S × ℝ) := (⋃ j ∈ {j : Fin n | j ≠ i}, band cl j) ∪ arcBandSet a ∪
    cl i '' ((Icc (t₀ - 1 / 2) (t₀ + 1 / 2) \ Ioo (t₀ - τ₁) (t₀ + τ₁)) ×ˢ Icc (-1 : ℝ) 1)
    with hCdef
  have hC : IsClosed C := by
    refine (((Set.toFinite _).isClosed_biUnion fun j _ => (hbf.isCompact_band j).isClosed).union
      ?_).union
      (((isCompact_Icc.diff isOpen_Ioo).prod isCompact_Icc).image (hbf.continuous i)).isClosed
    exact isClosed_iUnion_of_finite fun j => (h.isCompact_arc j).isClosed
  have hCs : ∀ s ∈ Icc (-1 : ℝ) 1, cl i (t₀, s) ∉ C := by
    intro s hs hmem
    have hsa : |s| ≤ 1 := abs_le.2 hs
    rcases hmem with (hmem | hmem) | hmem
    · obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.1 hmem
      exact Set.disjoint_left.1 (hbf.pairwise_disjoint_band hj) hmem
        ⟨(t₀, s), ⟨mem_univ _, hs⟩, rfl⟩
    · exact Set.disjoint_left.1 hbs.2.2.2.2.2 ⟨i, t₀, s, hsa, rfl⟩ hmem
    · obtain ⟨⟨t, s'⟩, ⟨ht, hs'⟩, heq⟩ := hmem
      dsimp only at ht hs'
      obtain ⟨-, -, z, hz⟩ := hbf.2.2.2.1 i i t s' t₀ s (abs_le.2 hs') hsa heq
      have hz0 : z = 0 := by
        have h1 : |(z : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [ht.1.1, ht.1.2]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [hz0, Int.cast_zero, add_zero] at hz
      exact ht.2 ⟨by linarith, by linarith⟩
  have hBC : bandSystemSet cl a ⊆ cl i '' (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) ∪ C := by
    rintro y (⟨j, t, s, hs, rfl⟩ | hy)
    · by_cases hj : j = i
      · subst hj
        have hz1 : ((⌊t - t₀ + 1 / 2⌋ : ℤ) : ℝ) ≤ t - t₀ + 1 / 2 := Int.floor_le _
        have hz2 : t - t₀ + 1 / 2 < (⌊t - t₀ + 1 / 2⌋ : ℤ) + 1 := Int.lt_floor_add_one _
        have hper : cl j (t - (⌊t - t₀ + 1 / 2⌋ : ℤ), s) = cl j (t, s) := by
          have h1 := hbf.apply_add_int j (t - (⌊t - t₀ + 1 / 2⌋ : ℤ)) s ⌊t - t₀ + 1 / 2⌋
          rw [sub_add_cancel] at h1
          exact h1.symm
        by_cases hin : t - (⌊t - t₀ + 1 / 2⌋ : ℤ) ∈ Ioo (t₀ - τ₁) (t₀ + τ₁)
        · exact Or.inl ⟨(_, s), ⟨Ioo_subset_Icc_self hin, abs_le.1 hs⟩, hper⟩
        · exact Or.inr (Or.inr ⟨(_, s), ⟨⟨⟨by linarith, by linarith⟩, hin⟩, abs_le.1 hs⟩, hper⟩)
      · exact Or.inr (Or.inl (Or.inl (mem_iUnion₂.2
          ⟨j, hj, (t, s), ⟨mem_univ _, abs_le.1 hs⟩, rfl⟩)))
    · exact Or.inr (Or.inl (Or.inr hy))
  have hR : UniqueDiffOn ℝ (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by norm_num))
  have hinj : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ)
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (cl i) (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) (t₀, s)) := by
    intro s hs
    have hmem : ((t₀, s) : ℝ × ℝ) ∈ Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith, by linarith⟩, hs⟩
    rw [mfderivWithin_eq_mfderiv (hR _ hmem).uniqueMDiffWithinAt
      ((hbf.1 i).mdifferentiableAt (by simp))]
    exact hbf.2.2.1 i t₀ s (abs_le.2 hs)
  obtain ⟨Φ, hΦ, hsupp, hfix, hnew, htr⟩ := exists_isInteriorDiffeotopy_of_isStraightCrossing o hW
    (B := bandSystemSet cl a) hτ₁ (hbf.1 i).contMDiffOn hinj ht₀ hstr hoff
    (hV.inter hC.isOpen_compl) (fun s hs => ⟨hVs s hs, hCs s hs⟩)
    (fun y hy => (hBC hy.1).resolve_right hy.2.2)
  exact ⟨Φ, hΦ, fun u y hy => hsupp u y fun hN => hy hN.1, hfix, hnew, htr⟩

/-- **The diffeotopy for one segment of a rectangle over the wall.**  Let the rectangles of a
tangle cross the wall straight, and let `V` be an open neighbourhood of the segment `t = t₀` of
the rectangle `a k`, which lies over the wall.  Then there is an interior diffeotopy with
support in `V` which fixes the points of the tangle over the wall, sends no other point of the
tangle over the wall at the times of `[0, 1]`, and makes the curves along the rectangle
transverse to the wall on the segment at the time `1`. -/
theorem IsTangleParam.exists_isInteriorDiffeotopy_arc [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hW : IsWallCurve (𝓡∂ 2) W)
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (ha : ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W → IsStraightCrossing W (a k) p)
    (k : Fin m) {t₀ : ℝ} (ht₀I : t₀ ∈ Icc (0 : ℝ) 1) (ht₀ : (a k (t₀, 0)).1 ∈ W)
    {V : Set (S × ℝ)} (hV : IsOpen V) (hVs : ∀ s ∈ Icc (-1 : ℝ) 1, a k (t₀, s) ∈ V) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u y, y ∉ V → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ bandSystemSet cl a, y.1 ∈ W → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ bandSystemSet cl a, (Φ u y).1 ∈ W → y.1 ∈ W) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (a k (t, s))).1) t₀ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbs := h.1
  have ht₀' : t₀ ∈ Ioo (0 : ℝ) 1 := h.mem_Ioo_of_mem_wall hW k ht₀I ht₀
  have hstr0 := ha k (t₀, 0) ⟨ht₀I, h0⟩ ht₀
  have hstr : ∀ s ∈ Icc (-1 : ℝ) 1, IsStraightCrossing W (a k) (t₀, s) := fun s hs => by
    have e : (a k (t₀, s)).1 = (a k (t₀, 0)).1 := hstr0.1 s hs
    exact ha k (t₀, s) ⟨ht₀I, hs⟩ (e ▸ ht₀)
  -- the parameters of the core over the wall are isolated
  have hγ : ContinuousAt (fun t : ℝ => (a k (t, 0)).1) t₀ :=
    continuous_fst.continuousAt.comp (h.continuousAt_arc k ht₀' h0)
  obtain ⟨ε, hε, hiso⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hstr0.2.2.eventually_notMem hγ))
  set τ₁ : ℝ := min (ε / 2) (min t₀ (1 - t₀)) with hτdef
  have hτ₁ : 0 < τ₁ := lt_min (half_pos hε) (lt_min ht₀'.1 (by linarith [ht₀'.2]))
  have hτε : τ₁ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hτ0 : τ₁ ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hτ1 : τ₁ ≤ 1 - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1 ⊆ bandRect :=
    prod_mono (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl
  have hoff : ∀ p ∈ Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1, (a k p).1 ∈ W → p.1 = t₀ := by
    rintro ⟨t, s⟩ hp hpW
    obtain ⟨ht, hs⟩ := hp
    dsimp only at ht hs ⊢
    by_contra hne
    have h1 : (a k (t, 0)).1 = (a k (t, s)).1 := (ha k (t, s) (hsub ⟨ht, hs⟩) hpW).1 0 h0
    refine hiso (y := t) ?_ hne (h1 ▸ hpW)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  -- the rest of the tangle
  set C : Set (S × ℝ) := bandSet cl ∪ (⋃ j ∈ {j : Fin m | j ≠ k}, a j '' bandRect) ∪
    a k '' ((Icc 0 1 \ Ioo (t₀ - τ₁) (t₀ + τ₁)) ×ˢ Icc (-1 : ℝ) 1) with hCdef
  have hC : IsClosed C := by
    refine ((h.isClosed_tanglePiece none).union ((Set.toFinite _).isClosed_biUnion fun j _ =>
      (h.isCompact_arc j).isClosed)).union ?_
    exact (((isCompact_Icc.diff isOpen_Ioo).prod isCompact_Icc).image_of_continuousOn
      ((hbs.2.1 k).continuousOn.mono (prod_mono sdiff_subset subset_rfl))).isClosed
  have hCs : ∀ s ∈ Icc (-1 : ℝ) 1, a k (t₀, s) ∉ C := by
    intro s hs hmem
    have hp : ((t₀, s) : ℝ × ℝ) ∈ bandRect := ⟨ht₀I, hs⟩
    rcases hmem with (hmem | hmem) | hmem
    · exact Set.disjoint_left.1 hbs.2.2.2.2.2 hmem (mem_iUnion.2 ⟨k, (t₀, s), hp, rfl⟩)
    · obtain ⟨j, hj, q, hq, heq⟩ := mem_iUnion₂.1 hmem
      exact hj (hbs.2.2.2.1 j k q hq (t₀, s) hp heq).1
    · obtain ⟨q, ⟨hq1, hq2⟩, heq⟩ := hmem
      have hq : q = (t₀, s) := (hbs.2.2.2.1 k k q ⟨hq1.1, hq2⟩ (t₀, s) hp heq).2
      rw [hq] at hq1
      exact hq1.2 ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hBC : bandSystemSet cl a ⊆ a k '' (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) ∪ C := by
    rintro y (hy | hy)
    · exact Or.inr (Or.inl (Or.inl hy))
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
      by_cases hj : j = k
      · subst hj
        by_cases hin : q.1 ∈ Ioo (t₀ - τ₁) (t₀ + τ₁)
        · exact Or.inl ⟨q, ⟨Ioo_subset_Icc_self hin, hq.2⟩, rfl⟩
        · exact Or.inr (Or.inr ⟨q, ⟨⟨hq.1, hin⟩, hq.2⟩, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, q, hq, rfl⟩)))
  have hR : UniqueDiffOn ℝ (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by norm_num))
  have hinj : ∀ s ∈ Icc (-1 : ℝ) 1, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ)
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a k) (Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1) (t₀, s)) := by
    intro s hs
    have hmem : ((t₀, s) : ℝ × ℝ) ∈ Icc (t₀ - τ₁) (t₀ + τ₁) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨by linarith, by linarith⟩, hs⟩
    rw [mfderivWithin_subset hsub (hR _ hmem).uniqueMDiffWithinAt
      (((hbs.2.1 k).mdifferentiableOn (by simp)) _ (hsub hmem))]
    exact hbs.2.2.1 k (t₀, s) (hsub hmem)
  obtain ⟨Φ, hΦ, hsupp, hfix, hnew, htr⟩ := exists_isInteriorDiffeotopy_of_isStraightCrossing o hW
    (B := bandSystemSet cl a) hτ₁ ((hbs.2.1 k).mono hsub) hinj ht₀ hstr hoff
    (hV.inter hC.isOpen_compl) (fun s hs => ⟨hVs s hs, hCs s hs⟩)
    (fun y hy => (hBC hy.1).resolve_right hy.2.2)
  exact ⟨Φ, hΦ, fun u y hy => hsupp u y fun hN => hy hN.1, hfix, hnew, htr⟩

/-! ### The tangle -/

/-- **A straight tangle is made transverse to the wall by an interior diffeotopy.**  Let the
bands of a tangle parametrisation cross the wall straight.  Then there is an interior diffeotopy
which fixes the points of the tangle over the wall, sends no other point of the tangle over the
wall at the times of `[0, 1]`, and at the time `1` makes the curves along the bands transverse
to the wall at their parameters over the wall. -/
theorem exists_isInteriorDiffeotopy_isTransverseAtB [T2Space S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hW : IsWallCurve (𝓡∂ 2) W)
    {n m : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      IsStraightCrossing W (cl i) p)
    (ha : ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W → IsStraightCrossing W (a k) p) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet cl a, p.1 ∈ W → Φ u p = p) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSystemSet cl a, (Φ u p).1 ∈ W → p.1 ∈ W) ∧
      (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
        IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (cl i (t, p.2))).1) p.1) ∧
      ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W →
        IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (a k (t, p.2))).1) p.1 := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbs := h.1
  have hbf := hbs.1
  -- the segment through a parameter over the wall lies over the wall
  have hcl0 : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ W →
      (cl i (p.1, 0)).1 ∈ W := fun i p hp hpW => ((hcl i p hp hpW).1 0 h0).symm ▸ hpW
  have ha0 : ∀ k, ∀ p ∈ bandRect, (a k p).1 ∈ W → (a k (p.1, 0)).1 ∈ W :=
    fun k p hp hpW => ((ha k p hp hpW).1 0 h0).symm ▸ hpW
  -- the segments over the wall are finitely many
  have hfc : ∀ i, {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (cl i (t, 0)).1 ∈ W}.Finite := fun i => by
    have hγ : Continuous fun t : ℝ => (cl i (t, 0)).1 :=
      continuous_fst.comp ((hbf.continuous i).comp (by fun_prop))
    exact finite_setOf_mem_Icc_of_forall_eventually_notMem hW.isClosed hγ.continuousOn
      fun t _ htW => (hcl i (t, 0) h0 htW).2.2.eventually_notMem hγ.continuousAt
  have hfa : ∀ k, {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ (a k (t, 0)).1 ∈ W}.Finite := fun k => by
    have hγ : ContinuousOn (fun t : ℝ => (a k (t, 0)).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (((hbs.2.1 k).continuousOn).comp (by fun_prop)
        fun t ht => ⟨ht, h0⟩)
    exact finite_setOf_mem_Icc_of_forall_eventually_notMem hW.isClosed hγ fun t ht htW =>
      (ha k (t, 0) ⟨ht, h0⟩ htW).2.2.eventually_notMem (continuous_fst.continuousAt.comp
        (h.continuousAt_arc k (h.mem_Ioo_of_mem_wall hW k ht htW) h0))
  set Seg : Set ((Fin n ⊕ Fin m) × ℝ) := {x | Sum.elim
    (fun i => x.2 ∈ Ico (0 : ℝ) 1 ∧ (cl i (x.2, 0)).1 ∈ W)
    (fun k => x.2 ∈ Icc (0 : ℝ) 1 ∧ (a k (x.2, 0)).1 ∈ W) x.1} with hSeg
  have hfin : Seg.Finite := by
    refine ((Set.finite_iUnion fun i => (hfc i).image fun t =>
      ((Sum.inl i : Fin n ⊕ Fin m), t)).union (Set.finite_iUnion fun k => (hfa k).image fun t =>
      ((Sum.inr k : Fin n ⊕ Fin m), t))).subset ?_
    rintro ⟨i | k, t⟩ hx
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ⟨Ico_subset_Icc_self hx.1, hx.2⟩, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨k, t, hx, rfl⟩)
  have : Finite Seg := hfin.to_subtype
  -- the segments are compact and pairwise disjoint
  have hsegc : ∀ x : Seg, IsCompact (Sum.elim cl a x.1.1 '' ({x.1.2} ×ˢ Icc (-1 : ℝ) 1)) := by
    rintro ⟨⟨i | k, t⟩, hx⟩
    · exact (isCompact_singleton.prod isCompact_Icc).image (hbf.continuous i)
    · refine (isCompact_singleton.prod isCompact_Icc).image_of_continuousOn
        ((hbs.2.1 k).continuousOn.mono ?_)
      rintro ⟨t', s⟩ ⟨ht', hs⟩
      obtain rfl : t' = t := ht'
      exact ⟨hx.1, hs⟩
  have hsegd : Pairwise (Disjoint on fun x : Seg =>
      Sum.elim cl a x.1.1 '' ({x.1.2} ×ˢ Icc (-1 : ℝ) 1)) := by
    rintro ⟨⟨i | k, t⟩, hx⟩ ⟨⟨j | l, t'⟩, hy⟩ hne
    all_goals
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨⟨t₁, s⟩, ⟨ht₁, hs⟩, rfl⟩ ⟨⟨t₂, s'⟩, ⟨ht₂, hs'⟩, heq⟩
      obtain rfl : t₁ = t := ht₁
      obtain rfl : t₂ = t' := ht₂
      dsimp only [Sum.elim_inl, Sum.elim_inr] at heq
    · obtain ⟨hij, -, z, hz⟩ := hbf.2.2.2.1 j i t₂ s' t₁ s (abs_le.2 hs') (abs_le.2 hs) heq
      have hz0 : z = 0 := by
        have h1 : |(z : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [hz0, Int.cast_zero, add_zero] at hz
      exact hne (Subtype.ext (Prod.ext (congrArg Sum.inl hij.symm) hz))
    · exact Set.disjoint_left.1 hbs.2.2.2.2.2 ⟨i, t₁, s, abs_le.2 hs, rfl⟩
        (mem_iUnion.2 ⟨l, (t₂, s'), ⟨hy.1, hs'⟩, heq⟩)
    · exact Set.disjoint_left.1 hbs.2.2.2.2.2 ⟨j, t₂, s', abs_le.2 hs', heq⟩
        (mem_iUnion.2 ⟨k, (t₁, s), ⟨hx.1, hs⟩, rfl⟩)
    · obtain ⟨hlk, hpp⟩ := hbs.2.2.2.1 l k (t₂, s') ⟨hy.1, hs'⟩ (t₁, s) ⟨hx.1, hs⟩ heq
      exact hne (Subtype.ext (Prod.ext (congrArg Sum.inr hlk.symm) (Prod.ext_iff.1 hpp).1.symm))
  obtain ⟨V, hVo, hsegV, hVd⟩ := KRel.exists_isOpen_pairwise_disjoint hsegc hsegd
  -- the diffeotopies of the segments
  have hΘ : ∀ x : Seg, ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u y, y ∉ V x → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ bandSystemSet cl a, y.1 ∈ W → Φ u y = y) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ bandSystemSet cl a, (Φ u y).1 ∈ W → y.1 ∈ W) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1,
        IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (Sum.elim cl a x.1.1 (t, s))).1) x.1.2 := by
    rintro ⟨⟨i | k, t⟩, hx⟩
    · exact h.exists_isInteriorDiffeotopy_band o hW hcl i hx.2 (hVo _)
        fun s hs => hsegV _ ⟨(t, s), ⟨rfl, hs⟩, rfl⟩
    · exact h.exists_isInteriorDiffeotopy_arc o hW ha k hx.1 hx.2 (hVo _)
        fun s hs => hsegV _ ⟨(t, s), ⟨rfl, hs⟩, rfl⟩
  choose Θ hΘ1 hΘ2 hΘ3 hΘ4 hΘ5 using hΘ
  obtain ⟨Φ, hΦ, hΦout, hΦin, -, hΦfix⟩ :=
    exists_isInteriorDiffeotopy_of_pairwise_disjoint hΘ1 hΘ2 hVd
  -- near a segment the composite is the diffeotopy of the segment
  have hnear : ∀ x : Seg, ∀ s ∈ Icc (-1 : ℝ) 1,
      ContinuousAt (fun t => Sum.elim cl a x.1.1 (t, s)) x.1.2 →
      IsTransverseAtB (𝓡∂ 2) W (fun t => (Φ 1 (Sum.elim cl a x.1.1 (t, s))).1) x.1.2 := by
    intro x s hs hc
    refine (hΘ5 x s hs).congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ t in 𝓝 x.1.2, Sum.elim cl a x.1.1 (t, s) ∈ V x :=
      hc ((hVo x).mem_nhds (hsegV x ⟨(x.1.2, s), ⟨rfl, hs⟩, rfl⟩))
    filter_upwards [hmem] with t ht
    rw [hΦin x 1 ⟨zero_le_one, le_rfl⟩ _ ht]
  refine ⟨Φ, hΦ, fun u hu p hp hpW => hΦfix u p fun x => hΘ3 x u hu p hp hpW, ?_, ?_, ?_⟩
  · intro u hu p hp hpW
    by_cases hex : ∃ x, p ∈ V x
    · obtain ⟨x, hx⟩ := hex
      rw [hΦin x u hu p hx] at hpW
      exact hΘ4 x u hu p hp hpW
    · rwa [hΦout u p fun x hx => hex ⟨x, hx⟩] at hpW
  · intro i p hp hpW
    have hshift : ∀ t s : ℝ, cl i (-(⌊p.1⌋ : ℝ) + t, s) = cl i (t, s) := by
      intro t s
      have h1 := hbf.apply_add_int i t s (-⌊p.1⌋)
      rwa [Int.cast_neg, add_comm] at h1
    have he : Int.fract p.1 = -(⌊p.1⌋ : ℝ) + p.1 := by
      rw [Int.fract]
      ring
    have hW0 : (cl i (Int.fract p.1, 0)).1 ∈ W := by
      rw [he, hshift]
      exact hcl0 i p hp hpW
    have htr := hnear ⟨(Sum.inl i, Int.fract p.1), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hW0⟩
      p.2 hp ((hbf.continuous i).comp (by fun_prop)).continuousAt
    dsimp only [Sum.elim_inl] at htr
    rw [he] at htr
    refine htr.comp_const_add.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hshift]
  · intro k p hp hpW
    have hW0 := ha0 k p hp hpW
    exact hnear ⟨(Sum.inr k, p.1), hp.1, hW0⟩ p.2 hp.2
      (h.continuousAt_arc k (h.mem_Ioo_of_mem_wall hW k hp.1 hW0) hp.2)

end Skein
