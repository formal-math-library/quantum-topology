/-
The sides of the flat discs of a two-sided flat surface.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.FlatFibres
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Manifold3.TopologicalHaken

/-!
# Sides from a collar

A collar of a two-sided flat surface gives each flat disc a positive side: the height in the
collar has one sign on either side of the disc in its tetrahedron and changes sign across it.
Along a common edge two discs are crossed by one segment, so these sides agree there.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_isEdgeSideChoice_of_isTwoSided`.
-/

noncomputable section

open Set Function Topology NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- The level of a disc along a segment toward a corner. -/
theorem discLevel_segment {τ : Type} (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7) (s : ℝ)
    (y : Fin 4 → ℝ) (b : Fin 4) :
    discLevel x t k ((1 - s) • y + s • Pi.single b 1) =
      (1 - s) * discLevel x t k y + s * discWeight x t k b := by
  simp only [discLevel_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp [Pi.single_apply]

/-- The weights of a disc less its number are negative exactly at the corners it separates. -/
theorem discWeight_sub_neg_iff {τ : Type} {x : τ × Fin 10 → ℕ} (hx : IsDiscNumbers x) {t : τ}
    {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) (b : Fin 4) :
    (b ∈ separatedCorners k → discWeight x t k b - (j + 1) < 0) ∧
      (b ∉ separatedCorners k → 0 < discWeight x t k b - (j + 1)) := by
  have H := hx.isFlatCoordinates.isLevelSplit (t, false) k
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have h2 : discWeight x t k b ≤ 0 := H.nonpos b hb
    linarith
  · have h2 : (x (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight x t k b := H.le b hb
    linarith

/-- Every disc has a point off the faces of its tetrahedron. -/
theorem exists_pos_mem_flatPiece {τ : Type} {x : τ × Fin 10 → ℕ} (hx : IsDiscNumbers x) {t : τ}
    {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ y : stdSimplex ℝ (Fin 4), y ∈ flatPiece x t k j ∧ ∀ b, 0 < (y : Fin 4 → ℝ) b := by
  set A : Fin 4 → ℝ := fun b => discWeight x t k b - (j + 1) with hA
  set G := separatedCorners k with hG
  obtain ⟨hin, hout⟩ : G.Nonempty ∧ Gᶜ.Nonempty := by
    rw [hG]
    exact (by decide : ∀ k : Fin 7, (separatedCorners k).Nonempty ∧
      (separatedCorners k)ᶜ.Nonempty) k
  have hneg : ∀ b ∈ G, A b < 0 := fun b hb => (discWeight_sub_neg_iff hx hj b).1 hb
  have hpos : ∀ b ∈ Gᶜ, 0 < A b := fun b hb =>
    (discWeight_sub_neg_iff hx hj b).2 (Finset.mem_compl.1 hb)
  set v : Fin 4 → ℝ := fun b => if b ∈ G then -(Gᶜ.card : ℝ) / A b else G.card / A b with hv
  have hv0 : ∀ b, 0 < v b := fun b => by
    by_cases hb : b ∈ G
    · simp only [hv, hb, if_true]
      exact div_pos_of_neg_of_neg (by simp [hout]) (hneg b hb)
    · simp only [hv, hb, if_false]
      exact div_pos (by simp [hin]) (hpos b (Finset.mem_compl.2 hb))
  have hvA : ∑ b, v b * A b = 0 := by
    rw [← Finset.sum_add_sum_compl G]
    rw [Finset.sum_congr rfl fun b hb =>
        show v b * A b = -(Gᶜ.card : ℝ) by simp [hv, hb, (hneg b hb).ne],
      Finset.sum_congr rfl fun b hb =>
        show v b * A b = (G.card : ℝ) by
          simp [hv, Finset.mem_compl.1 hb, (hpos b hb).ne']]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  set T := ∑ b, v b
  have hT : 0 < T := Finset.sum_pos (fun b _ => hv0 b) Finset.univ_nonempty
  refine ⟨⟨fun b => v b / T, fun b => (div_pos (hv0 b) hT).le, ?_⟩, ?_,
    fun b => div_pos (hv0 b) hT⟩
  · rw [← Finset.sum_div, div_self hT.ne']
  · rw [mem_flatPiece_iff, discLevel_eq_sum]
    show ∑ b, v b / T * discWeight x t k b = j + 1
    simp only [hA, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hvA
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_eq_iff hT.ne', mul_comm ((j : ℝ) + 1)]
    linarith

/-- The points of a tetrahedron at levels in an interval form a connected set. -/
theorem isPreconnected_discLevel_preimage {τ : Type} (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 7)
    (a c r : ℝ) : IsPreconnected
      ((fun y : stdSimplex ℝ (Fin 4) => discLevel x t k y - r) ⁻¹' Ioo a c) := by
  let l : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := ∑ b, (LinearMap.proj b).smulRight (discWeight x t k b)
  have hl : ∀ v, l v = discLevel x t k v := fun v => by simp [l, discLevel_eq_sum]
  have hconv : Convex ℝ (stdSimplex ℝ (Fin 4) ∩ l ⁻¹' Ioo (a + r) (c + r)) :=
    (convex_stdSimplex ℝ (Fin 4)).inter ((convex_Ioo _ _).linear_preimage l)
  rw [IsInducing.subtypeVal.isPreconnected_image.symm]
  convert hconv.isPreconnected using 1
  ext v
  constructor
  · rintro ⟨w, ⟨h1, h3⟩, rfl⟩
    refine ⟨w.2, ?_⟩
    show l w.1 ∈ Ioo (a + r) (c + r)
    rw [hl]
    exact ⟨lt_sub_iff_add_lt.1 h1, sub_lt_iff_lt_add.1 h3⟩
  · rintro ⟨hv, h1, h3⟩
    rw [hl] at h1 h3
    exact ⟨⟨v, hv⟩, ⟨lt_sub_iff_add_lt.2 h1, sub_lt_iff_lt_add.2 h3⟩, rfl⟩

/-- Where a continuous function has no zero on a connected set, it has one sign there. -/
theorem pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsPreconnected U)
    {f : X → ℝ} (hf : ContinuousOn f U) (h0 : ∀ y ∈ U, f y ≠ 0) {y z : X} (hy : y ∈ U)
    (hz : z ∈ U) (h : 0 < f y) : 0 < f z := by
  by_contra hn
  obtain ⟨w, hw, hw0⟩ := hU.intermediate_value hz hy hf ⟨not_lt.1 hn, h.le⟩
  exact h0 w hw hw0

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- A continuous function with no zero near a disc off it has one sign on either side of it. -/
private theorem height_pos_iff {t : Fin (tetraList d).length} {k : Fin 7} {j : ℕ} {ε : ℝ}
    (hε : 0 < ε) {f : stdSimplex ℝ (Fin 4) → ℝ}
    (hf : ContinuousOn f {y | |discLevel x t k y - (j + 1)| < ε})
    (hne : ∀ y : stdSimplex ℝ (Fin 4), |discLevel x t k y - (j + 1)| < ε →
      discLevel x t k y - (j + 1) ≠ 0 → f y ≠ 0)
    {y y' : stdSimplex ℝ (Fin 4)} (hy : |discLevel x t k y - (j + 1)| < ε)
    (hy' : |discLevel x t k y' - (j + 1)| < ε)
    (hiff : 0 < discLevel x t k y - (j + 1) ↔ 0 < discLevel x t k y' - (j + 1))
    (hy0 : discLevel x t k y - (j + 1) ≠ 0) (hy0' : discLevel x t k y' - (j + 1) ≠ 0) :
    0 < f y ↔ 0 < f y' := by
  set F : stdSimplex ℝ (Fin 4) → ℝ := fun y => discLevel x t k y - (j + 1)
  have hconst : ∀ a c : ℝ, (∀ r ∈ Ioo a c, |r| < ε ∧ r ≠ 0) → ∀ y y', F y ∈ Ioo a c →
      F y' ∈ Ioo a c → 0 < f y → 0 < f y' := by
    intro a c hac y y' hy hy' hpos
    exact pos_of_isPreconnected (U := F ⁻¹' Ioo a c) (isPreconnected_discLevel_preimage x t k a c _)
      (hf.mono fun w hw => (hac _ hw).1) (fun w hw => hne w (hac _ hw).1 (hac _ hw).2) hy hy' hpos
  rcases lt_or_gt_of_ne hy0 with hlt | hlt
  · have hlt' : F y' < 0 := lt_of_le_of_ne (not_lt.1 fun h => hlt.not_gt (hiff.2 h)) hy0'
    have hI : ∀ r ∈ Ioo (-ε) 0, |r| < ε ∧ r ≠ 0 := fun r hr =>
      ⟨abs_lt.2 ⟨hr.1, hr.2.trans hε⟩, hr.2.ne⟩
    exact ⟨hconst _ _ hI y y' ⟨(abs_lt.1 hy).1, hlt⟩ ⟨(abs_lt.1 hy').1, hlt'⟩,
      hconst _ _ hI y' y ⟨(abs_lt.1 hy').1, hlt'⟩ ⟨(abs_lt.1 hy).1, hlt⟩⟩
  · have hI : ∀ r ∈ Ioo 0 ε, |r| < ε ∧ r ≠ 0 := fun r hr =>
      ⟨abs_lt.2 ⟨(neg_lt_zero.2 hε).trans hr.1, hr.2⟩, hr.1.ne'⟩
    exact ⟨hconst _ _ hI y y' ⟨hlt, (abs_lt.1 hy).2⟩ ⟨hiff.1 hlt, (abs_lt.1 hy').2⟩,
      hconst _ _ hI y' y ⟨hiff.1 hlt, (abs_lt.1 hy').2⟩ ⟨hlt, (abs_lt.1 hy).2⟩⟩

/-- Near a disc the tetrahedron lies in the collar, where the height has no zero off the disc. -/
private theorem exists_near (hx : IsLabelledNumbers V x)
    {h : ↥(flatSet V x) × Icc (-1 : ℝ) 1 → tetrahedraSpace d}
    (h0 : ∀ (p : ↥(flatSet V x)) (s : Icc (-1 : ℝ) 1), (s : ℝ) = 0 → h (p, s) = p)
    (hnhds : range h ∈ 𝓝ˢ (flatSet V x)) {height : tetrahedraSpace d → ℝ}
    (hheight : ∀ z, height (h z) = z.2)
    {pl : Fin (tetraList d).length → stdSimplex ℝ (Fin 4) → tetrahedraSpace d}
    (hval : ∀ t y, (pl t y : Fin (d.1 + 1) → ℝ) = placeMap V t y) {t : Fin (tetraList d).length}
    (hpl : Continuous (pl t)) {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ ε > (0 : ℝ), ∀ y : stdSimplex ℝ (Fin 4),
      |discLevel x t k y - (j + 1)| < ε → pl t y ∈ range h ∧
      (discLevel x t k y - (j + 1) ≠ 0 → height (pl t y) ≠ 0) := by
  have hzero : ∀ z, height (h z) = 0 → h z ∈ flatSet V x := fun z hz => by
    rw [hheight] at hz
    rw [show h z = h (z.1, z.2) from rfl, h0 z.1 z.2 hz]
    exact z.1.2
  set F : stdSimplex ℝ (Fin 4) → ℝ := fun y => discLevel x t k y - (j + 1)
  have hFc : Continuous F := (continuous_discLevel x t k).sub continuous_const
  have hFS : ∀ y, F y = 0 → pl t y ∈ flatSet V x := fun y hy =>
    ⟨t, y, ⟨k, j, hj, hy⟩, (hval t y).symm⟩
  have hK : IsClosed ((fun y => |F y|) '' (pl t ⁻¹' interior (range h))ᶜ) :=
    ((isOpen_interior.preimage (hpl)).isClosed_compl.isCompact.image hFc.abs).isClosed
  have h0K : (0 : ℝ) ∉ (fun y => |F y|) '' (pl t ⁻¹' interior (range h))ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy (subset_interior_iff_mem_nhdsSet.2 hnhds (hFS y (abs_eq_zero.1 he)))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0K
  set ε := min ε₀ (1 / 2)
  refine ⟨ε, lt_min hε₀ (by norm_num), fun y hy => ?_⟩
  have hmem : pl t y ∈ range h := interior_subset (by
    by_contra hn
    exact hball (show |F y| ∈ Metric.ball (0 : ℝ) ε₀ by
      simpa using hy.trans_le (min_le_left _ _)) ⟨y, hn, rfl⟩)
  refine ⟨hmem, fun hy0 he => ?_⟩
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨u, y', hy', he'⟩ := (hz ▸ hzero z (hz.symm ▸ he) : pl t y ∈ flatSet V x)
  obtain ⟨k', j', hj', hlev⟩ : y ∈ flatBand x t {0} :=
    (hx.mem_flatBand_iff (by simp) (by simp) ((hval t y).symm.trans he'.symm)).1 hy'
  obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj hj' (hy.trans_le (min_le_right _ _))
    (by rw [show discLevel x t k' y - (j' + 1) = 0 from hlev]; norm_num)
  exact hy0 hlev

/-- The line of the collar through a point of a disc off the faces reaches both sides near it. -/
private theorem exists_heights (hx : IsLabelledNumbers V x)
    (hsp : ∀ p, p ∈ tetrahedraSpace d ↔ ∃ t, ∃ y : stdSimplex ℝ (Fin 4), placeMap V t y = p)
    {h : ↥(flatSet V x) × Icc (-1 : ℝ) 1 → tetrahedraSpace d} (hemb : IsEmbedding h)
    (h0 : ∀ (p : ↥(flatSet V x)) (s : Icc (-1 : ℝ) 1), (s : ℝ) = 0 → h (p, s) = p)
    {height : tetrahedraSpace d → ℝ} (hheight : ∀ z, height (h z) = z.2)
    {pl : Fin (tetraList d).length → stdSimplex ℝ (Fin 4) → tetrahedraSpace d}
    (hval : ∀ t y, (pl t y : Fin (d.1 + 1) → ℝ) = placeMap V t y) {t : Fin (tetraList d).length}
    (hpl : Continuous (pl t)) {k : Fin 7} {j : ℕ} (hj : j < x (t, k.castLE (by norm_num))) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ s : Icc (-1 : ℝ) 1, |(s : ℝ)| = δ →
      ∃ y : stdSimplex ℝ (Fin 4), |discLevel x t k y - (j + 1)| < ε ∧
        discLevel x t k y - (j + 1) ≠ 0 ∧
        height (pl t y) = s := by
  classical
  have hV := hx.label_injective
  set F : stdSimplex ℝ (Fin 4) → ℝ := fun y => discLevel x t k y - (j + 1)
  have hFc : Continuous F := (continuous_discLevel x t k).sub continuous_const
  have hFS : ∀ y, F y = 0 → pl t y ∈ flatSet V x := fun y hy =>
    ⟨t, y, ⟨k, j, hj, hy⟩, (hval t y).symm⟩
  obtain ⟨y₀, hy₀, hy₀pos⟩ := exists_pos_mem_flatPiece hx.numbers hj
  have hy₀F : F y₀ = 0 := sub_eq_zero.2 (mem_flatPiece_iff.1 hy₀)
  let O : Set (tetrahedraSpace d) := {p | ∀ b, 0 < (p : Fin (d.1 + 1) → ℝ) (V t b)} ∩
    (pl t '' {y | ε ≤ |F y|})ᶜ
  have hO : IsOpen O := by
    refine IsOpen.inter ?_ ((isClosed_le continuous_const hFc.abs).isCompact.image
      (hpl)).isClosed.isOpen_compl
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun b =>
      isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)
  have hinO : ∀ p ∈ O, ∃ y, pl t y = p ∧ |F y| < ε := by
    rintro p ⟨hp, hpU⟩
    obtain ⟨u, y', he⟩ := (hsp _).1 p.2
    have hsub : range (V t) ⊆ range (V u) := range_subset_iff.2 fun b => by
      by_contra hn
      have := hp b
      rw [← he, placeMap_apply_of_notMem u _ fun c e => hn ⟨c, e⟩] at this
      exact this.false
    obtain rfl : t = u := hx.eq_of_range_eq t u (Set.eq_of_subset_of_ncard_le hsub
      (by rw [ncard_range_of_injective (hV t), ncard_range_of_injective (hV u)])
      (finite_range _))
    have he' : pl t y' = p := Subtype.ext ((hval t y').trans he)
    exact ⟨y', he', not_le.1 fun hle => hpU ⟨y', hle, he'⟩⟩
  have hy₀O : pl t y₀ ∈ O :=
    ⟨fun b => by simpa [hval, placeMap_apply_label hV] using hy₀pos b, fun ⟨y, hy, he⟩ => by
      obtain rfl : y = y₀ :=
        Subtype.ext (placeMap_injective hV t
          ((hval t y).symm.trans ((congrArg Subtype.val he).trans (hval t y₀))))
      exact hε.not_ge (by simpa [hy₀F] using hy)⟩
  let line : Icc (-1 : ℝ) 1 → tetrahedraSpace d := fun s => h (⟨_, hFS y₀ hy₀F⟩, s)
  have hnear : line ⁻¹' O ∈ 𝓝 (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) :=
    (hO.preimage (hemb.continuous.comp (by fun_prop))).mem_nhds (by
      show h _ ∈ O
      rw [h0 _ _ rfl]
      exact hy₀O)
  obtain ⟨δ₀, hδ₀, hδball⟩ := Metric.mem_nhds_iff.1 hnear
  set δ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hδ₀) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨δ, hδ, hδ1, fun s hs => ?_⟩
  have hs' : line s ∈ O := hδball (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |(s : ℝ) - 0| < δ₀
    rw [sub_zero, hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ₀))
  obtain ⟨y, hy, hFy⟩ := hinO _ hs'
  refine ⟨y, hFy, fun h0y => ?_, hy ▸ hheight _⟩
  have e : h (⟨_, hFS y h0y⟩, (⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1)) = h (⟨_, hFS y₀ hy₀F⟩, s) :=
    (h0 _ _ rfl).trans hy
  have := congrArg (fun z => (z.2 : ℝ)) (hemb.injective e)
  simp only at this
  rw [← this, abs_zero] at hs
  exact hδ.ne hs

/-- **The height in a collar changes sign across a disc.**  Near a flat disc of its tetrahedron the
height is positive exactly on one side of the disc. -/
theorem exists_height_sign (hx : IsLabelledNumbers V x)
    (hsp : ∀ p, p ∈ tetrahedraSpace d ↔ ∃ t, ∃ y : stdSimplex ℝ (Fin 4), placeMap V t y = p)
    {h : ↥(flatSet V x) × Icc (-1 : ℝ) 1 → tetrahedraSpace d} (hemb : IsEmbedding h)
    (h0 : ∀ (p : ↥(flatSet V x)) (s : Icc (-1 : ℝ) 1), (s : ℝ) = 0 → h (p, s) = p)
    (hnhds : range h ∈ 𝓝ˢ (flatSet V x)) {height : tetrahedraSpace d → ℝ}
    (hheight : ∀ z, height (h z) = z.2) (hcont : ContinuousOn height (range h))
    {pl : Fin (tetraList d).length → stdSimplex ℝ (Fin 4) → tetrahedraSpace d}
    (hval : ∀ t y, (pl t y : Fin (d.1 + 1) → ℝ) = placeMap V t y) (t : Fin (tetraList d).length)
    (k : Fin 7) (j : ℕ) (hj : j < x (t, k.castLE (by norm_num))) :
    ∃ ε > (0 : ℝ), ∃ β : Bool, ∀ y : stdSimplex ℝ (Fin 4),
      |discLevel x t k y - (j + 1)| < ε →
        (0 < discLevel x t k y - (j + 1) → (0 < height (pl t y) ↔ β = true)) ∧
        (discLevel x t k y - (j + 1) < 0 → (0 < height (pl t y) ↔ β = false)) := by
  classical
  have hpl : Continuous (pl t) := IsInducing.subtypeVal.continuous_iff.2
    (((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val).congr
      fun y => (hval t y).symm)
  set F : stdSimplex ℝ (Fin 4) → ℝ := fun y => discLevel x t k y - (j + 1) with hF
  obtain ⟨ε, hε, hnear⟩ := exists_near hx h0 hnhds hheight hval hpl hj
  have hside : ∀ y y', |F y| < ε → |F y'| < ε → (0 < F y ↔ 0 < F y') → F y ≠ 0 → F y' ≠ 0 →
      (0 < height (pl t y) ↔ 0 < height (pl t y')) := fun y y' =>
    height_pos_iff hε (hcont.comp hpl.continuousOn fun w hw => (hnear w hw).1)
      fun w hw => (hnear w hw).2
  obtain ⟨δ, hδ, hδ1, hget⟩ := exists_heights hx hsp hemb h0 hheight hval hpl hj hε
  obtain ⟨yp, hyp, hyp0, hypv⟩ := hget ⟨δ, by linarith, hδ1⟩ (abs_of_pos hδ)
  obtain ⟨ym, hym, hym0, hymv⟩ := hget ⟨-δ, by linarith, by linarith⟩
    (by simp [abs_of_pos hδ])
  have hp : 0 < height (pl t yp) := hypv ▸ hδ
  have hm : ¬ 0 < height (pl t ym) := by rw [hymv]; show ¬ 0 < -δ; linarith
  refine ⟨ε, hε, decide (0 < F yp), fun y hy => ?_⟩
  have hopp : 0 < F ym ↔ ¬ 0 < F yp := by
    refine ⟨fun a b => hm ((hside yp ym hyp hym (iff_of_true b a) hyp0 hym0).1 hp), fun a => ?_⟩
    by_contra b
    exact hm ((hside yp ym hyp hym (iff_of_false a b) hyp0 hym0).1 hp)
  refine ⟨fun hpos => ?_, fun hlt => ?_⟩
  · by_cases hb : 0 < F yp
    · exact iff_of_true ((hside yp y hyp hy (iff_of_true hb hpos) hyp0 hpos.ne').1 hp) (by simpa)
    · exact iff_of_false
        (fun a => hm ((hside y ym hy hym (iff_of_true hpos (hopp.2 hb)) hpos.ne' hym0).1 a))
        (by simpa using hb)
  · by_cases hb : 0 < F yp
    · exact iff_of_false (fun a => hm ((hside y ym hy hym
        (iff_of_false hlt.not_gt fun c => hopp.1 c hb) hlt.ne hym0).1 a)) (by simpa using hb)
    · exact iff_of_true ((hside yp y hyp hy (iff_of_false hb hlt.not_gt) hyp0 hlt.ne).1 hp)
        (by simpa using hb)

/-- **A two-sided flat surface has sides on edges.**  The signs of the height in a collar choose
sides of the flat discs that agree at common points of edges. -/
theorem exists_isEdgeSideChoice_of_isTwoSided (hd : IsTetrahedronList d)
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (h2 : IsTwoSided (flatSet V x)) :
    ∃ ν, IsEdgeSideChoice V x ν := by
  classical
  obtain ⟨V', hlab', -, -, -, hsp⟩ := exists_memberLabels hd
  obtain rfl : V' = V := funext fun t => funext fun b =>
    Fin.ext ((hlab' t b).symm.trans (hlab t b))
  obtain ⟨h, hemb, h0, hnhds, -⟩ := h2
  let pl : Fin (tetraList d).length → stdSimplex ℝ (Fin 4) → tetrahedraSpace d := fun t y =>
    ⟨placeMap V' t y, (hsp _).2 ⟨t, y, rfl⟩⟩
  -- the height in the collar
  let height : tetrahedraSpace d → ℝ := fun p =>
    if hp : p ∈ range h then ((hemb.toHomeomorph.symm ⟨p, hp⟩).2 : ℝ) else 0
  have hheight : ∀ z, height (h z) = z.2 := fun z => by
    simp only [height, mem_range_self, dif_pos]
    rw [show (⟨h z, mem_range_self z⟩ : range h) = hemb.toHomeomorph z from rfl,
      Homeomorph.symm_apply_apply]
  have hcont : ContinuousOn height (range h) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp
      (continuous_snd.comp hemb.toHomeomorph.symm.continuous)).congr fun p => ?_
    show _ = height p.1
    simp only [height, dif_pos p.2]
    rfl
  choose ε hε β hβ using exists_height_sign hx hsp hemb h0 hnhds hheight hcont (pl := pl)
    fun _ _ => rfl
  refine ⟨fun q => if hq : q.2.2 < x (q.1, q.2.1.castLE (by norm_num)) then β _ _ _ hq else false,
    ?_⟩
  intro t u k k' j j' y y' b b' hj hj' hy hy' he _ _ hbb
  simp only [dif_pos hj, dif_pos hj']
  set A := discWeight x t k b - (j + 1) with hA
  set A' := discWeight x u k' b' - (j' + 1) with hA'
  set s := min (1 / 2) (min (ε t k j hj / (|A| + 1)) (ε u k' j' hj' / (|A'| + 1)))
  have hs : 0 < s := lt_min (by norm_num)
    (lt_min (div_pos (hε t k j hj) (by positivity)) (div_pos (hε u k' j' hj') (by positivity)))
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let seg : stdSimplex ℝ (Fin 4) → Fin 4 → stdSimplex ℝ (Fin 4) := fun z c =>
    ⟨(1 - s) • (z : Fin 4 → ℝ) + s • Pi.single c 1, (convex_stdSimplex ℝ (Fin 4)) z.2
      (single_mem_stdSimplex ℝ c) (by linarith) hs.le (by ring)⟩
  have hlev : ∀ {t : Fin (tetraList d).length} {k : Fin 7} {j : ℕ} {z : stdSimplex ℝ (Fin 4)}
      (c : Fin 4), z ∈ flatPiece x t k j →
      discLevel x t k (seg z c) - (j + 1) = s * (discWeight x t k c - (j + 1)) := fun c hz => by
    rw [show ((seg _ c : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) = (1 - s) • _ + s • Pi.single c 1
      from rfl, discLevel_segment, mem_flatPiece_iff.1 hz]
    ring
  have hsmall : ∀ a e : ℝ, 0 < e → s ≤ e / (|a| + 1) → |s * a| < e := fun a e he' hse => by
    rw [abs_mul, abs_of_pos hs]
    rw [le_div_iff₀ (by positivity)] at hse
    nlinarith [abs_nonneg a]
  have heq : pl t (seg y b) = pl u (seg y' b') := Subtype.ext (by
    have hsingle : ∀ t c, placeMap V' t (Pi.single c 1) = Pi.single (V' t c) 1 := fun t c => by
      simp [placeMap, Pi.single_apply]
    show placeMap V' t ((1 - s) • (y : Fin 4 → ℝ) + s • Pi.single b 1) =
      placeMap V' u ((1 - s) • (y' : Fin 4 → ℝ) + s • Pi.single b' 1)
    simp only [map_add, map_smul, he, hsingle, hbb])
  obtain ⟨P, P'⟩ := hβ t k j hj (seg y b) (by
    rw [hlev b hy]
    exact hsmall A _ (hε t k j hj) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Q, Q'⟩ := hβ u k' j' hj' (seg y' b') (by
    rw [hlev b' hy']
    exact hsmall A' _ (hε u k' j' hj') ((min_le_right _ _).trans (min_le_right _ _)))
  have hread : ∀ {t : Fin (tetraList d).length} {k : Fin 7} {j : ℕ}
      (hj : j < x (t, k.castLE (by norm_num))) {z : stdSimplex ℝ (Fin 4)} (c : Fin 4)
      (hz : z ∈ flatPiece x t k j) {γ : Bool}
      (_ : 0 < discLevel x t k (seg z c) - (j + 1) → (0 < height (pl t (seg z c)) ↔ γ = true))
      (_ : discLevel x t k (seg z c) - (j + 1) < 0 → (0 < height (pl t (seg z c)) ↔ γ = false)),
      (xor (decide (c ∈ separatedCorners k)) γ = true ↔ 0 < height (pl t (seg z c))) :=
    fun {t k j} hj {z} c hz {γ} hP hN => by
      rw [hlev c hz] at hP hN
      obtain ⟨h1, h3⟩ := discWeight_sub_neg_iff hx.numbers hj c
      by_cases hc : c ∈ separatedCorners k
      · rw [hN (mul_neg_of_pos_of_neg hs (h1 hc))]
        simp [hc]
      · rw [hP (mul_pos hs (h3 hc))]
        simp [hc]
  exact Bool.eq_iff_iff.2 ((hread hj b hy P P').trans
    ((iff_of_eq (congrArg (fun p => 0 < height p) heq)).trans (hread hj' b' hy' Q Q').symm))

end NormalSurfaces.Haken.Hierarchy

end
