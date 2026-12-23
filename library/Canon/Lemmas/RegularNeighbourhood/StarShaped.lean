/-
Neighbourhoods that are star-shaped along join lines are isotopic.
-/
import Canon.Lemmas.RegularNeighbourhood.JoinSlide

/-!
# Neighbourhoods that are star-shaped along join lines

Around a full subpolyhedron `X` a compact neighbourhood that contains the part towards `X` of each
join line through one of its points is isotopic to the set of the points with weight at least one
half: the points slide along the join lines, by a factor that depends on the place where the line
leaves the neighbourhood.

## Main definition and result

* `ComparisonTheorems.RegularNeighbourhood.linePoint K X s x`: the points of the join line of `x`.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.isotopic_of_starShaped`: the isotopy.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Set Filter Topology

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X N : Set E} {x : E} {m s : ℝ}

/-- The point on the join line of `x` at which the vertices outside `X` have `s` times as much
weight as those in `X`. -/
def linePoint (K : SimplicialComplex ℝ E) (X : Set E) (s : ℝ) (x : E) : E :=
  slide K X (s * (weight K X x / (1 - weight K X x))) x

/-- The factor in the definition of the points of a join line is positive. -/
theorem factor_pos (hx : weight K X x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    0 < s * (weight K X x / (1 - weight K X x)) :=
  mul_pos hs (div_pos hx.1 (sub_pos.2 hx.2))

/-- The weight at the points of a join line. -/
theorem weight_linePoint (hx : weight K X x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) :
    weight K X (linePoint K X s x) = (1 + s)⁻¹ := by
  have h1 := sub_pos.2 hx.2
  rw [linePoint, (weight_part_slide (factor_pos hx hs) x).1, mul_assoc, div_mul_cancel₀ _ h1.ne',
    show weight K X x + s * weight K X x = (1 + s) * weight K X x by ring, mul_inv, mul_assoc,
    inv_mul_cancel₀ hx.1.ne', mul_one]

/-- Every point lies on its join line. -/
theorem linePoint_self (hx : weight K X x ∈ Ioo (0 : ℝ) 1) :
    linePoint K X ((1 - weight K X x) / weight K X x) x = x := by
  have h1 := sub_pos.2 hx.2
  rw [linePoint, div_mul_div_cancel₀ hx.1.ne', div_self h1.ne', slide_one]

/-- Slides move points along their join lines. -/
theorem slide_linePoint (hx : weight K X x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hm : 0 < m) :
    slide K X m (linePoint K X s x) = linePoint K X (m * s) x := by
  rw [linePoint, slide_slide (factor_pos hx hs) hm, linePoint, mul_assoc]

/-- A slide stays between `X` and the opposite simplices. -/
theorem weight_slide_mem_Ioo_iff (hm : 0 < m) :
    weight K X (slide K X m x) ∈ Ioo (0 : ℝ) 1 ↔ weight K X x ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ {m : ℝ} {x : E}, 0 < m → weight K X x ∈ Ioo (0 : ℝ) 1 →
      weight K X (slide K X m x) ∈ Ioo (0 : ℝ) 1 := fun {m x} hm hx => by
    have h := weight_add_pos K X x hm
    rw [(weight_part_slide hm x).1]
    refine ⟨mul_pos (inv_pos.2 h) hx.1, ?_⟩
    rw [inv_mul_lt_one₀ h]
    linarith [mul_pos hm (sub_pos.2 hx.2)]
  refine ⟨fun h => ?_, key hm⟩
  have := key (inv_pos.2 hm) h
  rwa [slide_slide hm (inv_pos.2 hm), inv_mul_cancel₀ hm.ne', slide_one] at this

/-- Points on the same join line have the same join line. -/
theorem linePoint_slide (hx : weight K X x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hm : 0 < m) :
    linePoint K X s (slide K X m x) = linePoint K X s x := by
  have h := weight_add_pos K X x hm
  have h1 := sub_pos.2 hx.2
  have e : weight K X (slide K X m x) / (1 - weight K X (slide K X m x)) * m =
      weight K X x / (1 - weight K X x) := by
    rw [(weight_part_slide hm x).1, show 1 - (weight K X x + m * (1 - weight K X x))⁻¹ *
      weight K X x = (weight K X x + m * (1 - weight K X x))⁻¹ * (m * (1 - weight K X x)) by
        field_simp
        ring]
    field_simp
  rw [linePoint, slide_slide hm (factor_pos ((weight_slide_mem_Ioo_iff hm).2 hx) hs), mul_assoc, e,
    linePoint]

/-- The points of a join line depend continuously on the place. -/
theorem continuousOn_linePoint (hx : weight K X x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun s => linePoint K X s x) (Ioi 0) := by
  have hne : ∀ s ∈ Ioi (0 : ℝ), weight K X x +
      s * (weight K X x / (1 - weight K X x)) * (1 - weight K X x) ≠ 0 := fun s hs =>
    (weight_add_pos K X x (factor_pos hx hs)).ne'
  unfold linePoint slide
  fun_prop (disch := assumption)

variable [FiniteDimensional ℝ E]

/-- The points at a fixed place of the join lines depend continuously on the line. -/
theorem IsFullNeighbourhood.continuousAt_linePoint (h : IsFullNeighbourhood K X)
    (hx : weight K X x ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) : ContinuousAt (linePoint K X s) x := by
  have hw := h.continuous_weight.continuousAt (x := x)
  have hp := h.continuous_part.continuousAt (x := x)
  have hm : ContinuousAt (fun x => s * (weight K X x / (1 - weight K X x))) x :=
    continuousAt_const.mul (hw.div (continuousAt_const.sub hw) (sub_pos.2 hx.2).ne')
  exact ((hw.add (hm.mul (continuousAt_const.sub hw))).inv₀
    (weight_add_pos K X x (factor_pos hx hs)).ne').smul (hp.add (hm.smul (continuousAt_id.sub hp)))

open unitInterval in
/-- **Star-shaped neighbourhoods.**  A compact neighbourhood of `X` in the open star of `X` that is
star-shaped along the join lines is isotopic to the set of the points with weight at least one
half. -/
theorem IsFullNeighbourhood.isotopic_of_starShaped (h : IsFullNeighbourhood K X) (hN : IsCompact N)
    (hXN : N ∈ 𝓝ˢ X) (hpos : ∀ x ∈ N, 0 < weight K X x)
    (hstar : ∀ x ∈ N, weight K X x < 1 → ∀ m ∈ Ioo (0 : ℝ) 1, slide K X m x ∈ interior N) :
    Surface.IsotopicWithCompactSupport N {x | 1 / 2 ≤ weight K X x} := by
  have hKc : IsCompact K.space :=
    h.finite.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have hXint : X ⊆ interior N := subset_interior_iff_mem_nhdsSet.2 hXN
  -- points of weight near one lie in the interior, and the weight on `N` is bounded below
  obtain ⟨a, ha, hNa⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x, (1 + a)⁻¹ ≤ weight K X x → x ∈ interior N := by
    obtain ⟨a, ha, hle⟩ := (hKc.diff (isOpen_interior (s := N))).exists_forall_le'
      (f := fun x => 1 - weight K X x) (a := 0)
      (continuousOn_const.sub h.continuous_weight.continuousOn) fun x hx =>
        sub_pos.2 ((weight_le_one K X x).lt_of_ne fun h1 =>
          hx.2 (hXint (h.weight_eq_one_iff.1 h1)))
    refine ⟨a, ha, fun x hx => ?_⟩
    by_contra hxN
    have hxK : x ∈ K.space := by
      by_contra hxK
      rw [weight_of_notMem hxK] at hx
      exact absurd hx (not_le.2 (by positivity))
    have h1 := hle x ⟨hxK, hxN⟩
    have h2 : 1 ≤ weight K X x * (1 + a) := by
      rwa [inv_le_iff_one_le_mul₀ (by positivity)] at hx
    nlinarith [weight_le_one K X x]
  obtain ⟨b, hab, hNb⟩ : ∃ b : ℝ, a ≤ b ∧ ∀ x ∈ N, (1 + b)⁻¹ < weight K X x := by
    obtain ⟨b, hb, hle⟩ := hN.exists_forall_le' h.continuous_weight.continuousOn hpos
    refine ⟨a + b⁻¹, by linarith [inv_pos.2 hb], fun x hx => lt_of_lt_of_le ?_ (hle x hx)⟩
    rw [inv_lt_comm₀ (by positivity) hb]
    linarith
  have hb : 0 < b := ha.trans_le hab
  -- the end of the neighbourhood on a join line
  set β : E → ℝ := fun x => sSup {s ∈ Icc a b | linePoint K X s x ∈ N} with hβ
  have hmem : ∀ {x}, weight K X x ∈ Ioo (0 : ℝ) 1 → β x ∈ Icc a b ∧ linePoint K X (β x) x ∈ N :=
    fun {x} hx => by
      have hcomp : IsCompact {s ∈ Icc a b | linePoint K X s x ∈ N} :=
        isCompact_Icc.of_isClosed_subset (((continuousOn_linePoint hx).mono fun s hs =>
          ha.trans_le hs.1).preimage_isClosed_of_isClosed isClosed_Icc hN.isClosed) fun s hs => hs.1
      refine hcomp.sSup_mem ⟨a, left_mem_Icc.2 hab, interior_subset (hNa _ ?_)⟩
      rw [weight_linePoint hx ha]
  have hβ0 : ∀ {x}, weight K X x ∈ Ioo (0 : ℝ) 1 → 0 < β x := fun hx => ha.trans_le (hmem hx).1.1
  have hint : ∀ {x s}, weight K X x ∈ Ioo (0 : ℝ) 1 → 0 < s → s < β x →
      linePoint K X s x ∈ interior N := fun {x s} hx hs hsβ => by
    have h1 := hstar _ (hmem hx).2 (by
      rw [weight_linePoint hx (hβ0 hx)]
      exact inv_lt_one_of_one_lt₀ (by linarith [hβ0 hx])) (s / β x)
      ⟨div_pos hs (hβ0 hx), (div_lt_one (hβ0 hx)).2 hsβ⟩
    rwa [slide_linePoint hx (hβ0 hx) (div_pos hs (hβ0 hx)), div_mul_cancel₀ _ (hβ0 hx).ne'] at h1
  have hout : ∀ {x s}, weight K X x ∈ Ioo (0 : ℝ) 1 → β x < s → linePoint K X s x ∉ N :=
    fun {x s} hx hs hsN => by
      rcases le_or_gt s b with hsb | hsb
      · exact hs.not_ge (le_csSup ⟨b, fun r hr => hr.1.2⟩ ⟨⟨(hmem hx).1.1.trans hs.le, hsb⟩, hsN⟩)
      · have h1 := hNb _ hsN
        rw [weight_linePoint hx ((hβ0 hx).trans hs)] at h1
        exact h1.not_ge (inv_anti₀ (by positivity) (by linarith))
  have hG : IsOpen {x | weight K X x ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage h.continuous_weight
  have hβc : ContinuousOn β {x | weight K X x ∈ Ioo (0 : ℝ) 1} := by
    intro x hx
    refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · obtain ⟨s, hs, hsβ⟩ := exists_between (max_lt hr (hβ0 hx))
      have hs0 := (le_max_right _ _).trans_lt hs
      filter_upwards [nhdsWithin_le_nhds ((h.continuousAt_linePoint hx hs0).eventually
        (isOpen_interior.mem_nhds (hint hx hs0 hsβ))), self_mem_nhdsWithin] with y hy hyG
      exact ((le_max_left _ _).trans_lt hs).trans_le
        (not_lt.1 fun hlt => hout hyG hlt (interior_subset hy))
    · have hr0 := (hβ0 hx).trans hr
      filter_upwards [nhdsWithin_le_nhds ((h.continuousAt_linePoint hx hr0).eventually
        (hN.isClosed.isOpen_compl.mem_nhds (hout hx hr))), self_mem_nhdsWithin] with y hy hyG
      refine (not_lt.1 fun hlt => hy (interior_subset (hint hyG hr0 hlt))).lt_of_ne fun he => hy ?_
      exact he ▸ (hmem hyG).2
  classical
  set k : E → ℝ := fun x => if weight K X x ∈ Ioo (0 : ℝ) 1 then (β x)⁻¹ else 1 with hk
  have hk1 : ∀ x, k x ∈ Icc (min b⁻¹ 1) (max a⁻¹ 1) := fun x => by
    by_cases hx : weight K X x ∈ Ioo (0 : ℝ) 1
    · obtain ⟨⟨h1, h2⟩, -⟩ := hmem hx
      simp only [hk, if_pos hx]
      exact ⟨min_le_of_left_le (inv_anti₀ (hβ0 hx) h2), le_max_of_le_left (inv_anti₀ ha h1)⟩
    · simp only [hk, if_neg hx]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hk2 : ContinuousOn k {x | weight K X x ∈ Ioo (0 : ℝ) 1} :=
    (hβc.inv₀ fun x hx => (hβ0 hx).ne').congr fun x hx => if_pos hx
  have hk3 : ∀ m x, 0 < m → k (slide K X m x) = k x := fun m x hm => by
    by_cases hx : weight K X x ∈ Ioo (0 : ℝ) 1
    · simp only [hk, if_pos hx, if_pos ((weight_slide_mem_Ioo_iff hm).2 hx), hβ]
      congr 2
      ext s
      refine and_congr_right fun hs => ?_
      rw [linePoint_slide hx (ha.trans_le hs.1) hm]
    · simp only [hk, if_neg hx, if_neg (mt (weight_slide_mem_Ioo_iff hm).1 hx)]
  obtain ⟨H, hH, hH0, hS, hH1⟩ := h.exists_isotopy_slide (lt_min (inv_pos.2 hb) one_pos) hk1 hk2 hk3
  refine ⟨H, hH, hH0, hS, ?_⟩
  have key : ∀ x, x ∈ N ↔ 1 / 2 ≤ weight K X (H 1 x) := fun x => by
    rw [hH1]
    by_cases hx : weight K X x ∈ Ioo (0 : ℝ) 1
    · have hkx : k x = (β x)⁻¹ := if_pos hx
      have hk0 : 0 < (β x)⁻¹ := inv_pos.2 (hβ0 hx)
      have hW := weight_add_pos K X x hk0
      have h1 : x ∈ N ↔ (1 - weight K X x) / weight K X x ≤ β x := by
        conv_lhs => rw [← linePoint_self hx]
        refine ⟨fun hxN => not_lt.1 fun hlt => hout hx hlt hxN, fun hle => ?_⟩
        rcases hle.eq_or_lt with he | hlt
        · exact he ▸ (hmem hx).2
        · exact interior_subset (hint hx (div_pos (sub_pos.2 hx.2) hx.1) hlt)
      rw [h1, hkx, (weight_part_slide hk0 x).1, div_le_iff₀ hx.1, inv_mul_eq_div, le_div_iff₀ hW,
        ← inv_mul_le_iff₀ (hβ0 hx)]
      constructor <;> intro <;> linarith
    · have hkx : k x = 1 := if_neg hx
      rw [hkx, slide_one]
      constructor
      · intro hxN
        have := (weight_le_one K X x).eq_of_not_lt fun h1 => hx ⟨hpos x hxN, h1⟩
        linarith
      · intro h1
        have := (weight_le_one K X x).eq_of_not_lt fun h2 => hx ⟨by linarith, h2⟩
        exact interior_subset (hXint (h.weight_eq_one_iff.1 this))
  ext y
  obtain ⟨x, rfl⟩ := (H 1).surjective y
  rw [(H 1).injective.mem_set_image, key]
  rfl

end ComparisonTheorems.RegularNeighbourhood
