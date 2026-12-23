/-
The polyhedron of a fundamental shadow link is a spine of the thickening.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Charts
import Canon.Lemmas.Topology.FundamentalShadowLink.Shadow.Slide

/-!
# The spine

The thickening of a fundamental shadow link without its polyhedron is the product of a half-open
interval with the manifold of the link without the link.

## Main results

* `FundamentalShadowLink.mk_mem_polyhedron_iff`: the points of the polyhedron.
* `FundamentalShadowLink.exists_spine`: the product.
-/

noncomputable section

open Set Topology
open Checks.ShadowLinkBlocks

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The order of the coordinates does not matter for the polyhedron. -/
theorem isTwiceLeast_permBlock {q : Block} (h : IsTwiceLeast q.1) (σ : Equiv.Perm (Fin 4)) :
    IsTwiceLeast (permBlock σ q).1 := by
  obtain ⟨i, j, hij, h1, h2⟩ := h
  refine ⟨σ i, σ j, σ.injective.ne hij, ?_, fun k => ?_⟩
  · simpa [permBlock] using h1
  · simpa [permBlock] using h2 (σ.symm k)

/-- **The points of the polyhedron.** -/
theorem mk_mem_polyhedron_iff (x : Fin g × ThickBlock) :
    Quot.mk D.ThickGlued x ∈ D.polyhedron ↔ x.2.1.2 = 0 ∧ IsTwiceLeast x.2.1.1.1 := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  rcases D.mk_thick_eq_iff.1 h with rfl | ⟨i, -, rfl⟩
  · exact hy
  · exact ⟨abs_eq_zero.1 ((D.abs_flipHeight _ _).trans (abs_eq_zero.2 hy.1)),
      isTwiceLeast_permBlock hy.2 _⟩

/-- Sliding commutes with crossing a facet. -/
theorem acrossFacet_slide (v : Fin g) (x : ThickBlock) (s : unitInterval) (i : Fin 4) :
    D.acrossFacet (v, slide x s) i =
      ((D.acrossFacet (v, x) i).1, slide (D.acrossFacet (v, x) i).2 s) := by
  refine Prod.ext rfl (Subtype.ext (Prod.ext (Subtype.ext (funext fun j => ?_)) ?_))
  · show _ = (1 - (s : ℝ)) * (permBlock (D.gluing (v, i)) x.1.1).1 j +
      s * (balance (permBlock (D.gluing (v, i)) x.1.1)).1 j
    rw [balance_permBlock]
    rfl
  · show D.flipHeight (v, i) ((1 - s) * x.1.2) = (1 - s) * D.flipHeight (v, i) x.1.2
    simp only [flipHeight]
    split_ifs <;> ring

/-- Sliding keeps the facets, and before its end it reaches them only from themselves. -/
theorem slide_apply_eq_iff {x : ThickBlock} {s : unitInterval} (hs : s < 1) {i : Fin 4} :
    (slide x s).1.1.1 i = 2 / 3 ↔ x.1.1.1 i = 2 / 3 := by
  have hs1 : 0 < 1 - (s : ℝ) := sub_pos.2 hs
  rw [slide_coord]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left ((balance x.1.1).2.1 i).2 (unitInterval.nonneg s)
    refine le_antisymm (x.1.1.2.1 i).2 (le_of_mul_le_mul_left ?_ hs1)
    linarith
  · intro h
    rw [h, balance_apply_eq h]
    ring

/-- The slide in the thickening. -/
def slideThickening (y : D.Thickening) (s : unitInterval) : D.Thickening :=
  Quot.lift (fun x : Fin g × ThickBlock => Quot.mk D.ThickGlued (x.1, slide x.2 s))
    (fun x y h => by
      obtain ⟨i, hi, rfl⟩ := h
      refine Quot.sound ⟨i, ?_, D.acrossFacet_slide x.1 x.2 s i⟩
      show (1 - (s : ℝ)) * x.2.1.1.1 i + s * (balance x.2.1.1).1 i = 2 / 3
      rw [hi, balance_apply_eq hi]
      ring) y

/-- The slide in the thickening is continuous. -/
theorem continuous_slideThickening :
    Continuous fun z : D.Thickening × unitInterval => D.slideThickening z.1 z.2 := by
  let q : (Fin g × ThickBlock) × unitInterval → D.Thickening × unitInterval :=
    Prod.map (Quot.mk D.ThickGlued) id
  have hq : Continuous q := continuous_quot_mk.prodMap continuous_id
  have hs : Function.Surjective q := Function.Surjective.prodMap Quot.mk_surjective
    Function.surjective_id
  have hq' : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hs
  rw [hq'.continuous_iff]
  exact continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_slide.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- **The link in the thickening** consists of the points with two vanishing coordinates. -/
theorem mk_mem_image_link_iff (x : Fin g × ThickBlock) :
    Quot.mk D.ThickGlued x ∈ D.toThickening '' D.link ↔
      ∃ i j, i ≠ j ∧ x.2.1.1.1 i = 0 ∧ x.2.1.1.1 j = 0 := by
  constructor
  · rintro ⟨_, ⟨y, ⟨i, j, hij, hi, hj⟩, rfl⟩, h⟩
    rcases D.mk_thick_eq_iff.1 (h : Quot.mk D.ThickGlued (layerPoint y) = _) with rfl | ⟨k, -, rfl⟩
    · exact ⟨i, j, hij, hi, hj⟩
    · refine ⟨D.gluing (y.1, k) i, D.gluing (y.1, k) j, (D.gluing (y.1, k)).injective.ne hij, ?_, ?_⟩
      · simpa [acrossFacet, layerPoint, permBlock] using hi
      · simpa [acrossFacet, layerPoint, permBlock] using hj
  · rintro ⟨i, j, hij, hi, hj⟩
    obtain ⟨v, ⟨q, t⟩, hx⟩ := x
    have ht : t = 0 := abs_eq_zero.1 (le_antisymm ((hx i).trans_eq hi) (abs_nonneg t))
    have hlow : low q.1 = 0 := le_antisymm ((low_le _ i).trans_eq hi) (low_nonneg q)
    refine ⟨_, ⟨(v, q, false), ⟨i, j, hij, hi, hj⟩, rfl⟩, congrArg (Quot.mk D.ThickGlued)
      (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_)))⟩
    show height (q, false) = t
    simp [height, hlow, ht]

/-- A slide from the boundary meets the polyhedron only at its end, or on the link. -/
theorem slideThickening_mem_iff {y : D.Thickening} (hy : y ∈ range D.toThickening)
    (s : unitInterval) :
    D.slideThickening y s ∈ D.polyhedron ↔ y ∈ D.toThickening '' D.link ∨ s = 1 := by
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.mk_surjective y
  replace hy : |x.1.2| = low x.1.1.1 := (D.mk_mem_range_toThickening_iff (v, x)).1 hy
  refine (D.mk_mem_polyhedron_iff (v, slide x s)).trans
    (Iff.trans ?_ (or_congr_left (D.mk_mem_image_link_iff (v, x)).symm))
  show (1 - (s : ℝ)) * x.1.2 = 0 ∧ IsTwiceLeast (slide x s).1.1.1 ↔
    (∃ i j, i ≠ j ∧ x.1.1.1 i = 0 ∧ x.1.1.1 j = 0) ∨ s = 1
  constructor
  · rintro ⟨h1, h2⟩
    rw [or_iff_not_imp_right]
    intro hs
    have hs1 : 1 - (s : ℝ) ≠ 0 := fun h => hs (Subtype.ext (sub_eq_zero.1 h).symm)
    have ht := (mul_eq_zero.1 h1).resolve_left hs1
    have h3 := balance_eq_self h2
    rw [(low_slide x s).2] at h3
    have h4 : balance x.1.1 = x.1.1 := Subtype.ext (funext fun i => by
      have h5 := congrArg (fun q : Block => q.1 i) h3
      simp only [slide_coord] at h5
      exact mul_left_cancel₀ hs1 (by linarith))
    rw [← low_balance_eq_zero_iff, h4, ← hy, ht, abs_zero]
  · rintro (h | rfl)
    · have h0 : low x.1.1.1 = 0 := by
        obtain ⟨i, j, -, hi, -⟩ := h
        exact le_antisymm ((low_le _ i).trans_eq hi) (low_nonneg x.1.1)
      have h1 : IsTwiceLeast x.1.1.1 := by
        obtain ⟨i, j, hij, hi, hj⟩ := h
        exact ⟨i, j, hij, hi.trans hj.symm, fun k => hi.trans_le (x.1.1.2.1 k).1⟩
      refine ⟨by rw [abs_eq_zero.1 (hy.trans h0), mul_zero], ?_⟩
      have h2 : (slide x s).1.1 = x.1.1 := Subtype.ext (funext fun i => by
        rw [slide_coord, balance_eq_self h1]
        ring)
      rwa [h2]
    · refine ⟨by simp, ?_⟩
      have h2 : (slide x 1).1.1 = balance x.1.1 := Subtype.ext (funext fun i => by
        simp [slide_coord])
      rw [h2]
      exact isTwiceLeast_balance _

/-- Slides from the boundary off the link meet only at their common end in the polyhedron. -/
theorem slideThickening_inj {y z : D.Thickening} (hy : y ∈ range D.toThickening)
    (hz : z ∈ range D.toThickening) (hyl : y ∉ D.toThickening '' D.link) {s t : unitInterval}
    (hs : s < 1) (ht : t < 1) (h : D.slideThickening y s = D.slideThickening z t) :
    y = z ∧ s = t := by
  obtain ⟨⟨v, x⟩, rfl⟩ := Quot.mk_surjective y
  obtain ⟨⟨w, x'⟩, rfl⟩ := Quot.mk_surjective z
  replace hy : |x.1.2| = low x.1.1.1 := (D.mk_mem_range_toThickening_iff (v, x)).1 hy
  replace hz : |x'.1.2| = low x'.1.1.1 := (D.mk_mem_range_toThickening_iff (w, x')).1 hz
  have hpos (x : ThickBlock) (hx : ¬∃ i j, i ≠ j ∧ x.1.1.1 i = 0 ∧ x.1.1.1 j = 0) :
      0 < low (balance x.1.1).1 :=
    lt_of_le_of_ne (low_nonneg _) fun h => hx ((low_balance_eq_zero_iff x.1.1).1 h.symm)
  have hx0 := fun h => hyl ((D.mk_mem_image_link_iff (v, x)).2 h)
  rcases D.mk_thick_eq_iff.1 h with h | ⟨i, hi, h⟩
  · obtain ⟨rfl, h1⟩ := Prod.ext_iff.1 h
    obtain ⟨rfl, rfl⟩ := slide_inj hy hz (hpos x hx0) hs ht h1
    exact ⟨rfl, rfl⟩
  · have hi' : x.1.1.1 i = 2 / 3 := (slide_apply_eq_iff hs).1 hi
    rw [D.acrossFacet_slide] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have hb : |(D.acrossFacet (v, x) i).2.1.2| = low (D.acrossFacet (v, x) i).2.1.1.1 :=
      (D.abs_flipHeight _ _).trans (hy.trans (low_permBlock _ _).symm)
    have hb0 : 0 < low (balance (D.acrossFacet (v, x) i).2.1.1).1 := by
      show 0 < low (balance (permBlock (D.gluing (v, i)) x.1.1)).1
      rw [balance_permBlock, low_permBlock]
      exact hpos x hx0
    obtain ⟨h3, rfl⟩ := slide_inj hb hz hb0 hs ht h2
    exact ⟨Quot.sound ⟨i, hi', Prod.ext h1 h3⟩, rfl⟩

/-- **The spine**: the thickening without the polyhedron is a product. -/
theorem exists_spine : ∃ h : ↥(D.polyhedronᶜ) ≃ₜ
    ↥(range D.toThickening \ D.toThickening '' D.link) × Set.Ico (0 : ℝ) 1,
    ∀ x, (h.symm (x, ⟨0, Set.left_mem_Ico.2 zero_lt_one⟩) : D.Thickening) = x := by
  have : CompactSpace D.Space := inferInstanceAs (CompactSpace (Quot D.Glued))
  have : CompactSpace (range D.toThickening) :=
    isCompact_iff_compactSpace.1 (isCompact_range D.continuous_toThickening)
  let f : range D.toThickening × unitInterval → D.Thickening := fun z => D.slideThickening z.1 z.2
  have hf : Continuous f := D.continuous_slideThickening.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hmem (z : range D.toThickening × unitInterval) : f z ∈ D.polyhedronᶜ ↔
      z.1.1 ∉ D.toThickening '' D.link ∧ z.2 < 1 := by
    rw [mem_compl_iff, D.slideThickening_mem_iff z.1.2, not_or, lt_iff_le_and_ne]
    exact and_congr_right fun _ => (and_iff_right unitInterval.le_one').symm
  have hbij : Function.Bijective (D.polyhedronᶜ.restrictPreimage f) := by
    constructor
    · rintro ⟨z, hz⟩ ⟨z', hz'⟩ h
      obtain ⟨h1, h2⟩ := D.slideThickening_inj z.1.2 z'.1.2 ((hmem z).1 hz).1 ((hmem z).1 hz).2
        ((hmem z').1 hz').2 (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
    · rintro ⟨w, hw⟩
      obtain ⟨⟨v, z⟩, rfl⟩ := Quot.mk_surjective w
      obtain ⟨x, s, -, hx, rfl⟩ := exists_slide_eq fun h => hw ((D.mk_mem_polyhedron_iff (v, z)).2 h)
      exact ⟨⟨(⟨Quot.mk D.ThickGlued (v, x), (D.mk_mem_range_toThickening_iff (v, x)).2 hx⟩, s), hw⟩,
        rfl⟩
  let e : f ⁻¹' D.polyhedronᶜ ≃ₜ ↥(D.polyhedronᶜ) :=
    (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hf.restrictPreimage
      (hf.isClosedMap.restrictPreimage _)
  let e' : f ⁻¹' D.polyhedronᶜ ≃ₜ
      ↥(range D.toThickening \ D.toThickening '' D.link) × Set.Ico (0 : ℝ) 1 :=
    { toFun := fun z => (⟨z.1.1, z.1.1.2, ((hmem z).1 z.2).1⟩, ⟨z.1.2, z.1.2.2.1, ((hmem z).1 z.2).2⟩)
      invFun := fun z => ⟨(⟨z.1, z.1.2.1⟩, ⟨z.2, z.2.2.1, z.2.2.2.le⟩),
        (hmem (⟨z.1, z.1.2.1⟩, ⟨z.2, z.2.2.1, z.2.2.2.le⟩)).2 ⟨z.1.2.2, z.2.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e.symm.trans e', fun x => ?_⟩
  show D.slideThickening x 0 = x
  obtain ⟨⟨v, z⟩, h⟩ := Quot.mk_surjective x.1
  rw [← h]
  exact congrArg (fun z => Quot.mk D.ThickGlued (v, z)) (slide_zero z)

end FundamentalShadowLink
