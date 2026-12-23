/-
The piece of a point in the complement of an adapted surface.
-/
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Crossing
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.Pieces
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap

/-!
# The projection to the decomposed surface

Every crossing of an adapted surface is reached from the closed region, so a point off the
surface whose trajectory meets the level zero is on the piece of exactly one point of the
decomposed surface.  The piece is constant along curves off the surface and depends smoothly on
the point.

## Main results

* `Sutured.BalancedDiagram.IsAdaptedTo.exists_start_mem_closure`
* `Sutured.BalancedDiagram.IsAdaptedTo.piece_unique`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_piece`
* `Sutured.BalancedDiagram.IsOnPiece.of_curve`
* `Sutured.BalancedDiagram.IsAdaptedTo.exists_local_piece`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SurfaceCut

variable {X : Type} [TopologicalSpace X] (C : SurfaceCut X)

/-- Over the region a point of the first copy is not one of the second. -/
theorem notMem_range_liftB_of_mem_range_liftA {z : C.Decomposed} (hz : C.proj z ∈ C.region)
    (hA : z ∈ range C.liftA) : z ∉ range C.liftB := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hA
  exact (C.liftA_eq_liftB_iff.1 hy.symm).2 (by simpa using hz)

/-- A point off the second piece is on the first, over the region. -/
theorem mem_range_liftA_of_notMem_range_liftB {z : C.Decomposed} (hz : z ∉ range C.liftB) :
    z ∈ range C.liftA ∧ C.proj z ∈ C.region := by
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨mem_range_self x, by_contra fun h => hz ⟨C.intoPieceB x, ?_⟩⟩
    rw [proj_liftA] at h
    exact (C.liftA_eq_liftB_iff.2 ⟨(C.coe_intoPieceB h).symm, h⟩).symm
  · exact absurd (mem_range_self y) hz

/-- A point off the first piece is on the second, over the region. -/
theorem mem_range_liftB_of_notMem_range_liftA {z : C.Decomposed} (hz : z ∉ range C.liftA) :
    z ∈ range C.liftB ∧ C.proj z ∈ C.region := by
  rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact absurd (mem_range_self x) hz
  · refine ⟨mem_range_self y, by_contra fun h => hz ⟨C.intoPieceA y, ?_⟩⟩
    rw [proj_liftB] at h
    exact C.liftA_eq_liftB_iff.2 ⟨C.coe_intoPieceA h, by rwa [C.coe_intoPieceA h]⟩

/-- Through every point of the decomposed surface there is a smooth local section of the
projection. -/
theorem exists_section [ChartedSpace ℂ X] [RiemannSurface X] (z₀ : C.Decomposed) :
    ∃ s : X → C.Decomposed, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ s (C.proj z₀) ∧ s (C.proj z₀) = z₀ ∧
      ∀ᶠ p in 𝓝 (C.proj z₀), C.proj (s p) = p := by
  have hreal : ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {g : Y → C.Decomposed},
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω g → ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := fun {Y} _ _ {g} h x =>
    ⟨(h x).1, ((h x).2.restrict_scalars ℝ).of_le le_top⟩
  classical
  rcases C.exists_lift z₀ with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · refine ⟨fun p => if hp : p ∈ C.pieceA then C.liftA ⟨p, hp⟩ else C.liftA x, ?_, ?_, ?_⟩
    · rw [proj_liftA]
      refine contMDiffAt_subtype_iff.1 ?_
      exact ((hreal C.contMDiff_liftA).contMDiffAt).congr_of_eventuallyEq
        (.of_forall fun p => dif_pos p.2)
    · simp [x.2]
    · rw [proj_liftA]
      filter_upwards [C.pieceA.isOpen.mem_nhds x.2] with p hp
      rw [dif_pos (SetLike.mem_coe.1 hp), proj_liftA]
  · refine ⟨fun p => if hp : p ∈ C.pieceB then C.liftB ⟨p, hp⟩ else C.liftB y, ?_, ?_, ?_⟩
    · rw [proj_liftB]
      refine contMDiffAt_subtype_iff.1 ?_
      exact ((hreal C.contMDiff_liftB).contMDiffAt).congr_of_eventuallyEq
        (.of_forall fun p => dif_pos p.2)
    · simp [y.2]
    · rw [proj_liftB]
      filter_upwards [C.pieceB.isOpen.mem_nhds y.2] with p hp
      rw [dif_pos (SetLike.mem_coe.1 hp), proj_liftB]

end SurfaceCut

/-- The height does not decrease along an integral curve of a gradient-like field. -/
theorem IsGradientLike.monotoneOn_height {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    {f : M → ℝ} {a b : Fin d → M} (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {c : ℝ → M} {s : Set ℝ} (hs : s.OrdConnected) (hc : IsMIntegralCurveOn c w s) :
    MonotoneOn (f ∘ c) s := fun r hr r' hr' h => by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hc' := hc.mono (hs.out hr hr')
  by_cases h0 : w (c r) = 0
  · rw [Function.comp_apply, Function.comp_apply, apply_eq_of_field_eq_zero hgl.1
      ordConnected_Icc hc' (left_mem_Icc.2 h) (right_mem_Icc.2 h) h0]
  · exact (hgl.height_lt hT hlt hc' h0).le

namespace BalancedDiagram

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- The surface of a diagram is at level zero in the interior. -/
theorem inclusion_mem_level (D : BalancedDiagram γ) (p : D.Surface) :
    D.inclusion p ∈ (𝓡∂ 3).interior M ∧ D.height (D.inclusion p) = 0 :=
  D.range_inclusion.subset ⟨p, rfl⟩

/-- The field does not vanish on the level zero. -/
theorem field_ne_zero_of_height_eq_zero {q : M} (hq : D.height q = 0) : D.field q ≠ 0 :=
  fun h0 => by
  obtain ⟨-, -, -, hzero, hlz, huz, -, -, -⟩ := id D.isGradientLike
  rcases (hzero q).1 h0 with ⟨i, rfl⟩ | ⟨j, rfl⟩
  exacts [(hlz i).2.ne hq, (huz j).2.ne' hq]

/-- A point reached in positive time is higher. -/
theorem height_lt_of_reaches {q y : M} {t : ℝ} (ht : 0 < t) (hq : D.field q ≠ 0)
    (h : CurveReaches D.field q t y) : D.height q < D.height y := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  rw [uIcc_of_le ht.le] at hc
  exact D.isGradientLike.height_lt D.tori_eq_empty ht hc hq

/-- A trajectory meets the level zero once. -/
theorem eq_of_reaches_level {q q' : M} {t : ℝ} (hq : D.height q = 0) (hq' : D.height q' = 0)
    (h : CurveReaches D.field q t q') : t = 0 ∧ q = q' := by
  obtain rfl : t = 0 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have := height_lt_of_reaches (neg_pos.2 ht) (field_ne_zero_of_height_eq_zero hq') h.symm
      linarith
    · exact ht
    · have := height_lt_of_reaches ht (field_ne_zero_of_height_eq_zero hq) h
      linarith
  obtain ⟨c, -, rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The limits of points of the surface are at level zero. -/
theorem height_eq_zero_of_mem_closure {T : Set D.Surface} {q : M}
    (hq : q ∈ closure (D.inclusion '' T)) : D.height q = 0 :=
  closure_minimal (by rintro _ ⟨p, -, rfl⟩; exact (D.inclusion_mem_level p).2)
    (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq

/-- **Along a curve off the surface the piece does not change.** -/
theorem IsOnPiece.of_curve {z : C.Decomposed} {t : ℝ} {c : ℝ → M} {s : Set ℝ} (hs : s.OrdConnected)
    (hc : IsMIntegralCurveOn c D.field s) (hU : ∀ r ∈ s, c r ∈ (𝓡∂ 3).interior M \ S.carrier)
    {r r' : ℝ} (hr : r ∈ s) (hr' : r' ∈ s) (h : D.IsOnPiece C S z t (c r)) :
    D.IsOnPiece C S z (t + (r' - r)) (c r') := by
  refine ⟨h.1.trans D.isGradientLike.1 (CurveReaches.of_curve hc hs hr hr'), hU r' hr',
    fun T y hy hT => ?_⟩
  have hout : r + (T - t) ∉ uIcc r r' := fun hm => by
    have hm' := hs.uIcc_subset hr hr' hm
    have h1 := h.1.trans D.isGradientLike.1 (CurveReaches.of_curve hc hs hr hm')
    rw [show t + (r + (T - t) - r) = T by ring] at h1
    exact (hU _ hm').2 (h1.eq D.isGradientLike.1 hT ▸ hy)
  obtain ⟨hA, hB⟩ := h.2.2 T y hy hT
  refine ⟨fun hz => not_le.1 fun hle => hout ?_, fun hz => not_le.1 fun hle => hout ?_⟩
  · exact mem_uIcc.2 (Or.inl ⟨by linarith [hA hz], by linarith⟩)
  · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith [hB hz]⟩)

namespace IsAdaptedTo

variable (ha : D.IsAdaptedTo C S)

include ha

/-- **Every point of the surface is a crossing from the closed region.** -/
theorem exists_start_mem_closure {y : M} (hy : y ∈ S.carrier) :
    ∃ q ∈ closure (D.inclusion '' C.region), ∃ t, CurveReaches D.field q t y := by
  obtain ⟨B, hB⟩ := ha.exists_time_bound
  have : (𝓝[S.carrier ∩ (𝓡∂ 3).interior M] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (S.carrier_subset_closure_interior hy)
  let l : Ultrafilter M := Ultrafilter.of (𝓝[S.carrier ∩ (𝓡∂ 3).interior M] y)
  have hl : (l : Filter M) ≤ 𝓝[S.carrier ∩ (𝓡∂ 3).interior M] y := Ultrafilter.of_le _
  have hst : ∀ x, ∃ (q : M) (t : ℝ), x ∈ S.carrier ∩ (𝓡∂ 3).interior M →
      q ∈ D.inclusion '' interior C.region ∧ CurveReaches D.field q t x := fun x => by
    by_cases hx : x ∈ S.carrier ∩ (𝓡∂ 3).interior M
    · obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory x hx
      exact ⟨D.inclusion p, t, fun _ => ⟨mem_image_of_mem _ hp, ht⟩⟩
    · exact ⟨x, 0, fun h => absurd h hx⟩
  choose qs ts hqt using hst
  have hev : ∀ᶠ x in (l : Filter M), ts x ∈ Icc (-B) B ∧
      qs x ∈ D.inclusion '' interior C.region ∧ CurveReaches D.field (qs x) (ts x) (id x) := by
    filter_upwards [hl eventually_mem_nhdsWithin] with x hx
    obtain ⟨h1, h2⟩ := hqt x hx
    exact ⟨hB _ h1 _ _ hx.1 h2, h1, h2⟩
  obtain ⟨τ, -, hτl⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map ts)
    (le_principal_iff.2 (hev.mono fun x hx => hx.1))
  obtain ⟨q, hq⟩ := exists_tendsto_ultrafilter l qs
  obtain ⟨y₀, hy₀, hy₀l⟩ :=
    exists_curveReaches_of_tendsto D.isGradientLike.1 (hev.mono fun x hx => hx.2.2) hq hτl
  rw [tendsto_nhds_unique hy₀l (hl.trans nhdsWithin_le_nhds)] at hy₀
  refine ⟨q, ?_, τ, hy₀⟩
  rw [← ha.closure_image_interior]
  exact mem_closure_of_tendsto hq (hev.mono fun x hx => hx.2.1)

/-- A trajectory from the level that crosses starts in the region. -/
theorem mem_region_of_crossing {p : D.Surface} {t : ℝ} {y : M} (hy : y ∈ S.carrier)
    (h : CurveReaches D.field (D.inclusion p) t y) : p ∈ C.region := by
  obtain ⟨q, hq, t', ht'⟩ := ha.exists_start_mem_closure hy
  obtain ⟨-, rfl⟩ := eq_of_reaches_level (height_eq_zero_of_mem_closure hq)
    (D.inclusion_mem_level p).2 (ht'.trans D.isGradientLike.1 h.symm)
  obtain ⟨p', hp', he⟩ :=
    mem_image_of_mem_closure C.isClosed_region hq (D.inclusion_mem_level p).1
  exact D.isEmbedding.injective he ▸ hp'

/-- A trajectory from the region crosses. -/
theorem exists_crossing_of_mem_region {p : D.Surface} (hp : p ∈ C.region) :
    ∃ T, ∃ y ∈ S.carrier, CurveReaches D.field (D.inclusion p) T y := by
  obtain ⟨B, hB⟩ := ha.exists_crossing_of_mem_closure
  obtain ⟨T, -, y, hy, h⟩ := hB _ (subset_closure (mem_image_of_mem _ hp))
  exact ⟨T, y, hy, h⟩

/-- The point of the decomposed surface and the time of a point on a piece are unique. -/
theorem piece_unique {z z' : C.Decomposed} {t t' : ℝ} {x : M} (h : D.IsOnPiece C S z t x)
    (h' : D.IsOnPiece C S z' t' x) : z = z' ∧ t = t' := by
  obtain ⟨htt, he⟩ := eq_of_reaches_level (D.inclusion_mem_level _).2 (D.inclusion_mem_level _).2
    (h.1.trans D.isGradientLike.1 h'.1.symm)
  replace he := D.isEmbedding.injective he
  obtain rfl : t = t' := by linarith
  refine ⟨?_, rfl⟩
  by_cases hp : C.proj z ∈ interior C.region
  · obtain ⟨T, y, hy, hr⟩ := ha.exists_crossing_of_mem_region (interior_subset hp)
    obtain ⟨hA, hB⟩ := h.2.2 T y hy hr
    obtain ⟨hA', hB'⟩ := h'.2.2 T y hy (he ▸ hr)
    rcases C.exists_lift z with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases C.exists_lift z' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact congrArg C.liftA (Subtype.ext (by simpa using he))
    · linarith [hA (mem_range_self a), hB' (mem_range_self b)]
    · linarith [hB (mem_range_self a), hA' (mem_range_self b)]
    · exact congrArg C.liftB (Subtype.ext (by simpa using he))
  · exact (C.existsUnique_proj_eq hp).unique rfl he.symm

/-- **A point off the surface reached from the level is on a piece.** -/
theorem exists_piece {p : D.Surface} {t : ℝ} {x : M}
    (h : CurveReaches D.field (D.inclusion p) t x)
    (hx : x ∈ (𝓡∂ 3).interior M \ S.carrier) :
    ∃ z, C.proj z = p ∧ D.IsOnPiece C S z t x := by
  have hgl := D.isGradientLike
  by_cases hp : p ∈ C.region
  swap
  · obtain ⟨z, rfl, -⟩ := C.existsUnique_proj_eq fun hi => hp (interior_subset hi)
    exact ⟨z, rfl, h, hx, fun T y hy hr => absurd (ha.mem_region_of_crossing hy hr) hp⟩
  obtain ⟨T, y, hy, hr⟩ := ha.exists_crossing_of_mem_region hp
  have hb : ∀ q, D.height q ∈ Icc (-1 : ℝ) 1 := hgl.2.2.2.2.2.2.1.1
  rcases lt_trichotomy t T with htT | rfl | hTt
  · have hpB : p ∉ C.edgeB := fun hB => by
      obtain ⟨⟨t', y'⟩, hr', -, hy', hy'R⟩ := ha.begins_edgeB p hB
      obtain ⟨rfl, rfl⟩ := ha.crossing_unique hy' hy hr' hr
      have h1 := h.symm.trans hgl.1 hr
      by_cases h0 : D.field x = 0
      · obtain ⟨c, hc, hc0, hct⟩ := h1
        have := apply_eq_of_field_eq_zero hgl.1 ordConnected_uIcc hc left_mem_uIcc right_mem_uIcc
          (by rw [hc0]; exact h0)
        rw [hc0, hct] at this
        exact hx.2 (this ▸ hy)
      · have h2 := height_lt_of_reaches (by linarith) h0 h1
        rw [hgl.2.2.2.2.2.2.1.2.1 _ hy'R] at h2
        linarith [(hb x).1]
    refine ⟨C.liftA ⟨p, hpB⟩, C.proj_liftA _, h, hx, fun T' y' hy' hr' => ?_⟩
    rw [C.proj_liftA] at hr'
    obtain ⟨rfl, -⟩ := ha.crossing_unique hy' hy hr' hr
    exact ⟨fun _ => htT, fun hB => absurd hB
      (C.notMem_range_liftB_of_mem_range_liftA (by simpa using hp) (mem_range_self _))⟩
  · exact absurd (h.eq hgl.1 hr ▸ hy) hx.2
  · have hpA : p ∉ C.edgeA := fun hA => by
      obtain ⟨⟨t', y'⟩, hr', -, hy', hy'R⟩ := ha.ends_edgeA p hA
      obtain ⟨rfl, rfl⟩ := ha.crossing_unique hy' hy hr' hr
      have hne : D.field y' ≠ 0 := fun h0 => by
        have := hgl.abs_lt_one_of_zero h0
        rw [hgl.2.2.2.2.2.2.1.2.2.1 _ hy'R, abs_one] at this
        exact lt_irrefl _ this
      have h2 := height_lt_of_reaches (by linarith) hne (hr.symm.trans hgl.1 h)
      rw [hgl.2.2.2.2.2.2.1.2.2.1 _ hy'R] at h2
      linarith [(hb x).2]
    refine ⟨C.liftB ⟨p, hpA⟩, C.proj_liftB _, ?_, hx, fun T' y' hy' hr' => ?_⟩
    · rwa [C.proj_liftB]
    rw [C.proj_liftB] at hr'
    obtain ⟨rfl, -⟩ := ha.crossing_unique hy' hy hr' hr
    exact ⟨fun hA => absurd (mem_range_self _)
      (C.notMem_range_liftB_of_mem_range_liftA (by simpa using hp) hA), fun _ => hTt⟩

/-- **Near a point on a piece the piece and the time depend smoothly on the point.** -/
theorem exists_local_piece {z₀ : C.Decomposed} {t₀ : ℝ} {x₀ : M}
    (h₀ : D.IsOnPiece C S z₀ t₀ x₀) :
    ∃ (π : M → C.Decomposed) (τ : M → ℝ), ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π x₀ ∧
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ x₀ ∧ π x₀ = z₀ ∧ τ x₀ = t₀ ∧
      ∀ᶠ x in 𝓝 x₀, D.IsOnPiece C S (π x) (τ x) x := by
  classical
  have hgl := D.isGradientLike
  have hT := D.tori_eq_empty
  obtain ⟨hr₀, hxU, hcross₀⟩ := id h₀
  set q₀ := D.inclusion (C.proj z₀) with hq₀def
  have hq₀ : D.height q₀ = 0 := (D.inclusion_mem_level _).2
  have hx1 : |D.height x₀| < 1 :=
    hgl.abs_lt_one_of_interior (fun q => hgl.abs_lt_one_of_zero) hxU.1
  set s := (|D.height x₀| + 1) / 2 with hs
  have hs1 : s < 1 := by rw [hs]; linarith
  have hxs : |D.height x₀| < s := by rw [hs]; linarith
  obtain ⟨v, Θ, hΘ, hvw, -⟩ := hgl.exists_heightFlow hT ((abs_nonneg _).trans hxs.le) hs1
    fun q => hgl.abs_lt_one_of_zero
  -- a curve between heights that are small is one of the flow
  have hflow : ∀ {q x : M} {t : ℝ}, |D.height q| ≤ s → |D.height x| ≤ s →
      CurveReaches D.field q t x → Θ t q = x := fun {q x t} hq hx hr => by
    obtain ⟨c, hc, rfl, rfl⟩ := hr
    have hm : ∀ u ∈ uIcc 0 t, |D.height (c u)| ≤ s := fun u hu => by
      have hmono := hgl.monotoneOn_height hT ordConnected_uIcc hc
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.2 ⟨(abs_le.1 hq).1.trans (hmono left_mem_uIcc hu h1),
          (hmono hu right_mem_uIcc h2).trans (abs_le.1 hx).2⟩
      · exact abs_le.2 ⟨(abs_le.1 hx).1.trans (hmono right_mem_uIcc hu h1),
          (hmono hu left_mem_uIcc h2).trans (abs_le.1 hq).2⟩
    refine CurveReaches.eq hΘ.contMDiff_field (q := c 0) (t := t)
      ⟨fun u => Θ u (c 0), (hΘ.isMIntegralCurve _).isMIntegralCurveOn _, hΘ.map_zero _, rfl⟩
      ⟨c, fun u hu => ?_, rfl, rfl⟩
    rw [hvw _ (hm u hu)]
    exact hc u hu
  have hq₀s : |D.height q₀| ≤ s := by rw [hq₀, abs_zero]; exact (abs_nonneg _).trans hxs.le
  have hx₀ : Θ t₀ q₀ = x₀ := hflow hq₀s hxs.le hr₀
  have hvx : v x₀ ≠ 0 := by
    rw [← hx₀]
    exact hΘ.field_flow_ne_zero (by rw [hvw _ hq₀s]; exact field_ne_zero_of_height_eq_zero hq₀) _
  have hex₀ : D.height (Θ (-t₀) x₀) = 0 := by rw [← hx₀, hΘ.flow_neg_flow, hq₀]
  have hlev : levelTime D.height Θ 0 x₀ = -t₀ := hΘ.levelTime_eq hvx hex₀
  -- the nearby points
  have hnear : ∀ᶠ x in 𝓝 x₀, |D.height x| < s ∧ x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ v x ≠ 0 ∧
      ∃ t, D.height (Θ t x) = 0 := by
    filter_upwards [(hgl.2.1.continuous.abs.tendsto x₀).eventually (eventually_lt_nhds hxs),
      ((((𝓡∂ 3).isOpen_interior (M := M) (n := ∞) (by simp)).sdiff S.isClosed_carrier).mem_nhds
        hxU), hΘ.eventually_field_ne_zero hvx,
      hΘ.eventually_levelTime_mem hvx ⟨_, hex₀⟩ one_pos] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4.1⟩
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hnear
  set τ : M → ℝ := fun x => -levelTime D.height Θ 0 x with hτ
  set q : M → M := fun x => Θ (levelTime D.height Θ 0 x) x with hq
  have : Nonempty D.Surface := ⟨C.proj z₀⟩
  set p : M → D.Surface := fun x => invFun D.inclusion (q x) with hp
  have hip : ∀ x ∈ O, D.inclusion (p x) = q x := fun x hx => invFun_eq
    (D.range_inclusion.superset ⟨(hΘ.mem_interior_iff _ _).2 (hO x hx).2.1.1,
      IsHeightFlow.apply_levelTime (hO x hx).2.2.2⟩)
  have hreach : ∀ x ∈ O, CurveReaches D.field (q x) (τ x) x := fun x hx => by
    refine ⟨fun u => Θ u (q x), fun u hu => ?_, hΘ.map_zero _, hΘ.flow_neg_flow _ _⟩
    have hm := hΘ.monotone_height (q x)
    have hb : |D.height (Θ u (q x))| ≤ s := by
      have hq0 : D.height (Θ 0 (q x)) = 0 := by
        rw [hΘ.map_zero]; exact IsHeightFlow.apply_levelTime (hO x hx).2.2.2
      have hqx : D.height (Θ (τ x) (q x)) = D.height x := by rw [hΘ.flow_neg_flow]
      have := (hO x hx).1
      rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.2 ⟨by linarith [hm h1, abs_nonneg (D.height x)],
          by linarith [hm h2, le_abs_self (D.height x)]⟩
      · exact abs_le.2 ⟨by linarith [hm h1, neg_abs_le (D.height x)],
          by linarith [hm h2, abs_nonneg (D.height x)]⟩
    rw [← hvw _ hb]
    exact hΘ.isMIntegralCurve (q x) u |>.hasMFDerivWithinAt
  -- the point of the level is smooth
  let V : TopologicalSpace.Opens M := ⟨O, hOo⟩
  have hpV : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun x : V => p x := by
    refine D.contMDiff_of_comp_inclusion fun x => ?_
    refine (contMDiffAt_subtype_iff (f := q).2 ?_).congr_of_eventuallyEq
      (.of_forall fun y => hip y y.2)
    exact hΘ.contMDiffAt_flow_levelTime (hO x x.2).2.1.1 (hO x x.2).2.2.1 (hO x x.2).2.2.2
  have hp₀ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ p x₀ := contMDiffAt_subtype_iff.1 (hpV ⟨x₀, hxO⟩)
  have hpx : p x₀ = C.proj z₀ := D.isEmbedding.injective <| by
    rw [hip x₀ hxO, hq]
    simp only [hlev]
    rw [← hx₀, hΘ.flow_neg_flow]
  obtain ⟨σ, hσs, hσ₀, hσp⟩ := C.exists_section z₀
  set π : M → C.Decomposed := fun x => σ (p x) with hπdef
  have hπ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π x₀ := (hpx.symm ▸ hσs).comp x₀ hp₀
  have hπ₀ : π x₀ = z₀ := by simp only [hπdef, hpx, hσ₀]
  have hτc : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ x₀ :=
    (hΘ.contMDiffAt_levelTime hxU.1 hvx ⟨_, hex₀⟩).neg
  have hτ₀ : τ x₀ = t₀ := by simp only [hτ, hlev, neg_neg]
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ O ∧ D.inclusion (C.proj (π x)) = q x := by
    filter_upwards [hOo.mem_nhds hxO,
      (hp₀.continuousAt.tendsto.eventually (hpx.symm ▸ hσp))] with x hx hpr
    exact ⟨hx, by rw [hπdef]; simp only [hpr, hip x hx]⟩
  refine ⟨π, τ, hπ, hτc, hπ₀, hτ₀, ?_⟩
  -- the sides of the crossings
  by_contra hcon
  rw [not_eventually] at hcon
  set Bad : Set M := {x | ∃ T, ∃ y ∈ S.carrier, CurveReaches D.field (q x) T y ∧
    (π x ∈ range C.liftA ∧ T ≤ τ x ∨ π x ∈ range C.liftB ∧ τ x ≤ T) ∧
    D.inclusion (C.proj (π x)) = q x}
  have hbad : ∃ᶠ x in 𝓝 x₀, x ∈ Bad := (hcon.and_eventually hev).mono fun x ⟨hx, hxO', hpr⟩ => by
    simp only [BalancedDiagram.IsOnPiece, hpr, hreach x hxO', (hO x hxO').2.1, true_and] at hx
    push Not at hx
    obtain ⟨T, y, hy, hT', hAB⟩ := hx
    refine ⟨T, y, hy, hT', ?_, hpr⟩
    by_cases hA : π x ∈ range C.liftA ∧ T ≤ τ x
    · exact Or.inl hA
    · exact Or.inr (hAB fun h => not_le.1 fun h' => hA ⟨h, h'⟩)
  choose! T y hy hT' hside hpr using id (fun x (hx : x ∈ Bad) => hx)
  set l := 𝓝 x₀ ⊓ 𝓟 Bad
  have hlne : l.NeBot := frequently_mem_iff_neBot.1 hbad
  have hin : ∀ᶠ x in l, _ := eventually_inf_principal.2 (.of_forall fun x hx => hx)
  have hreg : ∀ᶠ x in l, C.proj (π x) ∈ C.region := hin.mono fun x hx =>
    ha.mem_region_of_crossing (hy x hx) (by rw [hpr x hx]; exact hT' x hx)
  have hqlim : Tendsto q l (𝓝 q₀) := by
    have h1 := (hΘ.continuousAt_flow_levelTime hvx ⟨_, hex₀⟩).tendsto.mono_left
      (inf_le_left : l ≤ 𝓝 x₀)
    rwa [show Θ (levelTime D.height Θ 0 x₀) x₀ = q₀ by rw [hlev, ← hx₀, hΘ.flow_neg_flow]] at h1
  have hzr : C.proj z₀ ∈ C.region := by
    have := hπ.continuousAt
    exact C.isClosed_region.mem_of_tendsto
      (((C.continuous_proj.tendsto _).comp (hπ₀ ▸ this.tendsto)).mono_left inf_le_left) hreg
  obtain ⟨T₀, y₀, hy₀, hr₀'⟩ := ha.exists_crossing_of_mem_region hzr
  have hTl : Tendsto T l (𝓝 T₀) := (ha.tendsto_crossing (ys := y)
    ((hin.and hreg).mono fun x ⟨hx, hx'⟩ => ⟨subset_closure
      ⟨_, hx', hpr x hx⟩, hy x hx, hT' x hx⟩) hqlim hy₀ hr₀').1
  obtain ⟨hA₀, hB₀⟩ := hcross₀ T₀ y₀ hy₀ hr₀'
  have hτl : Tendsto τ l (𝓝 t₀) := (hτ₀ ▸ hτc.continuousAt.tendsto).mono_left inf_le_left
  have hπl : Tendsto π l (𝓝 z₀) := (hπ₀ ▸ hπ.continuousAt.tendsto).mono_left inf_le_left
  rcases frequently_or_distrib.1
      ((hin.and hreg).frequently.mono fun x ⟨hx, hx'⟩ =>
        (hside x hx).imp (fun h => (⟨hx', h⟩ : _ ∧ _ ∧ _)) fun h => (⟨hx', h⟩ : _ ∧ _ ∧ _))
    with hA | hB
  · have hz : z₀ ∈ range C.liftA := by
      have hz' : z₀ ∈ (range C.liftB)ᶜ :=
        C.gluing.isOpenEmbedding_inr.isOpen_range.isClosed_compl.mem_of_frequently_of_tendsto
          (hA.mono fun x hx => C.notMem_range_liftB_of_mem_range_liftA hx.1 hx.2.1) hπl
      exact (C.mem_range_liftA_of_notMem_range_liftB hz').1
    exact (hA₀ hz).not_ge (le_of_tendsto_of_tendsto_of_frequently hTl hτl
      (hA.mono fun x hx => hx.2.2))
  · have hz : z₀ ∈ range C.liftB := by
      have hz' : z₀ ∈ (range C.liftA)ᶜ :=
        C.gluing.isOpenEmbedding_inl.isOpen_range.isClosed_compl.mem_of_frequently_of_tendsto
          (hB.mono fun x hx h => C.notMem_range_liftB_of_mem_range_liftA hx.1 h hx.2.1) hπl
      exact (C.mem_range_liftB_of_notMem_range_liftA hz').1
    exact (hB₀ hz).not_ge (le_of_tendsto_of_tendsto_of_frequently hτl hTl
      (hB.mono fun x hx => hx.2.2))

end IsAdaptedTo

end BalancedDiagram

end Sutured
