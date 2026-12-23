/-
Tubes around the coupons of a ribbon diagram and the bands of their tails.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.FrontTube
import Canon.Lemmas.RibbonGraph.Tail.Chart
import Canon.Lemmas.RibbonGraph.TailExists.DescentSquares
import Canon.Lemmas.RibbonGraph.TailExists.Setup

/-!
# Tubes along tails

For a clear system of descending tails whose bands are disjoint and miss the squares of the
coupons below their bases, the front tubes of the charts around the squares and the bands, cut
off above the bottom face, are embedded in the open cube, pairwise disjoint, and meet no other
square and the ribbons only near the legs of their own coupon.

## Main definitions

* `RibbonGraphB.Diagram.Tail.pushRegion`: the square and the band down to a height above the face.
* `RibbonGraphB.Diagram.TailSystem.pushTube`: a neighbourhood of that region in tube coordinates.
* `RibbonGraphB.Diagram.TailSystem.IsTubeRadius`: a radius for which the tubes are embedded and
  disjoint.

## Main results

* `RibbonGraphB.Diagram.TailSystem.exists_isTubeRadius`: small radii are such radii, and the
  ribbons in the tubes are then near the legs.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} (T : D.Tail c)

/-- The square of the coupon with the band of the tail down to half the margin above the bottom
face, in the coordinates of the chart. -/
def pushRegion : Set (ℝ × ℝ) :=
  unitSquare ∪
    Icc (T.column - T.halfWidth) (T.column + T.halfWidth) ×ˢ Icc (T.margin / 2 - T.depth) 0

/-- The region of the push is compact. -/
theorem isCompact_pushRegion : IsCompact T.pushRegion :=
  (isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)

/-- The region of the push lies in the square and the band. -/
theorem pushRegion_subset : T.pushRegion ⊆ unitSquare ∪ T.band :=
  union_subset_union_right _ (prod_mono subset_rfl
    (Icc_subset_Icc (by linarith [T.margin_pos]) le_rfl))

/-- A point of the region of the push is a point of the square or a point of the band below the
bottom base, above the lower edge. -/
theorem mem_square_or_of_mem_pushRegion {q : ℝ × ℝ} (hq : q ∈ T.pushRegion) :
    q ∈ unitSquare ∨ q ∈ T.band ∧ q.2 < 0 ∧ -T.depth < q.2 := by
  rcases hq with hq | hq
  · exact Or.inl hq
  by_cases h : 0 ≤ q.2
  · refine Or.inl ⟨⟨?_, ?_⟩, h, by linarith [hq.2.2]⟩
    · linarith [hq.1.1, T.column_pos]
    · linarith [hq.1.2, T.column_lt]
  · exact Or.inr ⟨⟨hq.1, by linarith [hq.2.1, T.margin_pos], hq.2.2⟩, not_le.1 h,
      by linarith [hq.2.1, T.margin_pos]⟩

/-- Near the square the chart is the square of the coupon. -/
theorem chart_eventuallyEq {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.chart =ᶠ[𝓝 q] D.plaque c := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (show -T.margin < q.2 by linarith [hq.2.1, T.margin_pos])] with p hp using T.chart_eq p hp

/-- On the region of the push the height of the chart grows, if the tail descends. -/
theorem fderiv_chart_up (hmono : T.IsMonotone) {q : ℝ × ℝ} (hq : q ∈ T.pushRegion) :
    0 < (fderiv ℝ T.chart q (0, 1)).2.2 := by
  rcases T.mem_square_or_of_mem_pushRegion hq with h | h
  · rw [(T.chart_eventuallyEq h).fderiv_eq]
    exact D.plaque_upward c q h
  · exact hmono q h.1

/-- The chart is immersed on the region of the push. -/
theorem fderiv_chart_injective {q : ℝ × ℝ} (hq : q ∈ T.pushRegion) :
    Function.Injective (fderiv ℝ T.chart q) :=
  T.chart_immersion q (T.pushRegion_subset hq)

/-- The chart carries the region of the push into the open cube. -/
theorem chart_mem_openCube_of_pushRegion {q : ℝ × ℝ} (hq : q ∈ T.pushRegion) :
    T.chart q ∈ openCube := by
  rcases T.mem_square_or_of_mem_pushRegion hq with h | h
  · rw [T.chart_eq_plaque h]
    exact D.plaque_mem_openCube c q h
  · exact T.chart_mem_openCube q h.1 h.2.2

end Tail

namespace TailSystem

variable (τ : D.TailSystem)

/-- The neighbourhood of radius `η` of the region of the push, in the coordinates of the front
tube of the chart. -/
def pushTube (η : ℝ) (c : Fin D.graph.coupons) : Set (ℝ × ℝ × ℝ) :=
  Metric.thickening η ({0} ×ˢ (τ c).pushRegion)

/-- The radius `η` makes the front tubes of the charts around the regions of the push embedded,
upward and orientation keeping in the open cube, pairwise disjoint, and disjoint from the
squares of the other coupons. -/
structure IsTubeRadius (η : ℝ) : Prop where
  pos : 0 < η
  injOn : ∀ c, InjOn (frontTube (τ c).chart) (τ.pushTube η c)
  mem_openCube : ∀ c, ∀ v ∈ τ.pushTube η c, frontTube (τ c).chart v ∈ openCube
  upward : ∀ c, ∀ v ∈ τ.pushTube η c, 0 < (fderiv ℝ (frontTube (τ c).chart) v (0, 0, 1)).2.2
  det_pos : ∀ c, ∀ v ∈ τ.pushTube η c,
    0 < det3 (fderiv ℝ (frontTube (τ c).chart) v (1, 0, 0))
      (fderiv ℝ (frontTube (τ c).chart) v (0, 1, 0)) (fderiv ℝ (frontTube (τ c).chart) v (0, 0, 1))
  disjoint : ∀ c c', c ≠ c' → Disjoint (frontTube (τ c).chart '' τ.pushTube η c)
    (frontTube (τ c').chart '' τ.pushTube η c')
  plaque_notMem : ∀ c c', c ≠ c' → ∀ q ∈ unitSquare,
    D.plaque c' q ∉ frontTube (τ c).chart '' τ.pushTube η c

variable {τ}

/-- The point over a point of the region of the push lies in the tube. -/
theorem mem_pushTube {η : ℝ} (hη : 0 < η) {c : Fin D.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ (τ c).pushRegion) : ((0 : ℝ), q) ∈ τ.pushTube η c :=
  Metric.self_subset_thickening hη _ ⟨rfl, hq⟩

/-- A smaller radius is a radius as well. -/
theorem IsTubeRadius.mono {η η' : ℝ} (h : τ.IsTubeRadius η) (h0 : 0 < η') (hle : η' ≤ η) :
    τ.IsTubeRadius η' :=
  have hs : ∀ c, τ.pushTube η' c ⊆ τ.pushTube η c := fun _ => Metric.thickening_mono hle _
  { pos := h0
    injOn := fun c => (h.injOn c).mono (hs c)
    mem_openCube := fun c v hv => h.mem_openCube c v (hs c hv)
    upward := fun c v hv => h.upward c v (hs c hv)
    det_pos := fun c v hv => h.det_pos c v (hs c hv)
    disjoint := fun c c' hne => (h.disjoint c c' hne).mono (image_mono (hs c)) (image_mono (hs c'))
    plaque_notMem := fun c c' hne q hq hm => h.plaque_notMem c c' hne q hq (image_mono (hs c) hm) }

/-- The images of the regions of the push of two coupons are disjoint. -/
theorem disjoint_image_pushRegion
    (hoff : ∀ c c', ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ D.plaque c' '' unitSquare)
    (hband : ∀ c c', c ≠ c' →
      Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' (τ c').band))
    {c c' : Fin D.graph.coupons} (hne : c ≠ c') :
    Disjoint ((τ c).chart '' (τ c).pushRegion) ((τ c').chart '' (τ c').pushRegion) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', he⟩
  rcases (τ c).mem_square_or_of_mem_pushRegion hq with h | h <;>
    rcases (τ c').mem_square_or_of_mem_pushRegion hq' with h' | h'
  · rw [(τ c).chart_eq_plaque h, (τ c').chart_eq_plaque h'] at he
    exact hne (D.plaque_injective c' c q' q h' h he).1.symm
  · rw [(τ c).chart_eq_plaque h] at he
    exact hoff c' c q' h'.1 h'.2.1 ⟨q, h, he.symm⟩
  · rw [(τ c').chart_eq_plaque h'] at he
    exact hoff c c' q h.1 h.2.1 ⟨q', h', he⟩
  · exact Set.disjoint_left.1 (hband c c' hne) ⟨q, h.1, rfl⟩ ⟨q', h'.1, he⟩

/-- The chart of a coupon is injective on the region of the push. -/
theorem injOn_pushRegion (hτ : τ.IsClear)
    (hoff : ∀ c c', ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ D.plaque c' '' unitSquare)
    (c : Fin D.graph.coupons) : InjOn (τ c).chart (τ c).pushRegion := by
  intro q hq q' hq' he
  rcases (τ c).mem_square_or_of_mem_pushRegion hq with h | h <;>
    rcases (τ c).mem_square_or_of_mem_pushRegion hq' with h' | h'
  · rw [(τ c).chart_eq_plaque h, (τ c).chart_eq_plaque h'] at he
    exact (D.plaque_injective c c q q' h h' he).2
  · rw [(τ c).chart_eq_plaque h] at he
    exact absurd ⟨q, h, he⟩ (hoff c c q' h'.1 h'.2.1)
  · rw [(τ c).chart_eq_plaque h'] at he
    exact absurd ⟨q', h', he.symm⟩ (hoff c c q h.1 h.2.1)
  · exact hτ.injOn c (Or.inr h.1) (Or.inr h'.1) he

/-- **Tubes along tails exist.** For a clear system of descending tails with disjoint bands that
miss the squares below their bases, and every positive `ρ`, there is a radius of the tubes such
that a point of a ribbon in the tube of a coupon has a parameter within `ρ` of an end attached to
that coupon. -/
theorem exists_isTubeRadius (hτ : τ.IsClear) (hmono : ∀ c, (τ c).IsMonotone)
    (hband : ∀ c c', c ≠ c' →
      Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' (τ c').band))
    (hoff : ∀ c c', ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ D.plaque c' '' unitSquare)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η, τ.IsTubeRadius η ∧ ∀ c r, ∀ s ∈ Icc (0 : ℝ) 1,
      D.strand r s ∈ frontTube (τ c).chart '' τ.pushTube η c →
        ∃ e top, (r, e) ∈ D.graph.legs c top ∧ |s - level e| < ρ := by
  classical
  set K : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) := fun c => (τ c).chart '' (τ c).pushRegion with hK
  have hKc : ∀ c, IsCompact (K c) := fun c =>
    (τ c).isCompact_pushRegion.image (τ c).chart_contDiff.continuous
  -- what the tube of a coupon has to avoid
  set bad : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) := fun c =>
    (⋃ c' ∈ {c' | c' ≠ c}, D.plaque c' '' unitSquare) ∪
      ⋃ r, D.strand r '' (Icc 0 1 ∩ ⋂ e ∈ {e | ∃ top, (r, e) ∈ D.graph.legs c top},
        {s | ρ ≤ |s - level e|}) with hbad
  have hbadc : ∀ c, IsCompact (bad c) := fun c => by
    refine ((Set.toFinite _).isCompact_biUnion fun c' _ =>
      ((isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c').continuous)).union
      (isCompact_iUnion fun r => IsCompact.image ?_ (D.strand_contDiff r).continuous)
    exact isCompact_Icc.inter_right (isClosed_biInter fun e _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hKbad : ∀ c, Disjoint (K c) (bad c) := by
    intro c
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ (h | h)
    · obtain ⟨c', hc', q', hq', he⟩ := mem_iUnion₂.1 h
      rcases (τ c).mem_square_or_of_mem_pushRegion hq with h1 | h1
      · rw [(τ c).chart_eq_plaque h1] at he
        exact hc' (D.plaque_injective c' c q' q hq' h1 he).1
      · exact hoff c c' q h1.1 h1.2.1 ⟨q', hq', he⟩
    · obtain ⟨r, s, ⟨hs, hfar⟩, he⟩ := mem_iUnion.1 h
      rcases (τ c).mem_square_or_of_mem_pushRegion hq with h1 | h1
      · rw [(τ c).chart_eq_plaque h1] at he
        obtain ⟨e, top, hl, hse, -⟩ := D.strand_plaque r c s q hs h1 he
        have := mem_iInter₂.1 hfar e ⟨top, hl⟩
        simp only [mem_ofPred_eq, hse, sub_self, abs_zero] at this
        linarith
      · exact hτ.strand_notMem c r s hs ⟨q, h1.1, he.symm⟩
  -- disjoint open neighbourhoods
  have hsep : ∀ c, ∃ δ > 0, ∀ c', c ≠ c' →
      Disjoint (Metric.thickening δ (K c)) (Metric.thickening δ (K c')) := fun c => by
    obtain ⟨δ, hδ, h⟩ := TailExists.exists_pos_forall_finite (ι := Fin D.graph.coupons)
      (P := fun c' δ => c ≠ c' → Disjoint (Metric.thickening δ (K c)) (Metric.thickening δ (K c')))
      (fun c' => by
        by_cases hne : c = c'
        · exact ⟨1, one_pos, fun _ _ _ h => absurd hne h⟩
        · obtain ⟨δ, hδ, h⟩ := (disjoint_image_pushRegion hoff hband hne).exists_thickenings
            (hKc c) (hKc c').isClosed
          exact ⟨δ, hδ, fun δ' _ hle _ => h.mono (Metric.thickening_mono hle _)
            (Metric.thickening_mono hle _)⟩)
    exact ⟨δ, hδ, fun c' hne => h c' δ hδ le_rfl hne⟩
  choose δ hδ hδd using hsep
  have hex : ∀ c, ∃ η > 0, InjOn (frontTube (τ c).chart) (τ.pushTube η c) ∧
      ∀ v ∈ τ.pushTube η c, frontTube (τ c).chart v ∈
          openCube ∩ (⋂ c', Metric.thickening (δ c') (K c)) ∩ (bad c)ᶜ ∧
        0 < (fderiv ℝ (frontTube (τ c).chart) v (0, 0, 1)).2.2 ∧
        0 < det3 (fderiv ℝ (frontTube (τ c).chart) v (1, 0, 0))
          (fderiv ℝ (frontTube (τ c).chart) v (0, 1, 0))
          (fderiv ℝ (frontTube (τ c).chart) v (0, 0, 1)) := fun c =>
    exists_frontTube_radius (τ c).chart_contDiff (τ c).isCompact_pushRegion
      (fun q hq => (τ c).fderiv_chart_injective hq)
      (fun q hq => (τ c).fderiv_chart_up (hmono c) hq) (injOn_pushRegion hτ hoff c)
      ((TailExists.isOpen_openCube'.inter
        (isOpen_iInter_of_finite fun _ => Metric.isOpen_thickening)).inter
        (hbadc c).isClosed.isOpen_compl)
      fun q hq => ⟨⟨(τ c).chart_mem_openCube_of_pushRegion hq,
        mem_iInter.2 fun c' => Metric.self_subset_thickening (hδ c') _ ⟨q, hq, rfl⟩⟩,
        fun hb => Set.disjoint_left.1 (hKbad c) ⟨q, hq, rfl⟩ hb⟩
  choose η hη hinj hprop using hex
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ c, η₀ ≤ η c := by
    obtain ⟨η₀, hη₀, h⟩ := TailExists.exists_pos_forall_finite (ι := Fin D.graph.coupons)
      (P := fun c η' => η' ≤ η c) (fun c => ⟨η c, hη c, fun _ _ hle => hle⟩)
    exact ⟨η₀, hη₀, fun c => h c η₀ hη₀ le_rfl⟩
  have hs : ∀ c, τ.pushTube η₀ c ⊆ τ.pushTube (η c) c := fun c =>
    Metric.thickening_mono (hle c) _
  refine ⟨η₀, ⟨hη₀, fun c => (hinj c).mono (hs c), fun c v hv => (hprop c v (hs c hv)).1.1.1,
    fun c v hv => (hprop c v (hs c hv)).2.1, fun c v hv => (hprop c v (hs c hv)).2.2,
    fun c c' hne => ?_, fun c c' hne q hq hm => ?_⟩, fun c r s hs' hm => ?_⟩
  · refine (hδd c c' hne).mono ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩
    · exact mem_iInter.1 (hprop c v (hs c hv)).1.1.2 c
    · exact mem_iInter.1 (hprop c' v (hs c' hv)).1.1.2 c
  · obtain ⟨v, hv, he⟩ := hm
    exact (hprop c v (hs c hv)).1.2
      (Or.inl (mem_iUnion₂.2 ⟨c', hne.symm, q, hq, he.symm⟩))
  · obtain ⟨v, hv, he⟩ := hm
    by_contra hno
    push Not at hno
    exact (hprop c v (hs c hv)).1.2 (Or.inr (mem_iUnion.2 ⟨r, s, ⟨hs', mem_iInter₂.2 fun e he' =>
      he'.elim fun top hl => hno e top hl⟩, he.symm⟩))

end TailSystem

end Diagram

end RibbonGraphB

end
