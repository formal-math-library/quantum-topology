/-
A diagram over a surface near a straight level.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.Section

/-!
# A diagram near a straight level

The levels near a regular level are regular and those near a straight level are straight. At the
heights close to a straight level the diagram consists of vertical segments over the points of
the boundary at that level, and no coupon reaches these heights.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsRegularLevel.eventually`,
  `RibbonGraphB.SurfaceDiagram.IsStraightLevel.eventually`: nearby levels.
* `RibbonGraphB.SurfaceDiagram.IsStraightLevel.exists_window`: the figure near a straight level.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

/-- The stretching of a slab is injective on the points of figures. -/
theorem SurfaceFigure.mem_mapSpace_slabMap_iff {a b : ℝ} (hab : a < b) (T : SurfaceFigure M C)
    (z : (M × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (slabMap a b z.1, slabDeriv a b z.2.1, slabDeriv a b z.2.2.1, z.2.2.2) ∈
      (T.mapSpace (slabMap a b)).1 ↔ z ∈ T.1 := by
  simp only [SurfaceFigure.mapSpace, mem_image, spaceMapDeriv_slabMap]
  refine ⟨fun ⟨w, hw, e⟩ => ?_, fun hz => ⟨z, hz, rfl⟩⟩
  simp only [Prod.mk.injEq] at e
  obtain rfl : w = z := Prod.ext (slabMap_injective hab e.1) (Prod.ext
    (slabDeriv_injective hab e.2.1) (Prod.ext (slabDeriv_injective hab e.2.2.1) e.2.2.2))
  exact hw

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

variable {S : SurfaceDiagram U A B} {t : ℝ}

/-- A continuous height that avoids `t` on a compact set avoids the levels near `t` there. -/
theorem eventually_forall_ne_of_isCompact {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {K : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, f x ≠ t) :
    ∀ᶠ t' in 𝓝 t, ∀ x ∈ K, f x ≠ t' := by
  filter_upwards [(hK.image hf).isClosed.isOpen_compl.mem_nhds
    (show t ∈ (f '' K)ᶜ from fun ⟨x, hx, e⟩ => h x hx e)] with t' ht' x hx e
  exact ht' ⟨x, hx, e⟩

/-- **The levels near a regular level are regular.** -/
theorem IsRegularLevel.eventually (h : S.IsRegularLevel t) :
    ∀ᶠ t' in 𝓝 t, S.IsRegularLevel t' := by
  have h1 : ∀ᶠ t' in 𝓝 t, ∀ c, ∀ q ∈ unitSquare, (S.plaque c q).2 ≠ t' :=
    Filter.eventually_all.2 fun c => eventually_forall_ne_of_isCompact
      (S.plaque_contMDiff c).2.continuous (isCompact_Icc.prod isCompact_Icc) (h.avoid c)
  have h2 : ∀ᶠ t' in 𝓝 t, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1 ∩ {s | S.speed r s = 0},
      (S.strand r s).2 ≠ t' :=
    Filter.eventually_all.2 fun r => eventually_forall_ne_of_isCompact
      (S.strand_contMDiff r).2.continuous
      (isCompact_Icc.inter_right (isClosed_eq (S.continuous_speed r) continuous_const))
      fun s hs he => h.speed_ne r s hs.1 he hs.2
  filter_upwards [h1, h2] with t' ha hs
  exact ⟨ha, fun r s hsI he h0 => hs r s ⟨hsI, h0⟩ he⟩

/-- **The levels near a straight level are straight.** -/
theorem IsStraightLevel.eventually (h : S.IsStraightLevel t) :
    ∀ᶠ t' in 𝓝 t, S.IsStraightLevel t' := by
  set G : Fin S.graph.ribbons → ℝ → M × ℝ × ℝ := fun r y =>
    ((S.strand r y).1, (S.framing r y).1, (S.framing r y).2.1) with hG
  set O : Fin S.graph.ribbons → Set ℝ := fun r =>
    {s | ∀ᶠ y in 𝓝 s, y ∈ Icc (0 : ℝ) 1 → ∀ᶠ z in 𝓝[Icc 0 1] y, G r z = G r y} with hO
  have hev : ∀ᶠ t' in 𝓝 t, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1 \ O r, (S.strand r s).2 ≠ t' := by
    refine Filter.eventually_all.2 fun r => eventually_forall_ne_of_isCompact
      (S.strand_contMDiff r).2.continuous (isCompact_Icc.diff isOpen_setOfPred_eventually_nhds)
      fun s hs he => hs.2 ?_
    have h1 : ∀ᶠ y in 𝓝 s, y ∈ Icc (0 : ℝ) 1 → G r y = G r s :=
      (eventually_nhdsWithin_iff.1 (h.straight r s hs.1 he)).mono fun y hy hyI => by
        obtain ⟨e1, e2, e3⟩ := hy hyI
        simp [hG, e1, e2, e3]
    filter_upwards [h1, eventually_eventually_nhds.2 h1] with y hy hy' hyI
    exact eventually_nhdsWithin_iff.2 (hy'.mono fun z hz hzI => (hz hzI).trans (hy hyI).symm)
  filter_upwards [hev, h.toIsRegularLevel.eventually] with t' ht' hreg
  refine ⟨hreg, fun r s hs he => ?_⟩
  have hsO : s ∈ O r := by
    by_contra hn
    exact ht' r s ⟨hs, hn⟩ he
  exact (hsO.self_of_nhds hs).mono fun z hz => by
    simp only [hG, Prod.mk.injEq] at hz
    exact hz

/-- At a straight level in `(0, 1)` a slab ends on either side. -/
theorem IsStraightLevel.isSlab (h : S.IsStraightLevel t) (ht : t ∈ Ioo (0 : ℝ) 1) :
    S.IsSlab 0 t ∧ S.IsSlab t 1 :=
  ⟨⟨S.isStraightLevel_level false, h, le_rfl, ht.2.le, ht.1⟩,
    ⟨h, S.isStraightLevel_level true, ht.1.le, le_rfl, ht.2⟩⟩

/-- **The figure near a straight level** consists of vertical segments over the boundary at the
level, and no coupon comes near the level. -/
theorem IsStraightLevel.exists_window (h : S.IsStraightLevel t) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ η > 0, 0 < t - η ∧ t + η < 1 ∧
      (∀ z, z.1.2 ∈ Icc (t - η) (t + η) → (z ∈ S.figure.1 ↔
        z ∈ ((S.levelBoundary h).segments (Icc (t - η) (t + η))).1)) ∧
      ∀ w ∈ S.figure.2, ∀ q, (w.1 q).2 ∉ Icc (t - η) (t + η) := by
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨h₀, h₁⟩ := h.isSlab ⟨ht0, ht1⟩
  obtain ⟨d₀, hd₀, hd₀', hend₀, -⟩ := (S.slab h₀).exists_end_collar
  obtain ⟨d₁, hd₁, hd₁', hend₁, -⟩ := (S.slab h₁).exists_end_collar
  obtain ⟨ρ, hρ, hav⟩ := Metric.eventually_nhds_iff.1 h.toIsRegularLevel.eventually
  set η : ℝ := min (min (t * d₀) ((1 - t) * d₁)) (ρ / 2) with hη
  have hη0 : 0 < η := lt_min (lt_min (mul_pos ht0 hd₀) (mul_pos (sub_pos.2 ht1) hd₁)) (half_pos hρ)
  have hηa : η ≤ t * d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηb : η ≤ (1 - t) * d₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hlo : 0 < t - η := by nlinarith
  have hhi : t + η < 1 := by nlinarith
  refine ⟨η, hη0, hlo, hhi, fun z hz => ?_, fun w hw q hq => ?_⟩
  · have key : ∀ {a b : ℝ} (hab : S.IsSlab a b) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C),
        z.1.2 ∈ Icc a b →
        ((slabMap a b z.1, slabDeriv a b z.2.1, slabDeriv a b z.2.2.1, z.2.2.2) ∈
          (S.slab hab).figure.1 ↔
            (slabMap a b z.1, slabDeriv a b z.2.1, slabDeriv a b z.2.2.1, z.2.2.2) ∈
              X.cylinder.1) →
        (z ∈ S.figure.1 ↔ z ∈ (X.segments (Icc (t - η) (t + η))).1) := by
      intro a b hab X hzab hiff
      have e : X.cylinder = (X.segments (Icc a b)).mapSpace (slabMap a b) := by
        rw [X.cylinder_eq_segments]
        refine Eq.symm ((X.segments_across_height (φ := fun s => (s - a) / (b - a)) (by fun_prop)
          fun s _ => by simp [sub_pos.2 hab.lt]).trans ?_)
        congr 1
        rw [ContinuousOn.image_Icc_of_monotoneOn hab.lt.le (by fun_prop)
          (Monotone.monotoneOn (fun u v huv => div_le_div_of_nonneg_right (by linarith)
            (sub_pos.2 hab.lt).le) _)]
        simp [(sub_pos.2 hab.lt).ne']
      rw [figure_slab, SurfaceFigure.mem_mapSpace_slabMap_iff hab.lt, e,
        SurfaceFigure.mem_mapSpace_slabMap_iff hab.lt] at hiff
      refine Iff.trans (Iff.trans ?_ hiff) ?_
      · exact ⟨fun hz' => ⟨hz', mem_univ _, hzab⟩, And.left⟩
      · constructor
        · rintro ⟨x, hx, s, -, u, hu, y, hy, w, rfl⟩
          exact ⟨x, hx, s, hz, u, hu, y, hy, w, rfl⟩
        · rintro ⟨x, hx, s, -, u, hu, y, hy, w, rfl⟩
          exact ⟨x, hx, s, hzab, u, hu, y, hy, w, rfl⟩
    rcases le_total z.1.2 t with hzt | hzt
    · refine key h₀ _ ⟨by linarith [hz.1], hzt⟩ (hend₀ true _ ?_)
      show |(z.1.2 - 0) / (t - 0) - level true| ≤ d₀
      simp only [level, if_true, sub_zero]
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ ht0]; nlinarith [hz.1]
      · rw [sub_le_iff_le_add, div_le_iff₀ ht0]; nlinarith
    · refine key h₁ _ ⟨hzt, by linarith [hz.2]⟩ (hend₁ false _ ?_)
      show |(z.1.2 - t) / (1 - t) - level false| ≤ d₁
      have h1t : 0 < 1 - t := sub_pos.2 ht1
      simp only [level, Bool.false_eq_true, if_false, sub_zero]
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ h1t]; nlinarith
      · rw [div_le_iff₀ h1t]; nlinarith [hz.2]
  · obtain ⟨c, rfl⟩ := hw
    refine (hav (y := (S.plaque c q).2) ?_).avoid c q q.2 rfl
    rw [Real.dist_eq]
    have hηρ : η ≤ ρ / 2 := min_le_right _ _
    have h1 : t - η ≤ (S.plaque c q).2 := hq.1
    have h2 : (S.plaque c q).2 ≤ t + η := hq.2
    exact abs_lt.2 ⟨by linarith, by linarith⟩

end SurfaceDiagram

end RibbonGraphB

end
