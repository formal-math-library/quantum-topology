/-
The parts of the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndSheets
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayChart

/-!
# The parts of the surface of a disc

The surface of a holomorphic disc consists of points on the axes of the handles, of points on the
lines behind the pages, and of points in the pages at a distance from their edges. The zeros of a
normal section are on the surface or on the short orbit. We distinguish the rays of the handles, the
ends of the disc, the edges of the pages, and the rest of the pages.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.zero_cases`: the parts of the curve.
* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_notMem_closedBall`: late and early points of a disc
  are far from the basepoint.
* `SeibergWitten.HeegaardPlug.PlugField.eventually_page_mem_short`: points of the pages near the
  basepoint are near the short orbit.
-/

open Complex HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℝ}

/-- The lines behind the pages do not meet the handles inside of the first sphere. -/
theorem AlignedField.line_notMem_closedBall {A : Set M} {μ B : ℝ}
    (N : AlignedField F A H P ν ε δ μ B) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) {r : ℝ} (hr : r ≤ H.radius 0)
    (hrB : H.radius 0 < B) (i : Fin g ⊕ Fin g) : N.line j p ∉ N.handle i '' closedBall 0 r := by
  intro hi
  obtain ⟨y, hy, h3⟩ := image_mono (closedBall_subset_closedBall hr) hi
  obtain rfl | hij := eq_or_ne i j
  · exact N.line_notMem i p hp ⟨y, hy, h3⟩
  · exact disjoint_left.1 (N.disjoint hij) (.inl (h3 ▸ (N.handle i).map_source
      ((N.isScaled i).source_eq ▸ closedBall_subset_ball hrB hy))) (.inr ⟨p, hp, rfl⟩)

/-- In the pages the neighbourhoods of the basepoint are near the short orbit. -/
theorem PlugField.eventually_page_mem_short [CompactSpace M] (F : PlugField o ι a b c thin T L)
    (hT : 0 < T) : ∀ᶠ s in 𝓝 (c.symm 0), s ≠ c.symm 0 → ∀ t, (s, t) ∈ F.page.source →
      F.page (s, t) ∈ F.short.image F.short.radius := by
  obtain ⟨r, hr, h1⟩ := F.exists_forall_mem_short F.short.radius_pos le_rfl
  have h2 := Real.tendsto_exp_atBot.comp
    (F.tendsto_height.const_mul_atBot (r := 2 * π / T) (by positivity))
  refine eventually_nhdsWithin_iff.1 ((h2.eventually_lt_const hr).mono fun s hs t ht => h1 _ ?_)
  rwa [F.winding_page _ ht, norm_exp_time]

variable [RiemannSurface S] [Nonempty S] {K κ ℓ l a₀ a₁ b₁ t : ℝ}
  {q : ℂ → SymmetricProductSpace S g} {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- Late and early points of a disc are far from the basepoint. -/
theorem IsDiscPlan.exists_notMem_closedBall (hD : IsPlugDiagram a b c T)
    (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) : ∃ R : ℝ, ∀ ζ ∈ verticalStrip 0 1,
      R < |ζ.im| → ∀ s ∈ points (q ζ), s ∉ c.symm '' closedBall 0 1 := by
  have hc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))).isClosed
  have h1 {ς : ℝ} (hς : ς = 1 ∨ ς = -1) : ∃ R : ℝ, ∀ ζ ∈ verticalStrip 0 1, R < ς * ζ.im →
      ∀ s ∈ points (q ζ), s ∉ c.symm '' closedBall 0 1 := by
    obtain ⟨R₀, _, p, y₁, y₂, h1, -, -, h2⟩ := h.exists_sheets hς
    choose R hR using fun i => (h2 i).2 _ (hc.isOpen_compl.mem_nhds (h.collar (.inl i) (y₁ i) (by
      simpa using h.edge_mem_Ioc.1.trans_le h.edge_le)).2.2)
    obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
    refine ⟨max R₀ R', fun ζ hζ hR₁ s hs => ?_⟩
    obtain ⟨i, rfl⟩ := (h1 ζ hζ ((le_max_left _ _).trans_lt hR₁)).2 s hs
    exact hR i ζ hζ (((hR' ⟨i, rfl⟩).trans (le_max_right _ _)).trans_lt hR₁)
  obtain ⟨R, hR⟩ := h1 (.inl rfl)
  obtain ⟨R', hR'⟩ := h1 (.inr rfl)
  refine ⟨max R R', fun ζ hζ hR₁ => ?_⟩
  obtain h2 | h2 := abs_cases ζ.im <;> rw [h2.1] at hR₁
  · exact hR ζ hζ (by linarith [le_max_left R R'])
  · exact hR' ζ hζ (by linarith [le_max_right R R'])

namespace DiscSetting

variable (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t)
  (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)

include h

/-- The numbers of a handle with a long ray. -/
private theorem handle_numbers : 0 ≤ b₁ ∧ b₁ + l + 1 ≤ H.radius 0 ∧ H.radius 0 < D.size := by
  have h1 := h.add_le_tubeLength.trans (H.tubeLength_le_core.trans (H.le_radius 0 le_rfl))
  have h2 := H.strictMono_radius (show 0 < d + 1 by linarith [h.two_lt])
  exact ⟨by linarith [h.one_le, h.nine_le, h.add_le, h.lt], h1, by linarith [D.radius_le]⟩

/-- Points of the pages off the disc about the basepoint. -/
private theorem page_props {x : ℂ × S}
    (hx : ε - D.μ + (1 - 2 * ε + 2 * D.μ) * x.1.re ∈ Ioo ε (1 - ε)) (hxc : x.2 ≠ c.symm 0)
    (hxc' : x.2 ∉ c.symm '' closedBall 0 1) :
    let p := F.pageMap (narrowPoint ε D.μ x)
    |x.1.im| / 2 ≤ |p.1| ∧ ‖F.winding p.2‖ = 1 ∧
      ∀ i, p.2 ∉ D.field.handle i '' closedBall 0 b₁ := by
  intro p
  obtain ⟨h1, h2⟩ := F.mem_source_narrowPoint h.mem_Ioc ⟨hx, hxc⟩
  have h3 := F.height_eq_zero x.2 hxc'
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · have h4 : p.1 = (1 - 2 * ε + 2 * D.μ) * x.1.im := by
      have h5 : p.1 = (narrowPoint ε D.μ x).1.im - F.height x.2 := rfl
      rw [h5, h3]
      simp [narrowPoint]
    have h6 : 1 / 2 ≤ 1 - 2 * ε + 2 * D.μ := by linarith [h.mem_Ioc.2, D.pos]
    rw [h4, abs_mul, abs_of_pos (one_half_pos.trans_le h6), div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
  · refine (congrArg norm (F.winding_page _ h1)).trans ?_
    rw [h3, norm_exp]
    simp
  · have h4 := D.handle_numbers h
    obtain ⟨y, hy, h5⟩ := hi
    have h6 : p.2 ∈ (D.field.handle i).target := h5 ▸ (D.field.handle i).map_source
      ((D.field.isScaled i).source_eq ▸ closedBall_subset_ball (by linarith [h.nine_le]) hy)
    exact D.field.page_notMem D.pos D.page_notMem h1 h2 i (.inl h6)

variable (hμ : 4 * D.μ ≤ ℓ) {ℓ₁ : ℝ} (hℓ₁ : 4 * ℓ₁ ≤ ℓ)

include hμ hℓ₁

/-- Near the edges of the pages the surface is in the collars. -/
private theorem curve_mem_lineDomain (j : Fin g ⊕ Fin g) (s : ℝ) {t' : ℝ}
    (ht : t' ∈ Ioo (-ℓ₁) (D.field.delay j)) :
    (D.curve j (s, t'), t') ∈ lineDomain δ D.μ (-δ) (D.field.delay j) := by
  obtain h0 | h0 := le_or_gt 0 t'
  · exact (D.isDiscSection.isGuided.curve_mem j D.pos s ⟨h0, ht.2⟩).2
  have h1 := h.edge_mem_Ioc.1
  have h2 := h.mem_Ioc
  have hμ0 := D.pos
  have hκ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [h2.2]
  have h3 : ((D.μ - t' + s * I) / (1 - 2 * ε + 2 * D.μ : ℝ) : ℂ).re ∈ Ioo 0 ℓ := by
    rw [div_ofReal_re]
    have h4 : (D.μ - t' + s * I : ℂ).re = D.μ - t' := by simp
    rw [h4, mem_Ioo, div_lt_iff₀ hκ]
    refine ⟨div_pos (by linarith) hκ, ?_⟩
    nlinarith [ht.1, h2.2, mul_pos h1 hμ0]
  refine ⟨⟨by linarith [ht.1, h.edge_le], ht.2⟩, ?_⟩
  have h4 := (h.norm_le j _ h3).1
  rw [D.isDiscSection.curve_eq j s t' ⟨by linarith [ht.1], h0.le⟩]
  have h5 : δ * Real.exp (-2 * max t' 0 / D.μ) = δ := by simp [max_eq_right h0.le]
  exact h4.trans_lt (h5.symm ▸ half_lt_self (h1.trans_le h.edge_le))

/-- **The parts of the surface**: the axes, the lines, and the pages at a distance from their
edges. -/
private theorem surface_cases (h0 : 0 < ℓ₁) {p : ℝ × M} (hp : p ∈ D.surface) :
    (∃ j, ∃ r ∈ Icc 0 (D.handle.radius 0), D.field.handle j (spacePoint (r, 0)) = p.2) ∨
    (∃ j, ∃ t' ∈ Ioo (-ℓ₁) (D.field.delay j), D.field.line j (D.curve j (p.1, t'), t') = p.2) ∨
    ∃ x : ℂ × S, (x.1.re ∈ Icc (ℓ₁ / 2) (1 - ℓ₁ / 2) ∧
        ε - D.μ + (1 - 2 * ε + 2 * D.μ) * x.1.re ∈ Ioo ε (1 - ε)) ∧
      x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ x) = p := by
  have h1 := h.edge_mem_Ioc
  have h2 := h.mem_Ioc
  have hμ0 := D.pos
  have hδ : 0 < δ := h1.1.trans_le h.edge_le
  obtain (⟨ζ, hζ, s, hs, hsc, rfl⟩ | ⟨j, t', ht', h3⟩) | h3 := hp
  · have hline {t' : ℝ} (ht' : t' ∈ Ioc (-ℓ₁) 0) (hζt : ζ.re = ε - t' ∨ ζ.re = 1 - ε + t') :
        ∃ j, ∃ t' ∈ Ioo (-ℓ₁) (D.field.delay j),
          D.field.line j (D.curve j ((discMap F.height F.page (ζ, s)).1, t'), t') =
            (discMap F.height F.page (ζ, s)).2 := by
      have h3 (i : Fin g ⊕ Fin g) : t' < D.field.delay i :=
        ht'.2.trans_lt (D.field.delay_pos hμ0 (by linarith [h.two_lt]) i)
      obtain ⟨i, hi⟩ := D.isDiscSection.isGuided.exists_line_eq ⟨by linarith [ht'.1], ht'.2⟩
        ⟨by linarith [ht'.1, h.edge_le], by linarith [ht'.2]⟩
        (fun i => (D.curve_mem_lineDomain h hμ hℓ₁ i ζ.im ⟨ht'.1, h3 i⟩).2.trans_le
          (mul_exp_max_le hδ.le hμ0 _)) hζt hs
      exact ⟨i, t', ⟨ht'.1, h3 i⟩, by rw [hi]⟩
    by_cases h3 : ζ.re < ε + ℓ₁
    · exact .inr (.inl (hline (t' := ε - ζ.re) ⟨by linarith, by linarith [hζ.1]⟩ (.inl (by ring))))
    by_cases h4 : 1 - ε - ℓ₁ < ζ.re
    · exact .inr (.inl (hline (t' := ζ.re - 1 + ε) ⟨by linarith, by linarith [hζ.2]⟩
        (.inr (by ring))))
    have hκ : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [h2.2]
    refine .inr (.inr ⟨((ζ - (ε - D.μ : ℝ)) / (1 - 2 * ε + 2 * D.μ : ℝ), s), ⟨?_, ?_⟩, hs, hsc, ?_⟩)
    · dsimp only
      rw [div_ofReal_re, sub_re, ofReal_re, mem_Icc, le_div_iff₀ hκ, div_le_iff₀ hκ]
      have h5 : ℓ₁ / 2 * (1 - 2 * ε + 2 * D.μ) ≤ ℓ₁ / 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [h1.2, h2.1]) (half_pos h0).le
      constructor <;> linarith
    · dsimp only
      rw [div_ofReal_re, sub_re, ofReal_re, mul_div_cancel₀ _ hκ.ne', add_sub_cancel]
      exact ⟨by linarith, by linarith⟩
    · rw [narrowPoint, mul_div_cancel₀ _ (ofReal_ne_zero.2 hκ.ne'), add_sub_cancel]
      rfl
  · exact .inr (.inl ⟨j, t', ⟨by linarith [ht'.1], ht'.2⟩, h3⟩)
  · exact .inl h3

/-- **The parts of the curve**: a zero of the section is on the short orbit, on a ray, near an end,
near an edge, or in a page at a distance from its edges. -/
theorem zero_cases (h0 : 0 < ℓ₁) {R₀ R₂ : ℝ} (hR : 2 * R₀ ≤ R₂)
    (hR₂ : ∀ ζ ∈ verticalStrip 0 1, R₂ < |ζ.im| → ∀ s ∈ points (q ζ), s ∉ c.symm '' closedBall 0 1)
    {p : ℝ × M} (hp : p ∈ D.region) (hσ : D.σ p.1 p.2 = 0)
    (hi : ∀ i, p.2 ∉ D.field.handle i '' closedBall 0 (a₀ + l)) :
    (∃ s, F.short (s, 0) = p.2) ∨
    (∃ j, ∃ r ∈ Ioo (a₀ + l) (b₁ + 1), D.field.handle j (spacePoint (r, 0)) = p.2) ∨
    (p ∈ D.surface ∧ R₀ < |p.1| ∧ ‖F.winding p.2‖ = 1 ∧
      ∀ i, p.2 ∉ D.field.handle i '' closedBall 0 b₁) ∨
    (|p.1| ≤ R₀ ∧ ∃ j,
      (∃ t' ∈ Ioo (-ℓ₁) (D.field.delay j), D.field.line j (D.curve j (p.1, t'), t') = p.2) ∨
        ∃ r ∈ Ioc b₁ (H.radius 0), D.field.handle j (spacePoint (r, 0)) = p.2) ∨
    ∃ x : ℂ × S, (x.1.re ∈ Icc (ℓ₁ / 2) (1 - ℓ₁ / 2) ∧ |x.1.im| ≤ R₂ ∧
        ε - D.μ + (1 - 2 * ε + 2 * D.μ) * x.1.re ∈ Ioo ε (1 - ε)) ∧
      x.2 ∈ points (q x.1) ∧ x.2 ≠ c.symm 0 ∧ F.pageMap (narrowPoint ε D.μ x) = p := by
  by_cases hw : F.winding p.2 = 0
  · obtain ⟨s, hs⟩ := (F.winding_eq_zero_iff _).1 hw
    exact .inl ⟨s, hs.symm⟩
  have hps : p ∈ D.surface := (D.isDiscSection.eq_zero_iff p (D.region_subset hp) hw).1 hσ
  obtain ⟨hb₁, hlb, hB⟩ := D.handle_numbers h
  have hrad : D.handle.radius = H.radius := D.isRaised.radius_eq
  have hδ : 0 < δ := h.edge_mem_Ioc.1.trans_le h.edge_le
  have hl := h.nine_le
  refine .inr ?_
  obtain ⟨j, r, hr, hj⟩ | ⟨j, t', ht', hj⟩ | ⟨x, ⟨hx, hxμ⟩, hxq, hxc, rfl⟩ :=
    D.surface_cases h hμ hℓ₁ h0 hps
  · rw [hrad] at hr
    have h1 : a₀ + l < r := by
      by_contra h1
      refine hi j ⟨spacePoint (r, 0), ?_, hj⟩
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by linarith [h.one_le]),
        norm_spacePoint_sq]
      have h2 : r ^ 2 ≤ (a₀ + l) ^ 2 := pow_le_pow_left₀ hr.1 (not_lt.1 h1) 2
      simpa using h2
    obtain h2 | h2 := lt_or_ge r (b₁ + 1)
    · exact .inl ⟨j, r, ⟨h1, h2⟩, hj⟩
    obtain h3 | h3 := lt_or_ge R₀ |p.1|
    · refine .inr (.inl ⟨hps, h3, ?_, fun i => ?_⟩) <;> rw [← hj]
      · exact D.field.norm_winding_axis hδ ⟨by linarith, by linarith [hr.2]⟩
      · exact D.field.axis_notMem j (by linarith) (hr.2.trans_lt hB) i
    · exact .inr (.inr (.inl ⟨h3, j, .inr ⟨r, ⟨by linarith, hr.2⟩, hj⟩⟩))
  · obtain h3 | h3 := lt_or_ge R₀ |p.1|
    · have h4 := D.curve_mem_lineDomain h hμ hℓ₁ j p.1 ht'
      refine .inr (.inl ⟨hps, h3, ?_, fun i => ?_⟩) <;> rw [← hj]
      · exact D.field.norm_winding_line D.pos h4
      · exact D.field.line_notMem_closedBall h4 (by rw [hrad]; linarith) (by rw [hrad]; exact hB) i
    · exact .inr (.inr (.inl ⟨h3, j, .inl ⟨t', ht', hj⟩⟩))
  · obtain h3 | h3 := lt_or_ge R₂ |x.1.im|
    · obtain ⟨h4, h5, h6⟩ := D.page_props h hxμ hxc
        (hR₂ x.1 ⟨by linarith [hx.1], by linarith [hx.2]⟩ h3 _ hxq)
      exact .inr (.inl ⟨hps, by linarith, h5, h6⟩)
    · exact .inr (.inr (.inr ⟨x, ⟨hx, h3, hxμ⟩, hxq, hxc, rfl⟩))

end DiscSetting

end SeibergWitten.HeegaardPlug
