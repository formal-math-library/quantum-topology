/-
The zeros near the short orbit of a plug lie on known pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EmptyTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeZeros

/-!
# Pages near the short orbit

Let the zeros of solutions for larger and larger multiples of the field of a plug tend to known
pages outside the plug and over the surface. If near the short orbit there are no others, neither
close to it nor at early and at late times, then there are no others at all.

## Main results

* `SeibergWitten.HeegaardPlug.HasFieldLimit.eventually_notMem_of_mem_pages`: zeros on the pages.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.eventually_notMem_of_isolated`: zeros near the short
  orbit.
* `SeibergWitten.HeegaardPlug.HasFieldLimit.eventually_notMem_of_plane`: the case of one page.
-/

open Complex Filter FloerAnalysis HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {ε : ℝ}

namespace PlugField

variable (F ε) in
/-- The points outside the plug, and the points of the open pages over the surface. -/
def pages : Set M :=
  F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)} ∪
    F.page '' {q | q.1 ≠ c.symm 0 ∧ q.2 ∈ Ioo (1 + ε) (2 - ε)}

theorem isOpen_pages [T1Space S] (hε : 0 ≤ ε) : IsOpen (F.pages ε) := by
  refine (F.back.isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_snd)
    fun q hq => ?_).union (F.page.isOpen_image_of_subset_source ((isOpen_ne.preimage
      continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)) fun q hq => ?_)
  · rw [F.back_source]
    exact ⟨⟨by linarith [hq.1], hq.2⟩, fun h => absurd hq.1 (not_lt.2 h)⟩
  · exact F.mem_page_source_of_mem_Ioo hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩

/-- Points on the closed pages are on the open pages. -/
theorem mem_pages_of_mem_slab (hT : 6 < T) {s₀ : ℝ} (hε : ε < s₀) (hs₀ : 0 < s₀) {x : M}
    (hx : x ∈ F.slab (11 / 4) (13 / 4) ∪ F.slab (1 + s₀) (2 - s₀)) (h0 : F.winding x ≠ 0) :
    x ∈ F.pages ε := by
  obtain hx | hx := hx
  · obtain ⟨q, -, hq, rfl⟩ := F.exists_back_eq hT (by norm_num) (by linarith) hx h0
    exact .inl (mem_image_of_mem _ ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  · obtain ⟨q, hq', hq, rfl⟩ := F.exists_page_eq hT (by linarith) (by linarith) hx h0
    rw [F.page_source] at hq'
    exact .inr (mem_image_of_mem _ ⟨hq'.1, by linarith [hq.1], by linarith [hq.2]⟩)

end PlugField

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [RiemannSurface S]
  {A : Set M} {D : ℝ} {P : PathSequence o} {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞}
  (h : IsFieldSequence F A ε D P) (hL : HasFieldLimit P F ε N B E) {Z : Set (ℝ × M)}
  (hB : ∀ q : ℂ × ℂ, 2 - q.1.re ∈ Ioo (5 / 2) (T + 1 / 2) → F.backMap q ∉ Z → B q.1 q.2 = 0)
  {U : ℂ → SymmetricProductSpace S g} (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
    ∀ p ∉ points (U ζ), p ≠ c.symm 0 → N ζ p = 0)
include h hL hB hU

/-- **No other zeros on the pages**: the zeros there tend to the known pages only. -/
theorem HasFieldLimit.eventually_notMem_of_mem_pages (hε : 0 ≤ ε) {p : ℝ × M}
    (hp : p.2 ∈ F.pages ε) (hpZ : p ∉ Z) (hpU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      ∀ q ∈ points (U ζ), q ≠ c.symm 0 → F.pageMap (ζ, q) ≠ p) :
    ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ P.smallSet q.1 := by
  obtain ⟨s, x⟩ := p
  obtain ⟨⟨w, t⟩, hq, rfl⟩ | ⟨⟨p, t⟩, ⟨hp0, hq⟩, rfl⟩ := hp
  · have h1 : (2 : ℝ) - ((2 - t : ℝ) + (s + F.backHeight w : ℝ) * I).re = t := by simp
    have h2 : F.backMap ((2 - t : ℝ) + (s + F.backHeight w : ℝ) * I, w) = (s, F.back (w, t)) := by
      refine Prod.ext ?_ (congrArg (fun t => F.back (w, t)) h1)
      change ((2 - t : ℝ) + (s + F.backHeight w : ℝ) * I : ℂ).im - F.backHeight w = s
      simp
    set ζ : ℂ := (2 - t : ℝ) + (s + F.backHeight w : ℝ) * I
    have h3 : (w, 2 - ζ.re) ∈ F.back.source := by
      rw [F.back_source, h1]
      exact ⟨⟨by linarith [hq.1], hq.2⟩, fun h => absurd hq.1 (not_lt.2 h)⟩
    rw [← h2] at hpZ ⊢
    exact ((hL.back (ζ, w) h3).eq_zero_iff (h.isSteadyAt (h.backMap_notMem h3))
      (h.isBoxAt_backMap h3).map_nhds).1 (hB (ζ, w) (h1.symm ▸ hq) hpZ)
  · have h1 : (2 : ℝ) - ((2 - t : ℝ) + (s + F.height p : ℝ) * I).re = t := by simp
    have h2 : F.pageMap ((2 - t : ℝ) + (s + F.height p : ℝ) * I, p) = (s, F.page (p, t)) := by
      refine Prod.ext ?_ (congrArg (fun t => F.page (p, t)) h1)
      change ((2 - t : ℝ) + (s + F.height p : ℝ) * I : ℂ).im - F.height p = s
      simp
    set ζ : ℂ := (2 - t : ℝ) + (s + F.height p : ℝ) * I
    have h3 : ζ.re ∈ Ioo ε (1 - ε) := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have h4 : (p, 2 - ζ.re) ∈ F.page.source :=
      F.mem_page_source_of_mem_Ioo hp0 (h1.symm ▸ ⟨by linarith [hq.1], by linarith [hq.2]⟩)
    rw [← h2]
    exact ((hL.page (ζ, p) hp0 h3).eq_zero_iff
      (h.isSteadyAt (h.isProductAt _ h4 (h1.symm ▸ hq)).1)
      (h.isBoxAt_pageMap h4 (h1.symm ▸ hq)).map_nhds).1
        (hU ζ h3 p (fun h5 => hpU ζ h3 p h5 hp0 h2) hp0)

variable {s₀ : ℝ} (hε : ε ∈ Ioo 0 s₀) (hUs : ∀ ζ : ℂ,
    ζ.re ∈ Ioo ε s₀ ∪ Ioo (1 - s₀) (1 - ε) → ∀ p ∈ points (U ζ), p ∉ c.symm '' closedBall 0 1)
  (hD : IsPlugDiagram a b c T) (hZ : ∀ p ∈ Z, p.2 ∈ F.slab (11 / 4) (13 / 4))
include hε hUs hD hZ

/-- Zeros near the short orbit that lie on the open pages lie on the closed pages. -/
private theorem mem_slab {x : ℂ × ℂ} (hx : ‖x.2‖ < F.short.radius) (hxE : E x.1 x.2 ≠ 0)
    (hxp : (F.tubeMap x).2 ∈ F.pages ε) :
    (F.tubeMap x).2 ∈ F.slab (11 / 4) (13 / 4) ∪ F.slab (1 + s₀) (2 - s₀) := by
  by_cases hxZ : F.tubeMap x ∈ Z
  · exact .inl (hZ _ hxZ)
  have h1 := mt ((hL.short x hx).eq_zero_iff (h.isSteadyAt (h.tubeMap_notMem hx))
    (h.isBoxAt_tubeMap hx).map_nhds).2 hxE
  have h2 := mt (hL.eventually_notMem_of_mem_pages h hB hU hε.1.le hxp hxZ) h1
  push Not at h2
  obtain ⟨ζ, hζ, p, hp, hp0, h3⟩ := h2
  have h4 : 2 - ζ.re ∈ Ioo 1 2 := ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩
  have h5 : 2 - ζ.re ∈ Icc (1 + s₀) (2 - s₀) := by
    by_contra h5
    obtain ⟨t, w, hw, h6⟩ := F.exists_tubeMap_eq_short x
    refine F.page_ne_short hD.lt hD.irrational ((closedBall_subset_closedBall one_le_two).trans
      hD.closedBall_subset) (hUs ζ ?_ p hp) h4 (p := (t, w)) (hw.trans_lt hx)
        (congrArg Prod.snd (h3.trans h6))
    by_contra h7
    exact h5 ⟨by linarith [not_lt.1 fun h8 => h7 (.inr ⟨h8, hζ.2⟩)],
      by linarith [not_lt.1 fun h8 => h7 (.inl ⟨hζ.1, h8⟩)]⟩
  refine .inr (F.mem_slab (h := F.height p) h5 ?_)
  rw [← h3]
  exact F.winding_page (p, 2 - ζ.re) (F.mem_page_source_of_mem_Ioo hp0 h4)

/-- **No other zeros near the short orbit**: if the zeros close to the short orbit, and those near
it at early and at late times, lie on the pages or on the orbit, then so do all zeros near it. -/
theorem HasFieldLimit.eventually_notMem_of_isolated
    (h0 : ∀ ζ, ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), x.2 ≠ 0 → E x.1 x.2 ≠ 0 → (F.tubeMap x).2 ∈ F.pages ε)
    {S₁ : ℝ} (h1 : ∀ x : ℂ × ℂ, S₁ < |x.1.im| → x.2 ≠ 0 → ‖x.2‖ < F.short.radius / 2 →
      E x.1 x.2 ≠ 0 → (F.tubeMap x).2 ∈ F.pages ε) {k : ℕ} (hk : ∀ ζ, E ζ 0 = k) {p : ℝ × M}
    (hp : p.2 ∈ F.short.image (F.short.radius / 2) ∪
      F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) (hpZ : p ∉ Z)
    (hpU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 → F.pageMap (ζ, q) ≠ p)
    (hp0 : k ≠ 0 → ∀ t, F.short (t, 0) ≠ p.2) : ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ P.smallSet q.1 := by
  by_cases hpp : p.2 ∈ F.pages ε
  · exact hL.eventually_notMem_of_mem_pages h hB hU hε.1.le hpp hpZ hpU
  obtain ⟨s, x⟩ := p
  obtain ⟨⟨t, w⟩, hw, rfl⟩ := hp.resolve_right fun h2 => hpp (.inl h2)
  have hr := half_lt_self F.short.radius_pos
  have h2 (t : ℝ) : ‖exp (t * F.short.rotation 0 * I)‖ = 1 := by
    exact_mod_cast norm_exp_ofReal_mul_I (t * F.short.rotation 0)
  set y : ℂ × ℂ := ((-t : ℝ) + s * I, exp ((-t : ℝ) * F.short.rotation 0 * I) * w) with hy
  have hyw : ‖y.2‖ = ‖w‖ := by rw [hy, norm_mul, h2, one_mul]
  have h3 : F.tubeMap y = (s, F.short (t, w)) := by
    refine Prod.ext (by simp [y, PlugField.tubeMap]) ?_
    change F.short (-y.1.re, exp (-(y.1.re * F.short.rotation 0) * I) * y.2) = _
    have h4 : y.1.re = -t := by simp [y]
    rw [h4, neg_neg, hy, ← mul_assoc, ← exp_add]
    simp
  have hyr : ‖y.2‖ < F.short.radius / 2 := hyw.trans_lt hw
  rw [← h3]
  refine ((hL.short y (hyr.trans hr)).eq_zero_iff (h.isSteadyAt (h.tubeMap_notMem (hyr.trans hr)))
    (h.isBoxAt_tubeMap (hyr.trans hr)).map_nhds).1 ?_
  obtain hy0 | hy0 := eq_or_ne y.2 0
  · have h4 : k = 0 := by
      by_contra h4
      refine hp0 h4 t ?_
      rw [norm_eq_zero.1 (hyw.symm.trans (norm_eq_zero.2 hy0))]
    rw [hy0, hk, h4, Nat.cast_zero]
  refine eq_zero_of_isolated (fun q hq => ⟨h.isSteadyAt (h.tubeMap_notMem hq),
    h.isBoxAt_tubeMap hq, hL.short q hq⟩) (hyr.trans hr) (X := {p | p.2 ∉ F.pages ε})
    (fun x hx0 hxr hxE => ?_) (fun ζ => ?_) (S₁ := S₁) (fun x hx hx0 hxr hxp => ?_) hy0 le_rfl
    (by rwa [h3])
  · have hxr' := hxr.trans_lt (hyr.trans hr)
    have hc : ContinuousAt (fun x => (F.tubeMap x).2) x := (F.continuousAt_tubeMap hxr' x.1).snd
    by_cases hx : (F.tubeMap x).2 ∈ F.pages ε
    · filter_upwards [hc.eventually_mem ((F.isOpen_pages hε.1.le).mem_nhds hx)] with y hy _
      exact iff_of_false (not_not.2 hy) (not_not.2 hx)
    have h4 : F.winding (F.tubeMap x).2 ≠ 0 := fun h4 => by
      obtain ⟨κ, hκ, h5⟩ := F.exists_winding_tubeMap hD.lt hD.irrational
      have h6 := h5 (-I * x.1) x.2 hxr'
      rw [show I * (-I * x.1) = x.1 by linear_combination -x.1 * I_mul_I, h4, mul_zero] at h6
      exact div_ne_zero (mul_ne_zero (exp_ne_zero _) hx0) hκ h6.symm
    have h5 := ((F.isCompact_slab (11 / 4) (13 / 4)).union
      (F.isCompact_slab (1 + s₀) (2 - s₀))).isClosed.isOpen_compl.mem_nhds fun h5 =>
        hx (F.mem_pages_of_mem_slab hD.lt hε.2 (hε.1.trans hε.2) h5 h4)
    filter_upwards [hc.eventually_mem h5,
      continuous_snd.norm.continuousAt.eventually_lt_const hxr'] with y h6 h7 h8
    exact iff_of_true (fun h9 => h6 (mem_slab h hL hB hU hε hUs hD hZ h7 h8 h9)) hx
  · filter_upwards [h0 ζ] with x hx hx0 hxp
    by_contra h4
    exact hxp (hx hx0 h4)
  · by_contra h4
    exact hxp (h1 x hx hx0 (hxr.trans_lt hyr) h4)

omit hB hZ hU in
open Classical in
/-- **No other zeros for one page**: if outside the plug the limit is one page, and close to the
short orbit, and near it at early and at late times, it consists of this page and of the orbit,
then the same is true everywhere near the orbit, except for the known pages over the surface. -/
theorem HasFieldLimit.eventually_notMem_of_plane (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) →
      ∀ p ≠ c.symm 0, N ζ p = (points (U ζ)).count p) {σ₀ : ℂ}
    (hσ₀ : σ₀.im ∈ Icc (11 / 4) (13 / 4)) (hB : ∀ σ : ℂ, σ.im ∈ Ioo (5 / 2) (T + 1 / 2) →
      ∀ w, B (2 + I * σ) w = if σ = σ₀ then ⊤ else 0) {k : ℕ} {r S₁ : ℝ} (hr : 0 < r)
    (hE : ∀ Z w : ℂ, ‖w‖ < F.short.radius / 2 → ‖w‖ < r ∨ S₁ < |Z.re| →
      E (I * Z) w = if w = 0 then (k : ℕ∞) else
        if F.tubeMap (I * Z, w) ∈ F.plane σ₀ then 1 else 0) {p : ℝ × M}
    (hp : p.2 ∈ F.short.image (F.short.radius / 2) ∪
      F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)})
    (hpU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ q ∈ points (U ζ), q ≠ c.symm 0 → F.pageMap (ζ, q) ≠ p)
    (hpσ : p ∉ F.plane σ₀) (hp0 : k ≠ 0 → ∀ t, F.short (t, 0) ≠ p.2) :
    ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ P.smallSet q.1 := by
  have hσ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2) := ⟨by linarith [hσ₀.1], by linarith [hσ₀.2, hD.lt]⟩
  have hI (ζ : ℂ) : I * (-I * ζ) = ζ := by linear_combination -ζ * I_mul_I
  have hR := half_pos F.short.radius_pos
  have h1 {x : ℂ × ℂ} (hx : ‖x.2‖ < F.short.radius / 2) (hx' : ‖x.2‖ < r ∨ S₁ < |x.1.im|)
      (hx0 : x.2 ≠ 0) (hxE : E x.1 x.2 ≠ 0) : (F.tubeMap x).2 ∈ F.pages ε := by
    have h1 := hE (-I * x.1) x.2 hx (by simpa using hx')
    rw [hI, if_neg hx0] at h1
    have h2 : F.tubeMap x ∈ F.plane σ₀ := by
      by_contra h2
      exact hxE (h1.trans (if_neg h2))
    rw [F.plane_eq_range hD.lt hσ] at h2
    obtain ⟨w, hw⟩ := h2
    rw [← hw]
    exact .inl ⟨(w, 2 - (2 + I * σ₀).re), by simpa using hσ, rfl⟩
  refine hL.eventually_notMem_of_isolated h (Z := F.plane σ₀) (fun q hq hq' => ?_)
    (fun ζ hζ p hp hp0 => ?_) hε hUs hD (fun p hp => ?_) (fun ζ => ?_)
      (fun x hx hx0 hxr => h1 hxr (.inr hx) hx0) (fun ζ => ?_) hp hpσ hpU hp0
  · have h2 : 2 + I * (I * (2 - q.1)) = q.1 := by linear_combination (2 - q.1) * I_mul_I
    have h3 := hB (I * (2 - q.1)) (by simpa using hq) q.2
    rw [h2] at h3
    rw [h3, if_neg]
    intro h4
    refine hq' ?_
    rw [F.plane_eq_range hD.lt hσ, ← h4, h2]
    exact ⟨q.2, rfl⟩
  · rw [hU ζ hζ p hp0, Multiset.count_eq_zero_of_notMem hp, Nat.cast_zero]
  · exact mem_iUnion₂.2 ⟨_, hσ₀, F.mem_slice_of_mem_plane hp⟩
  · filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const
      (by simpa using lt_min hR hr : ‖((ζ, (0 : ℂ)) : ℂ × ℂ).2‖ < min (F.short.radius / 2) r)]
      with x hx hx0
    exact h1 (hx.trans_le (min_le_left _ _)) (.inl (hx.trans_le (min_le_right _ _))) hx0
  · have h2 := hE (-I * ζ) 0 (by simpa using hR) (.inl (by simpa using hr))
    rwa [hI, if_pos rfl] at h2

end SeibergWitten.HeegaardPlug
