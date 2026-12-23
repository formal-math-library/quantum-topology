/-
The two parts of a surface glued over a band, and maps glued on them.
-/
import Canon.Lemmas.RiemannSurface.StripGluing

/-!
# The parts of a glued surface

On a surface glued from the part of one map to the strip below a height and that of another above
it, the points below the upper edge of the band are those of the first part and the points above
the lower edge those of the second, and two maps that agree over the band give one map.

## Main results

* `StripCover.IsStripMap.add_height`: a map to the strip moved up.
* `StripCover.IsStripGluing.fibre_lower`, `StripCover.IsStripGluing.fibre_upper`: the fibres.
* `StripCover.IsStripGluing.exists_glue`: maps are glued.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace StripCover

/-- A map to the strip moved along it is one. -/
theorem IsStripMap.add_height {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ} {P Q : Set X} (hv : IsStripMap v P Q)
    (r : ℝ) : IsStripMap (fun q => v q + r * Complex.I) P Q where
  finite := hv.finite
  subset_boundary := hv.subset_boundary
  disjoint := hv.disjoint
  continuousOn := hv.continuousOn.add continuousOn_const
  holomorphic e he := (hv.holomorphic e he).add_const _
  strip q hq := by simpa using hv.strip q hq
  boundary q hb hq := by simpa using hv.boundary q hb hq
  tendsto_bot q hq := by
    simpa using tendsto_atBot_add_const_right _ r (hv.tendsto_bot q hq)
  tendsto_top q hq := by
    simpa using tendsto_atTop_add_const_right _ r (hv.tendsto_top q hq)
  meets := hv.meets

variable {X₁ X₂ Y : Type} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [ChartedSpace (EuclideanHalfSpace 2) Y] {d₁ : X₁ → ℂ} {P₁ Q₁ : Set X₁} {d₂ : X₂ → ℂ}
  {P₂ Q₂ : Set X₂} {a : ℝ} {φ : OpenPartialHomeomorph X₁ X₂} {g₁ : X₁ → Y} {g₂ : X₂ → Y}
  {v : Y → ℂ}

namespace IsStripGluing

variable (h : IsStripGluing d₁ P₁ Q₁ d₂ P₂ Q₂ a φ g₁ g₂ v)
include h

/-- The first part is taken injectively. -/
theorem injOn_lower : InjOn g₁ (lowerPart d₁ P₁ Q₁ a) := fun r hr r' hr' e => by
  obtain ⟨Φ, hΦs, hΦ⟩ := h.exists_lower r hr
  exact Φ.injOn (hΦs ▸ hr) (hΦs ▸ hr') (by rw [hΦ]; exact e)

/-- The second part is taken injectively. -/
theorem injOn_upper : InjOn g₂ (upperPart d₂ P₂ Q₂ (-a)) := fun r hr r' hr' e => by
  obtain ⟨Φ, hΦs, hΦ⟩ := h.exists_upper r hr
  exact Φ.injOn (hΦs ▸ hr) (hΦs ▸ hr') (by rw [hΦ]; exact e)

/-- The first part is taken to a neighbourhood of each of its points. -/
theorem map_nhds_lower {r : X₁} (hr : r ∈ lowerPart d₁ P₁ Q₁ a) : map g₁ (𝓝 r) = 𝓝 (g₁ r) := by
  obtain ⟨Φ, hΦs, rfl⟩ := h.exists_lower r hr
  exact Φ.map_nhds_eq (hΦs ▸ hr)

/-- The second part is taken to a neighbourhood of each of its points. -/
theorem map_nhds_upper {r : X₂} (hr : r ∈ upperPart d₂ P₂ Q₂ (-a)) :
    map g₂ (𝓝 r) = 𝓝 (g₂ r) := by
  obtain ⟨Φ, hΦs, rfl⟩ := h.exists_upper r hr
  exact Φ.map_nhds_eq (hΦs ▸ hr)

variable (hs : φ.source = {r | r ∉ P₁ ∪ Q₁ ∧ |(d₁ r).im| < a})
  (ht : φ.target = {r | r ∉ P₂ ∪ Q₂ ∧ |(d₂ r).im| < a}) (h₁ : Disjoint P₁ Q₁) (h₂ : Disjoint P₂ Q₂)

include ht in
/-- A point of the first part other than the lower punctures goes to no puncture. -/
theorem lower_notMem {r : X₁} (hr : r ∉ P₁ ∪ Q₁) (hlt : (d₁ r).im < a) :
    g₁ r ∉ g₁ '' P₁ ∪ g₂ '' Q₂ := by
  have hm : r ∈ lowerPart d₁ P₁ Q₁ a := .inr ⟨fun e => hr (.inr e), hlt⟩
  rintro (⟨p, hp, e⟩ | ⟨q, hq, e⟩)
  · exact hr (.inl (h.injOn_lower (.inl hp) hm e ▸ hp))
  · obtain ⟨hrs, hq'⟩ := (h.eq_iff r hm q (.inl hq)).1 e.symm
    exact (ht.subset (φ.map_source hrs)).1 (.inr (hq' ▸ hq))

include hs in
/-- A point of the second part other than the upper punctures goes to no puncture. -/
theorem upper_notMem {r : X₂} (hr : r ∉ P₂ ∪ Q₂) (hlt : -a < (d₂ r).im) :
    g₂ r ∉ g₁ '' P₁ ∪ g₂ '' Q₂ := by
  have hm : r ∈ upperPart d₂ P₂ Q₂ (-a) := .inr ⟨fun e => hr (.inl e), hlt⟩
  rintro (⟨q, hq, e⟩ | ⟨p, hp, e⟩)
  · exact (hs.subset ((h.eq_iff q (.inl hq) r hm).1 e).1).1 (.inl hq)
  · exact hr (.inr (h.injOn_upper (.inl hp) hm e ▸ hp))

include hs ht in
/-- The points below the upper edge of the band are those of the first part. -/
theorem exists_lower_of_lt (ha : 0 < a) {y : Y} (hy : y ∉ g₁ '' P₁ ∪ g₂ '' Q₂)
    (hlt : (v y).im < a) : ∃ r, r ∉ P₁ ∪ Q₁ ∧ (d₁ r).im < a ∧ g₁ r = y := by
  have key : ∀ r, r ∈ lowerPart d₁ P₁ Q₁ a → g₁ r = y →
      ∃ r, r ∉ P₁ ∪ Q₁ ∧ (d₁ r).im < a ∧ g₁ r = y := fun r hr e => by
    have hP : r ∉ P₁ := fun hp => hy (.inl ⟨r, hp, e⟩)
    exact ⟨r, fun hh => hh.elim hP (hr.resolve_left hP).1, (hr.resolve_left hP).2, e⟩
  rcases h.cover y with ⟨r, hr, -, e⟩ | ⟨r, hr, hr0, e⟩
  · exact key r hr e
  · have hQ : r ∉ Q₂ := fun hq => hy (.inr ⟨r, hq, e⟩)
    obtain ⟨hP, -⟩ := hr.resolve_left hQ
    have hge : 0 ≤ (d₂ r).im := not_lt.1 fun h0 => hr0 (.inr ⟨hQ, h0⟩)
    rw [← e, h.proj_upper r hr hQ] at hlt
    have hrt : r ∈ φ.target :=
      ht ▸ ⟨fun hh => hh.elim hP hQ, abs_lt.2 ⟨by linarith, hlt⟩⟩
    obtain ⟨h', -⟩ := hs.subset (φ.map_target hrt)
    have hlow : φ.symm r ∈ lowerPart d₁ P₁ Q₁ a := .inr ⟨fun hh => h' (.inr hh),
      (abs_lt.1 (hs.subset (φ.map_target hrt)).2).2⟩
    exact key _ hlow (((h.eq_iff _ hlow r hr).2 ⟨φ.map_target hrt, φ.right_inv hrt⟩).trans e)

include hs ht in
/-- The points above the lower edge of the band are those of the second part. -/
theorem exists_upper_of_gt {y : Y} (hy : y ∉ g₁ '' P₁ ∪ g₂ '' Q₂)
    (hlt : -a < (v y).im) : ∃ r, r ∉ P₂ ∪ Q₂ ∧ -a < (d₂ r).im ∧ g₂ r = y := by
  have key : ∀ r, r ∈ upperPart d₂ P₂ Q₂ (-a) → g₂ r = y →
      ∃ r, r ∉ P₂ ∪ Q₂ ∧ -a < (d₂ r).im ∧ g₂ r = y := fun r hr e => by
    have hQ : r ∉ Q₂ := fun hp => hy (.inr ⟨r, hp, e⟩)
    exact ⟨r, fun hh => hh.elim (hr.resolve_left hQ).1 hQ, (hr.resolve_left hQ).2, e⟩
  rcases h.cover y with ⟨r, hr, -, e⟩ | ⟨r, hr, -, e⟩
  · have hP : r ∉ P₁ := fun hq => hy (.inl ⟨r, hq, e⟩)
    obtain ⟨hQ, hlt'⟩ := hr.resolve_left hP
    rw [← e, h.proj_lower r hr] at hlt
    have hrs : r ∈ φ.source :=
      hs ▸ ⟨fun hh => hh.elim hP hQ, abs_lt.2 ⟨hlt, hlt'⟩⟩
    obtain ⟨h', h''⟩ := ht.subset (φ.map_source hrs)
    have hup : φ r ∈ upperPart d₂ P₂ Q₂ (-a) :=
      .inr ⟨fun hh => h' (.inl hh), (abs_lt.1 h'').1⟩
    exact key _ hup (((h.eq_iff r hr _ hup).2 ⟨hrs, rfl⟩).symm.trans e)
  · exact key r hr e

include hs ht in
/-- **The fibres below the upper edge** of the band are those of the first part. -/
theorem fibre_lower (ha : 0 < a) {w : ℂ} (hw : w.im < a) :
    {y | y ∉ g₁ '' P₁ ∪ g₂ '' Q₂ ∧ v y = w} = g₁ '' {r | r ∉ P₁ ∪ Q₁ ∧ d₁ r = w} := by
  ext y
  refine ⟨fun ⟨hy, hv⟩ => ?_, ?_⟩
  · obtain ⟨r, hr, hlt, rfl⟩ := h.exists_lower_of_lt hs ht ha hy (hv ▸ hw)
    exact ⟨r, ⟨hr, by rw [← h.proj_lower r (.inr ⟨fun e => hr (.inr e), hlt⟩), hv]⟩, rfl⟩
  · rintro ⟨r, ⟨hr, rfl⟩, rfl⟩
    exact ⟨h.lower_notMem ht hr hw, h.proj_lower r (.inr ⟨fun e => hr (.inr e), hw⟩)⟩

include hs ht in
/-- **The fibres above the lower edge** of the band are those of the second part. -/
theorem fibre_upper {w : ℂ} (hw : -a < w.im) :
    {y | y ∉ g₁ '' P₁ ∪ g₂ '' Q₂ ∧ v y = w} = g₂ '' {r | r ∉ P₂ ∪ Q₂ ∧ d₂ r = w} := by
  ext y
  refine ⟨fun ⟨hy, hv⟩ => ?_, ?_⟩
  · obtain ⟨r, hr, hlt, rfl⟩ := h.exists_upper_of_gt hs ht hy (hv ▸ hw)
    exact ⟨r, ⟨hr, by
      rw [← h.proj_upper r (.inr ⟨fun e => hr (.inl e), hlt⟩) fun e => hr (.inr e), hv]⟩, rfl⟩
  · rintro ⟨r, ⟨hr, rfl⟩, rfl⟩
    exact ⟨h.upper_notMem hs hr hw,
      h.proj_upper r (.inr ⟨fun e => hr (.inl e), hw⟩) fun e => hr (.inr e)⟩

/-- **Maps are glued.** -/
theorem exists_glue {S : Type*} [TopologicalSpace S] {u₁ : X₁ → S} {u₂ : X₂ → S}
    (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hu : ∀ r ∈ φ.source, u₁ r = u₂ (φ r)) :
    ∃ u : Y → S, Continuous u ∧ (∀ r ∈ lowerPart d₁ P₁ Q₁ a, u (g₁ r) = u₁ r) ∧
      ∀ r ∈ upperPart d₂ P₂ Q₂ (-a), u (g₂ r) = u₂ r := by
  classical
  have hex : ∀ y, (∃ r ∈ lowerPart d₁ P₁ Q₁ a, g₁ r = y) ∨
      ∃ r ∈ upperPart d₂ P₂ Q₂ (-a), g₂ r = y := fun y =>
    (h.cover y).imp (fun ⟨r, h1, _, h2⟩ => ⟨r, h1, h2⟩) fun ⟨r, h1, _, h2⟩ => ⟨r, h1, h2⟩
  let u : Y → S := fun y => if h' : ∃ r ∈ lowerPart d₁ P₁ Q₁ a, g₁ r = y then u₁ h'.choose
    else u₂ ((hex y).resolve_left h').choose
  have hl : ∀ r ∈ lowerPart d₁ P₁ Q₁ a, u (g₁ r) = u₁ r := fun r hr => by
    have h' : ∃ r' ∈ lowerPart d₁ P₁ Q₁ a, g₁ r' = g₁ r := ⟨r, hr, rfl⟩
    simp only [u, dif_pos h']
    rw [h.injOn_lower h'.choose_spec.1 hr h'.choose_spec.2]
  have hr : ∀ r ∈ upperPart d₂ P₂ Q₂ (-a), u (g₂ r) = u₂ r := fun r hr => by
    by_cases h' : ∃ r' ∈ lowerPart d₁ P₁ Q₁ a, g₁ r' = g₂ r
    · simp only [u, dif_pos h']
      obtain ⟨hs', he⟩ := (h.eq_iff _ h'.choose_spec.1 r hr).1 h'.choose_spec.2
      rw [hu _ hs', he]
    · simp only [u, dif_neg h']
      have hc := ((hex (g₂ r)).resolve_left h').choose_spec
      rw [h.injOn_upper hc.1 hr hc.2]
  refine ⟨u, continuous_iff_continuousAt.2 fun y => ?_, hl, hr⟩
  rcases hex y with ⟨r, hrm, rfl⟩ | ⟨r, hrm, rfl⟩
  · obtain ⟨Φ, hΦs, -⟩ := h.exists_lower r hrm
    rw [ContinuousAt, ← h.map_nhds_lower hrm, tendsto_map'_iff, hl r hrm]
    refine (hu₁.tendsto r).congr' ?_
    filter_upwards [Φ.open_source.mem_nhds (hΦs ▸ hrm)] with p hp
    exact (hl p (hΦs ▸ hp)).symm
  · obtain ⟨Φ, hΦs, -⟩ := h.exists_upper r hrm
    rw [ContinuousAt, ← h.map_nhds_upper hrm, tendsto_map'_iff, hr r hrm]
    refine (hu₂.tendsto r).congr' ?_
    filter_upwards [Φ.open_source.mem_nhds (hΦs ▸ hrm)] with p hp
    exact (hr p (hΦs ▸ hp)).symm

end IsStripGluing

end StripCover
