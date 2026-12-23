import Canon.Lemmas.Supergeometry.Line.HalfLine

/-!
# The direction of the time on the core of an object

Near a point of the core of an object the positive side consists of the points of positive time or
of those of negative time.

## Main definitions

* `Supermanifold.LineChart.time c y`: the time of the point `y` in the chart `c`.
* `Supermanifold.LineObject.direction`: the direction of the time on the positive side.

## Main results

* `Supermanifold.LineFamily.IsIsometry.eventually_time`: on the fibres isometries preserve
  differences of times.
* `Supermanifold.LineObject.eventually_mem_side_iff`: the sides in a chart.
* `Supermanifold.LineObject.Map.direction_toFun`: maps of objects respect the direction.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

universe u

namespace Supermanifold

variable {S' S : Supermanifold.{u}}

/-- The time of a point in a chart. -/
def LineChart.time {M : Supermanifold.{u}} (c : LineChart M) (y : M.space) : ℝ :=
  open Classical in if h : y ∈ c.domain then M.evalAt ⟨y, h⟩ c.coords.time else 0

theorem LineChart.time_eq {M : Supermanifold.{u}} (c : LineChart M) (p : Hom M S) {y : M.space}
    (h : y ∈ c.domain) : c.time y = (c.position p ⟨y, h⟩).2 :=
  dif_pos h

theorem LineChart.continuousAt_time {M : Supermanifold.{u}} (c : LineChart M) {y : M.space}
    (hy : y ∈ c.domain) : ContinuousAt c.time y :=
  (c.domain.isOpenEmbedding'.continuousAt_iff (x := ⟨y, hy⟩) (g := c.time)).1
    ((continuous_evalAt c.coords.time).continuousAt.congr
      (.of_forall fun x => (dif_pos x.2 : c.time x.1 = _).symm))

/-- On each fibre there are points near a given one in the future and in the past. -/
theorem LineFamily.frequently_time (Z : LineFamily S) {c : LineChart Z.total} (hc : c ∈ Z.atlas)
    {x : Z.total.space} (hx : x ∈ c.domain) (ε : ℤˣ) : ∃ᶠ q in 𝓝 x, Z.proj q = Z.proj x ∧
      0 < (ε : ℤ) * (c.time q - c.time x) := by
  have h : ∃ᶠ w in 𝓝 (c.time x), 0 < (ε : ℤ) * (w - c.time x) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using frequently_gt_nhds (c.time x)
    · simpa using frequently_lt_nhds (c.time x)
  have e : c.position Z.proj ⟨x, hx⟩ = (Z.proj x, c.time x) :=
    Prod.ext rfl (c.time_eq Z.proj hx).symm
  have h₁ : ContinuousAt (fun w => (Z.proj x, w)) (c.time x) := by fun_prop
  have h₂ := h₁.tendsto.frequently (p := fun p => p.1 = Z.proj x ∧
    0 < (ε : ℤ) * (p.2 - c.time x)) (h.mono fun w hw => ⟨rfl, hw⟩)
  rw [← e, ← (Z.isOpenEmbedding c hc).1.map_nhds_eq, frequently_map] at h₂
  rw [← c.domain.isOpenEmbedding'.map_nhds_eq ⟨x, hx⟩, frequently_map]
  exact h₂.mono fun q hq => ⟨hq.1, by rw [c.time_eq Z.proj q.2]; exact hq.2⟩

/-- On the fibres isometries preserve differences of times. -/
theorem LineFamily.IsIsometry.eventually_time {f : Hom S' S} {Y' : LineFamily S'} {Y : LineFamily S}
    {φ : LocalHom Y'.total Y.total} (h : IsIsometry f Y' Y φ) {c' : LineChart Y'.total}
    (hc' : c' ∈ Y'.atlas) {c : LineChart Y.total} (hc : c ∈ Y.atlas) {y : φ.domain}
    (hy : y.1 ∈ c'.domain) (hy' : φ.map y ∈ c.domain) : ∀ᶠ x in 𝓝 y, Y'.proj x.1 = Y'.proj y.1 →
      c.time (φ.map x) - c.time (φ.map y) = c'.time x.1 - c'.time y.1 := by
  obtain ⟨a, ha⟩ := h.exists_shift hc' hc hy hy'
  obtain ⟨h₁, h₂, h₃⟩ := ha.self_of_nhds
  filter_upwards [ha] with x ⟨h₄, h₅, h₆⟩ hx
  rw [c.time_eq Y.proj h₂, c.time_eq Y.proj h₅, c'.time_eq Y'.proj h₁, c'.time_eq Y'.proj h₄, h₃,
    h₆, hx]
  ring

/-- The times of two charts have the same differences on the fibres. -/
theorem LineFamily.eventually_time_eq (Y : LineFamily S) {c c' : LineChart Y.total}
    (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas) {y : Y.total.space} (hy : y ∈ c.domain)
    (hy' : y ∈ c'.domain) : ∀ᶠ x in 𝓝 y,
      Y.proj x = Y.proj y → c'.time x - c'.time y = c.time x - c.time y := by
  rw [← Opens.isOpenEmbedding' ⊤ |>.map_nhds_eq ⟨y, trivial⟩, eventually_map]
  exact Y.isIsometry_id.eventually_time hc hc' (y := ⟨y, trivial⟩) hy hy'

namespace LineObject

/-- Near a point of the core the sides of an object are given by the sign of the time. -/
theorem exists_unit_mem_side_iff (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.total.space} (hy : y ∈ range Y.incl) (hyc : y ∈ c.domain) : ∃ d : ℤˣ, ∀ᶠ x in 𝓝 y,
      (x ∈ Y.plus ↔ 0 < (d : ℤ) * c.time x) ∧ (x ∈ Y.minus ↔ (d : ℤ) * c.time x < 0) := by
  obtain ⟨σ, hσ⟩ := Y.exists_mem_side_iff hc (y := ⟨y, hyc⟩) hy
  have h : ∀ᶠ x in 𝓝 y, (x ∈ Y.plus ↔ 0 < σ * c.time x) ∧ (x ∈ Y.minus ↔ σ * c.time x < 0) := by
    rw [← c.domain.isOpenEmbedding'.map_nhds_eq ⟨y, hyc⟩, eventually_map]
    exact hσ.mono fun x hx => by rwa [c.time_eq Y.proj x.2]
  rcases lt_trichotomy σ 0 with h₀ | rfl | h₀
  · refine ⟨-1, h.mono fun x hx => ?_⟩
    simpa [mul_pos_iff, mul_neg_iff, h₀, h₀.not_gt] using hx
  · obtain ⟨x, hx, h⟩ := ((mem_closure_iff_frequently.1 (Y.core_subset_closure hy).1).and_eventually
      h).exists
    simp [h.1] at hx
  · refine ⟨1, h.mono fun x hx => ?_⟩
    simpa [mul_pos_iff, mul_neg_iff, h₀, h₀.not_gt] using hx

theorem time_of_mem_core (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : Y.total.space} (hy : y ∈ range Y.incl) (hyc : y ∈ c.domain) : c.time y = 0 := by
  obtain ⟨y, rfl⟩ := hy
  exact (c.time_eq Y.proj hyc).trans (Y.evalAt_time hc hyc)

/-- Isometries that map the positive side of an object to that of another respect the sign of the
time on it. -/
theorem IsMap.unit_eq {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    {φ : LocalHom Y'.total Y.total} (hφ : IsMap f Y' Y φ) {y : φ.domain} (hy : y.1 ∈ range Y'.incl)
    {c' : LineChart Y'.total} (hc' : c' ∈ Y'.atlas) (hyc' : y.1 ∈ c'.domain) {c : LineChart Y.total}
    (hc : c ∈ Y.atlas) (hyc : φ.map y ∈ c.domain) {d' d : ℤˣ}
    (hd' : ∀ᶠ x in 𝓝 y.1, x ∈ Y'.plus ↔ 0 < (d' : ℤ) * c'.time x)
    (hd : ∀ᶠ x in 𝓝 (φ.map y), x ∈ Y.plus ↔ 0 < (d : ℤ) * c.time x) : d = d' := by
  have h₀ : φ.map y ∈ range Y.incl := by
    obtain ⟨_, ⟨h, g, e⟩, -, -⟩ := hφ
    obtain ⟨_, _⟩ := y
    obtain ⟨y, rfl⟩ := hy
    exact ⟨g y, congrArg (fun k : Hom Y'.core Y.total => k y) e.symm⟩
  have h₁ := Y'.frequently_time hc' hyc' d'
  rw [← φ.domain.isOpenEmbedding'.map_nhds_eq, frequently_map] at h₁
  rw [← φ.domain.isOpenEmbedding'.map_nhds_eq, eventually_map] at hd'
  obtain ⟨x, ⟨hx, hx'⟩, h₂, h₃, h₄⟩ := (h₁.and_eventually (hd'.and
    ((φ.map.toContinuousMap.continuous.continuousAt.eventually hd).and
      (hφ.1.eventually_time hc' hc hyc' hyc)))).exists
  replace h₄ := h₄ hx
  rw [Y'.time_of_mem_core hc' hy hyc', sub_zero] at hx' h₄
  rw [Y.time_of_mem_core hc h₀ hyc, sub_zero] at h₄
  have h₅ := h₃.1 (hφ.2.2.1 ⟨x, h₂.2 hx', rfl⟩)
  rw [h₄] at h₅
  rcases Int.units_eq_one_or d with rfl | rfl <;> rcases Int.units_eq_one_or d' with rfl | rfl <;>
    first | rfl | (simp at hx' h₅; linarith)

theorem exists_direction (Y : LineObject S) (y : range Y.incl) : ∃ d : ℤˣ, ∀ c ∈ Y.atlas,
    y.1 ∈ c.domain → ∀ᶠ x in 𝓝 y.1,
      (x ∈ Y.plus ↔ 0 < (d : ℤ) * c.time x) ∧ (x ∈ Y.minus ↔ (d : ℤ) * c.time x < 0) := by
  obtain ⟨c', hc', hy'⟩ := Y.exists_chart y.1
  obtain ⟨d', h'⟩ := Y.exists_unit_mem_side_iff hc' y.2 hy'
  refine ⟨d', fun c hc hy => ?_⟩
  obtain ⟨d, h⟩ := Y.exists_unit_mem_side_iff hc y.2 hy
  obtain rfl := Y.isMap_id.unit_eq (y := ⟨y.1, trivial⟩) y.2 hc' hy' hc hy
    (h'.mono fun _ h => h.1) (h.mono fun _ h => h.1)
  exact h

/-- The direction of the time on the positive side, at a point of the core: `1` if the times on the
positive side are positive near the point, `-1` if they are negative. -/
def direction (Y : LineObject S) (y : range Y.incl) : ℤˣ :=
  (Y.exists_direction y).choose

/-- Near a point of the core the sides are given by the sign of the time. -/
theorem eventually_mem_side_iff (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    (y : range Y.incl) (hy : y.1 ∈ c.domain) : ∀ᶠ x in 𝓝 y.1,
      (x ∈ Y.plus ↔ 0 < (Y.direction y : ℤ) * c.time x) ∧
        (x ∈ Y.minus ↔ (Y.direction y : ℤ) * c.time x < 0) :=
  (Y.exists_direction y).choose_spec c hc hy

theorem direction_eq (Y : LineObject S) {c : LineChart Y.total} (hc : c ∈ Y.atlas)
    {y : range Y.incl} (hy : y.1 ∈ c.domain) {d : ℤˣ}
    (h : ∀ᶠ x in 𝓝 y.1, x ∈ Y.plus ↔ 0 < (d : ℤ) * c.time x) : Y.direction y = d :=
  Y.isMap_id.unit_eq (y := ⟨y.1, trivial⟩) y.2 hc hy hc hy h
    ((Y.eventually_mem_side_iff hc y hy).mono fun _ h => h.1)

theorem continuous_direction (Y : LineObject S) : Continuous Y.direction := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y.1
  refine (continuousAt_const (y := Y.direction y)).congr ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    (Y.eventually_mem_side_iff hc y hy).eventually_nhds,
      continuous_subtype_val.continuousAt.preimage_mem_nhds (c.domain.2.mem_nhds hy)] with z hz hz'
  exact (Y.direction_eq hc hz' (hz.mono fun _ h => h.1)).symm

/-- Maps of objects respect the direction of the time. -/
theorem Map.direction_toFun {f : Hom S' S} {Y' : LineObject S'} {Y : LineObject S}
    (φ : LineObject.Map f Y' Y) (y : range Y'.incl) :
    Y.direction (φ.germ.toFun y) = Y'.direction y := by
  obtain ⟨κ, e, hκ⟩ := φ.exists_isMap
  rw [e]
  obtain ⟨c', hc', hy'⟩ := Y'.exists_chart y.1
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (κ.1.map ⟨y.1, κ.2.1 y.2⟩)
  exact hκ.unit_eq (y := ⟨y.1, κ.2.1 y.2⟩) y.2 hc' hy' hc hy
    ((Y'.eventually_mem_side_iff hc' y hy').mono fun _ h => h.1)
    ((Y.eventually_mem_side_iff hc ⟨_, κ.2.2 ⟨⟨y.1, κ.2.1 y.2⟩, y.2, rfl⟩⟩ hy).mono
      fun _ h => h.1)

end LineObject

end Supermanifold

end
