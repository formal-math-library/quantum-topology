/-
The vertex events of a moving polygon: a projected vertex passes through a projected edge.
-/
import Canon.Lemmas.Reidemeister.EdgeData

/-!
# Vertex events

In a continuous family of polygonal configurations, seen through a projection onto the plane, the
set of crossings changes when a projected vertex passes through the interior of a projected edge
`h`.  This covers both a moving vertex that passes through a fixed edge and a moving edge that
sweeps over a fixed vertex.

The tool is the side function `Reidemeister.lineSide`: the determinant that tells on which side of
the projected line of an edge a projected vertex lies.  Two projected edges cross exactly when
each of them separates the end points of the other strictly (`Reidemeister.crosses_iff_lineSide`).
Near a configuration in which the end point of an edge `a` lies in the interior of the projected
edge `h`, the edges `a` and `h` therefore cross exactly when the two end points of `a` are on
opposite sides of the line of `h` (`Reidemeister.eventually_crosses_iff_of_end`,
`Reidemeister.eventually_crosses_iff_of_start`), and the height of `a` above `h` over the
crossing tends to the height of the vertex above `h` (`Reidemeister.tendsto_gap_of_end`,
`Reidemeister.tendsto_gap_of_start`).
-/

open Set Filter Topology Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- The side of the projected vertex `c` with respect to the projected line of the edge `h`: the
determinant of the projected edge vector of `h` and the vector from the start of `h` to `c`.  It
is positive when `c` lies to the left of the directed line, negative when it lies to the right,
and zero when it lies on the line. -/
def lineSide (next : ι → ι) (v : ι → E) (h c : ι) : ℝ :=
  planeDet (pdir π next v h) (π (v c) - π (v h))

variable {π z} {next : ι → ι}

/-- The determinant changes sign with its second argument. -/
theorem planeDet_neg_right (u w : EuclideanSpace ℝ (Fin 2)) : planeDet u (-w) = -planeDet u w := by
  simp [planeDet]; ring

/-- The start of an edge lies on its line. -/
theorem lineSide_self (v : ι → E) (h : ι) : lineSide π next v h h = 0 := by
  rw [lineSide, sub_self, planeDet_zero_right]

/-- The end of an edge lies on its line. -/
theorem lineSide_next (v : ι → E) (h : ι) : lineSide π next v h (next h) = 0 := by
  rw [lineSide]
  exact planeDet_self _

/-- The determinant of two projected edge vectors is the difference of the sides of the two end
points of the first edge with respect to the second. -/
theorem planeDet_pdir_eq_lineSide (v : ι → E) (a h : ι) :
    planeDet (pdir π next v a) (pdir π next v h) =
      lineSide π next v h a - lineSide π next v h (next a) := by
  rw [lineSide, lineSide, ← planeDet_sub_right, planeDet_swap, ← planeDet_neg_right]
  simp only [pdir]
  congr 1
  abel

/-- The intersection parameter on the edge `a` of the lines of `a` and `h`, through the sides of
the end points of `a` with respect to `h`. -/
theorem xParam_eq_lineSide_div (v : ι → E) (a h : ι) :
    xParam π next v a h =
      lineSide π next v h a / (lineSide π next v h a - lineSide π next v h (next a)) := by
  rw [← planeDet_pdir_eq_lineSide, xParam, lineParam, lineSide]
  congr 1
  rw [planeDet_swap, ← planeDet_neg_right, neg_sub]

/-- The common point of the lines of `a` and `h` is an interior point of the edge `a` exactly
when the two end points of `a` lie strictly on opposite sides of the line of `h`. -/
theorem xParam_mem_Ioo_iff (v : ι → E) (a h : ι) :
    xParam π next v a h ∈ Ioo (0 : ℝ) 1 ↔
      lineSide π next v h a * lineSide π next v h (next a) < 0 := by
  rw [xParam_eq_lineSide_div]
  set p := lineSide π next v h a
  set q := lineSide π next v h (next a)
  constructor
  · rintro ⟨h0, h1⟩
    have hd : p - q ≠ 0 := by
      intro hd
      rw [hd, div_zero] at h0
      exact lt_irrefl _ h0
    rcases lt_or_gt_of_ne hd with hd | hd
    · have hp : p < 0 := by
        by_contra hp
        exact absurd h0 (not_lt.mpr (div_nonpos_of_nonneg_of_nonpos (not_lt.mp hp) hd.le))
      have hq : 0 < q := by
        rw [div_lt_one_of_neg hd] at h1
        linarith
      exact mul_neg_of_neg_of_pos hp hq
    · have hp : 0 < p := by
        by_contra hp
        exact absurd h0 (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) hd.le))
      have hq : q < 0 := by
        rw [div_lt_one hd] at h1
        linarith
      exact mul_neg_of_pos_of_neg hp hq
  · intro hpq
    rcases mul_neg_iff.mp hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · have hd : 0 < p - q := by linarith
      exact ⟨div_pos hp hd, by rw [div_lt_one hd]; linarith⟩
    · have hd : p - q < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg hp hd, by rw [div_lt_one_of_neg hd]; linarith⟩

/-- Two projected edges cross exactly when each of them separates the two end points of the other
strictly. -/
theorem crosses_iff_lineSide (v : ι → E) (a h : ι) :
    Crosses π next v a h ↔
      lineSide π next v h a * lineSide π next v h (next a) < 0 ∧
        lineSide π next v a h * lineSide π next v a (next h) < 0 := by
  rw [Crosses, xParam_mem_Ioo_iff, xParam_mem_Ioo_iff]
  constructor
  · exact fun hc => hc.2
  · intro hc
    refine ⟨?_, hc⟩
    rw [planeDet_pdir_eq_lineSide]
    intro h0
    have : lineSide π next v h a = lineSide π next v h (next a) := by linarith
    rw [this] at hc
    exact absurd hc.1 (not_lt.mpr (mul_self_nonneg _))

/-- The sides that occur when the end point of the edge `a` projects to the point of parameter
`s` of the projected edge `h`. -/
theorem lineSide_of_end (v : ι → E) {a h : ι} {s : ℝ}
    (hend : π (v (next a)) = π (edgePoint next v h s)) :
    lineSide π next v h (next a) = 0 ∧
      lineSide π next v a h = -s * lineSide π next v h a ∧
      lineSide π next v a (next h) = (1 - s) * lineSide π next v h a := by
  rw [map_edgePoint] at hend
  have h1 : lineSide π next v h (next a) = 0 := by
    rw [lineSide, hend, add_sub_cancel_left, planeDet_smul_right, planeDet_self, mul_zero]
  have hd := planeDet_pdir_eq_lineSide (π := π) (next := next) v a h
  rw [h1, sub_zero] at hd
  refine ⟨h1, ?_, ?_⟩
  · have e : π (v h) - π (v a) = pdir π next v a - s • pdir π next v h := by
      simp only [pdir, hend]
      abel
    rw [lineSide, e, planeDet_sub_right, planeDet_self, planeDet_smul_right, hd]
    ring
  · have e : π (v (next h)) - π (v a) = pdir π next v a + (1 - s) • pdir π next v h := by
      simp only [pdir, hend, sub_smul, one_smul]
      abel
    rw [lineSide, e, planeDet_add_right, planeDet_self, planeDet_smul_right, hd]
    ring

/-- The sides that occur when the start point of the edge `a` projects to the point of parameter
`s` of the projected edge `h`. -/
theorem lineSide_of_start (v : ι → E) {a h : ι} {s : ℝ}
    (hstart : π (v a) = π (edgePoint next v h s)) :
    lineSide π next v h a = 0 ∧
      lineSide π next v a h = s * lineSide π next v h (next a) ∧
      lineSide π next v a (next h) = -(1 - s) * lineSide π next v h (next a) := by
  rw [map_edgePoint] at hstart
  have h1 : lineSide π next v h a = 0 := by
    rw [lineSide, hstart, add_sub_cancel_left, planeDet_smul_right, planeDet_self, mul_zero]
  have hd := planeDet_pdir_eq_lineSide (π := π) (next := next) v a h
  rw [h1, zero_sub] at hd
  refine ⟨h1, ?_, ?_⟩
  · have e : π (v h) - π (v a) = -(s • pdir π next v h) := by
      rw [hstart]
      abel
    rw [lineSide, e, planeDet_neg_right, planeDet_smul_right, hd]
    ring
  · have e : π (v (next h)) - π (v a) = (1 - s) • pdir π next v h := by
      simp only [pdir, hstart, sub_smul, one_smul]
      abel
    rw [lineSide, e, planeDet_smul_right, hd]
    ring

/-- If the end point of the edge `a` projects to the point of parameter `s` of the projected edge
`h`, and the start point of `a` does not lie on the line of `h`, then the lines of `a` and `h`
meet at the parameter `1` of `a` and the parameter `s` of `h`. -/
theorem xParam_of_end (v : ι → E) {a h : ι} {s : ℝ}
    (hend : π (v (next a)) = π (edgePoint next v h s)) (ha : lineSide π next v h a ≠ 0) :
    planeDet (pdir π next v a) (pdir π next v h) = lineSide π next v h a ∧
      xParam π next v a h = 1 ∧ xParam π next v h a = s := by
  have hd := planeDet_pdir_eq_lineSide (π := π) (next := next) v a h
  rw [(lineSide_of_end v hend).1, sub_zero] at hd
  have hne : planeDet (pdir π next v a) (pdir π next v h) ≠ 0 := by rw [hd]; exact ha
  have := xParam_of_map_edgePoint_eq hne (s := 1) (t := s) (by rw [edgePoint_one]; exact hend)
  exact ⟨hd, this.1.symm, this.2.symm⟩

/-- If the start point of the edge `a` projects to the point of parameter `s` of the projected
edge `h`, and the end point of `a` does not lie on the line of `h`, then the lines of `a` and `h`
meet at the parameter `0` of `a` and the parameter `s` of `h`. -/
theorem xParam_of_start (v : ι → E) {a h : ι} {s : ℝ}
    (hstart : π (v a) = π (edgePoint next v h s)) (ha : lineSide π next v h (next a) ≠ 0) :
    planeDet (pdir π next v a) (pdir π next v h) = -lineSide π next v h (next a) ∧
      xParam π next v a h = 0 ∧ xParam π next v h a = s := by
  have hd := planeDet_pdir_eq_lineSide (π := π) (next := next) v a h
  rw [(lineSide_of_start v hstart).1, zero_sub] at hd
  have hne : planeDet (pdir π next v a) (pdir π next v h) ≠ 0 := by
    rw [hd]; exact neg_ne_zero.mpr ha
  have := xParam_of_map_edgePoint_eq hne (s := 0) (t := s) (by rw [edgePoint_zero]; exact hstart)
  exact ⟨hd, this.1.symm, this.2.symm⟩

/-- In an embedded configuration, seen through a projection and a height that together separate
points, a vertex whose projection lies in the interior of a projected edge is not at the height
of that edge. -/
theorem height_ne_of_isEmbedded {v : ι → E} (hπz : ∀ x y : E, π x = π y → z x = z y → x = y)
    (hv : IsEmbedded next v) {m h : ι} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hm : π (v m) = π (edgePoint next v h s)) : z (v m) ≠ z (edgePoint next v h s) := by
  intro hz
  have e : edgePoint next v m 0 = edgePoint next v h s := by
    rw [edgePoint_zero]
    exact hπz _ _ hm hz
  have := (hv m h 0 ⟨le_rfl, zero_lt_one⟩ s ⟨hs.1.le, hs.2⟩ e).2
  exact hs.1.ne this

section Family

variable {X : Type*} [TopologicalSpace X] {v : X → ι → E} {x₀ : X}

/-- The side function of a continuous family of configurations is continuous. -/
theorem continuousAt_lineSide (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) (h c : ι) :
    ContinuousAt (fun x => lineSide π next (v x) h c) x₀ :=
  continuousAt_planeDet_comp (continuousAt_pdir hv h)
    ((π.continuous.continuousAt.comp (hv c)).sub (π.continuous.continuousAt.comp (hv h)))

/-- **An edge arriving on another edge.**  Suppose that in the configuration `v x₀` the end point
of the edge `a` projects to an interior point of the projected edge `h`, while the start point of
`a` does not project onto the line of `h`.  Then for all configurations of the family near
`v x₀` the edges `a` and `h` cross exactly when the two end points of `a` project strictly to
opposite sides of the line of `h`. -/
theorem eventually_crosses_iff_of_end (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a h : ι}
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hend : π (v x₀ (next a)) = π (edgePoint next (v x₀) h s))
    (ha : lineSide π next (v x₀) h a ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (Crosses π next (v x) a h ↔
      lineSide π next (v x) h a * lineSide π next (v x) h (next a) < 0) := by
  obtain ⟨-, e1, e2⟩ := lineSide_of_end (v x₀) hend
  have key : lineSide π next (v x₀) a h * lineSide π next (v x₀) a (next h) < 0 := by
    rw [e1, e2]
    have h1 : 0 < lineSide π next (v x₀) h a ^ 2 := by positivity
    have h2 : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
    nlinarith [mul_pos h2 h1]
  have hc := ((continuousAt_lineSide (π := π) (next := next) hv a h).mul
    (continuousAt_lineSide hv a (next h))).eventually (Iio_mem_nhds key)
  filter_upwards [hc] with x hx
  rw [crosses_iff_lineSide]
  exact and_iff_left hx

/-- **An edge leaving from another edge.**  Suppose that in the configuration `v x₀` the start
point of the edge `a` projects to an interior point of the projected edge `h`, while the end
point of `a` does not project onto the line of `h`.  Then for all configurations of the family
near `v x₀` the edges `a` and `h` cross exactly when the two end points of `a` project strictly
to opposite sides of the line of `h`. -/
theorem eventually_crosses_iff_of_start (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a h : ι}
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hstart : π (v x₀ a) = π (edgePoint next (v x₀) h s))
    (ha : lineSide π next (v x₀) h (next a) ≠ 0) :
    ∀ᶠ x in 𝓝 x₀, (Crosses π next (v x) a h ↔
      lineSide π next (v x) h a * lineSide π next (v x) h (next a) < 0) := by
  obtain ⟨-, e1, e2⟩ := lineSide_of_start (v x₀) hstart
  have key : lineSide π next (v x₀) a h * lineSide π next (v x₀) a (next h) < 0 := by
    rw [e1, e2]
    have h1 : 0 < lineSide π next (v x₀) h (next a) ^ 2 := by positivity
    have h2 : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
    nlinarith [mul_pos h2 h1]
  have hc := ((continuousAt_lineSide (π := π) (next := next) hv a h).mul
    (continuousAt_lineSide hv a (next h))).eventually (Iio_mem_nhds key)
  filter_upwards [hc] with x hx
  rw [crosses_iff_lineSide]
  exact and_iff_left hx

/-- When the end point of the edge `a` arrives on the projected edge `h` at its parameter `s`,
the gap of `a` over `h` tends to the height of that end point above the edge `h`. -/
theorem tendsto_gap_of_end (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a h : ι} {s : ℝ}
    (hend : π (v x₀ (next a)) = π (edgePoint next (v x₀) h s))
    (ha : lineSide π next (v x₀) h a ≠ 0) :
    Tendsto (fun x => gap π z next (v x) a h) (𝓝 x₀)
      (𝓝 (z (v x₀ (next a)) - z (edgePoint next (v x₀) h s))) := by
  obtain ⟨hd, e1, e2⟩ := xParam_of_end (v x₀) hend ha
  have hc := continuousAt_gap (π := π) (z := z) (next := next) hv (a := a) (b := h)
    (by rw [hd]; exact ha)
  rw [ContinuousAt, gap, e1, e2, edgePoint_one] at hc
  exact hc

/-- When the start point of the edge `a` lies on the projected edge `h` at its parameter `s`,
the gap of `a` over `h` tends to the height of that start point above the edge `h`. -/
theorem tendsto_gap_of_start (hv : ∀ a, ContinuousAt (fun x => v x a) x₀) {a h : ι} {s : ℝ}
    (hstart : π (v x₀ a) = π (edgePoint next (v x₀) h s))
    (ha : lineSide π next (v x₀) h (next a) ≠ 0) :
    Tendsto (fun x => gap π z next (v x) a h) (𝓝 x₀)
      (𝓝 (z (v x₀ a) - z (edgePoint next (v x₀) h s))) := by
  obtain ⟨hd, e1, e2⟩ := xParam_of_start (v x₀) hstart ha
  have hc := continuousAt_gap (π := π) (z := z) (next := next) hv (a := a) (b := h)
    (by rw [hd]; exact neg_ne_zero.mpr ha)
  rw [ContinuousAt, gap, e1, e2, edgePoint_zero] at hc
  exact hc

/-- For two real numbers `p`, `q` of the same sign, a third number has the sign opposite to `q`
exactly when it has the sign opposite to `p`. -/
theorem mul_neg_iff_mul_neg_of_mul_pos {p q l : ℝ} (h : 0 < p * q) : l * q < 0 ↔ p * l < 0 := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [mul_neg_iff, mul_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact Or.inl ⟨hp, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨h2, hq⟩
      · linarith
  · rw [mul_neg_iff, mul_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inr ⟨hp, h1⟩
      · linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact Or.inl ⟨h2, hq⟩

/-- For two real numbers `p`, `q` of opposite signs, a third number has the sign opposite to `q`
exactly when it has the sign of `p`. -/
theorem mul_neg_iff_mul_pos_of_mul_neg {p q l : ℝ} (h : p * q < 0) : l * q < 0 ↔ 0 < p * l := by
  rcases mul_neg_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rw [mul_neg_iff, mul_pos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨hp, h1⟩
      · linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h2, hq⟩
      · linarith
  · rw [mul_neg_iff, mul_pos_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact Or.inr ⟨hp, h1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · exact Or.inr ⟨h2, hq⟩

end Family

end Reidemeister
