/-
The fundamental group of the standard handlebody, with its crossing function.
-/
import Canon.Manifold3.Handlebody
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.PuncturedTorus
import Canon.Lemmas.FundamentalGroup.PuncturedTorus.Basic
import Canon.Lemmas.Knot.BridgeArcsFree
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Subpath
import Canon.Lemmas.Manifold3.HandlebodyCrossing.Basic

/-!
# The fundamental group of the standard handlebody

The standard handlebody `Manifold3.handlebody g` is the product of the disc with `g` holes and
the unit interval.  Cut it along the half-strips that go up from the holes: over the hole
about `k`, the points `(x + iy, s)` with `|x - k| ≤ 1 / 4` and `0 ≤ y`.  What remains
(`Manifold3.handlebodyCut`) is pushed down onto an arc below the holes and is simply connected.
The points near the half-strip over the hole about `k` (`Manifold3.handlebodyColumn`) form a
simply connected set, which is pushed radially away from the hole onto its top point, and the
columns of different holes are disjoint.  A column meets the cut handlebody in its two sides
(`Manifold3.handlebodySide`), each of which is path connected.  So
`FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ` applies.

The resulting isomorphism with the free group comes with a crossing function on paths
(`Manifold3.IsHandleCrossing`).  It computes the class of a loop from a subdivision of the loop
into pieces inside the cut handlebody and pieces inside one column
(`Manifold3.IsHandleCrossing.map_of_crossing`).
-/

namespace Manifold3

open Set unitInterval MulOpposite

/-! ### Real coordinates -/

/-! ### The cut handlebody -/

/-! ### The columns over the holes -/

/-! ### The two sides of a column -/

/-! ### The crossing function -/

/-! ### Straight paths at height `0` -/

/-- The points of the straight path between two points at height `0`. -/
theorem segment_mk_apply (x₁ y₁ x₂ y₂ : ℝ) (t : I) :
    Path.segment ((⟨x₁, y₁⟩ : ℂ), (0 : ℝ)) ((⟨x₂, y₂⟩ : ℂ), (0 : ℝ)) t =
      ((⟨(1 - t) * x₁ + t * x₂, (1 - t) * y₁ + t * y₂⟩ : ℂ), (0 : ℝ)) := by
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp

/-- The point `(x + iy, 0)` lies in the standard handlebody when `x + iy` lies in the disc and
outside the holes. -/
theorem mk_mem_handlebody_iff (g : ℕ) (x y : ℝ) :
    ((⟨x, y⟩ : ℂ), (0 : ℝ)) ∈ handlebody g ↔ x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 ∧
      ∀ k : ℕ, k < g → 1 / 16 ≤ (x - k) ^ 2 + y ^ 2 := by
  rw [mem_handlebody_iff]
  simp

/-- A point `x + iy` with `|x - k| ≤ 1 / 2` for a hole `k` and `|y| ≤ 1 / 2` lies in the disc
of radius `g + 1`. -/
theorem sq_add_sq_le_of_abs_sub_le {g k : ℕ} (hk : k < g) {x y : ℝ} (hx : |x - k| ≤ 1 / 2)
    (hy : |y| ≤ 1 / 2) : x ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2 := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ x + 1 / 2 by linarith)
    (show (0 : ℝ) ≤ (g : ℝ) - 1 / 2 - x by linarith),
    mul_nonneg (show (0 : ℝ) ≤ y + 1 / 2 by linarith) (show (0 : ℝ) ≤ 1 / 2 - y by linarith)]

/-- A straight path at the depth `1 / 2` below the centres of the holes lies in the cut
handlebody. -/
theorem lowSegment_mem_handlebodyCut (g : ℕ) {x₁ x₂ : ℝ} (h₁ : |x₁| ≤ g + 1 / 2)
    (h₂ : |x₂| ≤ g + 1 / 2) (t : I) :
    Path.segment ((⟨x₁, -(1 / 2)⟩ : ℂ), (0 : ℝ)) ((⟨x₂, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyCut g := by
  rw [segment_mk_apply]
  obtain ⟨ht0, ht1⟩ := t.2
  obtain ⟨a1, a2⟩ := abs_le.1 h₁
  obtain ⟨b1, b2⟩ := abs_le.1 h₂
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have c1 : -((g : ℝ) + 1 / 2) ≤ (1 - (t : ℝ)) * x₁ + t * x₂ := by nlinarith
  have c2 : (1 - (t : ℝ)) * x₁ + t * x₂ ≤ (g : ℝ) + 1 / 2 := by nlinarith
  refine ⟨(mk_mem_handlebody_iff g _ _).2 ⟨?_, fun k _ => ?_⟩, fun k _ h => ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg ((1 - (t : ℝ)) * x₁ + t * x₂ - k)]
  · have h2 : (0 : ℝ) ≤ (1 - (t : ℝ)) * -(1 / 2) + t * -(1 / 2) := h.2
    nlinarith

/-- A vertical straight path beside the hole about `k`, at a distance between `1 / 4` and
`1 / 2` from its axis and at heights between `-1 / 2` and `1 / 2`, lies in the cut
handlebody. -/
theorem sideSegment_mem_handlebodyCut {g k : ℕ} (hk : k < g) {d : ℝ} (hd : 1 / 4 < |d|)
    (hd' : |d| < 1 / 2) {y₁ y₂ : ℝ} (h₁ : |y₁| ≤ 1 / 2) (h₂ : |y₂| ≤ 1 / 2) (t : I) :
    Path.segment ((⟨k + d, y₁⟩ : ℂ), (0 : ℝ)) ((⟨k + d, y₂⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyCut g := by
  rw [segment_mk_apply]
  obtain ⟨ht0, ht1⟩ := t.2
  obtain ⟨a1, a2⟩ := abs_le.1 h₁
  obtain ⟨b1, b2⟩ := abs_le.1 h₂
  have hx : (1 - (t : ℝ)) * ((k : ℝ) + d) + t * ((k : ℝ) + d) = k + d := by ring
  have hy : |(1 - (t : ℝ)) * y₁ + t * y₂| ≤ 1 / 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hxk : |(k : ℝ) + d - k| < 1 / 2 := by simpa using hd'
  rw [hx]
  refine ⟨(mk_mem_handlebody_iff g _ _).2 ⟨?_, fun j _ => ?_⟩, fun j _ h => ?_⟩
  · exact sq_add_sq_le_of_abs_sub_le hk hxk.le hy
  · by_cases hjk : j = k
    · subst hjk
      have h3 : 1 / 16 < ((j : ℝ) + d - j) ^ 2 :=
        sixteenth_lt_sq_of_quarter_lt_abs (by simpa using hd)
      nlinarith [sq_nonneg ((1 - (t : ℝ)) * y₁ + t * y₂)]
    · have h3 := half_lt_abs_sub_natCast hjk hxk
      nlinarith [abs_nonneg ((k : ℝ) + d - j), sq_abs ((k : ℝ) + d - j),
        sq_nonneg ((1 - (t : ℝ)) * y₁ + t * y₂)]
  · have h1 : |(k : ℝ) + d - j| ≤ 1 / 4 := h.1
    by_cases hjk : j = k
    · subst hjk
      rw [add_sub_cancel_left] at h1
      linarith
    · have h3 := half_lt_abs_sub_natCast hjk hxk
      linarith

/-- A horizontal straight path at the height `1 / 2` over the hole about `k`, between two
points at distance less than `1 / 2` from the axis of the hole, lies in the column over this
hole. -/
theorem topSegment_mem_handlebodyColumn {g k : ℕ} (hk : k < g) {d₁ d₂ : ℝ} (h₁ : |d₁| < 1 / 2)
    (h₂ : |d₂| < 1 / 2) (t : I) :
    Path.segment ((⟨k + d₁, 1 / 2⟩ : ℂ), (0 : ℝ)) ((⟨k + d₂, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyColumn g k := by
  rw [segment_mk_apply]
  obtain ⟨ht0, ht1⟩ := t.2
  obtain ⟨a1, a2⟩ := abs_lt.1 h₁
  obtain ⟨b1, b2⟩ := abs_lt.1 h₂
  have hx : (1 - (t : ℝ)) * ((k : ℝ) + d₁) + t * ((k : ℝ) + d₂) - k =
      (1 - (t : ℝ)) * d₁ + t * d₂ := by ring
  have hy : (1 - (t : ℝ)) * (1 / 2) + t * (1 / 2) = 1 / 2 := by ring
  have hd : |(1 - (t : ℝ)) * d₁ + t * d₂| < 1 / 2 := by
    rw [abs_lt]
    constructor
    · rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · nlinarith
    · rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · nlinarith
  rw [hy]
  refine ⟨(mk_mem_handlebody_iff g _ _).2 ⟨?_, fun j _ => ?_⟩, ?_, ?_⟩
  · exact sq_add_sq_le_of_abs_sub_le hk (by rw [hx]; exact hd.le) (by norm_num)
  · nlinarith [sq_nonneg ((1 - (t : ℝ)) * ((k : ℝ) + d₁) + t * ((k : ℝ) + d₂) - j)]
  · show |(1 - (t : ℝ)) * ((k : ℝ) + d₁) + t * ((k : ℝ) + d₂) - k| < 1 / 2
    rw [hx]
    exact hd
  · show -2 * |(1 - (t : ℝ)) * ((k : ℝ) + d₁) + t * ((k : ℝ) + d₂) - k| < 1 / 2
    rw [hx]
    linarith [abs_nonneg ((1 - (t : ℝ)) * d₁ + t * d₂)]

/-- A point at height `y` on the right of the hole about `k`, at a distance between `1 / 4` and
`1 / 2` from its axis, lies on the right side of the column over this hole. -/
theorem right_mem_handlebodySide {g k : ℕ} (hk : k < g) {d y : ℝ} (hd : 1 / 4 < d)
    (hd' : d < 1 / 2) (hy : |y| ≤ 1 / 2) :
    ((⟨k + d, y⟩ : ℂ), (0 : ℝ)) ∈ handlebodySide g k 1 := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  refine mem_handlebodySide_of hk (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_ le_rfl zero_le_one
  · show 0 < 1 * ((k : ℝ) + d - k)
    linarith
  · show 1 * ((k : ℝ) + d - k) < 1 / 2
    linarith
  · show -2 * (1 * ((k : ℝ) + d - k)) < y
    linarith
  · show 1 * ((k : ℝ) + d - k) ≤ 1 / 4 → y < 0
    intro h
    linarith
  · show ((k : ℝ) + d) ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2
    exact sq_add_sq_le_of_abs_sub_le hk (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith) hy
  · show 1 / 16 ≤ (1 * ((k : ℝ) + d - k)) ^ 2 + y ^ 2
    nlinarith [sq_nonneg y]

/-- A point at height `y` on the left of the hole about `k`, at a distance between `1 / 4` and
`1 / 2` from its axis, lies on the left side of the column over this hole. -/
theorem left_mem_handlebodySide {g k : ℕ} (hk : k < g) {d y : ℝ} (hd : 1 / 4 < d)
    (hd' : d < 1 / 2) (hy : |y| ≤ 1 / 2) :
    ((⟨k - d, y⟩ : ℂ), (0 : ℝ)) ∈ handlebodySide g k (-1) := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  refine mem_handlebodySide_of hk (Or.inr rfl) ?_ ?_ ?_ ?_ ?_ ?_ le_rfl zero_le_one
  · show 0 < -1 * ((k : ℝ) - d - k)
    linarith
  · show -1 * ((k : ℝ) - d - k) < 1 / 2
    linarith
  · show -2 * (-1 * ((k : ℝ) - d - k)) < y
    linarith
  · show -1 * ((k : ℝ) - d - k) ≤ 1 / 4 → y < 0
    intro h
    linarith
  · show ((k : ℝ) - d) ^ 2 + y ^ 2 ≤ ((g : ℝ) + 1) ^ 2
    refine sq_add_sq_le_of_abs_sub_le hk ?_ hy
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith
  · show 1 / 16 ≤ (-1 * ((k : ℝ) - d - k)) ^ 2 + y ^ 2
    nlinarith [sq_nonneg y]

/-- The sum of a hole `k` and of a number of absolute value at most `1 / 2` is at most
`g + 1 / 2` in absolute value. -/
theorem abs_natCast_add_le {g k : ℕ} (hk : k < g) {d : ℝ} (hd : |d| ≤ 1 / 2) :
    |(k : ℝ) + d| ≤ g + 1 / 2 := by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The straight path at depth `1 / 2` from the base point to a point below the hole about `k`
or beside it, on its right, lies in the cut handlebody. -/
theorem outSegment_mem_handlebodyCut {g k : ℕ} (hk : k < g) {d : ℝ} (hd : |d| ≤ 1 / 2) (t : I) :
    Path.segment ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyCut g :=
  lowSegment_mem_handlebodyCut g (by rw [abs_zero]; positivity) (abs_natCast_add_le hk hd) t

/-- The straight path at depth `1 / 2` to the base point from a point below the hole about `k`
or beside it, on its left, lies in the cut handlebody. -/
theorem backSegment_mem_handlebodyCut {g k : ℕ} (hk : k < g) {d : ℝ} (hd : |d| ≤ 1 / 2)
    (t : I) :
    Path.segment ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyCut g :=
  lowSegment_mem_handlebodyCut g
    (by rw [sub_eq_add_neg]; exact abs_natCast_add_le hk (by rwa [abs_neg]))
    (by rw [abs_zero]; positivity) t

/-- A vertical straight path on the right of the hole about `k`, at a distance between `1 / 4`
and `1 / 2` from its axis and at heights between `-1 / 2` and `1 / 2`, lies in the cut
handlebody. -/
theorem rightSegment_mem_handlebodyCut {g k : ℕ} (hk : k < g) {d : ℝ} (hd : 1 / 4 < d)
    (hd' : d < 1 / 2) {y₁ y₂ : ℝ} (h₁ : |y₁| ≤ 1 / 2) (h₂ : |y₂| ≤ 1 / 2) (t : I) :
    Path.segment ((⟨k + d, y₁⟩ : ℂ), (0 : ℝ)) ((⟨k + d, y₂⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyCut g :=
  sideSegment_mem_handlebodyCut hk (by rwa [abs_of_pos (by linarith)])
    (by rwa [abs_of_pos (by linarith)]) h₁ h₂ t

/-- A vertical straight path on the left of the hole about `k`, at a distance between `1 / 4`
and `1 / 2` from its axis and at heights between `-1 / 2` and `1 / 2`, lies in the cut
handlebody. -/
theorem leftSegment_mem_handlebodyCut {g k : ℕ} (hk : k < g) {d : ℝ} (hd : 1 / 4 < d)
    (hd' : d < 1 / 2) {y₁ y₂ : ℝ} (h₁ : |y₁| ≤ 1 / 2) (h₂ : |y₂| ≤ 1 / 2) (t : I) :
    Path.segment ((⟨k - d, y₁⟩ : ℂ), (0 : ℝ)) ((⟨k - d, y₂⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyCut g := by
  have h := sideSegment_mem_handlebodyCut hk (d := -d)
    (by rwa [abs_neg, abs_of_pos (by linarith)]) (by rwa [abs_neg, abs_of_pos (by linarith)])
    h₁ h₂ t
  rwa [← sub_eq_add_neg] at h

/-- The horizontal straight path at the height `1 / 2` over the hole about `k`, from its right
to its left, lies in the column over this hole. -/
theorem overSegment_mem_handlebodyColumn {g k : ℕ} (hk : k < g) {d₁ d₂ : ℝ}
    (h₁ : |d₁| < 1 / 2) (h₂ : |d₂| < 1 / 2) (t : I) :
    Path.segment ((⟨k + d₁, 1 / 2⟩ : ℂ), (0 : ℝ)) ((⟨k - d₂, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈
      handlebodyColumn g k := by
  have h := topSegment_mem_handlebodyColumn hk (d₁ := d₁) (d₂ := -d₂) h₁ (by rwa [abs_neg]) t
  rwa [← sub_eq_add_neg] at h

/-! ### Crossing functions and the loops around the holes -/

/-- A crossing function has the value of the generator `k` on the loop that runs
counterclockwise around the hole about `k`: from the base point to the right below the hole, up
on its right, to the left over it, down on its left, and back. -/
theorem IsHandleCrossing.map_counterclockwise {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    {k : ℕ} (hk : k < g) {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2)
    (h₁ : ∀ t, Path.segment ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₂ : ∀ t, Path.segment ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨k + d, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₃ : ∀ t, Path.segment ((⟨k + d, 1 / 2⟩ : ℂ), (0 : ℝ))
      ((⟨k - d, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₄ : ∀ t, Path.segment ((⟨k - d, 1 / 2⟩ : ℂ), (0 : ℝ))
      ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₅ : ∀ t, Path.segment ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g) :
    Ψ _ _ ((((((Path.segment _ _).subtypeMk h₁).trans ((Path.segment _ _).subtypeMk h₂)).trans
      ((Path.segment _ _).subtypeMk h₃)).trans ((Path.segment _ _).subtypeMk h₄)).trans
      ((Path.segment _ _).subtypeMk h₅)) = op (FreeGroup.of ⟨k, hk⟩) := by
  have hdabs : |d| ≤ 1 / 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hdlt : |d| < 1 / 2 := by rwa [abs_of_pos (by linarith)]
  have hy₁ : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num
  have hy₂ : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have e₁ := h.map_cut ((Path.segment _ _).subtypeMk h₁)
    fun t => outSegment_mem_handlebodyCut hk hdabs t
  have e₂ := h.map_cut ((Path.segment _ _).subtypeMk h₂)
    fun t => rightSegment_mem_handlebodyCut hk hd hd' hy₁ hy₂ t
  have e₃ := h.map_leftward ⟨k, hk⟩ ((Path.segment _ _).subtypeMk h₃)
    (fun t => overSegment_mem_handlebodyColumn hk hdlt hdlt t)
    (right_mem_handlebodySide hk hd hd' hy₂) (left_mem_handlebodySide hk hd hd' hy₂)
  have e₄ := h.map_cut ((Path.segment _ _).subtypeMk h₄)
    fun t => leftSegment_mem_handlebodyCut hk hd hd' hy₂ hy₁ t
  have e₅ := h.map_cut ((Path.segment _ _).subtypeMk h₅)
    fun t => backSegment_mem_handlebodyCut hk hdabs t
  rw [h.map_trans, h.map_trans, h.map_trans, h.map_trans, e₁, e₂, e₃, e₄, e₅, one_mul, one_mul,
    mul_one, mul_one]

/-- A crossing function has the value of the inverse of the generator `k` on the loop that runs
clockwise around the hole about `k`: from the base point to the left below the hole, up on its
left, to the right over it, down on its right, and back. -/
theorem IsHandleCrossing.map_clockwise {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    {k : ℕ} (hk : k < g) {d : ℝ} (hd : 1 / 4 < d) (hd' : d < 1 / 2)
    (h₁ : ∀ t, Path.segment ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₂ : ∀ t, Path.segment ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨k - d, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₃ : ∀ t, Path.segment ((⟨k - d, 1 / 2⟩ : ℂ), (0 : ℝ))
      ((⟨k + d, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₄ : ∀ t, Path.segment ((⟨k + d, 1 / 2⟩ : ℂ), (0 : ℝ))
      ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₅ : ∀ t, Path.segment ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g) :
    Ψ _ _ ((((((Path.segment _ _).subtypeMk h₁).trans ((Path.segment _ _).subtypeMk h₂)).trans
      ((Path.segment _ _).subtypeMk h₃)).trans ((Path.segment _ _).subtypeMk h₄)).trans
      ((Path.segment _ _).subtypeMk h₅)) = op (FreeGroup.of ⟨k, hk⟩)⁻¹ := by
  have hdabs : |d| ≤ 1 / 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hdlt : |d| < 1 / 2 := by rwa [abs_of_pos (by linarith)]
  have hy₁ : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num
  have hy₂ : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have h0 : |(0 : ℝ)| ≤ g + 1 / 2 := by
    rw [abs_zero]
    positivity
  have hl : |(k : ℝ) - d| ≤ g + 1 / 2 := by
    rw [sub_eq_add_neg]
    exact abs_natCast_add_le hk (by rwa [abs_neg])
  have e₁ := h.map_cut ((Path.segment _ _).subtypeMk h₁)
    fun t => lowSegment_mem_handlebodyCut g h0 hl t
  have e₂ := h.map_cut ((Path.segment _ _).subtypeMk h₂)
    fun t => leftSegment_mem_handlebodyCut hk hd hd' hy₁ hy₂ t
  have e₃ := h.map_rightward ⟨k, hk⟩ ((Path.segment _ _).subtypeMk h₃)
    (fun t => by
      have h' := topSegment_mem_handlebodyColumn hk (d₁ := -d) (d₂ := d)
        (by rwa [abs_neg]) hdlt t
      rwa [← sub_eq_add_neg] at h')
    (left_mem_handlebodySide hk hd hd' hy₂) (right_mem_handlebodySide hk hd hd' hy₂)
  have e₄ := h.map_cut ((Path.segment _ _).subtypeMk h₄)
    fun t => rightSegment_mem_handlebodyCut hk hd hd' hy₂ hy₁ t
  have e₅ := h.map_cut ((Path.segment _ _).subtypeMk h₅)
    fun t => lowSegment_mem_handlebodyCut g (abs_natCast_add_le hk hdabs) h0 t
  rw [h.map_trans, h.map_trans, h.map_trans, h.map_trans, e₁, e₂, e₃, e₄, e₅, one_mul, one_mul,
    mul_one, mul_one]

/-- A crossing function has the value `1` on the loop that passes below the hole about `k`: from
the base point to the right below the hole, to the left below it, and back. -/
theorem IsHandleCrossing.map_below {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    {k : ℕ} (hk : k < g) {d : ℝ} (hd : |d| ≤ 1 / 2)
    (h₁ : ∀ t, Path.segment ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₂ : ∀ t, Path.segment ((⟨k + d, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g)
    (h₃ : ∀ t, Path.segment ((⟨k - d, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebody g) :
    Ψ _ _ ((((Path.segment _ _).subtypeMk h₁).trans ((Path.segment _ _).subtypeMk h₂)).trans
      ((Path.segment _ _).subtypeMk h₃)) = 1 := by
  have hl : |(k : ℝ) - d| ≤ g + 1 / 2 := by
    rw [sub_eq_add_neg]
    exact abs_natCast_add_le hk (by rwa [abs_neg])
  have e₁ := h.map_cut ((Path.segment _ _).subtypeMk h₁)
    fun t => outSegment_mem_handlebodyCut hk hd t
  have e₂ := h.map_cut ((Path.segment _ _).subtypeMk h₂)
    fun t => lowSegment_mem_handlebodyCut g (abs_natCast_add_le hk hd) hl t
  have e₃ := h.map_cut ((Path.segment _ _).subtypeMk h₃)
    fun t => backSegment_mem_handlebodyCut hk hd t
  rw [h.map_trans, h.map_trans, e₁, e₂, e₃, one_mul, one_mul]

/-- A generator of a free group is not its own inverse. -/
theorem freeGroup_of_inv_ne {ι : Type*} (i : ι) : (FreeGroup.of i)⁻¹ ≠ FreeGroup.of i := by
  intro h
  have h2 := congrArg (FreeGroup.lift fun _ : ι => Multiplicative.ofAdd (1 : ℤ)) h
  rw [map_inv, FreeGroup.lift_apply_of] at h2
  have h3 : (-1 : ℤ) = 1 := congrArg Multiplicative.toAdd h2
  omega

/-- There is a loop at the base point that crosses the handle of index `i` exactly once, from
right to left: it runs inside the cut handlebody to a point on the right side of the column
over the hole about `i`, inside this column to a point on its left side, and back inside the
cut handlebody. -/
theorem exists_crossing_paths (g : ℕ) (i : Fin g) :
    ∃ (a b : handlebody g)
      (ζ₁ : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g) a)
      (κ : Path a b)
      (ζ₂ : Path b (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g)),
      (∀ t, (ζ₁ t : ℂ × ℝ) ∈ handlebodyCut g) ∧ (∀ t, (κ t : ℂ × ℝ) ∈ handlebodyColumn g i) ∧
      (a : ℂ × ℝ) ∈ handlebodySide g i 1 ∧ (b : ℂ × ℝ) ∈ handlebodySide g i (-1) ∧
      ∀ t, (ζ₂ t : ℂ × ℝ) ∈ handlebodyCut g := by
  have hy₁ : |(-(1 / 2) : ℝ)| ≤ 1 / 2 := by norm_num
  have hy₂ : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  have hd : (1 / 4 : ℝ) < 3 / 8 := by norm_num
  have hd' : (3 / 8 : ℝ) < 1 / 2 := by norm_num
  have hdabs : |(3 / 8 : ℝ)| ≤ 1 / 2 := by norm_num
  have hdlt : |(3 / 8 : ℝ)| < 1 / 2 := by norm_num
  have m₁ : ∀ t, Path.segment ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨i + 3 / 8, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebodyCut g :=
    fun t => outSegment_mem_handlebodyCut i.2 hdabs t
  have m₂ : ∀ t, Path.segment ((⟨i + 3 / 8, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨i + 3 / 8, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈ handlebodyCut g :=
    fun t => rightSegment_mem_handlebodyCut i.2 hd hd' hy₁ hy₂ t
  have m₃ : ∀ t, Path.segment ((⟨i + 3 / 8, 1 / 2⟩ : ℂ), (0 : ℝ))
      ((⟨i - 3 / 8, 1 / 2⟩ : ℂ), (0 : ℝ)) t ∈ handlebodyColumn g i :=
    fun t => overSegment_mem_handlebodyColumn i.2 hdlt hdlt t
  have m₄ : ∀ t, Path.segment ((⟨i - 3 / 8, 1 / 2⟩ : ℂ), (0 : ℝ))
      ((⟨i - 3 / 8, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebodyCut g :=
    fun t => leftSegment_mem_handlebodyCut i.2 hd hd' hy₂ hy₁ t
  have m₅ : ∀ t, Path.segment ((⟨i - 3 / 8, -(1 / 2)⟩ : ℂ), (0 : ℝ))
      ((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)) t ∈ handlebodyCut g :=
    fun t => backSegment_mem_handlebodyCut i.2 hdabs t
  refine ⟨_, _,
    ((Path.segment _ _).subtypeMk fun t => handlebodyCut_subset g (m₁ t)).trans
      ((Path.segment _ _).subtypeMk fun t => handlebodyCut_subset g (m₂ t)),
    (Path.segment _ _).subtypeMk fun t => handlebodyColumn_subset g i (m₃ t),
    ((Path.segment _ _).subtypeMk fun t => handlebodyCut_subset g (m₄ t)).trans
      ((Path.segment _ _).subtypeMk fun t => handlebodyCut_subset g (m₅ t)),
    ?_, fun t => m₃ t, right_mem_handlebodySide i.2 hd hd' hy₂,
    left_mem_handlebodySide i.2 hd hd' hy₂, ?_⟩
  · exact Path.trans_mem (s := (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyCut g)
      (fun t => m₁ t) (fun t => m₂ t)
  · exact Path.trans_mem (s := (Subtype.val : handlebody g → ℂ × ℝ) ⁻¹' handlebodyCut g)
      (fun t => m₄ t) (fun t => m₅ t)

/-- The isomorphism of a crossing function sends to the generator `i` the class of every loop
at the base point that crosses the handle of index `i` exactly once, from right to left. -/
theorem IsHandleCrossing.map_crossing {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    (i : Fin g) {a b : handlebody g}
    (ζ₁ : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g) a)
    (κ : Path a b)
    (ζ₂ : Path b (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g))
    (h₁ : ∀ t, (ζ₁ t : ℂ × ℝ) ∈ handlebodyCut g)
    (hκ : ∀ t, (κ t : ℂ × ℝ) ∈ handlebodyColumn g i) (ha : (a : ℂ × ℝ) ∈ handlebodySide g i 1)
    (hb : (b : ℂ × ℝ) ∈ handlebodySide g i (-1)) (h₂ : ∀ t, (ζ₂ t : ℂ × ℝ) ∈ handlebodyCut g) :
    ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((ζ₁.trans κ).trans ζ₂))) =
      FreeGroup.of i := by
  rw [h.map_loop, h.map_trans, h.map_trans, h.map_cut ζ₁ h₁, h.map_cut ζ₂ h₂,
    h.map_leftward i κ hκ ha hb, one_mul, mul_one, unop_op]

/-! ### Loops that cross one handle once -/

/-- A function of the paths of a space does not depend on the names of the end points. -/
theorem crossing_cast {X α : Type*} [TopologicalSpace X] (Ψ : ∀ a b : X, Path a b → α)
    {a a' b b' : X} (ha : a' = a) (hb : b' = b) (p : Path a b) :
    Ψ a' b' (p.cast ha hb) = Ψ a b p := by
  subst ha hb
  rfl

/-- A crossing function is multiplicative along a subdivision of a path into three pieces. -/
theorem IsHandleCrossing.map_subpath {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    {a b : handlebody g} (γ : Path a b) (s t : I) :
    Ψ _ _ γ = Ψ _ _ (γ.subpath 0 s) * Ψ _ _ (γ.subpath s t) * Ψ _ _ (γ.subpath t 1) := by
  have e1 : Ψ _ _ (γ.subpath 0 1) = Ψ _ _ γ := by
    rw [Path.subpath_zero_one]
    exact crossing_cast Ψ γ.source γ.target γ
  rw [← e1, ← h.map_homotopic _ _ ⟨Path.Homotopy.subpathTransSubpath γ 0 t 1⟩, h.map_trans,
    ← h.map_homotopic _ _ ⟨Path.Homotopy.subpathTransSubpath γ 0 s t⟩, h.map_trans]

/-- The points of a piece of a path are points of the path at the times of the piece. -/
theorem exists_eq_subpath_apply {X : Type*} [TopologicalSpace X] {a b : X} (γ : Path a b)
    {s t : I} (hst : s ≤ t) (u : I) : ∃ v : I, s ≤ v ∧ v ≤ t ∧ γ v = γ.subpath s t u := by
  have hu : γ.subpath s t u ∈ range (γ.subpath s t) := mem_range_self u
  rw [Path.range_subpath_of_le γ s t hst] at hu
  obtain ⟨v, hv, hvu⟩ := hu
  exact ⟨v, hv.1, hv.2, hvu⟩

/-- **A loop that crosses the handle of index `i` once, from right to left.** A crossing function
sends to the generator `i` the class of every loop at the base point that stays in the cut
handlebody up to a time `s`, then in the column over the hole about `i` up to a time `t`, going
from the right of the line `x = i` to its left, and then again in the cut handlebody. -/
theorem IsHandleCrossing.map_of_crossing {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    (i : Fin g)
    (γ : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩)
    {s t : I} (hst : s ≤ t) (h₁ : ∀ u, u ≤ s → (γ u : ℂ × ℝ) ∈ handlebodyCut g)
    (hκ : ∀ u, s ≤ u → u ≤ t → (γ u : ℂ × ℝ) ∈ handlebodyColumn g i)
    (hs : ((i : ℕ) : ℝ) < (γ s : ℂ × ℝ).1.re) (ht : (γ t : ℂ × ℝ).1.re < (i : ℕ))
    (h₂ : ∀ u, t ≤ u → (γ u : ℂ × ℝ) ∈ handlebodyCut g) :
    ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = FreeGroup.of i := by
  have c₁ : Ψ _ _ (γ.subpath 0 s) = 1 := h.map_cut _ fun u => by
    obtain ⟨v, -, hv, e⟩ := exists_eq_subpath_apply γ (unitInterval.nonneg' : (0 : I) ≤ s) u
    rw [← e]
    exact h₁ v hv
  have c₂ : Ψ _ _ (γ.subpath t 1) = 1 := h.map_cut _ fun u => by
    obtain ⟨v, hv, -, e⟩ := exists_eq_subpath_apply γ (unitInterval.le_one' : t ≤ (1 : I)) u
    rw [← e]
    exact h₂ v hv
  have c₃ : Ψ _ _ (γ.subpath s t) = op (FreeGroup.of i) := by
    refine h.map_leftward i _ (fun u => ?_) ⟨hκ s le_rfl hst, h₁ s le_rfl, ?_⟩
      ⟨hκ t hst le_rfl, h₂ t le_rfl, ?_⟩
    · obtain ⟨v, hv, hv', e⟩ := exists_eq_subpath_apply γ hst u
      rw [← e]
      exact hκ v hv hv'
    · linarith
    · linarith
  rw [h.map_loop, h.map_subpath γ s t, c₁, c₂, c₃, one_mul, mul_one, unop_op]

/-- **A loop that crosses the handle of index `i` once, from left to right.** A crossing function
sends to the inverse of the generator `i` the class of every loop at the base point that stays
in the cut handlebody up to a time `s`, then in the column over the hole about `i` up to a time
`t`, going from the left of the line `x = i` to its right, and then again in the cut
handlebody. -/
theorem IsHandleCrossing.map_of_crossing_rightward {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    (i : Fin g)
    (γ : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩)
    {s t : I} (hst : s ≤ t) (h₁ : ∀ u, u ≤ s → (γ u : ℂ × ℝ) ∈ handlebodyCut g)
    (hκ : ∀ u, s ≤ u → u ≤ t → (γ u : ℂ × ℝ) ∈ handlebodyColumn g i)
    (hs : (γ s : ℂ × ℝ).1.re < (i : ℕ)) (ht : ((i : ℕ) : ℝ) < (γ t : ℂ × ℝ).1.re)
    (h₂ : ∀ u, t ≤ u → (γ u : ℂ × ℝ) ∈ handlebodyCut g) :
    ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = (FreeGroup.of i)⁻¹ := by
  have c₁ : Ψ _ _ (γ.subpath 0 s) = 1 := h.map_cut _ fun u => by
    obtain ⟨v, -, hv, e⟩ := exists_eq_subpath_apply γ (unitInterval.nonneg' : (0 : I) ≤ s) u
    rw [← e]
    exact h₁ v hv
  have c₂ : Ψ _ _ (γ.subpath t 1) = 1 := h.map_cut _ fun u => by
    obtain ⟨v, hv, -, e⟩ := exists_eq_subpath_apply γ (unitInterval.le_one' : t ≤ (1 : I)) u
    rw [← e]
    exact h₂ v hv
  have c₃ : Ψ _ _ (γ.subpath s t) = op (FreeGroup.of i)⁻¹ := by
    refine h.map_rightward i _ (fun u => ?_) ⟨hκ s le_rfl hst, h₁ s le_rfl, ?_⟩
      ⟨hκ t hst le_rfl, h₂ t le_rfl, ?_⟩
    · obtain ⟨v, hv, hv', e⟩ := exists_eq_subpath_apply γ hst u
      rw [← e]
      exact hκ v hv hv'
    · linarith
    · linarith
  rw [h.map_loop, h.map_subpath γ s t, c₁, c₂, c₃, one_mul, mul_one, unop_op]

/-- A crossing function sends to `1` the class of every loop at the base point inside the cut
handlebody. -/
theorem IsHandleCrossing.map_of_mem_handlebodyCut {g : ℕ}
    {ψ : FundamentalGroup (handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ ≃* FreeGroup (Fin g)}
    {Ψ : ∀ a b : handlebody g, Path a b → (FreeGroup (Fin g))ᵐᵒᵖ} (h : IsHandleCrossing g ψ Ψ)
    (γ : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g)
      ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩)
    (hγ : ∀ u, (γ u : ℂ × ℝ) ∈ handlebodyCut g) :
    ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 := by
  rw [h.map_loop, h.map_cut γ hγ, unop_one]

/-- A path that is made of three pieces runs through the first piece up to the time `1 / 4`. -/
theorem trans_trans_mem_range_fst {X : Type*} [TopologicalSpace X] {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path c d) {u : I} (hu : (u : ℝ) ≤ 1 / 4) :
    ((p.trans q).trans r) u ∈ range p := by
  rw [← Path.extend_extends' _ u, Path.extend_trans_of_le_half _ _ (by linarith),
    Path.extend_trans_of_le_half _ _ (by linarith), ← Path.extend_range p]
  exact mem_range_self _

/-- A path that is made of three pieces runs through the second piece between the times `1 / 4`
and `1 / 2`. -/
theorem trans_trans_mem_range_snd {X : Type*} [TopologicalSpace X] {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path c d) {u : I} (hu : 1 / 4 ≤ (u : ℝ)) (hu' : (u : ℝ) ≤ 1 / 2) :
    ((p.trans q).trans r) u ∈ range q := by
  rw [← Path.extend_extends' _ u, Path.extend_trans_of_le_half _ _ hu',
    Path.extend_trans_of_half_le _ _ (by linarith), ← Path.extend_range q]
  exact mem_range_self _

/-- A path that is made of three pieces runs through the third piece from the time `1 / 2`. -/
theorem trans_trans_mem_range_trd {X : Type*} [TopologicalSpace X] {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path c d) {u : I} (hu : 1 / 2 ≤ (u : ℝ)) :
    ((p.trans q).trans r) u ∈ range r := by
  rw [← Path.extend_extends' _ u, Path.extend_trans_of_half_le _ _ hu, ← Path.extend_range r]
  exact mem_range_self _

/-- A path that is made of three pieces is at the end of the first piece at the time `1 / 4`. -/
theorem trans_trans_apply_quarter {X : Type*} [TopologicalSpace X] {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path c d) {u : I} (hu : (u : ℝ) = 1 / 4) :
    ((p.trans q).trans r) u = b := by
  rw [← Path.extend_extends' _ u, Path.extend_trans_of_le_half _ _ (by linarith),
    Path.extend_trans_of_half_le _ _ (by linarith), hu]
  norm_num

/-- A path that is made of three pieces is at the end of the second piece at the time
`1 / 2`. -/
theorem trans_trans_apply_half {X : Type*} [TopologicalSpace X] {a b c d : X} (p : Path a b)
    (q : Path b c) (r : Path c d) {u : I} (hu : (u : ℝ) = 1 / 2) :
    ((p.trans q).trans r) u = c := by
  rw [← Path.extend_extends' _ u, Path.extend_trans_of_half_le _ _ (by linarith), hu]
  norm_num

/-- For every hole of the handlebody there is a loop at the base point that crosses the column
over this hole once, from right to left: it stays in the cut handlebody up to a time `s`, then
in the column up to a time `t`, going from the right of the line `x = i` to its left, and then
again in the cut handlebody. -/
theorem exists_crossing_loop (g : ℕ) (i : Fin g) :
    ∃ (γ : Path (⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩ : handlebody g)
        ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩) (s t : I), s ≤ t ∧
      (∀ u, u ≤ s → (γ u : ℂ × ℝ) ∈ handlebodyCut g) ∧
      (∀ u, s ≤ u → u ≤ t → (γ u : ℂ × ℝ) ∈ handlebodyColumn g i) ∧
      ((i : ℕ) : ℝ) < (γ s : ℂ × ℝ).1.re ∧ (γ t : ℂ × ℝ).1.re < (i : ℕ) ∧
      ∀ u, t ≤ u → (γ u : ℂ × ℝ) ∈ handlebodyCut g := by
  obtain ⟨a, b, ζ₁, κ, ζ₂, h₁, hκ, ha, hb, h₂⟩ := exists_crossing_paths g i
  have hs : ((⟨1 / 4, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 4 := rfl
  have ht : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 2 := rfl
  refine ⟨(ζ₁.trans κ).trans ζ₂, ⟨1 / 4, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩, Subtype.mk_le_mk.2 (by norm_num), fun u hu => ?_,
    fun u hu hu' => ?_, ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨v, hv⟩ := trans_trans_mem_range_fst ζ₁ κ ζ₂ (u := u) hu
    rw [← hv]
    exact h₁ v
  · obtain ⟨v, hv⟩ := trans_trans_mem_range_snd ζ₁ κ ζ₂ (u := u) hu hu'
    rw [← hv]
    exact hκ v
  · rw [trans_trans_apply_quarter ζ₁ κ ζ₂ hs]
    have := ha.2.2
    linarith
  · rw [trans_trans_apply_half ζ₁ κ ζ₂ ht]
    have := hb.2.2
    linarith
  · obtain ⟨v, hv⟩ := trans_trans_mem_range_trd ζ₁ κ ζ₂ (u := u) hu
    rw [← hv]
    exact h₂ v

end Manifold3
