/-
Straightening a tangle at a regular level: a framed tangle is fixed-end isotopic to one that,
near a given regular level, runs on vertical lines in the plane `y = 0` with the framing
`(0, -1, 0)`.
-/
import Canon.Tangle.Category
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.BandMoveWord
import Canon.Lemmas.Tangle.FramingPairs
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.MorseLevel
import Canon.Lemmas.Tangle.Reframe
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Tangles that are vertical at a level

A tangle is vertical near a height `ζ` when its points at heights close to `ζ` lie in the plane
`y = 0` and have vertical velocities; a framed tangle is flat near `ζ` when its framing is
`(0, -1, 0)` at these points.  A tangle with both properties can be cut at the level `ζ` into two
tangles of which it is the product.

Every framed tangle can be brought into this form near a regular level inside its box.  The
points of the tangle at the heights of a band of regular levels around `ζ` are moved, level by
level, onto vertical lines in the plane `y = 0`; the move is the identity outside the band, and
keeps the heights and the order of the points of every level, so it is an isotopy that keeps
the word of the tangle.  The framing vectors follow the velocities, and are then turned to
`(0, -1, 0)` near the level, in two steps, through a horizontal direction that is parallel to
none of the finitely many framing vectors at the level.

## Main definitions

* `TangleB.IsVerticalAt T ζ`: the tangle `T` is vertical near the height `ζ`.
* `FramedTangleB.IsFlatAt T ζ`: the framing of `T` is `(0, -1, 0)` near the height `ζ`.
* `TangleB.IsLevelBand S ζ δ ξ`: the heights within `δ` of `ζ` form a band of regular levels of
  `S`, over which `S` is a bundle of strands with the abscissas `ξ`.
* `TangleB.levelStraighten`, `FramedTangleB.levelStraighten`: a tangle straightened over a band.

## Main results

* `TangleB.IsLevelWord.exists_isLevelBand`: a regular level lies in a band of regular levels.
* `FramedTangleB.fixedEndIsotopic_levelStraighten`: a framed tangle is fixed-end isotopic to its
  straightening over a band.
* `FramedTangleB.exists_fixedEndIsotopic_isFlatAt`: the framing of a tangle that is vertical near
  a regular level can be made `(0, -1, 0)` near it.
* `FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_isWordIn`: straightening at a regular
  level.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The tangle `T` is vertical near the height `ζ`: its points at heights close to `ζ` lie in
the plane `y = 0` and have vertical velocities. -/
def IsVerticalAt (T : TangleB a c) (ζ : ℝ) : Prop :=
  ∃ δ > 0, ∀ j ∈ T.jets, |j.1.2.2 - ζ| < δ → j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- The framing of `T` is `(0, -1, 0)` at all points at heights close to `ζ`. -/
def IsFlatAt (T : FramedTangleB a c) (ζ : ℝ) : Prop :=
  ∃ δ > 0, ∀ q ∈ T.framing, |q.1.2.2 - ζ| < δ → q.2 = (0, -1, 0)

end FramedTangleB

namespace TangleB

variable {a c : ℕ}

/-! ### Cut-off functions -/

/-- A smooth function of the height that is `1` at the heights within `δ / 3` of `ζ` and `0` at
the heights at distance at least `2 δ / 3` from `ζ`. -/
noncomputable def levelBump (ζ δ z : ℝ) : ℝ :=
  Real.smoothTransition (2 - 3 * (z - ζ) / δ) * Real.smoothTransition (2 + 3 * (z - ζ) / δ)

/-- The cut-off function of a level is smooth. -/
theorem contDiff_levelBump (ζ δ : ℝ) : ContDiff ℝ ∞ (levelBump ζ δ) := by
  have h : ContDiff ℝ ∞ fun z : ℝ => 3 * (z - ζ) / δ :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const δ
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub h)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add h))

/-- The cut-off function of a level is nonnegative. -/
theorem levelBump_nonneg (ζ δ z : ℝ) : 0 ≤ levelBump ζ δ z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cut-off function of a level is at most one. -/
theorem levelBump_le_one (ζ δ z : ℝ) : levelBump ζ δ z ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The cut-off function of a level is one near the level. -/
theorem levelBump_eq_one {ζ δ z : ℝ} (hδ : 0 < δ) (h : |z - ζ| ≤ δ / 3) :
    levelBump ζ δ z = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e : 3 * (z - ζ) / δ ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · rw [le_div_iff₀ hδ]
      linarith
    · rw [div_le_iff₀ hδ]
      linarith
  unfold levelBump
  rw [Real.smoothTransition.one_of_one_le (by linarith [e.2]),
    Real.smoothTransition.one_of_one_le (by linarith [e.1]), mul_one]

/-- The cut-off function of a level vanishes away from the level. -/
theorem levelBump_eq_zero {ζ δ z : ℝ} (hδ : 0 < δ) (h : 2 * δ / 3 ≤ |z - ζ|) :
    levelBump ζ δ z = 0 := by
  unfold levelBump
  rcases le_abs'.1 h with h' | h'
  · have e : 3 * (z - ζ) / δ ≤ -2 := by
      rw [div_le_iff₀ hδ]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 + 3 * (z - ζ) / δ) (by linarith), mul_zero]
  · have e : 2 ≤ 3 * (z - ζ) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 3 * (z - ζ) / δ) (by linarith), zero_mul]

/-- Where the cut-off function of a level does not vanish, the height is close to the level. -/
theorem abs_sub_lt_of_levelBump_ne_zero {ζ δ z : ℝ} (hδ : 0 < δ) (h : levelBump ζ δ z ≠ 0) :
    |z - ζ| < δ := by
  by_contra hcon
  exact h (levelBump_eq_zero hδ (by linarith [not_lt.1 hcon]))

/-- The derivative of the cut-off function of a level vanishes where the function vanishes. -/
theorem deriv_levelBump_of_eq_zero {ζ δ z : ℝ} (h : levelBump ζ δ z = 0) :
    deriv (levelBump ζ δ) z = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
    rw [h]
    exact levelBump_nonneg ζ δ y)

/-- The derivative of the cut-off function of a level vanishes where the function is one. -/
theorem deriv_levelBump_of_eq_one {ζ δ z : ℝ} (h : levelBump ζ δ z = 1) :
    deriv (levelBump ζ δ) z = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => by
    rw [h]
    exact levelBump_le_one ζ δ y)

/-- A positive number below four positive numbers. -/
private theorem exists_pos_lt_and_lt_and_lt_and_lt {b₁ b₂ b₃ b₄ : ℝ} (h₁ : 0 < b₁)
    (h₂ : 0 < b₂) (h₃ : 0 < b₃) (h₄ : 0 < b₄) :
    ∃ δ > 0, δ < b₁ ∧ δ < b₂ ∧ δ < b₃ ∧ δ < b₄ := by
  have h0 : 0 < min (min b₁ b₂) (min b₃ b₄) := lt_min (lt_min h₁ h₂) (lt_min h₃ h₄)
  have e1 := min_le_left (min b₁ b₂) (min b₃ b₄)
  have e2 := min_le_right (min b₁ b₂) (min b₃ b₄)
  have e3 := min_le_left b₁ b₂
  have e4 := min_le_right b₁ b₂
  have e5 := min_le_left b₃ b₄
  have e6 := min_le_right b₃ b₄
  exact ⟨min (min b₁ b₂) (min b₃ b₄) / 2, by positivity, by linarith, by linarith, by linarith,
    by linarith⟩

/-- A continuous function that avoids a value on a compact set stays away from it. -/
theorem exists_pos_forall_le_abs_sub {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) {ζ : ℝ} (h : ∀ q ∈ K, f q ≠ ζ) :
    ∃ δ > 0, ∀ q ∈ K, δ ≤ |f q - ζ| := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne
      ((hf.sub continuousOn_const).abs : ContinuousOn (fun q => |f q - ζ|) K)
    exact ⟨|f x - ζ|, abs_pos.2 (sub_ne_zero.2 (h x hx)), fun q hq => hmin hq⟩

/-- The points of a finite list of numbers are separated. -/
theorem exists_pos_forall_three_mul_le (xs : List ℝ) :
    ∃ r > 0, ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 3 * r ≤ |x - y| := by
  have key : ∀ (x₀ : ℝ) (ys : List ℝ), ∃ r > 0, ∀ y ∈ ys, x₀ ≠ y → 3 * r ≤ |x₀ - y| := by
    intro x₀ ys
    induction ys with
    | nil => exact ⟨1, one_pos, fun y hy => absurd hy List.not_mem_nil⟩
    | cons y ys ih =>
      obtain ⟨r, hr, h⟩ := ih
      by_cases hy : x₀ = y
      · refine ⟨r, hr, fun y' hy' hne => ?_⟩
        rcases List.mem_cons.1 hy' with rfl | hy'
        · exact absurd hy hne
        · exact h y' hy' hne
      · have hpos : 0 < |x₀ - y| := abs_pos.2 (sub_ne_zero.2 hy)
        refine ⟨min r (|x₀ - y| / 3), lt_min hr (by positivity), fun y' hy' hne => ?_⟩
        rcases List.mem_cons.1 hy' with rfl | hy'
        · linarith [min_le_right r (|x₀ - y'| / 3)]
        · linarith [min_le_left r (|x₀ - y| / 3), h y' hy' hne]
  induction xs with
  | nil => exact ⟨1, one_pos, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x₀ xs ih =>
    obtain ⟨r, hr, h⟩ := ih
    obtain ⟨r₀, hr₀, h₀⟩ := key x₀ xs
    refine ⟨min r r₀, lt_min hr hr₀, fun x hx y hy hne => ?_⟩
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hne
    · have := h₀ y hy' (by rw [← hx']; exact hne)
      rw [hx']
      linarith [min_le_right r r₀]
    · have := h₀ x hx' (by rw [← hy']; exact Ne.symm hne)
      rw [hy', abs_sub_comm]
      linarith [min_le_right r r₀]
    · linarith [min_le_left r r₀, h x hx' y hy' hne]

/-- A function on a finite list of separated numbers extends to a smooth function that is
constant near every number of the list. -/
theorem exists_contDiff_eq_near (xs : List ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → 3 * r ≤ |x - y|) (m : ℝ → ℝ) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ∀ x₀ ∈ xs, ∀ x, |x - x₀| < r → μ x = m x₀ := by
  induction xs with
  | nil => exact ⟨fun _ => 0, contDiff_const, fun x₀ hx₀ => absurd hx₀ List.not_mem_nil⟩
  | cons x₀ xs ih =>
    obtain ⟨μ, hμ, hμeq⟩ := ih fun x hx y hy =>
      hsep x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have h3 : (0 : ℝ) < 3 * r := by positivity
    refine ⟨fun x => levelBump x₀ (3 * r) x * m x₀ + (1 - levelBump x₀ (3 * r) x) * μ x,
      ((contDiff_levelBump _ _).mul contDiff_const).add
        ((contDiff_const.sub (contDiff_levelBump _ _)).mul hμ), fun y₀ hy₀ x hx => ?_⟩
    by_cases hy : y₀ = x₀
    · subst hy
      have e : levelBump y₀ (3 * r) x = 1 := levelBump_eq_one h3 (by linarith)
      simp only [e]
      ring
    · have hy₀' : y₀ ∈ xs := (List.mem_cons.1 hy₀).resolve_left hy
      have h1 : 3 * r ≤ |y₀ - x₀| := hsep y₀ hy₀ x₀ List.mem_cons_self hy
      have h2 : |y₀ - x₀| ≤ |x - y₀| + |x - x₀| := by
        have := abs_sub_le y₀ x x₀
        rwa [abs_sub_comm y₀ x] at this
      have e : levelBump x₀ (3 * r) x = 0 := levelBump_eq_zero h3 (by linarith)
      simp only [e, hμeq y₀ hy₀' x hx]
      ring

/-! ### The band around a regular level -/

/-- Near a point of a tangle at which the height is not critical, the tangle has at most one
point at every height. -/
theorem exists_nhds_forall_height_eq (S : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ S.jets) (hv : j.2.2.2 ≠ 0) :
    ∃ U ∈ 𝓝 j.1, ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p ∈ U → q ∈ U → p.2.2 = q.2.2 → p = q := by
  obtain ⟨κ, t₀, ht₀, rfl⟩ := S.mem_jets_iff_comp.1 hj
  have hf : ContDiff ℝ ∞ fun t => (S.comp κ t).2.2 := (S.comp_contDiff κ).snd.snd
  have hd : ∀ t, deriv (fun t => (S.comp κ t).2.2) t = (deriv (S.comp κ) t).2.2 := fun t =>
    (Curve.deriv_snd_snd (((S.comp_contDiff κ).differentiable (by simp)) t)).symm
  have hdc : Continuous (deriv fun t => (S.comp κ t).2.2) :=
    (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hne : ∀ᶠ t in 𝓝 t₀, deriv (fun t => (S.comp κ t).2.2) t ≠ 0 :=
    hdc.continuousAt.eventually_ne (by rw [hd]; exact hv)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hne
  -- the height is injective on a window of parameters
  have hinj : ∀ t t', |t - t₀| < ε → |t' - t₀| < ε →
      (S.comp κ t).2.2 = (S.comp κ t').2.2 → t = t' := by
    have key : ∀ t t', |t - t₀| < ε → |t' - t₀| < ε → t < t' →
        (S.comp κ t).2.2 ≠ (S.comp κ t').2.2 := by
      intro t t' ht ht' hlt e
      obtain ⟨u, hu, hu0⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn e
      refine hball (y := u) ?_ hu0
      rw [abs_lt] at ht ht'
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    intro t t' ht ht' e
    rcases lt_trichotomy t t' with h | h | h
    · exact absurd e (key t t' ht ht' h)
    · exact h
    · exact absurd e.symm (key t' t ht' ht h)
  rcases κ with i | k
  · obtain ⟨U, hU, hUarc, hUcirc⟩ := S.arc_separated i ht₀ hε
    refine ⟨U, hU, fun p hp q hq hpU hqU hz => ?_⟩
    obtain ⟨κp, tp, htp, rfl⟩ := S.mem_carrier_iff_comp.1 hp
    obtain ⟨κq, tq, htq, rfl⟩ := S.mem_carrier_iff_comp.1 hq
    rcases κp with ip | kp
    · rcases κq with iq | kq
      · obtain ⟨rfl, h1⟩ := hUarc ip tp htp hpU
        obtain ⟨rfl, h2⟩ := hUarc iq tq htq hqU
        rw [hinj tp tq h1 h2 hz]
      · exact absurd hqU (hUcirc kq tq)
    · exact absurd hpU (hUcirc kp tp)
  · obtain ⟨U, hU, hUarc, hUcirc⟩ := S.circle_separated k t₀ hε
    refine ⟨U, hU, fun p hp q hq hpU hqU hz => ?_⟩
    obtain ⟨κp, tp, htp, rfl⟩ := S.mem_carrier_iff_comp.1 hp
    obtain ⟨κq, tq, htq, rfl⟩ := S.mem_carrier_iff_comp.1 hq
    rcases κp with ip | kp
    · exact absurd hpU (hUarc ip tp htp)
    · rcases κq with iq | kq
      · exact absurd hqU (hUarc iq tq htq)
      · obtain ⟨rfl, m, hm⟩ := hUcirc kp tp hpU
        obtain ⟨rfl, n, hn⟩ := hUcirc kq tq hqU
        have e1 : S.circle kq (tp - m) = S.circle kq tp := by
          have := S.circle_add_int kq (tp - m) m
          rw [sub_add_cancel] at this
          exact this.symm
        have e2 : S.circle kq (tq - n) = S.circle kq tq := by
          have := S.circle_add_int kq (tq - n) n
          rw [sub_add_cancel] at this
          exact this.symm
        have e3 : tp - m = tq - n := by
          refine hinj (tp - m) (tq - n) hm hn ?_
          show (S.circle kq (tp - m)).2.2 = (S.circle kq (tq - n)).2.2
          rw [e1, e2]
          exact hz
        show S.circle kq tp = S.circle kq tq
        rw [← e1, ← e2, e3]

/-- `S.IsLevelBand ζ δ ξ`: the heights within `δ` of `ζ` form a band of regular levels of the
tangle `S` inside its box, over which the tangle is a bundle of strands: no point of the band is
a critical point of the height, no two points of the band lie over the same point of the plane,
and the smooth function `ξ` is constant near the `x`-coordinate of every point of the band, with
values in the box that are ordered as the points of each level are. -/
structure IsLevelBand (S : TangleB a c) (ζ δ : ℝ) (ξ : ℝ → ℝ) : Prop where
  pos : 0 < δ
  lt_level : δ < ζ
  level_add_lt : ζ + δ < S.height
  contDiff : ContDiff ℝ ∞ ξ
  vert_ne_zero : ∀ j ∈ S.jets, |j.1.2.2 - ζ| < δ → j.2.2.2 ≠ 0
  deriv_eq_zero : ∀ p ∈ S.carrier, |p.2.2 - ζ| < δ → deriv ξ p.1 = 0
  apply_mem : ∀ p ∈ S.carrier, |p.2.2 - ζ| < δ → 0 < ξ p.1 ∧ ξ p.1 < S.width
  fst_ne : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, |p.2.2 - ζ| < δ → q.2.2 = p.2.2 → p ≠ q →
    p.1 ≠ q.1
  apply_lt : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, |p.2.2 - ζ| < δ → q.2.2 = p.2.2 → p.1 < q.1 →
    ξ p.1 < ξ q.1

/-- A regular level inside the box of a tangle lies in a band of regular levels with the same
sign word, over which the tangle is a bundle of strands. -/
theorem IsLevelWord.exists_isLevelBand {S : TangleB a c} {ζ : ℝ} {l : List Bool}
    (hl : S.IsLevelWord 0 S.width ζ l) (hζ : 0 < ζ ∧ ζ < S.height) :
    ∃ (δ : ℝ) (ξ : ℝ → ℝ), S.IsLevelBand ζ δ ξ ∧
      ∀ z, |z - ζ| < δ → S.IsLevelWord 0 S.width z l := by
  -- the levels near `ζ` are regular
  have hW := IsLevelWord.eventually (isSmoothFamily_const S) (e := 0) hl
  rw [nhds_prod_eq] at hW
  obtain ⟨δ₁, hδ₁, hW'⟩ := Metric.eventually_nhds_iff.1 hW.curry.self_of_nhds
  replace hW' : ∀ z, |z - ζ| < δ₁ → z ∈ Icc 0 S.height → S.IsLevelWord 0 S.width z l :=
    fun z hz hzI => hW' (by rwa [Real.dist_eq]) hzI
  obtain ⟨-, js, hmem, hpw, hne, -⟩ := hl
  have hlev : ∀ j ∈ S.jets, j.1.2.2 = ζ → j ∈ js := fun j hj hz =>
    (hmem j).2 ⟨hj, hz, S.fst_mem_Ioo_of_mem_jets hj⟩
  have hdist : ∀ j ∈ js, ∀ k ∈ js, j.1.1 = k.1.1 → j = k := fun j hj k hk e =>
    List.inj_on_of_nodup_map ((List.pairwise_map.2 hpw).imp fun h => h.ne) hj hk e
  -- the points of the level are separated
  obtain ⟨r, hr, hsep⟩ := exists_pos_forall_three_mul_le (js.map fun j => j.1.1)
  have hsep' : ∀ j ∈ js, ∀ k ∈ js, j ≠ k → 3 * r ≤ |j.1.1 - k.1.1| := fun j hj k hk hjk =>
    hsep _ (List.mem_map_of_mem hj) _ (List.mem_map_of_mem hk) fun e => hjk (hdist j hj k hk e)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_contDiff_eq_near _ hr hsep id
  have hξeq' : ∀ j ∈ js, ∀ x, |x - j.1.1| < r → ξ x = j.1.1 := fun j hj x hx =>
    hξeq _ (List.mem_map_of_mem hj) x hx
  have hopen : ∀ x₀ : ℝ, IsOpen {p : ℝ × ℝ × ℝ | |p.1 - x₀| < r} := fun x₀ =>
    isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
  -- neighbourhoods of the points of the level
  have hU : ∀ j ∈ js, ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ j.1 ∈ U ∧
      (∀ p ∈ U, |p.1 - j.1.1| < r) ∧
      ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p ∈ U → q ∈ U → p.2.2 = q.2.2 → p = q := by
    intro j hj
    obtain ⟨V, hV, hVinj⟩ := S.exists_nhds_forall_height_eq ((hmem j).1 hj).1 (hne j hj)
    obtain ⟨W, hWV, hWo, hjW⟩ := mem_nhds_iff.1 hV
    exact ⟨W ∩ {p | |p.1 - j.1.1| < r}, hWo.inter (hopen _),
      ⟨hjW, by simpa using hr⟩, fun p hp => hp.2,
      fun p hp q hq hpU hqU => hVinj p hp q hq (hWV hpU.1) (hWV hqU.1)⟩
  choose! U hUo hUmem hUx hUinj using hU
  -- the other points of the tangle stay away from the level
  have hK : IsCompact (S.carrier \ ⋃ j ∈ js, U j) :=
    S.isCompact_carrier.diff (isOpen_biUnion fun j hj => hUo j hj)
  obtain ⟨δ₂, hδ₂, hfar⟩ := exists_pos_forall_le_abs_sub hK
    (f := fun q : ℝ × ℝ × ℝ => q.2.2) continuous_snd.snd.continuousOn (ζ := ζ) (by
      rintro q ⟨hq, hnot⟩ hz
      rw [carrier_eq_image_jets] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have hjs := hlev j hj hz
      exact hnot (mem_biUnion hjs (hUmem j hjs)))
  obtain ⟨δ, hδ, hδ1, hδ2, hδζ, hδh'⟩ :=
    exists_pos_lt_and_lt_and_lt_and_lt hδ₁ hδ₂ hζ.1 (sub_pos.2 hζ.2)
  have hδh : ζ + δ < S.height := by linarith
  have hN : ∀ q ∈ S.carrier, |q.2.2 - ζ| < δ → ∃ j ∈ js, q ∈ U j := by
    intro q hq hz
    by_contra hcon
    have : q ∈ S.carrier \ ⋃ j ∈ js, U j := by
      refine ⟨hq, fun h => hcon ?_⟩
      obtain ⟨j, hj, hqU⟩ := mem_iUnion₂.1 h
      exact ⟨j, hj, hqU⟩
    linarith [hfar q this]
  have hIcc : ∀ z, |z - ζ| < δ → z ∈ Icc 0 S.height := fun z hz => by
    rw [abs_lt] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- two points of one level of the band belong to different points of the level `ζ`
  have hpair : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, |p.2.2 - ζ| < δ → q.2.2 = p.2.2 → p ≠ q →
      ∃ j ∈ js, ∃ k ∈ js, |p.1 - j.1.1| < r ∧ |q.1 - k.1.1| < r ∧ 3 * r ≤ |j.1.1 - k.1.1| := by
    intro p hp q hq hz hqz hpq
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    obtain ⟨k, hk, hqU⟩ := hN q hq (by rwa [hqz])
    refine ⟨j, hj, k, hk, hUx j hj p hpU, hUx k hk q hqU, hsep' j hj k hk ?_⟩
    rintro rfl
    exact hpq (hUinj j hj p hp q hq hpU hqU hqz.symm)
  refine ⟨δ, ξ, ⟨hδ, hδζ, hδh, hξ, ?_, ?_, ?_, ?_, ?_⟩, fun z hz =>
    hW' z (by linarith) (hIcc z hz)⟩
  · intro j hj hz
    obtain ⟨-, js', hmem', -, hne', -⟩ := hW' _ (by linarith) (hIcc _ hz)
    exact hne' j ((hmem' j).2 ⟨hj, rfl, S.fst_mem_Ioo_of_mem_jets hj⟩)
  · intro p hp hz
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    have h : ξ =ᶠ[𝓝 p.1] fun _ => j.1.1 := by
      have hx : {x : ℝ | |x - j.1.1| < r} ∈ 𝓝 p.1 :=
        (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
          (hUx j hj p hpU)
      filter_upwards [hx] with x hx' using hξeq' j hj x hx'
    rw [h.deriv_eq, deriv_const]
  · intro p hp hz
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    rw [hξeq' j hj _ (hUx j hj p hpU)]
    exact S.fst_mem_Ioo_of_mem_jets ((hmem j).1 hj).1
  · intro p hp q hq hz hqz hpq e
    obtain ⟨j, hj, k, hk, h1, h2, h3⟩ := hpair p hp q hq hz hqz hpq
    rw [e] at h1
    rw [abs_lt] at h1 h2
    rcases le_abs'.1 h3 with h | h <;> linarith
  · intro p hp q hq hz hqz hlt
    obtain ⟨j, hj, k, hk, h1, h2, h3⟩ := hpair p hp q hq hz hqz (fun e => by
      rw [e] at hlt
      exact lt_irrefl _ hlt)
    rw [hξeq' j hj _ h1, hξeq' k hk _ h2]
    rw [abs_lt] at h1 h2
    rcases le_abs'.1 h3 with h | h <;> linarith

/-! ### The straightening of a band -/

/-- The displacement of the points of space that straightens a band of strands: at the heights
where the cut-off function is one it moves the point `(x, y, z)` to `(ξ x, 0, z)`. -/
noncomputable def levelShift (ζ δ : ℝ) (ξ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (levelBump ζ δ p.2.2 * (ξ p.1 - p.1), -(levelBump ζ δ p.2.2 * p.2.1), 0)

/-- The image of the vector `v` at the point `p` under the differential of the displacement
`TangleB.levelShift`. -/
noncomputable def levelShiftVec (ζ δ : ℝ) (ξ : ℝ → ℝ) (p v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (deriv (levelBump ζ δ) p.2.2 * v.2.2 * (ξ p.1 - p.1) +
      levelBump ζ δ p.2.2 * (deriv ξ p.1 * v.1 - v.1),
    -(deriv (levelBump ζ δ) p.2.2 * v.2.2 * p.2.1 + levelBump ζ δ p.2.2 * v.2.1), 0)

section Shift

variable {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The derivative of the displacement along a curve. -/
theorem hasDerivAt_levelShift (ζ δ : ℝ) (hξ : ContDiff ℝ ∞ ξ) {γ : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun t => levelShift ζ δ ξ (γ t)) (levelShiftVec ζ δ ξ (γ t) v) t := by
  have h1 : HasDerivAt (fun t => (γ t).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h2 : HasDerivAt (fun t => (γ t).2) v.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have h21 : HasDerivAt (fun t => (γ t).2.1) v.2.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have h22 : HasDerivAt (fun t => (γ t).2.2) v.2.2 t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h2
  have hβ : HasDerivAt (fun t => levelBump ζ δ (γ t).2.2)
      (deriv (levelBump ζ δ) (γ t).2.2 * v.2.2) t :=
    (((contDiff_levelBump ζ δ).differentiable (by simp)) _).hasDerivAt.comp t h22
  have hξ' : HasDerivAt (fun t => ξ (γ t).1) (deriv ξ (γ t).1 * v.1) t :=
    ((hξ.differentiable (by simp)) _).hasDerivAt.comp t h1
  exact (hβ.mul (hξ'.sub h1)).prodMk ((hβ.mul h21).neg.prodMk (hasDerivAt_const t (0 : ℝ)))

/-- The derivative of a straightened curve. -/
theorem hasDerivAt_add_smul_levelShift (ζ δ : ℝ) (hξ : ContDiff ℝ ∞ ξ) {γ : ℝ → ℝ × ℝ × ℝ}
    {v : ℝ × ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ v t) (s : ℝ) :
    HasDerivAt (fun t => γ t + s • levelShift ζ δ ξ (γ t))
      (v + s • levelShiftVec ζ δ ξ (γ t) v) t :=
  hγ.add ((hasDerivAt_levelShift ζ δ hξ hγ).const_smul s)

/-- The displacement along a smooth map is smooth. -/
theorem contDiff_levelShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ζ δ : ℝ)
    (hξ : ContDiff ℝ ∞ ξ) {γ : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => levelShift ζ δ ξ (γ t) := by
  have hβ : ContDiff ℝ ∞ fun t => levelBump ζ δ (γ t).2.2 :=
    (contDiff_levelBump ζ δ).comp hγ.snd.snd
  exact (hβ.mul ((hξ.comp hγ.fst).sub hγ.fst)).prodMk
    ((hβ.mul hγ.snd.fst).neg.prodMk contDiff_const)

/-- The differential of the displacement along smooth maps is smooth. -/
theorem contDiff_levelShiftVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (ζ δ : ℝ)
    (hξ : ContDiff ℝ ∞ ξ) {γ v : E → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun t => levelShiftVec ζ δ ξ (γ t) (v t) := by
  have hβ : ContDiff ℝ ∞ fun t => levelBump ζ δ (γ t).2.2 :=
    (contDiff_levelBump ζ δ).comp hγ.snd.snd
  have hβ' : ContDiff ℝ ∞ fun t => deriv (levelBump ζ δ) (γ t).2.2 :=
    (contDiff_infty_iff_deriv.1 (contDiff_levelBump ζ δ)).2.comp hγ.snd.snd
  have hξ' : ContDiff ℝ ∞ fun t => deriv ξ (γ t).1 :=
    (contDiff_infty_iff_deriv.1 hξ).2.comp hγ.fst
  exact (((hβ'.mul hv.snd.snd).mul ((hξ.comp hγ.fst).sub hγ.fst)).add
    (hβ.mul ((hξ'.mul hv.fst).sub hv.fst))).prodMk
    ((((hβ'.mul hv.snd.snd).mul hγ.snd.fst).add (hβ.mul hv.snd.fst)).neg.prodMk contDiff_const)

/-- The displacement vanishes where the cut-off function does. -/
theorem levelShift_of_levelBump_eq_zero {p : ℝ × ℝ × ℝ} (h : levelBump ζ δ p.2.2 = 0) :
    levelShift ζ δ ξ p = 0 := by
  simp [levelShift, h]

/-- The differential of the displacement vanishes where the cut-off function does. -/
theorem levelShiftVec_of_levelBump_eq_zero {p : ℝ × ℝ × ℝ} (h : levelBump ζ δ p.2.2 = 0)
    (v : ℝ × ℝ × ℝ) : levelShiftVec ζ δ ξ p v = 0 := by
  simp [levelShiftVec, h, deriv_levelBump_of_eq_zero h]

/-- The cut-off function of a level inside a box vanishes on the end lines of the box. -/
theorem levelBump_eq_zero_of_mem_endLines {w h : ℝ} (hδ : 0 < δ) (h1 : δ < ζ)
    (h2 : ζ + δ < h) {p : ℝ × ℝ × ℝ} (hp : p ∈ endLines w h) : levelBump ζ δ p.2.2 = 0 := by
  refine levelBump_eq_zero hδ ?_
  rcases hp.2.2.2 with e | e
  · rw [e, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  · rw [e, abs_of_pos (by linarith)]
    linarith

end Shift

namespace IsLevelBand

variable {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The cut-off function of a band vanishes on the end lines of the box. -/
theorem levelBump_eq_zero_of_mem_endLines (hB : S.IsLevelBand ζ δ ξ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ endLines S.width S.height) : levelBump ζ δ p.2.2 = 0 :=
  TangleB.levelBump_eq_zero_of_mem_endLines hB.pos hB.lt_level hB.level_add_lt hp

/-- The cut-off function of a band vanishes at the critical points of the height. -/
theorem levelBump_eq_zero_of_vert (hB : S.IsLevelBand ζ δ ξ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ S.jets) (hv : j.2.2.2 = 0) :
    levelBump ζ δ j.1.2.2 = 0 := by
  by_contra h
  exact hB.vert_ne_zero j hj (abs_sub_lt_of_levelBump_ne_zero hB.pos h) hv

/-- The velocities of the straightened curves do not vanish. -/
theorem add_smul_levelShiftVec_ne_zero (hB : S.IsLevelBand ζ δ ξ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ S.jets) (hj0 : j.2 ≠ 0) (s : ℝ) :
    j.2 + s • levelShiftVec ζ δ ξ j.1 j.2 ≠ 0 := by
  intro h
  have hz : j.2.2.2 = 0 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    simpa [levelShiftVec] using this
  rw [levelShiftVec_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_vert hj hz), smul_zero,
    add_zero] at h
  exact hj0 h

/-- The straightening maps are injective on the tangle. -/
theorem eq_of_add_smul_levelShift_eq (hB : S.IsLevelBand ζ δ ξ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) (hq : q ∈ S.carrier)
    (e : p + s • levelShift ζ δ ξ p = q + s • levelShift ζ δ ξ q) : p = q := by
  have hz : p.2.2 = q.2.2 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
    simpa [levelShift] using this
  by_cases hβ : levelBump ζ δ p.2.2 = 0
  · rwa [levelShift_of_levelBump_eq_zero hβ, levelShift_of_levelBump_eq_zero (hz ▸ hβ),
      smul_zero, add_zero, add_zero] at e
  · have hslab : |p.2.2 - ζ| < δ := abs_sub_lt_of_levelBump_ne_zero hB.pos hβ
    by_contra hpq
    have hx : p.1 ≠ q.1 := hB.fst_ne p hp q hq hslab hz.symm hpq
    have ex : p.1 + s * (levelBump ζ δ p.2.2 * (ξ p.1 - p.1)) =
        q.1 + s * (levelBump ζ δ p.2.2 * (ξ q.1 - q.1)) := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.1) e
      simpa [levelShift, hz] using this
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s * levelBump ζ δ p.2.2 := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu ▸ mul_nonneg hs.1 (levelBump_nonneg _ _ _)
    have hu1 : u ≤ 1 := hu ▸ mul_le_one₀ hs.2 (levelBump_nonneg _ _ _) (levelBump_le_one _ _ _)
    have ex' : (1 - u) * (q.1 - p.1) + u * (ξ q.1 - ξ p.1) = 0 := by
      rw [hu]
      linarith
    have key : ∀ A B : ℝ, 0 < A → 0 < B → (1 - u) * A + u * B ≠ 0 := by
      intro A B hA hB
      rcases le_or_gt u (1 / 2) with h | h
      · nlinarith [mul_nonneg hu0 hB.le]
      · nlinarith [mul_nonneg (sub_nonneg.2 hu1) hA.le]
    rcases lt_or_gt_of_ne hx with h | h
    · exact key _ _ (sub_pos.2 h) (sub_pos.2 (hB.apply_lt p hp q hq hslab hz.symm h)) ex'
    · refine key (p.1 - q.1) (ξ p.1 - ξ q.1) (sub_pos.2 h)
        (sub_pos.2 (hB.apply_lt q hq p hp (by rwa [← hz]) hz h)) ?_
      linarith

/-- The straightening maps keep the points of the tangle in the open box. -/
theorem add_smul_levelShift_mem_openBox (hB : S.IsLevelBand ζ δ ξ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier)
    (hbox : p ∈ openBox S.width S.height) :
    p + s • levelShift ζ δ ξ p ∈ openBox S.width S.height := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hbox
  by_cases hβ : levelBump ζ δ p.2.2 = 0
  · rw [levelShift_of_levelBump_eq_zero hβ, smul_zero, add_zero]
    exact ⟨p1, p2, p3, p4, p5, p6⟩
  · have hslab : |p.2.2 - ζ| < δ := abs_sub_lt_of_levelBump_ne_zero hB.pos hβ
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s * levelBump ζ δ p.2.2 := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := hu ▸ mul_nonneg hs.1 (levelBump_nonneg _ _ _)
    have hu1 : u ≤ 1 := hu ▸ mul_le_one₀ hs.2 (levelBump_nonneg _ _ _) (levelBump_le_one _ _ _)
    have hx := (convex_Ioo (0 : ℝ) S.width) (mem_Ioo.2 ⟨p1, p2⟩)
      (mem_Ioo.2 (hB.apply_mem p hp hslab)) (sub_nonneg.2 hu1) hu0 (by ring)
    have hy := (convex_Ioo (-1 : ℝ) 1) (mem_Ioo.2 ⟨p3, p4⟩)
      (mem_Ioo.2 ⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) (sub_nonneg.2 hu1) hu0
      (by ring)
    simp only [smul_eq_mul, mem_Ioo, mul_zero, add_zero] at hx hy
    have e1 : (p + s • levelShift ζ δ ξ p).1 = (1 - u) * p.1 + u * ξ p.1 := by
      simp only [levelShift, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hu]
      ring
    have e2 : (p + s • levelShift ζ δ ξ p).2.1 = (1 - u) * p.2.1 := by
      simp only [levelShift, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul, hu]
      ring
    have e3 : (p + s • levelShift ζ δ ξ p).2.2 = p.2.2 := by
      simp [levelShift]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact hx.1
    · rw [e1]; exact hx.2
    · rw [e2]; exact hy.1
    · rw [e2]; exact hy.2
    · rw [e3]; exact p5
    · rw [e3]; exact p6

end IsLevelBand

/-- The tangle `S` straightened to the extent `s` over a band of regular levels: every point
`p` of `S` is moved to `p + s • levelShift p`. For `s = 1` the strands of the band run, near the
middle level, on vertical lines in the plane `y = 0`. -/
noncomputable def levelStraighten (S : TangleB a c) {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : S.IsLevelBand ζ δ ξ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : TangleB a c where
  width := S.width
  height := S.height
  width_pos := S.width_pos
  height_pos := S.height_pos
  arc i t := S.arc i t + s • levelShift ζ δ ξ (S.arc i t)
  circle j t := S.circle j t + s • levelShift ζ δ ξ (S.circle j t)
  arc_contDiff i := (S.arc_contDiff i).add
    ((contDiff_levelShift ζ δ hB.contDiff (S.arc_contDiff i)).const_smul s)
  circle_contDiff j := (S.circle_contDiff j).add
    ((contDiff_levelShift ζ δ hB.contDiff (S.circle_contDiff j)).const_smul s)
  circle_periodic j t := by
    show S.circle j (t + 1) + s • levelShift ζ δ ξ (S.circle j (t + 1)) = _
    rw [S.circle_periodic j t]
  arc_deriv_ne_zero i t ht := by
    have h := ((S.arc_contDiff i).differentiable (by simp) t).hasDerivAt
    rw [(hasDerivAt_add_smul_levelShift ζ δ hB.contDiff h s).deriv]
    exact hB.add_smul_levelShiftVec_ne_zero (j := (S.arc i t, deriv (S.arc i) t))
      (Or.inl ⟨i, t, ht, rfl⟩) (S.arc_deriv_ne_zero i t ht) s
  circle_deriv_ne_zero j t := by
    have h := ((S.circle_contDiff j).differentiable (by simp) t).hasDerivAt
    rw [(hasDerivAt_add_smul_levelShift ζ δ hB.contDiff h s).deriv]
    exact hB.add_smul_levelShiftVec_ne_zero (j := (S.circle j t, deriv (S.circle j) t))
      (Or.inr ⟨j, t, rfl⟩) (S.circle_deriv_ne_zero j t) s
  arc_injective i i' t ht t' ht' he := S.arc_injective i i' t ht t' ht'
    (hB.eq_of_add_smul_levelShift_eq hs (S.arc_mem_carrier i ht) (S.arc_mem_carrier i' ht') he)
  circle_injective j j' t ht t' ht' he := S.circle_injective j j' t ht t' ht'
    (hB.eq_of_add_smul_levelShift_eq hs (S.circle_mem_carrier j t) (S.circle_mem_carrier j' t')
      he)
  arc_ne_circle i j t ht t' he := S.arc_ne_circle i j t ht t'
    (hB.eq_of_add_smul_levelShift_eq hs (S.arc_mem_carrier i ht) (S.circle_mem_carrier j t') he)
  arc_mem_openBox i t ht := hB.add_smul_levelShift_mem_openBox hs
    (S.arc_mem_carrier i (Ioo_subset_Icc_self ht)) (S.arc_mem_openBox i t ht)
  circle_mem_openBox j t := hB.add_smul_levelShift_mem_openBox hs (S.circle_mem_carrier j t)
    (S.circle_mem_openBox j t)
  arc_zero_mem i := by
    show S.arc i 0 + s • levelShift ζ δ ξ (S.arc i 0) ∈ _
    rw [levelShift_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_mem_endLines
      (S.arc_zero_mem i)), smul_zero, add_zero]
    exact S.arc_zero_mem i
  arc_one_mem i := by
    show S.arc i 1 + s • levelShift ζ δ ξ (S.arc i 1) ∈ _
    rw [levelShift_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_mem_endLines
      (S.arc_one_mem i)), smul_zero, add_zero]
    exact S.arc_one_mem i

section Straighten

variable {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The components of a straightened tangle. -/
theorem levelStraighten_comp (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (κ : Fin a ⊕ Fin c) (t : ℝ) :
    (S.levelStraighten hB s hs).comp κ t = S.comp κ t + s • levelShift ζ δ ξ (S.comp κ t) := by
  rcases κ with i | j <;> rfl

/-- The velocities of the components of a straightened tangle. -/
theorem deriv_levelStraighten_comp (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (κ : Fin a ⊕ Fin c) (t : ℝ) :
    deriv ((S.levelStraighten hB s hs).comp κ) t =
      deriv (S.comp κ) t + s • levelShiftVec ζ δ ξ (S.comp κ t) (deriv (S.comp κ) t) := by
  have h := ((S.comp_contDiff κ).differentiable (by simp) t).hasDerivAt
  have e : (S.levelStraighten hB s hs).comp κ =
      fun t => S.comp κ t + s • levelShift ζ δ ξ (S.comp κ t) :=
    funext fun t => levelStraighten_comp hB hs κ t
  rw [e]
  exact (hasDerivAt_add_smul_levelShift ζ δ hB.contDiff h s).deriv

end Straighten

/-- The map of points with velocities that carries a tangle to its straightening to the extent
`s`: the straightening map together with its differential. -/
noncomputable def levelJet (ζ δ : ℝ) (ξ : ℝ → ℝ) (s : ℝ)
    (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (j.1 + s • levelShift ζ δ ξ j.1, j.2 + s • levelShiftVec ζ δ ξ j.1 j.2)

section StraightenJets

variable {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The points with velocities of a straightened tangle, parameter by parameter. -/
theorem levelStraighten_jet (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (κ : Fin a ⊕ Fin c) (t : ℝ) :
    ((S.levelStraighten hB s hs).comp κ t, deriv ((S.levelStraighten hB s hs).comp κ) t) =
      levelJet ζ δ ξ s (S.comp κ t, deriv (S.comp κ) t) := by
  rw [levelStraighten_comp, deriv_levelStraighten_comp]
  rfl

/-- The points with velocities of a straightened tangle are the images of those of the
tangle. -/
theorem mem_jets_levelStraighten (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j' ∈ (S.levelStraighten hB s hs).jets ↔ ∃ j ∈ S.jets, levelJet ζ δ ξ s j = j' := by
  rw [mem_jets_iff_comp]
  constructor
  · rintro ⟨κ, t, ht, rfl⟩
    exact ⟨_, S.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩, (levelStraighten_jet hB hs κ t).symm⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨κ, t, ht, rfl⟩ := S.mem_jets_iff_comp.1 hj
    exact ⟨κ, t, ht, (levelStraighten_jet hB hs κ t).symm⟩

/-- The straightening keeps the heights and the vertical velocities. -/
theorem levelJet_snd_snd (ζ δ : ℝ) (ξ : ℝ → ℝ) (s : ℝ) (j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (levelJet ζ δ ξ s j).1.2.2 = j.1.2.2 ∧ (levelJet ζ δ ξ s j).2.2.2 = j.2.2.2 := by
  simp [levelJet, levelShift, levelShiftVec]

/-- The straightening does not move the points at the heights outside the band. -/
theorem levelJet_of_not_lt (hδ : 0 < δ) (s : ℝ) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (h : ¬ |j.1.2.2 - ζ| < δ) : levelJet ζ δ ξ s j = j := by
  have h0 : levelBump ζ δ j.1.2.2 = 0 := levelBump_eq_zero hδ (by linarith [not_lt.1 h])
  simp [levelJet, levelShift_of_levelBump_eq_zero h0, levelShiftVec_of_levelBump_eq_zero h0]

/-- The straightening keeps the order of the points of every level of the band. -/
theorem IsLevelBand.levelJet_fst_lt (hB : S.IsLevelBand ζ δ ξ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ S.jets)
    (hj' : j' ∈ S.jets) (hz : |j.1.2.2 - ζ| < δ) (hzz : j'.1.2.2 = j.1.2.2)
    (hlt : j.1.1 < j'.1.1) : (levelJet ζ δ ξ s j).1.1 < (levelJet ζ δ ξ s j').1.1 := by
  have hc : j.1 ∈ S.carrier := by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hc' : j'.1 ∈ S.carrier := by
    rw [carrier_eq_image_jets]
    exact ⟨j', hj', rfl⟩
  have hξ := hB.apply_lt j.1 hc j'.1 hc' hz hzz hlt
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s * levelBump ζ δ j.1.2.2 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ mul_nonneg hs.1 (levelBump_nonneg _ _ _)
  have hu1 : u ≤ 1 := hu ▸ mul_le_one₀ hs.2 (levelBump_nonneg _ _ _) (levelBump_le_one _ _ _)
  have e1 : (levelJet ζ δ ξ s j).1.1 = (1 - u) * j.1.1 + u * ξ j.1.1 := by
    simp only [levelJet, levelShift, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hu]
    ring
  have e2 : (levelJet ζ δ ξ s j').1.1 = (1 - u) * j'.1.1 + u * ξ j'.1.1 := by
    simp only [levelJet, levelShift, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hu, hzz]
    ring
  rw [e1, e2]
  rcases le_or_gt u (1 / 2) with h | h
  · nlinarith [mul_nonneg hu0 (sub_pos.2 hξ).le]
  · nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_pos.2 hlt).le]

/-- Near the middle level of the band the fully straightened tangle runs on vertical lines in
the plane `y = 0`. -/
theorem IsLevelBand.levelJet_one (hB : S.IsLevelBand ζ δ ξ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ S.jets) (hz : |j.1.2.2 - ζ| ≤ δ / 3) :
    levelJet ζ δ ξ 1 j = ((ξ j.1.1, 0, j.1.2.2), (0, 0, j.2.2.2)) := by
  have hc : j.1 ∈ S.carrier := by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have h1 : levelBump ζ δ j.1.2.2 = 1 := levelBump_eq_one hB.pos hz
  have h2 : deriv ξ j.1.1 = 0 := hB.deriv_eq_zero j.1 hc (by linarith [hB.pos])
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [levelJet, levelShift, levelShiftVec, h1, deriv_levelBump_of_eq_one h1, h2]

/-- The cut-off function of a band vanishes along every arc near its two ends. -/
theorem IsLevelBand.exists_pos_forall_levelBump_eq_zero (hB : S.IsLevelBand ζ δ ξ) (i : Fin a) :
    ∃ ε > 0, ∀ t, |t| < ε ∨ |t - 1| < ε → levelBump ζ δ (S.arc i t).2.2 = 0 := by
  have hcont : Continuous fun t => (S.arc i t).2.2 := (S.arc_contDiff i).continuous.snd.snd
  have hopen : IsOpen {t : ℝ | δ < |(S.arc i t).2.2 - ζ|} :=
    isOpen_lt continuous_const (hcont.sub continuous_const).abs
  have key : ∀ p ∈ endLines S.width S.height, δ < |p.2.2 - ζ| := by
    intro p hp
    have h1 := hB.lt_level
    have h2 := hB.level_add_lt
    have h3 := hB.pos
    rcases hp.2.2.2 with h | h
    · rw [h, zero_sub, abs_neg, abs_of_pos (by linarith)]
      exact h1
    · rw [h, abs_of_pos (by linarith)]
      linarith
  obtain ⟨ε₀, hε₀, h₀⟩ := Metric.isOpen_iff.1 hopen 0 (key _ (S.arc_zero_mem i))
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hopen 1 (key _ (S.arc_one_mem i))
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t ht => levelBump_eq_zero hB.pos ?_⟩
  have h3 := hB.pos
  rcases ht with ht | ht
  · have : t ∈ Metric.ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    have h5 : δ < |(S.arc i t).2.2 - ζ| := h₀ this
    linarith
  · have : t ∈ Metric.ball (1 : ℝ) ε₁ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact lt_of_lt_of_le ht (min_le_right _ _)
    have h5 : δ < |(S.arc i t).2.2 - ζ| := h₁ this
    linarith

/-- The fully straightened tangle is vertical near the middle level of the band. -/
theorem isVerticalAt_levelStraighten (hB : S.IsLevelBand ζ δ ξ) :
    (S.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩).IsVerticalAt ζ := by
  refine ⟨δ / 3, by linarith [hB.pos], fun j' hj' hz => ?_⟩
  obtain ⟨j, hj, rfl⟩ := (mem_jets_levelStraighten hB _).1 hj'
  rw [(levelJet_snd_snd ζ δ ξ 1 j).1] at hz
  rw [hB.levelJet_one hj hz.le]
  exact ⟨rfl, rfl, rfl⟩

/-- A straightened tangle with vertical ends has vertical ends. -/
theorem HasVerticalEnds.levelStraighten (hv : S.HasVerticalEnds) (hB : S.IsLevelBand ζ δ ξ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (S.levelStraighten hB s hs).HasVerticalEnds := by
  intro i
  obtain ⟨ε, hε, h⟩ := hv i
  obtain ⟨ε', hε', h'⟩ := hB.exists_pos_forall_levelBump_eq_zero i
  refine ⟨min ε (ε' / 2), lt_min hε (by positivity), fun t ht => ?_⟩
  have hd := deriv_levelStraighten_comp hB hs (Sum.inl i) t
  have h0 : levelBump ζ δ (S.arc i t).2.2 = 0 := by
    refine h' t ?_
    have hm := min_le_right ε (ε' / 2)
    rcases ht with ht | ht
    · left
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · right
      rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd' : deriv ((S.levelStraighten hB s hs).arc i) t = deriv (S.arc i) t := by
    refine hd.trans ?_
    show deriv (S.arc i) t + s • levelShiftVec ζ δ ξ (S.arc i t) (deriv (S.arc i) t) = _
    rw [levelShiftVec_of_levelBump_eq_zero h0, smul_zero, add_zero]
  rw [hd']
  refine h t ?_
  have hm := min_le_left ε (ε' / 2)
  rcases ht with ht | ht
  · exact Or.inl ⟨ht.1, by linarith [ht.2]⟩
  · exact Or.inr ⟨by linarith [ht.1], ht.2⟩

end StraightenJets

/-! ### The framing of a straightened tangle -/

/-- A smooth function of the parameter of an arc that is one on the parameter interval and
vanishes at the parameters at distance at least `ε` from it. -/
noncomputable def arcCutoff (ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t + ε) / ε) * Real.smoothTransition ((1 + ε - t) / ε)

/-- The cut-off function of the parameter interval is smooth. -/
theorem contDiff_arcCutoff (ε : ℝ) : ContDiff ℝ ∞ (arcCutoff ε) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

/-- The cut-off function of the parameter interval is one on the interval. -/
theorem arcCutoff_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc (0 : ℝ) 1) : arcCutoff ε t = 1 := by
  unfold arcCutoff
  rw [Real.smoothTransition.one_of_one_le ((one_le_div₀ hε).2 (by linarith [ht.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div₀ hε).2 (by linarith [ht.2])), mul_one]

/-- The cut-off function of the parameter interval vanishes away from the interval. -/
theorem arcCutoff_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ -ε ∨ 1 + ε ≤ t) : arcCutoff ε t = 0 := by
  unfold arcCutoff
  rcases ht with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := (1 + ε - t) / ε)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), mul_zero]

/-- The product of a quotient of smooth functions and a smooth map that vanishes near the zeros
of the denominator is smooth. -/
theorem contDiff_div_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → ℝ} {W : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hW : ContDiff ℝ ∞ W) (h : ∀ x, g x = 0 → W =ᶠ[𝓝 x] 0) :
    ContDiff ℝ ∞ fun x => (f x / g x) • W x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : g x = 0
  · have e : (fun x => (f x / g x) • W x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h x hx] with y hy
      rw [hy, Pi.zero_apply, smul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq e
  · exact (hf.contDiffAt.div hg.contDiffAt hx).smul hW.contDiffAt

/-- The change of the framing vector `ν` at a point `p` of velocity `v` under the straightening
of a band, cut by the factor `k`: the component of `ν` along the velocity follows the velocity,
and the horizontal vector `ν - (ν.z / v.z) v` is kept. -/
noncomputable def levelFrameShift (ζ δ : ℝ) (ξ : ℝ → ℝ) (k : ℝ) (p v ν : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (ν.2.2 / v.2.2) • (k • levelShiftVec ζ δ ξ p v)

section FrameShift

variable {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- The framing does not change where the cut-off function of the band vanishes. -/
theorem levelFrameShift_of_levelBump_eq_zero {p : ℝ × ℝ × ℝ} (h : levelBump ζ δ p.2.2 = 0)
    (k : ℝ) (v ν : ℝ × ℝ × ℝ) : levelFrameShift ζ δ ξ k p v ν = 0 := by
  rw [levelFrameShift, levelShiftVec_of_levelBump_eq_zero h, smul_zero, smul_zero]

/-- Horizontal framing vectors do not change. -/
theorem levelFrameShift_of_snd_snd_eq_zero {ν : ℝ × ℝ × ℝ} (h : ν.2.2 = 0) (k : ℝ)
    (p v : ℝ × ℝ × ℝ) : levelFrameShift ζ δ ξ k p v ν = 0 := by
  rw [levelFrameShift, h, zero_div, zero_smul]

/-- A vector that is not tangent to a tangle at a point is carried by the straightening to a
vector that is not tangent to the straightened tangle. -/
theorem IsLevelBand.add_smul_levelFrameShift_ne_smul (hB : S.IsLevelBand ζ δ ξ)
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ S.jets) {ν : ℝ × ℝ × ℝ}
    (hν : ∀ r : ℝ, ν ≠ r • j.2) (s r : ℝ) :
    ν + s • levelFrameShift ζ δ ξ 1 j.1 j.2 ν ≠ r • (j.2 + s • levelShiftVec ζ δ ξ j.1 j.2) := by
  intro e
  rw [levelFrameShift, one_smul] at e
  by_cases hz : j.2.2.2 = 0
  · rw [levelShiftVec_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_vert hj hz), smul_zero,
      smul_zero, add_zero, add_zero] at e
    exact hν r e
  · have ez : ν.2.2 = r * j.2.2.2 := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
      simpa [levelShiftVec] using this
    have hr : ν.2.2 / j.2.2.2 = r := by
      rw [ez, mul_div_assoc, div_self hz, mul_one]
    rw [hr, smul_add, smul_comm r s] at e
    exact hν r (add_right_cancel e)

/-- The changes of the framing vectors along a curve form a smooth map, if every point of the
curve is a point of the tangle or has a neighbourhood on the curve in which the cut-off factor
or the cut-off function of the band vanishes. -/
theorem IsLevelBand.contDiff_levelFrameShift (hB : S.IsLevelBand ζ δ ξ)
    {γ ν : ℝ → ℝ × ℝ × ℝ} {k : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hk : ContDiff ℝ ∞ k)
    (h : ∀ t, (γ t, deriv γ t) ∈ S.jets ∨
      ∀ᶠ t' in 𝓝 t, k t' = 0 ∨ levelBump ζ δ (γ t').2.2 = 0) :
    ContDiff ℝ ∞ fun t => levelFrameShift ζ δ ξ (k t) (γ t) (deriv γ t) (ν t) := by
  have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  refine contDiff_div_smul hν.snd.snd hγ'.snd.snd
    (hk.smul (contDiff_levelShiftVec ζ δ hB.contDiff hγ hγ')) fun t hz => ?_
  rcases h t with hj | hev
  · have hfar : ¬ |(γ t).2.2 - ζ| < δ := fun hlt => hB.vert_ne_zero _ hj hlt hz
    have hopen : IsOpen {t' : ℝ | 2 * δ / 3 < |(γ t').2.2 - ζ|} :=
      isOpen_lt continuous_const (hγ.continuous.snd.snd.sub continuous_const).abs
    have hmem : t ∈ {t' : ℝ | 2 * δ / 3 < |(γ t').2.2 - ζ|} := by
      have := hB.pos
      have := not_lt.1 hfar
      show 2 * δ / 3 < |(γ t).2.2 - ζ|
      linarith
    filter_upwards [hopen.mem_nhds hmem] with t' ht'
    rw [levelShiftVec_of_levelBump_eq_zero (levelBump_eq_zero hB.pos (le_of_lt ht')), smul_zero]
    rfl
  · filter_upwards [hev] with t' ht'
    rcases ht' with h0 | h0
    · rw [h0, zero_smul]
      rfl
    · rw [levelShiftVec_of_levelBump_eq_zero h0, smul_zero]
      rfl

/-- A distance from the ends of the parameter interval of the `i`-th arc within which the arc
stays at the heights where the cut-off function of the band vanishes. -/
noncomputable def IsLevelBand.endRadius (hB : S.IsLevelBand ζ δ ξ) (i : Fin a) : ℝ :=
  Classical.choose (hB.exists_pos_forall_levelBump_eq_zero i)

/-- The distance `IsLevelBand.endRadius` is positive. -/
theorem IsLevelBand.endRadius_pos (hB : S.IsLevelBand ζ δ ξ) (i : Fin a) :
    0 < hB.endRadius i :=
  (Classical.choose_spec (hB.exists_pos_forall_levelBump_eq_zero i)).1

/-- The cut-off function of the band vanishes along the `i`-th arc at the parameters within
`IsLevelBand.endRadius` of the ends of the parameter interval. -/
theorem IsLevelBand.levelBump_eq_zero_of_abs_lt (hB : S.IsLevelBand ζ δ ξ) (i : Fin a) {t : ℝ}
    (ht : |t| < hB.endRadius i ∨ |t - 1| < hB.endRadius i) :
    levelBump ζ δ (S.arc i t).2.2 = 0 :=
  (Classical.choose_spec (hB.exists_pos_forall_levelBump_eq_zero i)).2 t ht

/-- Every parameter of an arc belongs to the parameter interval or has a neighbourhood in which
the cut-off function of the interval or that of the band vanishes. -/
theorem IsLevelBand.mem_jets_or_eventually (hB : S.IsLevelBand ζ δ ξ) (i : Fin a) (t : ℝ) :
    (S.arc i t, deriv (S.arc i) t) ∈ S.jets ∨
      ∀ᶠ t' in 𝓝 t, arcCutoff (hB.endRadius i) t' = 0 ∨ levelBump ζ δ (S.arc i t').2.2 = 0 := by
  have hε := hB.endRadius_pos i
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact Or.inl (Or.inl ⟨i, t, ht, rfl⟩)
  right
  rcases lt_or_ge t 0 with h0 | h0
  · filter_upwards [Iio_mem_nhds h0] with t' ht'
    rcases le_or_gt t' (-hB.endRadius i) with h | h
    · exact Or.inl (arcCutoff_eq_zero hε (Or.inl h))
    · exact Or.inr (hB.levelBump_eq_zero_of_abs_lt i (Or.inl (abs_lt.2 ⟨h, by
        have : t' < 0 := ht'
        linarith⟩)))
  · have h1 : 1 < t := by
      by_contra hcon
      exact ht ⟨h0, not_lt.1 hcon⟩
    filter_upwards [Ioi_mem_nhds h1] with t' ht'
    rcases le_or_gt (1 + hB.endRadius i) t' with h | h
    · exact Or.inl (arcCutoff_eq_zero hε (Or.inr h))
    · exact Or.inr (hB.levelBump_eq_zero_of_abs_lt i (Or.inr (abs_lt.2 ⟨by
        have : 1 < t' := ht'
        linarith, by linarith⟩)))

/-- The initial points of the arcs do not move under the straightening. -/
theorem levelStraighten_arc_zero (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (i : Fin a) : (S.levelStraighten hB s hs).arc i 0 = S.arc i 0 := by
  show S.arc i 0 + s • levelShift ζ δ ξ (S.arc i 0) = _
  rw [levelShift_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_mem_endLines
    (S.arc_zero_mem i)), smul_zero, add_zero]

/-- The final points of the arcs do not move under the straightening. -/
theorem levelStraighten_arc_one (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (i : Fin a) : (S.levelStraighten hB s hs).arc i 1 = S.arc i 1 := by
  show S.arc i 1 + s • levelShift ζ δ ξ (S.arc i 1) = _
  rw [levelShift_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_mem_endLines
    (S.arc_one_mem i)), smul_zero, add_zero]

end FrameShift

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-! ### The straightening of a framed tangle -/

/-- The framed tangle `T` straightened to the extent `s` over a band of regular levels: the
underlying tangle is straightened, and the framing vectors follow the velocities, their
horizontal components across the velocities being kept. -/
noncomputable def levelStraighten (T : FramedTangleB a c) {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : T.toTangleB.IsLevelBand ζ δ ξ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : FramedTangleB a c where
  toTangleB := T.toTangleB.levelStraighten hB s hs
  arcFrame i t := T.arcFrame i t + s • TangleB.levelFrameShift ζ δ ξ
    (TangleB.arcCutoff (hB.endRadius i) t) (T.arc i t) (deriv (T.arc i) t) (T.arcFrame i t)
  circleFrame j t := T.circleFrame j t + s • TangleB.levelFrameShift ζ δ ξ 1 (T.circle j t)
    (deriv (T.circle j) t) (T.circleFrame j t)
  arcFrame_not_tangent i t ht r := by
    have hd : deriv ((T.toTangleB.levelStraighten hB s hs).arc i) t = deriv (T.arc i) t +
        s • TangleB.levelShiftVec ζ δ ξ (T.arc i t) (deriv (T.arc i) t) :=
      TangleB.deriv_levelStraighten_comp hB hs (Sum.inl i) t
    rw [hd, TangleB.arcCutoff_eq_one (hB.endRadius_pos i) ht]
    exact hB.add_smul_levelFrameShift_ne_smul (j := (T.arc i t, deriv (T.arc i) t))
      (Or.inl ⟨i, t, ht, rfl⟩) (T.arcFrame_not_tangent i t ht) s r
  arcFrame_zero i := by
    rw [TangleB.levelFrameShift_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_mem_endLines
      (T.arc_zero_mem i)), smul_zero, add_zero]
    exact T.arcFrame_zero i
  arcFrame_one i := by
    rw [TangleB.levelFrameShift_of_levelBump_eq_zero (hB.levelBump_eq_zero_of_mem_endLines
      (T.arc_one_mem i)), smul_zero, add_zero]
    exact T.arcFrame_one i
  arcFrame_contDiff i := (T.arcFrame_contDiff i).add
    ((hB.contDiff_levelFrameShift (T.arc_contDiff i) (T.arcFrame_contDiff i)
      (TangleB.contDiff_arcCutoff _) (hB.mem_jets_or_eventually i)).const_smul s)
  circleFrame_not_tangent j t r := by
    have hd : deriv ((T.toTangleB.levelStraighten hB s hs).circle j) t = deriv (T.circle j) t +
        s • TangleB.levelShiftVec ζ δ ξ (T.circle j t) (deriv (T.circle j) t) :=
      TangleB.deriv_levelStraighten_comp hB hs (Sum.inr j) t
    rw [hd]
    exact hB.add_smul_levelFrameShift_ne_smul (j := (T.circle j t, deriv (T.circle j) t))
      (Or.inr ⟨j, t, rfl⟩) (T.circleFrame_not_tangent j t) s r
  circleFrame_periodic j t := by
    have hd : deriv (T.circle j) (t + 1) = deriv (T.circle j) t := by
      have := TangleB.deriv_add_intCast_of_periodic (T.circle_periodic j) t 1
      simpa using this
    show T.circleFrame j (t + 1) + s • TangleB.levelFrameShift ζ δ ξ 1 (T.circle j (t + 1))
      (deriv (T.circle j) (t + 1)) (T.circleFrame j (t + 1)) = _
    rw [T.circleFrame_periodic j t, T.circle_periodic j t, hd]
  circleFrame_contDiff j := (T.circleFrame_contDiff j).add
    ((hB.contDiff_levelFrameShift (T.circle_contDiff j) (T.circleFrame_contDiff j)
      contDiff_const fun t => Or.inl (Or.inr ⟨j, t, rfl⟩)).const_smul s)

section Straighten

variable (T : FramedTangleB a c) {ζ δ : ℝ} {ξ : ℝ → ℝ}

/-- A framed tangle is fixed-end isotopic to its full straightening over a band of regular
levels. -/
theorem fixedEndIsotopic_levelStraighten (hB : T.toTangleB.IsLevelBand ζ δ ξ) :
    T.FixedEndIsotopic (T.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩) := by
  have hI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => T.levelStraighten hB (Real.smoothTransition u) (hI u),
    ⟨TangleB.IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) fun j => ?_,
      fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun u i => ?_) fun u i => ?_, ?_, ?_⟩
  · exact ((T.arc_contDiff i).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (TangleB.contDiff_levelShift ζ δ hB.contDiff ((T.arc_contDiff i).comp contDiff_snd)))
  · exact ((T.circle_contDiff j).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        (TangleB.contDiff_levelShift ζ δ hB.contDiff ((T.circle_contDiff j).comp contDiff_snd)))
  · exact ((T.arcFrame_contDiff i).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hB.contDiff_levelFrameShift (T.arc_contDiff i) (T.arcFrame_contDiff i)
          (TangleB.contDiff_arcCutoff _) (hB.mem_jets_or_eventually i)).comp contDiff_snd))
  · exact ((T.circleFrame_contDiff j).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
        ((hB.contDiff_levelFrameShift (T.circle_contDiff j) (T.circleFrame_contDiff j)
          contDiff_const fun t => Or.inl (Or.inr ⟨j, t, rfl⟩)).comp contDiff_snd))
  · exact (TangleB.levelStraighten_arc_zero hB (hI u) i).trans
      (TangleB.levelStraighten_arc_zero hB (hI 0) i).symm
  · exact (TangleB.levelStraighten_arc_one hB (hI u) i).trans
      (TangleB.levelStraighten_arc_one hB (hI 0) i).symm
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_) (fun i t _ => ?_)
      fun j t => ?_
    all_goals
      simp only [levelStraighten, TangleB.levelStraighten, Real.smoothTransition.zero, zero_smul,
        add_zero]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j t => ?_) (fun i t _ => ?_)
      fun j t => ?_
    all_goals
      simp only [levelStraighten, TangleB.levelStraighten, Real.smoothTransition.one]

/-- Every pair of a point of a straightened framed tangle and the framing vector there comes
from such a pair of the tangle at the same height, with the same framing vector if that vector
is horizontal. -/
theorem exists_mem_framing_of_mem_framing_levelStraighten (hB : T.toTangleB.IsLevelBand ζ δ ξ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq' : q' ∈ (T.levelStraighten hB s hs).framing) :
    ∃ q ∈ T.framing, q'.1.2.2 = q.1.2.2 ∧ (q.2.2.2 = 0 → q'.2 = q.2) := by
  rcases hq' with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · refine ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, ?_, fun h => ?_⟩
    · show (T.arc i t + s • TangleB.levelShift ζ δ ξ (T.arc i t)).2.2 = (T.arc i t).2.2
      simp [TangleB.levelShift]
    · show T.arcFrame i t + s • TangleB.levelFrameShift ζ δ ξ _ (T.arc i t) (deriv (T.arc i) t)
        (T.arcFrame i t) = T.arcFrame i t
      rw [TangleB.levelFrameShift_of_snd_snd_eq_zero h, smul_zero, add_zero]
  · refine ⟨(T.circle j t, T.circleFrame j t), Or.inr ⟨j, t, rfl⟩, ?_, fun h => ?_⟩
    · show (T.circle j t + s • TangleB.levelShift ζ δ ξ (T.circle j t)).2.2 = (T.circle j t).2.2
      simp [TangleB.levelShift]
    · show T.circleFrame j t + s • TangleB.levelFrameShift ζ δ ξ _ (T.circle j t)
        (deriv (T.circle j) t) (T.circleFrame j t) = T.circleFrame j t
      rw [TangleB.levelFrameShift_of_snd_snd_eq_zero h, smul_zero, add_zero]

variable {T}

/-- The straightening keeps the framing `(0, -1, 0)` near a height. -/
theorem IsFlatAt.levelStraighten {z₀ : ℝ} (h : T.IsFlatAt z₀)
    (hB : T.toTangleB.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (T.levelStraighten hB s hs).IsFlatAt z₀ := by
  obtain ⟨η, hη, hflat⟩ := h
  refine ⟨η, hη, fun q' hq' hz => ?_⟩
  obtain ⟨q, hq, e1, e2⟩ := T.exists_mem_framing_of_mem_framing_levelStraighten hB hs hq'
  have e := hflat q hq (by rwa [← e1])
  rw [e2 (by rw [e]), e]

/-- The straightening keeps the blackboard framing. -/
theorem IsBlackboard.levelStraighten (h : T.IsBlackboard) (hB : T.toTangleB.IsLevelBand ζ δ ξ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (T.levelStraighten hB s hs).IsBlackboard := by
  refine ⟨fun i t ht => ?_, fun j t => ?_⟩
  · show T.arcFrame i t + s • TangleB.levelFrameShift ζ δ ξ _ (T.arc i t) (deriv (T.arc i) t)
      (T.arcFrame i t) = _
    rw [TangleB.levelFrameShift_of_snd_snd_eq_zero (by rw [h.1 i t ht]), smul_zero, add_zero]
    exact h.1 i t ht
  · show T.circleFrame j t + s • TangleB.levelFrameShift ζ δ ξ _ (T.circle j t)
      (deriv (T.circle j) t) (T.circleFrame j t) = _
    rw [TangleB.levelFrameShift_of_snd_snd_eq_zero (by rw [h.2 j t]), smul_zero, add_zero]
    exact h.2 j t

/-- A blackboard framing is `(0, -1, 0)` near every height. -/
theorem IsBlackboard.isFlatAt (h : T.IsBlackboard) (z₀ : ℝ) : T.IsFlatAt z₀ := by
  refine ⟨1, one_pos, fun q hq _ => ?_⟩
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact h.1 i t ht
  · exact h.2 j t

end Straighten

/-! ### Flattening the framing near a level -/

/-- At a point with a framing vector, a tangle has a nonzero velocity to which the framing
vector is not tangent. -/
theorem exists_mem_jets_of_mem_framing (T : FramedTangleB a c)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) :
    ∃ j ∈ T.jets, j.1 = q.1 ∧ j.2 ≠ 0 ∧ ∀ r : ℝ, q.2 ≠ r • j.2 := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact ⟨(T.arc i t, deriv (T.arc i) t), Or.inl ⟨i, t, ht, rfl⟩, rfl,
      T.arc_deriv_ne_zero i t ht, T.arcFrame_not_tangent i t ht⟩
  · exact ⟨(T.circle j t, deriv (T.circle j) t), Or.inr ⟨j, t, rfl⟩, rfl,
      T.circle_deriv_ne_zero j t, T.circleFrame_not_tangent j t⟩

/-- A framed tangle has one framing vector at each of its points. -/
theorem eq_of_mem_framing_of_fst_eq (T : FramedTangleB a c)
    {q q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.framing) (hq' : q' ∈ T.framing)
    (h : q.1 = q'.1) : q = q' := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩ <;>
    rcases hq' with ⟨i', t', ht', rfl⟩ | ⟨j', t', rfl⟩
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' h
    rfl
  · exact absurd h (T.arc_ne_circle i j' t ht t')
  · exact absurd h.symm (T.arc_ne_circle i' j t' ht' t)
  · exact Prod.ext h (T.circleFrame_eq_of_circle_eq h)

/-- The pairs of a point of a framed tangle and the framing vector there form a compact set. -/
theorem isCompact_framing (T : FramedTangleB a c) : IsCompact T.framing := by
  have e : T.framing = (⋃ i, (fun t => (T.arc i t, T.arcFrame i t)) '' Icc (0 : ℝ) 1) ∪
      ⋃ j, range fun t => (T.circle j t, T.circleFrame j t) := by
    ext q
    simp only [framing, mem_union, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
      · exact Or.inl ⟨i, t, ht, rfl⟩
      · exact Or.inr ⟨j, t, rfl⟩
    · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
      · exact Or.inl ⟨i, t, ht, rfl⟩
      · exact Or.inr ⟨j, t, rfl⟩
  rw [e]
  refine IsCompact.union (isCompact_iUnion fun i => ?_) (isCompact_iUnion fun j => ?_)
  · exact isCompact_Icc.image
      ((T.arc_contDiff i).continuous.prodMk (T.arcFrame_contDiff i).continuous)
  · exact Function.Periodic.compact_of_continuous
      (f := fun t => (T.circle j t, T.circleFrame j t))
      (fun t => Prod.ext (T.circle_periodic j t) (T.circleFrame_periodic j t)) one_ne_zero
      ((T.circle_contDiff j).continuous.prodMk (T.circleFrame_contDiff j).continuous)

/-- Among the directions `(1, k)` of the plane, `k` a natural number, one is parallel to none of
finitely many nonzero vectors. -/
private theorem exists_nat_forall_mul_sub_ne {L : Set (ℝ × ℝ)} (hL : L.Finite)
    (h0 : ∀ h ∈ L, h ≠ 0) : ∃ k : ℕ, ∀ h ∈ L, h.1 * k - h.2 ≠ 0 := by
  have hfin : (⋃ h ∈ L, {k : ℕ | h.1 * k - h.2 = 0}).Finite := by
    refine hL.biUnion fun h hh => Set.Subsingleton.finite fun k hk k' hk' => ?_
    have hk2 : h.1 * k - h.2 = 0 := hk
    have hk2' : h.1 * k' - h.2 = 0 := hk'
    have h1 : h.1 ≠ 0 := by
      intro e
      rw [e, zero_mul, zero_sub, neg_eq_zero] at hk2
      exact h0 h hh (Prod.ext e hk2)
    have e : h.1 * ((k : ℝ) - k') = 0 := by linarith
    rcases mul_eq_zero.1 e with e | e
    · exact absurd e h1
    · exact_mod_cast sub_eq_zero.1 e
  obtain ⟨k, hk⟩ := hfin.exists_notMem
  exact ⟨k, fun h hh hbad => hk (mem_biUnion hh hbad)⟩

/-- A change of the framing of a tangle towards a field of vectors, with the pairs of a point
and a framing vector of the result. -/
theorem exists_reframe_framing (T : FramedTangleB a c) {B : ℝ × ℝ × ℝ → ℝ}
    {C : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hB01 : ∀ p, B p ∈ Icc (0 : ℝ) 1)
    (hend : ∀ p ∈ TangleB.endLines T.width T.height, B p = 0)
    (hseg : ∀ q ∈ T.framing, ∀ j ∈ T.jets, j.1 = q.1 → B q.1 ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ r : ℝ, (1 - u) • q.2 + u • C q.1 ≠ r • j.2) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T.FixedEndIsotopic T' ∧
      ∀ q' ∈ T'.framing, ∃ q ∈ T.framing, q'.1 = q.1 ∧
        q'.2 = (1 - B q.1) • q.2 + B q.1 • C q.1 := by
  obtain ⟨T', hT', harc, hcirc, hiso⟩ := T.exists_reframe hB hC hB01 hend
    (fun i t ht hne u hu r => hseg (T.arc i t, T.arcFrame i t) (Or.inl ⟨i, t, ht, rfl⟩)
      (T.arc i t, deriv (T.arc i) t) (Or.inl ⟨i, t, ht, rfl⟩) rfl hne u hu r)
    (fun j t hne u hu r => hseg (T.circle j t, T.circleFrame j t) (Or.inr ⟨j, t, rfl⟩)
      (T.circle j t, deriv (T.circle j) t) (Or.inr ⟨j, t, rfl⟩) rfl hne u hu r)
  refine ⟨T', hT', hiso, ?_⟩
  rintro q' (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
  · refine ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, ?_, harc i t⟩
    show T'.toTangleB.arc i t = T.toTangleB.arc i t
    rw [hT']
  · refine ⟨(T.circle j t, T.circleFrame j t), Or.inr ⟨j, t, rfl⟩, ?_, hcirc j t⟩
    show T'.toTangleB.circle j t = T.toTangleB.circle j t
    rw [hT']

/-- A framed tangle that is vertical near a regular level inside its box is fixed-end isotopic
to a framed tangle with the same underlying tangle whose framing is `(0, -1, 0)` near the
level; a framing that is `(0, -1, 0)` near the bottom or near the top of the box stays so. -/
theorem exists_fixedEndIsotopic_isFlatAt (T : FramedTangleB a c) {ζ : ℝ} {l : List Bool}
    (hζ : 0 < ζ ∧ ζ < T.height) (hv : T.toTangleB.IsVerticalAt ζ)
    (hl : T.toTangleB.IsLevelWord 0 T.width ζ l) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ T.FixedEndIsotopic T' ∧
      T'.IsFlatAt ζ ∧ (T.IsFlatAt 0 → T'.IsFlatAt 0) ∧
      (T.IsFlatAt T.height → T'.IsFlatAt T.height) := by
  obtain ⟨δ', hδ', hvert⟩ := hv
  obtain ⟨-, js, hmem, -, -, -⟩ := hl
  -- the framing vectors at the points of the level
  have hfin : {q | q ∈ T.framing ∧ q.1.2.2 = ζ}.Finite := by
    refine Set.Finite.of_finite_image (f := Prod.fst)
      (((List.finite_toSet js).image Prod.fst).subset ?_) fun q hq q' hq' e =>
        T.eq_of_mem_framing_of_fst_eq hq.1 hq'.1 e
    rintro p ⟨q, ⟨hq, hz⟩, rfl⟩
    obtain ⟨j, hj, e, -, -⟩ := T.exists_mem_jets_of_mem_framing hq
    exact ⟨j, (hmem j).2 ⟨hj, by rw [e]; exact hz, T.toTangleB.fst_mem_Ioo_of_mem_jets hj⟩, e⟩
  -- a horizontal direction across all of them
  obtain ⟨k, hk⟩ := exists_nat_forall_mul_sub_ne (hfin.image fun q => (q.2.1, q.2.2.1)) (by
    rintro h ⟨q, ⟨hq, hz⟩, rfl⟩ e0
    obtain ⟨j, hj, e, hj0, hnt⟩ := T.exists_mem_jets_of_mem_framing hq
    obtain ⟨-, hj1, hj2⟩ := hvert j hj (by rw [e, hz, sub_self, abs_zero]; exact hδ')
    have hjz : j.2.2.2 ≠ 0 := fun h0 => hj0 (Prod.ext hj1 (Prod.ext hj2 h0))
    refine hnt (q.2.2.2 / j.2.2.2) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show q.2.1 = q.2.2.2 / j.2.2.2 * j.2.1
      rw [hj1, mul_zero]
      exact (Prod.ext_iff.1 e0).1
    · show q.2.2.1 = q.2.2.2 / j.2.2.2 * j.2.2.1
      rw [hj2, mul_zero]
      exact (Prod.ext_iff.1 e0).2
    · show q.2.2.2 = q.2.2.2 / j.2.2.2 * j.2.2.2
      rw [div_mul_cancel₀ _ hjz])
  -- the framing vectors near the level are across this direction
  have hK : IsCompact (T.framing ∩ {q | q.2.1 * k - q.2.2.1 = 0}) :=
    T.isCompact_framing.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨δ₂, hδ₂, hfar⟩ := TangleB.exists_pos_forall_le_abs_sub hK
    (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2)
    continuous_fst.snd.snd.continuousOn (ζ := ζ) (by
      rintro q ⟨hq, hbad⟩ hz
      exact hk _ ⟨q, ⟨hq, hz⟩, rfl⟩ hbad)
  obtain ⟨δ, hδ, hδ1, hδ2, hδζ, hδh'⟩ :=
    TangleB.exists_pos_lt_and_lt_and_lt_and_lt hδ' hδ₂ hζ.1 (sub_pos.2 hζ.2)
  have hδh : ζ + δ < T.height := by linarith
  have hkey : ∀ q ∈ T.framing, ∀ j ∈ T.jets, j.1 = q.1 → |q.1.2.2 - ζ| < δ →
      j.2.1 = 0 ∧ j.2.2.1 = 0 ∧ q.2.1 * k - q.2.2.1 ≠ 0 := by
    intro q hq j hj e hz
    obtain ⟨-, h1, h2⟩ := hvert j hj (by rw [e]; linarith)
    refine ⟨h1, h2, fun hbad => ?_⟩
    have := hfar q ⟨hq, hbad⟩
    linarith
  have hend : ∀ η, 0 < η → η ≤ δ → ∀ p ∈ TangleB.endLines T.width T.height,
      TangleB.levelBump ζ η p.2.2 = 0 := fun η hη hηδ p hp =>
    TangleB.levelBump_eq_zero_of_mem_endLines hη (by linarith) (by linarith) hp
  -- first the framing is moved to the chosen direction
  obtain ⟨T₂, hT₂, hiso₂, hfr₂⟩ := T.exists_reframe_framing
    (B := fun p => TangleB.levelBump ζ δ p.2.2) (C := fun _ => (1, (k : ℝ), 0))
    ((TangleB.contDiff_levelBump ζ δ).comp contDiff_snd.snd) contDiff_const
    (fun p => ⟨TangleB.levelBump_nonneg _ _ _, TangleB.levelBump_le_one _ _ _⟩)
    (hend δ hδ le_rfl) (by
      intro q hq j hj e hne u hu r heq
      obtain ⟨h1, h2, hQ⟩ := hkey q hq j hj e (TangleB.abs_sub_lt_of_levelBump_ne_zero hδ hne)
      have e1 : (1 - u) * q.2.1 + u * 1 = r * j.2.1 :=
        congrArg (fun w : ℝ × ℝ × ℝ => w.1) heq
      have e2 : (1 - u) * q.2.2.1 + u * k = r * j.2.2.1 :=
        congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) heq
      rw [h1, mul_zero] at e1
      rw [h2, mul_zero] at e2
      have hu1 : 1 - u ≠ 0 := by
        intro h0
        rw [h0] at e1
        linarith
      have e3 : (1 - u) * (q.2.1 * k - q.2.2.1) = 0 := by linear_combination (k : ℝ) * e1 - e2
      exact hQ ((mul_eq_zero.1 e3).resolve_left hu1))
  -- then to the vector `(0, -1, 0)`
  have hjets₂ : T₂.jets = T.jets := by rw [hT₂]
  obtain ⟨T₃, hT₃, hiso₃, hfr₃⟩ := T₂.exists_reframe_framing
    (B := fun p => TangleB.levelBump ζ (δ / 3) p.2.2) (C := fun _ => (0, -1, 0))
    ((TangleB.contDiff_levelBump ζ (δ / 3)).comp contDiff_snd.snd) contDiff_const
    (fun p => ⟨TangleB.levelBump_nonneg _ _ _, TangleB.levelBump_le_one _ _ _⟩)
    (by
      rw [hT₂]
      exact hend (δ / 3) (by positivity) (by linarith)) (by
      intro q₂ hq₂ j hj e hne u hu r heq
      obtain ⟨q, hq, e1, e2⟩ := hfr₂ q₂ hq₂
      have hz : |q.1.2.2 - ζ| < δ / 3 := by
        rw [← e1]
        exact TangleB.abs_sub_lt_of_levelBump_ne_zero (by positivity) hne
      rw [TangleB.levelBump_eq_one hδ hz.le, sub_self, zero_smul, zero_add, one_smul] at e2
      obtain ⟨h1, h2, -⟩ := hkey q hq j (hjets₂ ▸ hj) (e.trans e1) (by linarith)
      rw [e2] at heq
      have c1 : (1 - u) * 1 + u * 0 = r * j.2.1 := congrArg (fun w : ℝ × ℝ × ℝ => w.1) heq
      have c2 : (1 - u) * k + u * (-1) = r * j.2.2.1 :=
        congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) heq
      rw [h1, mul_zero] at c1
      rw [h2, mul_zero] at c2
      have hu1 : u = 1 := by linarith
      rw [hu1] at c2
      norm_num at c2)
  have hkeep : ∀ z₀, δ ≤ |z₀ - ζ| → T.IsFlatAt z₀ → T₃.IsFlatAt z₀ := by
    rintro z₀ hz₀ ⟨η, hη, hflat⟩
    refine ⟨min η (δ / 3), lt_min hη (by positivity), fun q₃ hq₃ hz => ?_⟩
    obtain ⟨q₂, hq₂, e1, e2⟩ := hfr₃ q₃ hq₃
    obtain ⟨q, hq, e1', e2'⟩ := hfr₂ q₂ hq₂
    have hz' : |q.1.2.2 - z₀| < min η (δ / 3) := by
      rw [← e1', ← e1]
      exact hz
    have hfarz : 2 * δ / 3 ≤ |q.1.2.2 - ζ| := by
      have h3 := abs_sub_le z₀ q.1.2.2 ζ
      rw [abs_sub_comm z₀ q.1.2.2] at h3
      have h4 := lt_of_lt_of_le hz' (min_le_right _ _)
      linarith
    rw [e2, e1', TangleB.levelBump_eq_zero (by positivity : (0 : ℝ) < δ / 3) (by linarith), e2',
      TangleB.levelBump_eq_zero hδ hfarz, sub_zero, one_smul, zero_smul, add_zero, one_smul,
      zero_smul, add_zero]
    exact hflat q hq (lt_of_lt_of_le hz' (min_le_left _ _))
  refine ⟨T₃, hT₃.trans hT₂, hiso₂.trans hiso₃, ⟨δ / 9, by positivity, fun q₃ hq₃ hz => ?_⟩,
    hkeep 0 ?_, hkeep T.height ?_⟩
  · obtain ⟨q₂, hq₂, e1, e2⟩ := hfr₃ q₃ hq₃
    rw [e2, TangleB.levelBump_eq_one (by positivity : (0 : ℝ) < δ / 3) (by rw [← e1]; linarith),
      sub_self, zero_smul, zero_add, one_smul]
  · rw [zero_sub, abs_neg, abs_of_pos hζ.1]
    exact hδζ.le
  · rw [abs_of_pos (by linarith)]
    linarith

/-! ### Straightening at a regular level -/

/-- **Straightening at a regular level, with the words of the windows.** A framed tangle with
vertical ends and the framing `(0, -1, 0)` near the bottom and the top of its box is fixed-end
isotopic to a framed tangle that, near a given regular level inside the box, runs on vertical
lines in the plane `y = 0` with the framing `(0, -1, 0)`, and that has the same properties at
the ends, the same word, the same sign word at the level, the blackboard framing if the given
tangle has it, and the same word in every window of the full width. -/
theorem exists_fixedEndIsotopic_isVerticalAt_of_isWordIn {T : FramedTangleB a c}
    (hv : T.toTangleB.HasVerticalEnds) (h0 : T.IsFlatAt 0) (h1 : T.IsFlatAt T.height)
    {w : List (Slab TangleB.RibbonCat.sig)} (hw : T.toTangleB.IsMorseWord w) {ζ : ℝ}
    (hζ : 0 < ζ ∧ ζ < T.height) {l : List Bool} (hl : T.toTangleB.IsLevelWord 0 T.width ζ l) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧ T'.toTangleB.IsVerticalAt ζ ∧
      T'.IsFlatAt ζ ∧ T'.toTangleB.HasVerticalEnds ∧ T'.IsFlatAt 0 ∧ T'.IsFlatAt T.height ∧
      T'.toTangleB.IsMorseWord w ∧ T'.toTangleB.IsLevelWord 0 T.width ζ l ∧
      (T.IsBlackboard → T'.IsBlackboard) ∧
      ∀ (a' b' : ℝ) (w' : List (Slab TangleB.RibbonCat.sig)),
        T.toTangleB.IsWordIn 0 T.width a' b' [] w' →
        T'.toTangleB.IsWordIn 0 T.width a' b' [] w' := by
  obtain ⟨δ, ξ, hB, hreg⟩ := hl.exists_isLevelBand hζ
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hiso : T.FixedEndIsotopic (T.levelStraighten hB 1 hI) :=
    T.fixedEndIsotopic_levelStraighten hB
  have hvert : (T.levelStraighten hB 1 hI).toTangleB.IsVerticalAt ζ :=
    TangleB.isVerticalAt_levelStraighten hB
  have hends : (T.levelStraighten hB 1 hI).toTangleB.HasVerticalEnds := hv.levelStraighten hB hI
  have hW := TangleB.isMorseWord_of_bandMove (S := T.toTangleB)
    (S' := (T.levelStraighten hB 1 hI).toTangleB) (Ψ := TangleB.levelJet ζ δ ξ 1) rfl rfl
    (fun κ t => TangleB.levelStraighten_jet hB hI κ t) (TangleB.levelJet_snd_snd ζ δ ξ 1)
    (fun j h => TangleB.levelJet_of_not_lt hB.pos 1 h)
    (fun j hj j' hj' hz hzz hlt => hB.levelJet_fst_lt hI hj hj' hz hzz hlt)
    fun z hz => ⟨l, hreg z hz⟩
  have hwin : ∀ (a' b' : ℝ) (w' : List (Slab TangleB.RibbonCat.sig)),
      T.toTangleB.IsWordIn 0 T.width a' b' [] w' →
      (T.levelStraighten hB 1 hI).toTangleB.IsWordIn 0 T.width a' b' [] w' :=
    fun a' b' w' h => TangleB.isWordIn_of_bandMove (S := T.toTangleB)
      (S' := (T.levelStraighten hB 1 hI).toTangleB) (Ψ := TangleB.levelJet ζ δ ξ 1) rfl
      (fun κ t => TangleB.levelStraighten_jet hB hI κ t) (TangleB.levelJet_snd_snd ζ δ ξ 1)
      (fun j h => TangleB.levelJet_of_not_lt hB.pos 1 h)
      (fun j hj j' hj' hz hzz hlt => hB.levelJet_fst_lt hI hj hj' hz hzz hlt)
      (fun z hz => ⟨l, hreg z hz⟩) h
  have hw₁ : (T.levelStraighten hB 1 hI).toTangleB.IsMorseWord w := hW.2 w hw
  have hl₁ : (T.levelStraighten hB 1 hI).toTangleB.IsLevelWord 0 T.width ζ l :=
    hW.1 ζ l (by rw [sub_self, abs_zero]; exact hB.pos) hl
  by_cases hbb : T.IsBlackboard
  · exact ⟨_, hiso, hvert, (hbb.levelStraighten hB hI).isFlatAt ζ, hends,
      h0.levelStraighten hB hI, h1.levelStraighten hB hI, hw₁, hl₁,
      fun _ => hbb.levelStraighten hB hI, hwin⟩
  · obtain ⟨T', hT', hiso', hflat, hf0, hf1⟩ :=
      (T.levelStraighten hB 1 hI).exists_fixedEndIsotopic_isFlatAt hζ hvert hl₁
    refine ⟨T', hiso.trans hiso', ?_, hflat, ?_, hf0 (h0.levelStraighten hB hI),
      hf1 (h1.levelStraighten hB hI), ?_, ?_, fun h => absurd h hbb, ?_⟩
    · rw [hT']
      exact hvert
    · rw [hT']
      exact hends
    · rw [hT']
      exact hw₁
    · rw [hT']
      exact hl₁
    · rw [hT']
      exact hwin

end FramedTangleB
