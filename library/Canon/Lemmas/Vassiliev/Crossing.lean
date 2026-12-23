/-
Two transversal arcs of the plane cross exactly once.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Canon.Lemmas.PLAlexander.Plane
import Canon.Lemmas.Vassiliev.NormalForm

/-!
# Two transversal arcs cross exactly once

Let `x`, `y` be two independent horizontal covectors, and let `A`, `B` be two curves of 3-space
such that on a window of `a` the `x`-coordinate of `A` grows at a rate between `3/4` and `5/4`
while its `y`-coordinate changes at a rate of at most `1/4`, and such that `B` is so on a window
of `b` with `x` and `y` exchanged. If `A a` and `B b` are close in both coordinates, the
projections of the two arcs cross at exactly one pair of parameters
(`Vassiliev.exists_unique_crossing`): the pair is the fixed point of the contraction
`(s, t) ↦ (s - (x (A s) - x (B t)), t - (y (B t) - y (A s)))` of a small square.
-/

open scoped NNReal

namespace Vassiliev

open PolyLink

/-- A function of rate between `3/4` and `5/4` on a window differs from the identity by a
function of rate at most `1/4`, and separates the points of the window at a rate of at least
`3/4`. -/
private theorem abs_sub_le_of_rate {g : ℝ → ℝ} {c r : ℝ}
    (h : ∀ s t, c - r ≤ s → s ≤ t → t ≤ c + r →
      3 / 4 * (t - s) ≤ g t - g s ∧ g t - g s ≤ 5 / 4 * (t - s))
    {s t : ℝ} (hs : |s - c| ≤ r) (ht : |t - c| ≤ r) :
    |(t - g t) - (s - g s)| ≤ 1 / 4 * |t - s| ∧ 3 / 4 * |t - s| ≤ |g t - g s| := by
  rw [abs_le] at hs ht
  rcases le_total s t with hst | hst
  · obtain ⟨h1, h2⟩ := h s t (by linarith) hst (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    exact h1
  · obtain ⟨h1, h2⟩ := h t s (by linarith) hst (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- A function of rate at most `1/4` on a window, for parameters in any order. -/
private theorem abs_sub_le_of_small {g : ℝ → ℝ} {c r : ℝ}
    (h : ∀ s t, c - r ≤ s → s ≤ t → t ≤ c + r → |g t - g s| ≤ 1 / 4 * (t - s))
    {s t : ℝ} (hs : |s - c| ≤ r) (ht : |t - c| ≤ r) : |g t - g s| ≤ 1 / 4 * |t - s| := by
  rw [abs_le] at hs ht
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h s t (by linarith) hst (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.mpr hst), abs_sub_comm]
    have := h t s (by linarith) hst (by linarith)
    linarith

/-- Two points are on one vertical line exactly when two independent horizontal covectors take
the same values on them. -/
private theorem sameProj_iff_dot2 {x y : R3} (hxy : cross2 x y ≠ 0) (p q : R3) :
    SameProj p q ↔ dot2 x p = dot2 x q ∧ dot2 y p = dot2 y q := by
  unfold SameProj dot2
  unfold cross2 at hxy
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    constructor
    · apply mul_left_cancel₀ hxy
      linear_combination y 1 * h0 - x 1 * h1
    · apply mul_left_cancel₀ hxy
      linear_combination x 0 * h1 - y 0 * h0

/-- **Two transversal arcs cross exactly once.**  Let `x`, `y` be independent horizontal
covectors. Let the curve `A` on the window of half-width `r` of the parameter `a` have
`x`-coordinate growing at a rate between `3/4` and `5/4` and `y`-coordinate changing at a rate of
at most `1/4`, and let the curve `B` on the window of `b` be so with `x` and `y` exchanged. If
the projections of `A a` and `B b` differ by at most `e` in both coordinates and `8e ≤ r`, then
there is exactly one pair of parameters `s`, `t` in the windows at which `A s` and `B t` are on
one vertical line, and `s`, `t` are within `4e` of `a`, `b`. -/
theorem exists_unique_crossing {x y : R3} (hxy : cross2 x y ≠ 0) {A B : ℝ → R3} {a b r e : ℝ}
    (hr : 8 * e ≤ r)
    (hA : ∀ s t, a - r ≤ s → s ≤ t → t ≤ a + r →
      3 / 4 * (t - s) ≤ dot2 x (A t) - dot2 x (A s) ∧
      dot2 x (A t) - dot2 x (A s) ≤ 5 / 4 * (t - s) ∧
      |dot2 y (A t) - dot2 y (A s)| ≤ 1 / 4 * (t - s))
    (hB : ∀ s t, b - r ≤ s → s ≤ t → t ≤ b + r →
      3 / 4 * (t - s) ≤ dot2 y (B t) - dot2 y (B s) ∧
      dot2 y (B t) - dot2 y (B s) ≤ 5 / 4 * (t - s) ∧
      |dot2 x (B t) - dot2 x (B s)| ≤ 1 / 4 * (t - s))
    (h0x : |dot2 x (A a) - dot2 x (B b)| ≤ e) (h0y : |dot2 y (A a) - dot2 y (B b)| ≤ e) :
    ∃ s t, |s - a| ≤ 4 * e ∧ |t - b| ≤ 4 * e ∧ SameProj (A s) (B t) ∧
      ∀ s' t', |s' - a| ≤ r → |t' - b| ≤ r → SameProj (A s') (B t') → s' = s ∧ t' = t := by
  have he : 0 ≤ e := (abs_nonneg _).trans h0x
  have h4r : 4 * e ≤ r := by linarith
  -- the four coordinate functions and their rates
  have hu : ∀ {s t : ℝ}, |s - a| ≤ r → |t - a| ≤ r →
      |(t - dot2 x (A t)) - (s - dot2 x (A s))| ≤ 1 / 4 * |t - s| ∧
        3 / 4 * |t - s| ≤ |dot2 x (A t) - dot2 x (A s)| := fun hs ht =>
    abs_sub_le_of_rate (g := fun s => dot2 x (A s))
      (fun s t h1 h2 h3 => ⟨(hA s t h1 h2 h3).1, (hA s t h1 h2 h3).2.1⟩) hs ht
  have hv : ∀ {s t : ℝ}, |s - a| ≤ r → |t - a| ≤ r →
      |dot2 y (A t) - dot2 y (A s)| ≤ 1 / 4 * |t - s| := fun hs ht =>
    abs_sub_le_of_small (g := fun s => dot2 y (A s))
      (fun s t h1 h2 h3 => (hA s t h1 h2 h3).2.2) hs ht
  have hw : ∀ {s t : ℝ}, |s - b| ≤ r → |t - b| ≤ r →
      |(t - dot2 y (B t)) - (s - dot2 y (B s))| ≤ 1 / 4 * |t - s| ∧
        3 / 4 * |t - s| ≤ |dot2 y (B t) - dot2 y (B s)| := fun hs ht =>
    abs_sub_le_of_rate (g := fun s => dot2 y (B s))
      (fun s t h1 h2 h3 => ⟨(hB s t h1 h2 h3).1, (hB s t h1 h2 h3).2.1⟩) hs ht
  have hp : ∀ {s t : ℝ}, |s - b| ≤ r → |t - b| ≤ r →
      |dot2 x (B t) - dot2 x (B s)| ≤ 1 / 4 * |t - s| := fun hs ht =>
    abs_sub_le_of_small (g := fun s => dot2 x (B s))
      (fun s t h1 h2 h3 => (hB s t h1 h2 h3).2.2) hs ht
  have haa : |a - a| ≤ r := by rw [sub_self, abs_zero]; linarith
  have hbb : |b - b| ≤ r := by rw [sub_self, abs_zero]; linarith
  -- the contraction of the square
  set S : Set (ℝ × ℝ) := {z | |z.1 - a| ≤ 4 * e ∧ |z.2 - b| ≤ 4 * e} with hS
  have hSc : IsComplete S := by
    apply IsClosed.isComplete
    have h1 : IsClosed {z : ℝ × ℝ | |z.1 - a| ≤ 4 * e} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {z : ℝ × ℝ | |z.2 - b| ≤ 4 * e} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  set T : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1 - dot2 x (A z.1) + dot2 x (B z.2), z.2 - dot2 y (B z.2) + dot2 y (A z.1)) with hT
  have hTS : Set.MapsTo T S S := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    simp only at hs ht
    have hs' : |s - a| ≤ r := hs.trans h4r
    have ht' : |t - b| ≤ r := ht.trans h4r
    have h1 := (hu haa hs').1
    have h2 := hp hbb ht'
    have h3 := (hw hbb ht').1
    have h4 := hv haa hs'
    rw [abs_le] at h0x h0y h1 h2 h3 h4 hs ht
    have hsa : |s - a| ≤ 4 * e := abs_le.mpr hs
    have htb : |t - b| ≤ 4 * e := abs_le.mpr ht
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> simp only [hT] <;> linarith
  have hTc : ContractingWith (1 / 2 : ℝ≥0) (hTS.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨⟨s, t⟩, hs, ht⟩ ⟨⟨s', t'⟩, hs', ht'⟩
    simp only at hs ht hs' ht'
    have h1 := (hu (hs'.trans h4r) (hs.trans h4r)).1
    have h2 := hp (ht'.trans h4r) (ht.trans h4r)
    have h3 := (hw (ht'.trans h4r) (ht.trans h4r)).1
    have h4 := hv (hs'.trans h4r) (hs.trans h4r)
    rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
      Set.MapsTo.val_restrict_apply, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq, Real.dist_eq]
    simp only [hT, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have h5 := le_max_left |s - s'| |t - t'|
    have h6 := le_max_right |s - s'| |t - t'|
    rw [abs_le] at h1 h2 h3 h4
    refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩) <;> linarith
  have hab : ((a, b) : ℝ × ℝ) ∈ S := by
    refine ⟨?_, ?_⟩ <;> simp only [sub_self, abs_zero] <;> linarith
  obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hfix, -, -⟩ :=
    hTc.exists_fixedPoint' hSc hTS hab (edist_ne_top _ _)
  simp only at hs ht
  have hfix1 : s - dot2 x (A s) + dot2 x (B t) = s := congrArg Prod.fst hfix
  have hfix2 : t - dot2 y (B t) + dot2 y (A s) = t := congrArg Prod.snd hfix
  have hx : dot2 x (A s) = dot2 x (B t) := by linarith
  have hy : dot2 y (A s) = dot2 y (B t) := by linarith
  refine ⟨s, t, hs, ht, (sameProj_iff_dot2 hxy _ _).mpr ⟨hx, hy⟩, ?_⟩
  intro s' t' hs' ht' hproj
  obtain ⟨hx', hy'⟩ := (sameProj_iff_dot2 hxy _ _).mp hproj
  have h1 := (hu (hs.trans h4r) hs').2
  have h2 := hp (ht.trans h4r) ht'
  have h3 := (hw (ht.trans h4r) ht').2
  have h4 := hv (hs.trans h4r) hs'
  rw [hx', hx] at h1
  rw [← hy', ← hy] at h3
  have h5 := abs_nonneg (s' - s)
  have h6 := abs_nonneg (t' - t)
  have h7 : |s' - s| = 0 := by linarith
  have h8 : |t' - t| = 0 := by linarith
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h7), sub_eq_zero.mp (abs_eq_zero.mp h8)⟩

end Vassiliev
