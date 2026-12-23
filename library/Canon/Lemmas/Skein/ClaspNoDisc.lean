import Canon.Lemmas.ContinuousLog.Square
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# A clasped teardrop bounds no disc

In the thickened half-plane `{x | 0 ≤ x 0} × ℝ` take the *teardrop band*: the vertical band of
half-width `1/4` over the closed curve `t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, `0 ≤ t ≤ 1`, at
the heights `t`; it leaves the boundary point `(0, 0)` at height `0` and comes back to it at
height `1`.  Take also the *clasping arc*: the curve `τ ↦ ((τ (1 - τ), 10 τ - 1), 10 τ - 1/2)`,
`0 ≤ τ ≤ 1`, which joins the boundary points `(0, -1)` and `(0, 9)` and runs through the loop
of the teardrop.

The teardrop and the vertical segment between its two ends bound no disc in the complement of
the clasping arc.  In the form proved here: let `a` map the rectangle `[0, 1] × [-1, 1]`
continuously onto the teardrop band, the points of parameter `t ∈ {0, 1}` being those over the
boundary line, and let `D` be a continuous map of the square `[0, 1] × [0, 1]` whose top edge
is the middle line `t ↦ a (t, 0)`, whose two sides are collapsed to the end points of the
middle line and whose bottom edge lies over a set of isolated points.  Then `D` meets the
clasping arc.

The proof evaluates the complex function
`W (x, h) = (x 1 + 1) (9 - x 1) / 100 - x 0 + i (h - x 1 - 1/2)`, which vanishes exactly on the
clasping arc, along `D`: it sends the teardrop band into the complement of the closed positive
real half-line, the vertical line over `(0, 0)` into the right half-plane, and the two ends of
the band to different sides of the real axis, so `W ∘ D` vanishes somewhere by
`ContinuousLog.exists_eq_zero_of_square`.

## Main statement

* `Skein.ClaspNoDisc.exists_mem_claspArc`: the statement above.
-/

open Set

namespace Skein.ClaspNoDisc

/-- The two coordinates of a point of the half-plane are continuous. -/
private theorem continuous_val (i : Fin 2) :
    Continuous fun x : EuclideanHalfSpace 2 => x.val i :=
  (EuclideanSpace.proj i).continuous.comp continuous_subtype_val

/-- A point of the teardrop band on the boundary of the half-plane lies over `(0, 0)`, on one of
the two ends of the band: its height is at most `1/4` or at least `3/4`. -/
private theorem boundary_of_mem_teardrop {x : EuclideanHalfSpace 2 × ℝ}
    (hx : ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      x.1.val 0 = t * (1 - t) ∧ x.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ x.2 = t + 1 / 4 * s)
    (h0 : x.1.val 0 = 0) : x.1.val 1 = 0 ∧ (x.2 ≤ 1 / 4 ∨ 3 / 4 ≤ x.2) := by
  obtain ⟨t, ht, s, hs, e0, e1, e2⟩ := hx
  rw [h0] at e0
  rcases mul_eq_zero.1 e0.symm with h | h
  · subst h
    refine ⟨by rw [e1]; ring, Or.inl ?_⟩
    rw [e2]
    linarith [hs.2]
  · have ht1 : t = 1 := by linarith
    subst ht1
    refine ⟨by rw [e1]; ring, Or.inr ?_⟩
    rw [e2]
    linarith [hs.1]

/-- Where a point of the teardrop band is at the height of the clasping arc, it lies beyond
the arc. -/
private theorem lt_of_mem_teardrop {x : EuclideanHalfSpace 2 × ℝ}
    (hx : ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      x.1.val 0 = t * (1 - t) ∧ x.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ x.2 = t + 1 / 4 * s)
    (h : x.2 = x.1.val 1 + 1 / 2) :
    (x.1.val 1 + 1) * (9 - x.1.val 1) / 100 - x.1.val 0 < 0 := by
  obtain ⟨t, ht, s, hs, e0, e1, e2⟩ := hx
  rw [e2, e1] at h
  rw [e0, e1]
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨hs0, hs1⟩ := hs
  -- the height condition reads `t² (3 - 2 t) = 1/2 + s/4`, which forces `1/4 ≤ t ≤ 3/4`
  have hA : 1 / 4 ≤ t := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_nonneg ht0 ht0, mul_nonneg (mul_nonneg ht0 ht0) ht0,
      mul_nonneg ht0 (sub_nonneg.2 hlt.le)]
  have hB : t ≤ 3 / 4 := by
    by_contra hlt
    push Not at hlt
    have hv0 : 0 ≤ 1 - t := by linarith
    nlinarith [mul_nonneg hv0 hv0, mul_nonneg (mul_nonneg hv0 hv0) hv0,
      mul_nonneg hv0 (sub_nonneg.2 (by linarith : (1 - t) ≤ 1 / 4))]
  have hu : 3 / 16 ≤ t * (1 - t) := by nlinarith
  have hu' : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hy : |t * (1 - t) * (1 - 2 * t)| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t * (1 - t))]
    have h2 : |1 - 2 * t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    calc t * (1 - t) * |1 - 2 * t| ≤ 1 / 4 * (1 / 2) :=
          mul_le_mul hu' h2 (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  nlinarith [sq_nonneg (t * (1 - t) * (1 - 2 * t))]

/-- The two ends of a parametrisation of the teardrop band lie on the two different end
segments of the band: the heights of the two end points of its middle line are on different
sides of `1/2`. -/
private theorem ends_of_teardrop {a : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (himg : a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ p.2 = t + 1 / 4 * s})
    (hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ((a p).1.val 0 = 0 ↔ p.1 = 0 ∨ p.1 = 1)) :
    ((a (0, 0)).2 - 1 / 2) * ((a (1, 0)).2 - 1 / 2) < 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      (a p).1.val 0 = t * (1 - t) ∧ (a p).1.val 1 = t * (1 - t) * (1 - 2 * t) ∧
        (a p).2 = t + 1 / 4 * s := fun p hp => by
    have : a p ∈ a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := mem_image_of_mem _ hp
    rwa [himg] at this
  -- along each end the height stays on one side of `1/2`
  have hside : ∀ t₀ ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      ((a (t₀, 0)).2 < 1 / 2 ↔ (a (t₀, s)).2 < 1 / 2) := by
    intro t₀ ht₀ s hs
    have ht₀' : t₀ ∈ Icc (0 : ℝ) 1 := by
      rcases ht₀ with rfl | rfl
      · exact h0
      · exact h1
    have hne : ∀ s' ∈ Icc (-1 : ℝ) 1, (a (t₀, s')).2 ≠ 1 / 2 := by
      intro s' hs' e
      have hb := (hbd (t₀, s') ⟨ht₀', hs'⟩).2 (by simpa using ht₀)
      rcases (boundary_of_mem_teardrop (hmem _ ⟨ht₀', hs'⟩) hb).2 with h | h <;> linarith
    have hcont : ContinuousOn (fun s' : ℝ => (a (t₀, s')).2) (Icc (-1 : ℝ) 1) :=
      continuous_snd.comp_continuousOn
        (ha.comp (by fun_prop) fun s' hs' => ⟨ht₀', hs'⟩)
    by_contra hcon
    -- the heights at `0` and at `s` are on different sides of `1/2`: intermediate value
    have hmemI : (1 / 2 : ℝ) ∈ uIcc ((a (t₀, 0)).2) ((a (t₀, s)).2) := by
      rw [mem_uIcc]
      by_cases hlt : (a (t₀, 0)).2 < 1 / 2
      · have : ¬(a (t₀, s)).2 < 1 / 2 := fun h => hcon ⟨fun _ => h, fun _ => hlt⟩
        exact Or.inl ⟨hlt.le, not_lt.1 this⟩
      · have : (a (t₀, s)).2 < 1 / 2 := by
          by_contra h
          exact hcon ⟨fun h' => absurd h' hlt, fun h' => absurd h' h⟩
        exact Or.inr ⟨this.le, not_lt.1 hlt⟩
    have hsub : uIcc (0 : ℝ) s ⊆ Icc (-1 : ℝ) 1 := uIcc_subset_Icc hz hs
    obtain ⟨s', hs', e⟩ := intermediate_value_uIcc (hcont.mono hsub) hmemI
    exact hne s' (hsub hs') e
  -- the two points of the band over `(0, 0)` at the heights `0` and `1`
  let o : EuclideanHalfSpace 2 := ⟨0, by simp⟩
  have ho0 : o.val 0 = 0 := rfl
  have ho1 : o.val 1 = 0 := rfl
  have hlow : ((o, (0 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈
      a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [himg]
    exact ⟨0, h0, 0, hz, by simp [ho0], by simp [ho1], by simp⟩
  have hhigh : ((o, (1 : ℝ)) : EuclideanHalfSpace 2 × ℝ) ∈
      a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    rw [himg]
    exact ⟨1, h1, 0, hz, by simp [ho0], by simp [ho1], by simp⟩
  obtain ⟨p, hp, hpe⟩ := hlow
  obtain ⟨p', hp', hpe'⟩ := hhigh
  have hp1 : p.1 = 0 ∨ p.1 = 1 := (hbd p hp).1 (by rw [hpe]; exact ho0)
  have hp1' : p'.1 = 0 ∨ p'.1 = 1 := (hbd p' hp').1 (by rw [hpe']; exact ho0)
  have hlt : (a (p.1, 0)).2 < 1 / 2 := by
    refine (hside p.1 hp1 p.2 hp.2).2 ?_
    rw [show (p.1, p.2) = p from rfl, hpe]
    norm_num
  have hgt : ¬(a (p'.1, 0)).2 < 1 / 2 := by
    intro h
    have := (hside p'.1 hp1' p'.2 hp'.2).1 h
    rw [show (p'.1, p'.2) = p' from rfl, hpe'] at this
    norm_num at this
  have hne0 : (a (0, 0)).2 ≠ 1 / 2 := by
    intro e
    have hb := (hbd (0, 0) ⟨h0, hz⟩).2 (Or.inl rfl)
    rcases (boundary_of_mem_teardrop (hmem _ ⟨h0, hz⟩) hb).2 with h | h <;> linarith
  have hne1 : (a (1, 0)).2 ≠ 1 / 2 := by
    intro e
    have hb := (hbd (1, 0) ⟨h1, hz⟩).2 (Or.inr rfl)
    rcases (boundary_of_mem_teardrop (hmem _ ⟨h1, hz⟩) hb).2 with h | h <;> linarith
  rcases hp1 with e | e <;> rcases hp1' with e' | e' <;> rw [e] at hlt <;> rw [e'] at hgt
  · exact absurd hlt hgt
  · exact mul_neg_of_neg_of_pos (by linarith)
      (by rcases lt_or_gt_of_ne hne1 with h | h; exacts [absurd h hgt, by linarith])
  · exact mul_neg_of_pos_of_neg
      (by rcases lt_or_gt_of_ne hne0 with h | h; exacts [absurd h hgt, by linarith])
      (by linarith)
  · exact absurd hlt hgt

/-- **A clasped teardrop bounds no disc.**  Let `a` map the rectangle `[0, 1] × [-1, 1]`
continuously onto the teardrop band of the thickened half-plane, the points of parameter
`t ∈ {0, 1}` being those over the boundary line, and let `X` be a set of isolated points of the
half-plane.  Let `D` be continuous on the square `[0, 1] × [0, 1]`, with top edge the middle line
`t ↦ a (t, 0)` of the band, with bottom edge over `X`, and with the two sides collapsed to the
end points `a (0, 0)` and `a (1, 0)`.  Then some point of the square is sent by `D` to a point
`((τ (1 - τ), 10 τ - 1), 10 τ - 1/2)`, `0 ≤ τ ≤ 1`, of the clasping arc. -/
theorem exists_mem_claspArc {X : Set (EuclideanHalfSpace 2)}
    (hX : ∀ x ∈ X, connectedComponentIn X x = {x})
    {a D : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (ha : ContinuousOn a (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
    (himg : a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ p.2 = t + 1 / 4 * s})
    (hbd : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ((a p).1.val 0 = 0 ↔ p.1 = 0 ∨ p.1 = 1))
    (hD : ContinuousOn D (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1, D (t, 1) = a (t, 0) ∧ (D (t, 0)).1 ∈ X)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = a (0, 0) ∧ D (1, u) = a (1, 0)) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∃ τ ∈ Icc (0 : ℝ) 1,
      (D p).1.val 0 = τ * (1 - τ) ∧ (D p).1.val 1 = 10 * τ - 1 ∧ (D p).2 = 10 * τ - 1 / 2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
      (a p).1.val 0 = t * (1 - t) ∧ (a p).1.val 1 = t * (1 - t) * (1 - 2 * t) ∧
        (a p).2 = t + 1 / 4 * s := fun p hp => by
    have : a p ∈ a '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := mem_image_of_mem _ hp
    rwa [himg] at this
  -- the two end points of the middle line lie over `(0, 0)`
  have hb0 := (hbd (0, 0) ⟨h0, hz⟩).2 (Or.inl rfl)
  have hb1 := (hbd (1, 0) ⟨h1, hz⟩).2 (Or.inr rfl)
  have hc0 := (boundary_of_mem_teardrop (hmem _ ⟨h0, hz⟩) hb0).1
  have hc1 := (boundary_of_mem_teardrop (hmem _ ⟨h1, hz⟩) hb1).1
  -- the bottom edge stays over one point of `X`
  have hbot : ContinuousOn (fun t : ℝ => (D (t, 0)).1) (Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (hD.comp (by fun_prop) fun t ht => ⟨ht, h0⟩)
  have hsub : (fun t : ℝ => (D (t, 0)).1) '' Icc (0 : ℝ) 1 ⊆ X := by
    rintro _ ⟨t, ht, rfl⟩
    exact (htop t ht).2
  have hcomp := (isPreconnected_Icc.image _ hbot).subset_connectedComponentIn
    (mem_image_of_mem _ h0) hsub
  have hx0 : (a (0, 0)).1 ∈ X := by
    rw [← (hside 0 h0).1]
    exact (htop 0 h0).2
  simp only [(hside 0 h0).1] at hcomp
  rw [hX _ hx0] at hcomp
  have hfoot : ∀ t ∈ Icc (0 : ℝ) 1, (D (t, 0)).1 = (a (0, 0)).1 := fun t ht =>
    hcomp (mem_image_of_mem _ ht)
  -- the function `W ∘ D`
  let re : ℝ × ℝ → ℝ := fun p =>
    ((D p).1.val 1 + 1) * (9 - (D p).1.val 1) / 100 - (D p).1.val 0
  let im : ℝ × ℝ → ℝ := fun p => (D p).2 - (D p).1.val 1 - 1 / 2
  have hv : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ => (D p).1.val i)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun i =>
    (continuous_val i).comp_continuousOn (continuous_fst.comp_continuousOn hD)
  have hre : ContinuousOn re (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((((hv 1).add continuousOn_const).mul (continuousOn_const.sub (hv 1))).div_const _).sub (hv 0)
  have him : ContinuousOn im (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    ((continuous_snd.comp_continuousOn hD).sub (hv 1)).sub continuousOn_const
  let f : ℝ × ℝ → ℂ := fun p => (re p : ℂ) + (im p : ℂ) * Complex.I
  have hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn hre).add
      ((Complex.continuous_ofReal.comp_continuousOn him).mul continuousOn_const)
  have hfre : ∀ p, (f p).re = re p := fun p => by simp [f]
  have hfim : ∀ p, (f p).im = im p := fun p => by simp [f]
  have hleft : ∀ u ∈ Icc (0 : ℝ) 1, f (0, u) = f (0, 1) := fun u hu => by
    simp only [f, re, im, (hside u hu).1, (hside 1 h1).1]
  have hright : ∀ u ∈ Icc (0 : ℝ) 1, f (1, u) = f (1, 1) := fun u hu => by
    simp only [f, re, im, (hside u hu).2, (hside 1 h1).2]
  have htop' : ∀ t ∈ Icc (0 : ℝ) 1, -f (t, 1) ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, hfre, hfim]
    by_cases e : im (t, 1) = 0
    · left
      have hx := hmem (t, 0) ⟨ht, hz⟩
      rw [← (htop t ht).1] at hx
      have := lt_of_mem_teardrop hx (by simp only [im] at e; linarith)
      simp only [re]
      linarith
    · right
      exact neg_ne_zero.2 e
  have hbot' : ∀ t ∈ Icc (0 : ℝ) 1, f (t, 0) ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff, hfre]
    left
    simp only [re, hfoot t ht, hb0, hc0]
    norm_num
  have himn : (f (0, 1)).im * (f (1, 1)).im < 0 := by
    rw [hfim, hfim]
    simp only [im, (hside 1 h1).1, (hside 1 h1).2, hc0, hc1]
    have := ends_of_teardrop ha himg hbd
    convert this using 2 <;> ring
  obtain ⟨p, hp, hp0⟩ := ContinuousLog.exists_eq_zero_of_square hf hleft hright htop' hbot' himn
  have e_re : re p = 0 := by rw [← hfre, hp0, Complex.zero_re]
  have e_im : im p = 0 := by rw [← hfim, hp0, Complex.zero_im]
  simp only [re, im] at e_re e_im
  have hnn : 0 ≤ (D p).1.val 0 := (D p).1.property
  -- the parameter on the clasping arc
  have hprod : 0 ≤ ((D p).1.val 1 + 1) * (9 - (D p).1.val 1) := by linarith
  have hlo : -1 ≤ (D p).1.val 1 := by nlinarith
  have hhi : (D p).1.val 1 ≤ 9 := by nlinarith
  refine ⟨p, hp, ((D p).1.val 1 + 1) / 10, ⟨by linarith, by linarith⟩, ?_, by ring, ?_⟩
  · linarith
  · linarith

end Skein.ClaspNoDisc
