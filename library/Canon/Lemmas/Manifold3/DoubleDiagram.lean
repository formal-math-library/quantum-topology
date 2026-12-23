/-
Heegaard diagrams of every genus: the meridian circles on the double of the standard handlebody.
-/
import Canon.Lemmas.Manifold3.DoubleMeridians
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# The meridian diagram on the double of a handlebody

The double of the standard handlebody of genus `g` is split by its two sheets into two handlebodies
of genus `g` (`Manifold3.isHeegaardSplitting_double`). This file puts a Heegaard diagram on that
splitting, for every `g`: the `g` meridian circles are at once attaching circles of the upper and of
the lower sheet (`Manifold3.exists_isAttachingCircles_double`).

## Main results

* `Manifold3.exists_isHeegaardDiagram_double`: the meridian circles form a Heegaard diagram of
  genus `g` on the double of the standard handlebody of genus `g`.
* `Manifold3.not_isHeegaardDiagram_double_of_iUnion_range`,
  `Manifold3.exists_circles_double_imaginary`: in genus two there are two disjoint circles, each
  bounding a disc in the upper sheet and each leaving the surface connected when it alone is
  removed, which together cover the part of the surface over the imaginary axis; such circles
  disconnect the surface, so they are not the lower circles of any Heegaard diagram.
-/

open Set Metric Topology

namespace Manifold3

/-- A Heegaard diagram of every genus. On the double of the standard handlebody of genus `g`,
split by its two sheets, the `g` meridian circles serve as lower and as upper circles: the
`i`-th circle lies over the segment of the real axis from `i + 1 / 4` to `i + 3 / 4`, for the
last index to `g + 1`, and runs around the rectangle that stands over this segment. -/
theorem exists_isHeegaardDiagram_double (g : ℕ) :
    ∃ α : Fin g → Circle → {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))},
      IsHeegaardDiagram g
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} α α ∧
      ∀ i : Fin g, Subtype.val '' range (α i) =
        {q : (ℂ × ℝ) × ℝ | q.2 = 0 ∧ q.1 ∈ frontier (handlebody g) ∧ q.1.1.im = 0 ∧
          (i : ℝ) + 1 / 4 ≤ q.1.1.re ∧ (q.1.1.re ≤ i + 3 / 4 ∨ ¬ (i : ℕ) + 1 < g)} := by
  obtain ⟨α, h1, h2, h3⟩ := exists_isAttachingCircles_double g
  exact ⟨α, isHeegaardDiagram_iff.2 ⟨isHeegaardSplitting_double g, h1, h2⟩, h3⟩

section Imaginary

/-!
## Two circles that together cut the surface

In genus two, the rectangles over the two segments of the imaginary axis in the disc with holes
are discs like the meridian discs above, and their boundary circles are disjoint. Each of the two
circles alone leaves the boundary surface connected, because the disc with two holes stays
connected when one half of the imaginary axis is removed. But every point of the boundary surface
over the imaginary axis lies on one of the two circles, so they separate the part of the surface
to the left of the imaginary axis from the part to its right, and they are not the lower circles
of a Heegaard diagram: the circles of a diagram must not disconnect the surface together, which
is more than not disconnecting it one by one.
-/

/-- The disc of the standard handlebody of genus `g ≥ 1` over the segment of the imaginary axis
from the circle about the origin to the outer circle, upwards for `ε = 1` and downwards for
`ε = -1`: a disc in the handlebody which meets the boundary surface exactly along its boundary
circle, and whose image is the rectangle over the segment. -/
theorem exists_imaginaryDisc {g : ℕ} (hg : 0 < g) {ε : ℝ} (hε : ε * ε = 1) :
    ∃ φ : closedBall (0 : ℂ) 1 → ℂ × ℝ, Continuous φ ∧ Function.Injective φ ∧
      (∀ z, φ z ∈ handlebody g) ∧ (∀ z, φ z ∈ frontier (handlebody g) ↔ ‖(z : ℂ)‖ = 1) ∧
      range φ = {x : ℂ × ℝ | x.1.re = 0 ∧ 1 / 4 ≤ ε * x.1.im ∧ ε * x.1.im ≤ g + 1 ∧
        x.2 ∈ Icc (0 : ℝ) 1} := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hεabs : |ε| = 1 := by
    have h1 : |ε| * |ε| = 1 := by rw [← abs_mul, hε, abs_one]
    nlinarith [abs_nonneg ε]
  -- the point of the segment at height `y`
  have hpt : ∀ t : ℝ, (⟨0, ε * (1 / 4)⟩ : ℂ) + t * ((⟨0, ε * (g + 1)⟩ : ℂ) - ⟨0, ε * (1 / 4)⟩) =
      ⟨0, ε * (1 / 4 + t * ((g : ℝ) + 3 / 4))⟩ := fun t => by
    apply Complex.ext
    · simp
    · simp
      ring
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 4 + t * ((g : ℝ) + 3 / 4) ∈ Icc (1 / 4 : ℝ) (g + 1) :=
    fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hnorm : ∀ y : ℝ, 0 ≤ y → ‖(⟨0, ε * y⟩ : ℂ)‖ = y := fun y hy0 => by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Real.sqrt_sq_eq_abs, abs_mul, hεabs, one_mul, abs_of_nonneg hy0]
  have hmem : ∀ y ∈ Icc (1 / 4 : ℝ) (g + 1), (⟨0, ε * y⟩ : ℂ) ∈ discWithHoles g := by
    intro y hy'
    refine ⟨by rw [hnorm y (by linarith [hy'.1])]; exact hy'.2, fun k _ => ?_⟩
    have h3 := Complex.abs_im_le_norm ((⟨0, ε * y⟩ : ℂ) - k)
    rw [Complex.sub_im, Complex.natCast_im, sub_zero, abs_mul, hεabs, one_mul,
      abs_of_nonneg (by linarith [hy'.1])] at h3
    exact hy'.1.trans h3
  have hfr : ∀ y ∈ Icc (1 / 4 : ℝ) (g + 1),
      ((⟨0, ε * y⟩ : ℂ) ∈ frontier (discWithHoles g) ↔ y = 1 / 4 ∨ y = g + 1) := by
    intro y hy'
    have hy0 : 0 ≤ y := by linarith [hy'.1]
    rw [frontier_discWithHoles]
    simp only [mem_ofPred_eq, hnorm y hy0]
    constructor
    · rintro ⟨-, h1 | ⟨k, -, h1⟩⟩
      · exact Or.inr h1
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [Nat.cast_zero, sub_zero, hnorm y hy0] at h1
          exact Or.inl h1
        · have h3 := Complex.abs_re_le_norm ((⟨0, ε * y⟩ : ℂ) - k)
          rw [Complex.sub_re, Complex.natCast_re, zero_sub, abs_neg, Nat.abs_cast, h1] at h3
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
    · rintro (rfl | rfl)
      · refine ⟨hmem _ hy', Or.inr ⟨0, hg, ?_⟩⟩
        rw [Nat.cast_zero, sub_zero, hnorm _ hy0]
      · exact ⟨hmem _ hy', Or.inl rfl⟩
  have hne : (⟨0, ε * (1 / 4)⟩ : ℂ) ≠ ⟨0, ε * (g + 1)⟩ := fun h => by
    have h1 : ε * (1 / 4) = ε * (g + 1) := congrArg Complex.im h
    have h2 : ε ≠ 0 := fun h0 => by simp [h0] at hε
    have h3 := mul_left_cancel₀ h2 h1
    linarith
  obtain ⟨φ, hc, hi, hH, hF, hr⟩ := exists_chordDisc (g := g) hne
    (fun t ht => by rw [hpt]; exact hmem _ (hy t ht))
    (fun t ht => by
      rw [hpt, hfr _ (hy t ht)]
      constructor
      · rintro (h | h)
        · exact Or.inl (by nlinarith)
        · exact Or.inr (by nlinarith)
      · rintro (rfl | rfl)
        · exact Or.inl (by ring)
        · exact Or.inr (by ring))
  refine ⟨φ, hc, hi, hH, hF, ?_⟩
  rw [hr]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, ht, hx⟩, hx2⟩
    rw [hpt] at hx
    have h3 := hy t ht
    rw [hx]
    change (0 : ℝ) = 0 ∧ 1 / 4 ≤ ε * (ε * (1 / 4 + t * ((g : ℝ) + 3 / 4))) ∧
      ε * (ε * (1 / 4 + t * ((g : ℝ) + 3 / 4))) ≤ g + 1 ∧ _
    rw [← mul_assoc, hε, one_mul]
    exact ⟨rfl, h3.1, h3.2, hx2⟩
  · rintro ⟨hx0, hx1, hx1', hx2⟩
    have hpos : (0 : ℝ) < (g : ℝ) + 3 / 4 := by linarith
    refine ⟨⟨(ε * x.1.im - 1 / 4) / ((g : ℝ) + 3 / 4),
      ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩, hx2⟩
    rw [hpt, div_mul_cancel₀ _ hpos.ne']
    apply Complex.ext
    · exact hx0
    · change x.1.im = ε * (1 / 4 + (ε * x.1.im - 1 / 4))
      have : ε * (1 / 4 + (ε * x.1.im - 1 / 4)) = ε * ε * x.1.im := by ring
      rw [this, hε, one_mul]

/-- On the double of the standard handlebody of genus `g`, circles which together cover exactly
the part of the Heegaard surface over the imaginary axis are not the lower circles of a Heegaard
diagram: the real part does not vanish on the rest of the surface, where it takes the values
`g + 1` and `-(g + 1)`, so the rest of the surface is not connected. -/
theorem not_isHeegaardDiagram_double_of_iUnion_range {g : ℕ}
    {α β : Fin g → Circle → {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
      |q.2| = infDist q.1 (frontier (handlebody g))}}
    (hα : ⋃ i, Subtype.val '' range (α i) =
      {q : (ℂ × ℝ) × ℝ | q.2 = 0 ∧ q.1 ∈ frontier (handlebody g) ∧ q.1.1.re = 0}) :
    ¬ IsHeegaardDiagram g
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} α β := by
  intro h
  have hne := frontier_handlebody_nonempty g
  have hfsub : frontier (handlebody g) ⊆ handlebody g := (isClosed_handlebody g).frontier_subset
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  -- the real part is a continuous function on the surface without the circles
  have hf : Continuous fun q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
      |q.2| = infDist q.1 (frontier (handlebody g))} => (q : (ℂ × ℝ) × ℝ).1.1.re :=
    Complex.continuous_re.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have himg := h.lower_connected.isPreconnected.image _ hf.continuousOn
  -- it takes the values `g + 1` and `-(g + 1)` there
  have hval : ∀ s : ℝ, |s| = g + 1 → s ∈ (fun q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
      |q.2| = infDist q.1 (frontier (handlebody g))} => (q : (ℂ × ℝ) × ℝ).1.1.re) ''
      (({q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2} ∩
        {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
          |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0}) \
        ⋃ i, range (α i)) := by
    intro s hs
    have h1 : ((s : ℂ), (0 : ℝ)) ∈ frontier (handlebody g) := by
      rw [frontier_handlebody]
      refine Or.inl ⟨ofReal_mem_discWithHoles_iff.2 ⟨hs.le, fun k hk => ?_⟩, Or.inl rfl⟩
      have h2 : |s| - |(k : ℝ)| ≤ |s - k| := abs_sub_abs_le_abs_sub s k
      have h3 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      rw [hs, Nat.abs_cast] at h2
      linarith
    have h2 : ((((s : ℂ), (0 : ℝ)), (0 : ℝ)) : (ℂ × ℝ) × ℝ) ∈ {q : (ℂ × ℝ) × ℝ |
        q.1 ∈ handlebody g ∧ |q.2| = infDist q.1 (frontier (handlebody g))} :=
      ⟨hfsub h1, by
        change |(0 : ℝ)| = infDist ((s : ℂ), (0 : ℝ)) (frontier (handlebody g))
        rw [abs_zero, infDist_zero_of_mem h1]⟩
    refine ⟨⟨_, h2⟩, ⟨⟨le_refl (0 : ℝ), le_refl (0 : ℝ)⟩, fun h3 => ?_⟩, Complex.ofReal_re s⟩
    obtain ⟨i, hi'⟩ := mem_iUnion.1 h3
    have h4 : ((((s : ℂ), (0 : ℝ)), (0 : ℝ)) : (ℂ × ℝ) × ℝ) ∈
        ⋃ i, Subtype.val '' range (α i) := mem_iUnion.2 ⟨i, _, hi', rfl⟩
    rw [hα] at h4
    have h5 : s = 0 := by simpa using h4.2.2
    rw [h5, abs_zero] at hs
    linarith
  -- so it vanishes somewhere, at a point `q` of the surface over the imaginary axis
  have h0 := himg.Icc_subset (hval (-((g : ℝ) + 1)) (by rw [abs_neg, abs_of_nonneg (by linarith)]))
    (hval ((g : ℝ) + 1) (abs_of_nonneg (by linarith)))
    (show (0 : ℝ) ∈ Icc (-((g : ℝ) + 1)) ((g : ℝ) + 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨q, ⟨⟨hqU, hqL⟩, hqn⟩, hq0⟩ := h0
  have hq2 : (q : (ℂ × ℝ) × ℝ).2 = 0 := le_antisymm hqL hqU
  have hqf : (q : (ℂ × ℝ) × ℝ).1 ∈ frontier (handlebody g) := by
    have h1 : infDist (q : (ℂ × ℝ) × ℝ).1 (frontier (handlebody g)) = 0 := by
      rw [← q.2.2, hq2, abs_zero]
    have h2 := (mem_closure_iff_infDist_zero hne).2 h1
    rwa [isClosed_frontier.closure_eq] at h2
  -- but such a point lies on one of the circles
  have h1 : (q : (ℂ × ℝ) × ℝ) ∈ ⋃ i, Subtype.val '' range (α i) := by
    rw [hα]
    exact ⟨hq2, hqf, hq0⟩
  obtain ⟨i, q', hq', hqq'⟩ := mem_iUnion.1 h1
  exact hqn (mem_iUnion.2 ⟨i, by rwa [← Subtype.ext hqq']⟩)

/-- The disc with two holes stays path-connected when the part of the imaginary axis above the
origin is removed. Six convex pieces of the closed disc overlap in a chain: the parts above the
line `im z = 1 / 4` to the left and to the right of the imaginary axis, the parts to the left of
`re z = -1 / 4` and below `im z = -1 / 4`, the strip `1 / 4 ≤ re z ≤ 3 / 4` between the holes, and
the part to the right of `re z = 5 / 4`. Every other point is joined to a piece above or below by
a vertical segment, which does not meet the imaginary axis. -/
theorem isPathConnected_discWithHoles_two_slit :
    IsPathConnected {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := by
  -- membership in the disc with two holes from bounds on the coordinates
  have hb : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 3 → ‖z‖ ≤ 3 := fun z hz => mem_closedBall_zero_iff.1 hz
  have him : ∀ z : ℂ, ‖z‖ ≤ 3 → 1 / 4 ≤ |z.im| → z ∈ discWithHoles 2 := fun z h1 h2 =>
    mem_discWithHoles_two_iff.2 ⟨h1, h2.trans (Complex.abs_im_le_norm z), by
      have h3 := Complex.abs_im_le_norm (z - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at h3
      exact h2.trans h3⟩
  have hre : ∀ z : ℂ, ‖z‖ ≤ 3 → 1 / 4 ≤ |z.re| → 1 / 4 ≤ |z.re - 1| → z ∈ discWithHoles 2 :=
    fun z h1 h2 h3 => mem_discWithHoles_two_iff.2 ⟨h1, h2.trans (Complex.abs_re_le_norm z), by
      have h4 := Complex.abs_re_le_norm (z - 1)
      rw [Complex.sub_re, Complex.one_re] at h4
      exact h3.trans h4⟩
  let P₁ : Set ℂ := closedBall 0 3 ∩ ({z | 1 / 4 ≤ z.im} ∩ {z | z.re < 0})
  let P₂ : Set ℂ := closedBall 0 3 ∩ {z | z.re ≤ -(1 / 4)}
  let P₃ : Set ℂ := closedBall 0 3 ∩ {z | z.im ≤ -(1 / 4)}
  let P₄ : Set ℂ := closedBall 0 3 ∩ ({z | 1 / 4 ≤ z.re} ∩ {z | z.re ≤ 3 / 4})
  let P₅ : Set ℂ := closedBall 0 3 ∩ ({z | 1 / 4 ≤ z.im} ∩ {z | 0 < z.re})
  let P₆ : Set ℂ := closedBall 0 3 ∩ {z | 5 / 4 ≤ z.re}
  have hP₁ : P₁ ⊆ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := fun z hz => by
    have h1 : 1 / 4 ≤ z.im := hz.2.1
    have h2 : z.re < 0 := hz.2.2
    exact ⟨him z (hb z hz.1) (h1.trans (le_abs_self _)), fun h => by linarith⟩
  have hP₂ : P₂ ⊆ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := fun z hz => by
    have h1 : z.re ≤ -(1 / 4) := hz.2
    refine ⟨hre z (hb z hz.1) ?_ ?_, fun h => by linarith⟩
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (neg_le_abs _)
  have hP₃ : P₃ ⊆ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := fun z hz => by
    have h1 : z.im ≤ -(1 / 4) := hz.2
    exact ⟨him z (hb z hz.1) (le_trans (by linarith) (neg_le_abs _)), fun _ => by linarith⟩
  have hP₄ : P₄ ⊆ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := fun z hz => by
    have h1 : 1 / 4 ≤ z.re := hz.2.1
    have h2 : z.re ≤ 3 / 4 := hz.2.2
    refine ⟨hre z (hb z hz.1) (h1.trans (le_abs_self _)) ?_, fun h => by linarith⟩
    exact le_trans (by linarith) (neg_le_abs _)
  have hP₅ : P₅ ⊆ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := fun z hz => by
    have h1 : 1 / 4 ≤ z.im := hz.2.1
    have h2 : 0 < z.re := hz.2.2
    exact ⟨him z (hb z hz.1) (h1.trans (le_abs_self _)), fun h => by linarith⟩
  have hP₆ : P₆ ⊆ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := fun z hz => by
    have h1 : 5 / 4 ≤ z.re := hz.2
    exact ⟨hre z (hb z hz.1) (le_trans (by linarith) (le_abs_self _))
      (le_trans (by linarith) (le_abs_self _)), fun h => by linarith⟩
  have hnorm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 3 ^ 2 → (⟨x, y⟩ : ℂ) ∈ closedBall (0 : ℂ) 3 :=
    fun x y h => by
      rw [mem_closedBall_zero_iff, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
      exact ⟨by norm_num, h⟩
  -- the points in which consecutive pieces overlap
  have p₁₂ : (⟨-(1 / 4), 1 / 4⟩ : ℂ) ∈ P₁ ∩ P₂ :=
    ⟨⟨hnorm _ _ (by norm_num), le_refl (1 / 4 : ℝ), show (-(1 / 4) : ℝ) < 0 by norm_num⟩,
      ⟨hnorm _ _ (by norm_num), le_refl (-(1 / 4) : ℝ)⟩⟩
  have p₂₃ : (⟨-(1 / 4), -(1 / 4)⟩ : ℂ) ∈ P₂ ∩ P₃ :=
    ⟨⟨hnorm _ _ (by norm_num), le_refl (-(1 / 4) : ℝ)⟩,
      ⟨hnorm _ _ (by norm_num), le_refl (-(1 / 4) : ℝ)⟩⟩
  have p₃₄ : (⟨1 / 4, -(1 / 4)⟩ : ℂ) ∈ P₃ ∩ P₄ :=
    ⟨⟨hnorm _ _ (by norm_num), le_refl (-(1 / 4) : ℝ)⟩,
      ⟨hnorm _ _ (by norm_num), le_refl (1 / 4 : ℝ), show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num⟩⟩
  have p₄₅ : (⟨1 / 4, 1 / 4⟩ : ℂ) ∈ P₄ ∩ P₅ :=
    ⟨⟨hnorm _ _ (by norm_num), le_refl (1 / 4 : ℝ), show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num⟩,
      ⟨hnorm _ _ (by norm_num), le_refl (1 / 4 : ℝ), show (0 : ℝ) < 1 / 4 by norm_num⟩⟩
  have p₃₆ : (⟨5 / 4, -(1 / 4)⟩ : ℂ) ∈ P₃ ∩ P₆ :=
    ⟨⟨hnorm _ _ (by norm_num), le_refl (-(1 / 4) : ℝ)⟩,
      ⟨hnorm _ _ (by norm_num), le_refl (5 / 4 : ℝ)⟩⟩
  have hU : IsPathConnected (P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅ ∪ P₆) := by
    have c₁ : IsPathConnected P₁ :=
      ((convex_closedBall 0 _).inter ((convex_halfSpace_im_ge _).inter
        (convex_halfSpace_re_lt _))).isPathConnected ⟨_, p₁₂.1⟩
    have c₂ : IsPathConnected P₂ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_re_le _)).isPathConnected ⟨_, p₁₂.2⟩
    have c₃ : IsPathConnected P₃ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_im_le _)).isPathConnected ⟨_, p₂₃.2⟩
    have c₄ : IsPathConnected P₄ :=
      ((convex_closedBall 0 _).inter ((convex_halfSpace_re_ge _).inter
        (convex_halfSpace_re_le _))).isPathConnected ⟨_, p₃₄.2⟩
    have c₅ : IsPathConnected P₅ :=
      ((convex_closedBall 0 _).inter ((convex_halfSpace_im_ge _).inter
        (convex_halfSpace_re_gt _))).isPathConnected ⟨_, p₄₅.2⟩
    have c₆ : IsPathConnected P₆ :=
      ((convex_closedBall 0 _).inter (convex_halfSpace_re_ge _)).isPathConnected ⟨_, p₃₆.2⟩
    have d₂ : IsPathConnected (P₁ ∪ P₂) := c₁.union c₂ ⟨_, p₁₂.1, p₁₂.2⟩
    have d₃ : IsPathConnected (P₁ ∪ P₂ ∪ P₃) := d₂.union c₃ ⟨_, Or.inr p₂₃.1, p₂₃.2⟩
    have d₄ : IsPathConnected (P₁ ∪ P₂ ∪ P₃ ∪ P₄) := d₃.union c₄ ⟨_, Or.inr p₃₄.1, p₃₄.2⟩
    have d₅ : IsPathConnected (P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅) := d₄.union c₅ ⟨_, Or.inr p₄₅.1, p₄₅.2⟩
    exact d₅.union c₆ ⟨_, Or.inl (Or.inl (Or.inr p₃₆.1)), p₃₆.2⟩
  have hUsub : P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅ ∪ P₆ ⊆
      {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} :=
    union_subset (union_subset (union_subset (union_subset (union_subset hP₁ hP₂) hP₃) hP₄) hP₅)
      hP₆
  -- every point is joined, off the removed part of the axis, to a point of the six pieces
  have hjoin : ∀ z ∈ {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)},
      ∃ w ∈ P₁ ∪ P₂ ∪ P₃ ∪ P₄ ∪ P₅ ∪ P₆,
        JoinedIn {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} z w := by
    intro z hz
    obtain ⟨hz3, hz0, hz1⟩ := mem_discWithHoles_two_iff.1 hz.1
    have hzb : z ∈ closedBall (0 : ℂ) 3 := mem_closedBall_zero_iff.2 hz3
    by_cases h2 : z.re ≤ -(1 / 4)
    · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hzb, h2⟩)))), JoinedIn.refl hz⟩
    by_cases h3 : z.im ≤ -(1 / 4)
    · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inr ⟨hzb, h3⟩))), JoinedIn.refl hz⟩
    by_cases h4 : 1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4
    · exact ⟨z, Or.inl (Or.inl (Or.inr ⟨hzb, h4.1, h4.2⟩)), JoinedIn.refl hz⟩
    by_cases h5 : 5 / 4 ≤ z.re
    · exact ⟨z, Or.inr ⟨hzb, h5⟩, JoinedIn.refl hz⟩
    rw [not_le] at h2 h3 h5
    -- the point is not on the imaginary axis: there it would lie in the hole about the origin
    -- or on the removed part of the axis
    have hre0 : z.re ≠ 0 := by
      intro h0
      have h5 : z.im ≤ 0 := hz.2 h0
      have h6 := Complex.norm_le_abs_re_add_abs_im z
      rw [h0, abs_zero, zero_add, abs_of_nonpos h5] at h6
      linarith
    by_cases h1 : 1 / 4 ≤ z.im
    · rcases lt_or_gt_of_ne hre0 with h6 | h6
      · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hzb, h1, h6⟩)))), JoinedIn.refl hz⟩
      · exact ⟨z, Or.inl (Or.inr ⟨hzb, h1, h6⟩), JoinedIn.refl hz⟩
    rw [not_le] at h1
    -- the point is not real: a real point here would lie in a hole
    have him0 : z.im ≠ 0 := by
      intro h0
      have h6 := Complex.norm_le_abs_re_add_abs_im z
      rw [h0, abs_zero, add_zero] at h6
      have h7 := Complex.norm_le_abs_re_add_abs_im (z - 1)
      rw [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero, h0, abs_zero,
        add_zero] at h7
      have h8 : 1 / 4 ≤ |z.re| := hz0.trans h6
      have h9 : 1 / 4 ≤ |z.re - 1| := hz1.trans h7
      rcases le_abs.1 h8 with h10 | h10
      · rcases le_abs.1 h9 with h11 | h11
        · linarith
        · exact h4 ⟨h10, by linarith⟩
      · linarith
    -- the vertical segment from `z` to the line `im = ± 1 / 4`
    have key : ∀ s : ℝ, |z.im| ≤ |s| → |s| ≤ 1 / 4 → (⟨z.re, s⟩ : ℂ) ∈
        {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := by
      intro s hs1 hs2
      have h6 : z.im ^ 2 ≤ s ^ 2 := sq_le_sq.2 hs1
      have h7 : s ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs s]
        exact pow_le_pow_left₀ (abs_nonneg _) hs2 2
      refine ⟨mem_discWithHoles_two_iff.2 ⟨?_, ?_, ?_⟩, fun h0 => absurd h0 hre0⟩
      · exact mem_closedBall_zero_iff.1 (hnorm _ _ (by nlinarith))
      · refine hz0.trans ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
        exact Real.sqrt_le_sqrt (by linarith)
      · refine hz1.trans ?_
        rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
        linarith
    have hseg : ∀ c : ℝ, |c| = 1 / 4 → 0 ≤ z.im * c → segment ℝ z (⟨z.re, c⟩ : ℂ) ⊆
        {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} := by
      rintro c hc hzc u ⟨a, b, ha, hb', hab, rfl⟩
      have hu : a • z + b • (⟨z.re, c⟩ : ℂ) = ⟨z.re, a * z.im + b * c⟩ := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          rw [← add_mul, hab, one_mul]
        · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero]
      rw [hu]
      refine key _ ?_ ?_
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hc with rfl | rfl
        · have hy : 0 ≤ z.im := by linarith
          have hb'' : 0 ≤ b * (1 / 4 - z.im) := mul_nonneg hb' (by linarith)
          rw [abs_of_nonneg hy, abs_of_nonneg (by positivity)]
          nlinarith
        · have hy : z.im ≤ 0 := by linarith
          have hb'' : 0 ≤ b * (1 / 4 + z.im) := mul_nonneg hb' (by linarith)
          have ha' : a * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hy
          rw [abs_of_nonpos hy, abs_of_nonpos (by linarith)]
          nlinarith
      · have hz4 : |z.im| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
        calc |a * z.im + b * c| ≤ |a * z.im| + |b * c| := abs_add_le _ _
          _ = a * |z.im| + b * |c| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb']
          _ ≤ a * (1 / 4) + b * (1 / 4) := by
            rw [hc]
            gcongr
          _ = 1 / 4 := by rw [← add_mul, hab, one_mul]
    rcases lt_or_gt_of_ne him0 with hy | hy
    · have hk := key (-(1 / 4)) (by rw [abs_of_neg hy]; norm_num; linarith) (by norm_num)
      exact ⟨⟨z.re, -(1 / 4)⟩, Or.inl (Or.inl (Or.inl (Or.inr
          ⟨mem_closedBall_zero_iff.2 (mem_discWithHoles_two_iff.1 hk.1).1,
            le_refl (-(1 / 4) : ℝ)⟩))),
        JoinedIn.of_segment_subset (hseg (-(1 / 4)) (by norm_num) (by nlinarith))⟩
    · have hk := key (1 / 4) (by rw [abs_of_pos hy]; norm_num; linarith) (by norm_num)
      have hkb : (⟨z.re, 1 / 4⟩ : ℂ) ∈ closedBall (0 : ℂ) 3 :=
        mem_closedBall_zero_iff.2 (mem_discWithHoles_two_iff.1 hk.1).1
      rcases lt_or_gt_of_ne hre0 with h6 | h6
      · exact ⟨⟨z.re, 1 / 4⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            ⟨hkb, le_refl (1 / 4 : ℝ), h6⟩)))),
          JoinedIn.of_segment_subset (hseg (1 / 4) (by norm_num) (by positivity))⟩
      · exact ⟨⟨z.re, 1 / 4⟩, Or.inl (Or.inr ⟨hkb, le_refl (1 / 4 : ℝ), h6⟩),
          JoinedIn.of_segment_subset (hseg (1 / 4) (by norm_num) (by positivity))⟩
  obtain ⟨p, hp⟩ := hU.nonempty
  refine ⟨p, hUsub hp, fun {z} hz => ?_⟩
  obtain ⟨w, hw, hzw⟩ := hjoin z hz
  exact ((hU.joinedIn p hp w hw).mono hUsub).trans hzw.symm

/-- The disc with two holes stays connected when the part of the imaginary axis above the origin,
for `ε = 1`, or below it, for `ε = -1`, is removed: complex conjugation maps the disc with holes
to itself and exchanges the two parts of the axis. -/
theorem isPreconnected_discWithHoles_two_slit {ε : ℝ} (hε : ε * ε = 1) :
    IsPreconnected {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → ε * z.im ≤ 0)} := by
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl
  · simpa only [one_mul] using isPathConnected_discWithHoles_two_slit.isConnected.isPreconnected
  · have h1 := isPathConnected_discWithHoles_two_slit.isConnected.isPreconnected.image _
      Complex.continuous_conj.continuousOn
    have h2 : (starRingEnd ℂ) '' {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → z.im ≤ 0)} =
        {z : ℂ | z ∈ discWithHoles 2 ∧ (z.re = 0 → -1 * z.im ≤ 0)} := by
      have hconj : ∀ z : ℂ, z ∈ discWithHoles 2 → (starRingEnd ℂ) z ∈ discWithHoles 2 := by
        intro z hz
        refine ⟨by rw [Complex.norm_conj]; exact hz.1, fun k hk => ?_⟩
        have h3 : (starRingEnd ℂ) z - k = (starRingEnd ℂ) (z - k) := by
          rw [map_sub, Complex.conj_natCast]
        rw [h3, Complex.norm_conj]
        exact hz.2 k hk
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        refine ⟨hconj w hw, fun h0 => ?_⟩
        rw [Complex.conj_re] at h0
        rw [Complex.conj_im]
        linarith [hw' h0]
      · rintro ⟨hz, hz'⟩
        refine ⟨(starRingEnd ℂ) z, ⟨hconj z hz, fun h0 => ?_⟩, Complex.conj_conj z⟩
        rw [Complex.conj_re] at h0
        rw [Complex.conj_im]
        linarith [hz' h0]
    rwa [h2] at h1

/-- Two circles on the double of the standard handlebody of genus two which together cover
exactly the part of the Heegaard surface over the imaginary axis. They run around the rectangles
over the two segments of the imaginary axis in the disc with two holes. They are disjoint simple
closed curves, each of them alone leaves the Heegaard surface connected, and each of them bounds
a disc in the upper sheet which meets the lower sheet exactly along it. -/
theorem exists_circles_double_imaginary :
    ∃ α : Fin 2 → Circle → {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody 2 ∧
        |q.2| = infDist q.1 (frontier (handlebody 2))},
      (∀ i, IsEmbedding (α i)) ∧
      (Pairwise fun i j => Disjoint (range (α i)) (range (α j))) ∧
      (⋃ i, Subtype.val '' range (α i) =
        {q : (ℂ × ℝ) × ℝ | q.2 = 0 ∧ q.1 ∈ frontier (handlebody 2) ∧ q.1.1.re = 0}) ∧
      (∀ i, IsConnected
        (({q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody 2 ∧
            |q.2| = infDist q.1 (frontier (handlebody 2))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2} ∩
          {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody 2 ∧
            |q.2| = infDist q.1 (frontier (handlebody 2))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0}) \
          range (α i))) ∧
      ∀ i, ∃ F : closedBall (0 : ℂ) 1 → {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody 2 ∧
          |q.2| = infDist q.1 (frontier (handlebody 2))},
        IsEmbedding F ∧
        range F ⊆ {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody 2 ∧
          |q.2| = infDist q.1 (frontier (handlebody 2))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2} ∧
        (∀ z : closedBall (0 : ℂ) 1, F z ∈ {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody 2 ∧
          |q.2| = infDist q.1 (frontier (handlebody 2))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} ↔
            ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u := by
  -- the upper segment for the index `0`, the lower segment for the index `1`
  obtain ⟨ε, hε, hε0, hε1, hsum⟩ : ∃ ε : Fin 2 → ℝ, (∀ i, ε i * ε i = 1) ∧ ε 0 = 1 ∧ ε 1 = -1 ∧
      ∀ i j, i ≠ j → ε i + ε j = 0 := by
    refine ⟨![1, -1], fun i => ?_, rfl, rfl, fun i j hij => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hεabs : ∀ i, |ε i| = 1 := fun i => by
    have h1 : |ε i| * |ε i| = 1 := by rw [← abs_mul, hε, abs_one]
    nlinarith [abs_nonneg (ε i)]
  choose φ hc hi hH hF hr using fun i : Fin 2 =>
    exists_imaginaryDisc (g := 2) (by norm_num) (hε i)
  have hne := frontier_handlebody_nonempty 2
  have hfsub : frontier (handlebody 2) ⊆ handlebody 2 := (isClosed_handlebody 2).frontier_subset
  have hsphere : ∀ i, φ i '' {z | ‖(z : ℂ)‖ = 1} =
      {x : ℂ × ℝ | x ∈ frontier (handlebody 2) ∧ x.1.re = 0 ∧ 1 / 4 ≤ ε i * x.1.im} := by
    intro i
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : φ i z ∈ range (φ i) := mem_range_self z
      rw [hr] at h1
      exact ⟨(hF i z).2 hz, h1.1, h1.2.1⟩
    · rintro ⟨hx, h0, h1⟩
      have h2 : ε i * x.1.im ≤ ((2 : ℕ) : ℝ) + 1 := by
        have h3 : |x.1.im| ≤ ((2 : ℕ) : ℝ) + 1 := (Complex.abs_im_le_norm x.1).trans (hfsub hx).1.1
        calc ε i * x.1.im ≤ |ε i * x.1.im| := le_abs_self _
          _ = |x.1.im| := by rw [abs_mul, hεabs, one_mul]
          _ ≤ _ := h3
      have h3 : x ∈ range (φ i) := by
        rw [hr]
        exact ⟨h0, h1, h2, (hfsub hx).2⟩
      obtain ⟨z, rfl⟩ := h3
      exact ⟨z, (hF i z).1 hx, rfl⟩
  have hd : Pairwise fun i j =>
      Disjoint (φ i '' {z | ‖(z : ℂ)‖ = 1}) (φ j '' {z | ‖(z : ℂ)‖ = 1}) := by
    intro i j hij
    rw [hsphere, hsphere, Set.disjoint_left]
    rintro x ⟨-, -, h1⟩ ⟨-, -, h2⟩
    have h3 : (ε i + ε j) * x.1.im = 0 := by rw [hsum i j hij, zero_mul]
    linarith
  obtain ⟨γ, hγ⟩ := exists_lift_graphDouble hH hF
  have hU := graphDouble_circles hne (σ := 1) (by norm_num) hc hi hH hF hd hγ
  simp only [one_mul] at hU
  refine ⟨γ, hU.1, hU.2.2.1, ?_, fun i => ?_, hU.2.2.2⟩
  swap
  · -- one circle alone: the rest of the boundary surface is the part over the disc with two
    -- holes without one half of the imaginary axis
    have hset : frontier (handlebody 2) \ ⋃ _ : Fin 1, φ i '' {z | ‖(z : ℂ)‖ = 1} =
        {x : ℂ × ℝ | x ∈ frontier (handlebody 2) ∧ (x.1.re = 0 → ε i * x.1.im ≤ 0)} := by
      rw [iUnion_const, hsphere]
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        refine ⟨hx, fun h0 => ?_⟩
        have h1 := (hfsub hx).1.2 0 (by norm_num)
        rw [Nat.cast_zero, sub_zero] at h1
        have h2 := Complex.norm_le_abs_re_add_abs_im x.1
        rw [h0, abs_zero, zero_add] at h2
        have h3 : |ε i * x.1.im| = |x.1.im| := by rw [abs_mul, hεabs, one_mul]
        have h4 : ¬ 1 / 4 ≤ ε i * x.1.im := fun h => hx' ⟨hx, h0, h⟩
        rcases le_abs.1 ((h1.trans h2).trans h3.ge) with h5 | h5
        · exact absurd h5 h4
        · linarith
      · rintro ⟨hx, hx'⟩
        exact ⟨hx, fun h => by linarith [hx' h.2.1, h.2.2]⟩
    have hconn : IsConnected
        (frontier (handlebody 2) \ ⋃ _ : Fin 1, φ i '' {z | ‖(z : ℂ)‖ = 1}) := by
      rw [hset]
      exact isConnected_frontier_handlebody_inter (P := fun z => z.re = 0 → ε i * z.im ≤ 0)
        (isPreconnected_discWithHoles_two_slit (hε i)) (neg_mem_frontier_discWithHoles 2)
        fun h => by
          rw [Complex.ofReal_re] at h
          norm_num at h
    have h1 := isConnected_graphDouble_sdiff_circles (isClosed_handlebody 2) hne (σ := 1)
      one_ne_zero (φ := fun _ : Fin 1 => φ i) hconn (γ := fun _ => γ i)
      fun _ u z hzu => hγ i u z hzu
    simpa only [one_mul, iUnion_const] using h1
  have hu : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  ext q
  constructor
  · intro hq
    obtain ⟨i, _, ⟨u, rfl⟩, rfl⟩ := mem_iUnion.1 hq
    rw [hγ i u ⟨u, hu u⟩ rfl]
    have h3 : φ i ⟨u, hu u⟩ ∈ φ i '' {z | ‖(z : ℂ)‖ = 1} := ⟨_, Circle.norm_coe u, rfl⟩
    rw [hsphere] at h3
    exact ⟨rfl, h3.1, h3.2.1⟩
  · rintro ⟨hq2, hqf, hq0⟩
    -- a point of the disc with holes on the imaginary axis is at least `1 / 4` away from `0`
    have him : 1 / 4 ≤ |q.1.1.im| := by
      have h1 := (hfsub hqf).1.2 0 (by norm_num)
      rw [Nat.cast_zero, sub_zero] at h1
      have h2 := Complex.norm_le_abs_re_add_abs_im q.1.1
      rw [hq0, abs_zero, zero_add] at h2
      exact h1.trans h2
    have hon : ∀ i, 1 / 4 ≤ ε i * q.1.1.im → q ∈ ⋃ i, Subtype.val '' range (γ i) := by
      intro i hi'
      have h1 : q.1 ∈ φ i '' {z | ‖(z : ℂ)‖ = 1} := by
        rw [hsphere]
        exact ⟨hqf, hq0, hi'⟩
      obtain ⟨z, hz, hzq⟩ := h1
      obtain ⟨u, hzu⟩ : ∃ u : Circle, (z : ℂ) = u := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
      refine mem_iUnion.2 ⟨i, γ i u, mem_range_self u, ?_⟩
      rw [hγ i u z hzu, hzq]
      exact Prod.ext rfl hq2.symm
    rcases le_abs.1 him with h1 | h1
    · exact hon 0 (by rw [hε0, one_mul]; exact h1)
    · exact hon 1 (by rw [hε1, neg_one_mul]; exact h1)

end Imaginary

end Manifold3
