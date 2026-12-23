/-
Moving strips of three-space by a smooth map which is rigid near every strip.
-/
import Canon.Lemmas.Skein.StripTube
import Canon.Lemmas.Skein.ChartMovingPiece
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Moving strips by a map of three-space

Let finitely many strips of `ℝ³`, in the cylinder coordinates of
`Canon.Lemmas.Skein.StripTube`, have the centre lines `q₀ i` and lie, over a set `J` of
heights, in pairwise disjoint round tubes of radius `w₂` about their centre lines.  Given new
centre lines `q i` and angles `φ i`, the map `Skein.StripTube.stripMap` moves the cross-section
of every tube by the rigid motion which carries `q₀ i` to `q i` and turns by the angle `φ i`,
cut off between the radii `w₁ < w₂`.  It is smooth and keeps the heights.  It is neither
injective nor an immersion in general; but on strips of half-width less than `w₁` about the
centre lines `q₀ i` it is the rigid motion, so that it carries these strips to the strips with
centre lines `q i` and with the half-width vectors turned by `φ i`, with their parameters, and
it is injective on their union as soon as the moved strips are pairwise disjoint.

## Main definitions and results

* `Skein.StripTube.cyl J R`: the solid cylinder of radius `R` over the heights in `J`.
* `Skein.StripTube.stripMap`, `Skein.StripTube.IsStripMove`: the map, and the conditions on the
  data which make it move the strips.
* `Skein.StripTube.contDiff_stripMap`: joint smoothness in a parameter of the data.
* `Skein.StripTube.IsStripMove.stripMap_strip`: the map on a point of a strip.
* `Skein.StripTube.IsStripMove.stripMap_image`, `Skein.StripTube.IsStripMove.injOn_stripMap`,
  `Skein.StripTube.IsStripMove.injective_fderiv_stripMap`: the image of a union of strips and
  of a set away from the tubes, and injectivity of the map and of its derivative there.
-/

open Set Function Filter
open Complex (I exp)
open scoped ContDiff Topology

noncomputable section

namespace Skein.StripTube

/-- The solid cylinder of radius `R` about the first axis over the heights in `J`. -/
def cyl (J : Set ℝ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ J ∧ ‖cx p‖ ≤ R}

/-- The cross-section coordinate of `p` is the complex number `p 1 + p 2 i`. -/
theorem cx_eq (p : EuclideanSpace ℝ (Fin 3)) : cx p = (p 1 : ℂ) + (p 2 : ℂ) * I := by
  apply Complex.ext <;> simp [cx]

/-- The cross-section coordinate is a smooth function of the point. -/
theorem contDiff_cx : ContDiff ℝ ∞ cx := by
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have h3 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℂ) + (p 2 : ℂ) * I :=
    (Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)
  have h4 : cx = fun p : EuclideanSpace ℝ (Fin 3) => (p 1 : ℂ) + (p 2 : ℂ) * I :=
    funext cx_eq
  rw [h4]
  exact h3

/-- The height is a smooth function of the point. -/
theorem contDiff_apply_zero : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff

/-- The point with height `y` and cross-section coordinate `z` depends smoothly on the pair `(y,
z)`. -/
theorem contDiff_pt : ContDiff ℝ ∞ fun p : ℝ × ℂ => pt p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The solid cylinder over a closed interval of heights is compact. -/
theorem isCompact_cyl (y₀ y₁ R : ℝ) : IsCompact (cyl (Icc y₀ y₁) R) := by
  have h : cyl (Icc y₀ y₁) R =
      (fun p : ℝ × ℂ => pt p.1 p.2) '' (Icc y₀ y₁ ×ˢ Metric.closedBall (0 : ℂ) R) := by
    ext p
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨(p 0, cx p), ⟨h0, by simpa using h1⟩, pt_cx p⟩
    · rintro ⟨⟨y, z⟩, ⟨h0, h1⟩, rfl⟩
      exact ⟨h0, by simpa using h1⟩
  rw [h]
  exact (isCompact_Icc.prod (isCompact_closedBall 0 R)).image contDiff_pt.continuous

/-- The cut-off function between the radii `w₁ < w₂`, as a function of the square of the
distance: it is `1` up to `w₁ ^ 2` and `0` from `w₂ ^ 2` on. -/
def cutoff (w₁ w₂ r : ℝ) : ℝ :=
  Real.smoothTransition ((w₂ ^ 2 - r) / (w₂ ^ 2 - w₁ ^ 2))

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff (w₁ w₂ : ℝ) : ContDiff ℝ ∞ (cutoff w₁ w₂) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The cut-off function is `1` up to `w₁ ^ 2`. -/
theorem cutoff_of_le {w₁ w₂ r : ℝ} (h0 : 0 < w₁) (h : w₁ < w₂) (hr : r ≤ w₁ ^ 2) :
    cutoff w₁ w₂ r = 1 := by
  have h1 : 0 < w₂ ^ 2 - w₁ ^ 2 := by nlinarith
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ h1]
  linarith

/-- The cut-off function is `0` from `w₂ ^ 2` on. -/
theorem cutoff_of_ge {w₁ w₂ r : ℝ} (h0 : 0 < w₁) (h : w₁ < w₂) (hr : w₂ ^ 2 ≤ r) :
    cutoff w₁ w₂ r = 0 := by
  have h1 : 0 < w₂ ^ 2 - w₁ ^ 2 := by nlinarith
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le

/-- The cut-off function is nonnegative. -/
theorem cutoff_nonneg (w₁ w₂ r : ℝ) : 0 ≤ cutoff w₁ w₂ r := Real.smoothTransition.nonneg _

/-- The cut-off function is at most `1`. -/
theorem cutoff_le_one (w₁ w₂ r : ℝ) : cutoff w₁ w₂ r ≤ 1 := Real.smoothTransition.le_one _

variable {m : ℕ}

/-- The map of `ℝ³` which moves the cross-section of the tube of radius `w₁` about the centre
line `q₀ i` by the rigid motion carrying `q₀ i` to `q i` and turning by the angle `φ i`, cut
off between the radii `w₁` and `w₂`; it keeps the heights. -/
def stripMap (w₁ w₂ : ℝ) (q₀ q : Fin m → ℝ → ℂ) (φ : Fin m → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pt (p 0) (cx p + ∑ i, (cutoff w₁ w₂ (‖cx p - q₀ i (p 0)‖ ^ 2) : ℂ) *
    (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)) - cx p))

/-- The strip-moving map keeps the height of every point. -/
@[simp]
theorem stripMap_apply_zero (w₁ w₂ : ℝ) (q₀ q : Fin m → ℝ → ℂ) (φ : Fin m → ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : stripMap w₁ w₂ q₀ q φ p 0 = p 0 := rfl

/-- **Joint smoothness.**  If the centre lines and the angles depend smoothly on a parameter,
jointly with the height, the maps depend smoothly on the parameter, jointly with the point. -/
theorem contDiff_stripMap (w₁ w₂ : ℝ) {q₀ : Fin m → ℝ → ℂ} (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i))
    {q : ℝ → Fin m → ℝ → ℂ} {φ : ℝ → Fin m → ℝ → ℝ}
    (hq : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => q p.1 i p.2)
    (hφ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 i p.2) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      stripMap w₁ w₂ q₀ (q p.1) (φ p.1) p.2 := by
  have hy : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0 :=
    contDiff_apply_zero.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => cx p.2 :=
    contDiff_cx.comp contDiff_snd
  have huy : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ((p.1, p.2 0) : ℝ × ℝ) :=
    contDiff_fst.prodMk hy
  have hQ₀ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => q₀ i (p.2 0) :=
    fun i => (hq₀ i).comp hy
  have hQ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => q p.1 i (p.2 0) :=
    fun i => (hq i).comp huy
  have hE : ∀ i, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      exp ((φ p.1 i (p.2 0) : ℂ) * I) := fun i =>
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp ((hφ i).comp huy)).mul contDiff_const)
  have hC : ∀ i, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ((cutoff w₁ w₂ (‖cx p.2 - q₀ i (p.2 0)‖ ^ 2) : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((contDiff_cutoff w₁ w₂).comp ((hz.sub (hQ₀ i)).norm_sq ℝ))
  have hsum : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      cx p.2 + ∑ i, (cutoff w₁ w₂ (‖cx p.2 - q₀ i (p.2 0)‖ ^ 2) : ℂ) *
        (q p.1 i (p.2 0) + exp (φ p.1 i (p.2 0) * I) * (cx p.2 - q₀ i (p.2 0)) - cx p.2) :=
    hz.add (ContDiff.sum fun i _ =>
      (hC i).mul (((hQ i).add ((hE i).mul (hz.sub (hQ₀ i)))).sub hz))
  exact contDiff_pt.comp (hy.prodMk hsum)

/-- The map is smooth when the data are. -/
theorem contDiff_stripMap_single (w₁ w₂ : ℝ) {q₀ q : Fin m → ℝ → ℂ} {φ : Fin m → ℝ → ℝ}
    (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i)) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) : ContDiff ℝ ∞ (stripMap w₁ w₂ q₀ q φ) :=
  (contDiff_stripMap w₁ w₂ hq₀ (q := fun _ => q) (φ := fun _ => φ)
    (fun i => (hq i).comp contDiff_snd) fun i => (hφ i).comp contDiff_snd).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞
        fun p : EuclideanSpace ℝ (Fin 3) => ((0 : ℝ), p))

/-- The map fixes a point at which every strip is cut off or is not moved. -/
theorem stripMap_eq_self {w₁ w₂ : ℝ} {q₀ q : Fin m → ℝ → ℂ} {φ : Fin m → ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i, cutoff w₁ w₂ (‖cx p - q₀ i (p 0)‖ ^ 2) = 0 ∨
      (q i (p 0) = q₀ i (p 0) ∧ exp (φ i (p 0) * I) = 1)) :
    stripMap w₁ w₂ q₀ q φ p = p := by
  have h0 : ∑ i, (cutoff w₁ w₂ (‖cx p - q₀ i (p 0)‖ ^ 2) : ℂ) *
      (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)) - cx p) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases h i with h1 | ⟨h1, h2⟩
    · rw [h1, Complex.ofReal_zero, zero_mul]
    · rw [h1, h2]
      ring
  rw [stripMap, h0, add_zero, pt_cx]

/-- The conditions under which `stripMap` moves strips: over the set `J` of heights, the
strips with centre lines `q₀ i` and half-width vectors `d₀ i` lie within the radius `w₁` of
their centre lines, the tubes of radius `w₂` about the centre lines are pairwise disjoint and
lie in the cylinder of radius `R`; the new centre lines `q i` and the angles `φ i` do not move
the strips outside `J`, keep the tubes in the cylinder over `J` and keep the strips pairwise
disjoint. -/
structure IsStripMove (J : Set ℝ) (R w₁ w₂ : ℝ) (q₀ d₀ q : Fin m → ℝ → ℂ)
    (φ : Fin m → ℝ → ℝ) : Prop where
  /-- The inner radius is positive. -/
  pos : 0 < w₁
  /-- The inner radius is less than the outer radius. -/
  lt : w₁ < w₂
  /-- The strips lie within the inner radius of their centre lines. -/
  width : ∀ i, ∀ y ∈ J, ‖d₀ i y‖ < w₁
  /-- The tubes about the centre lines are pairwise disjoint. -/
  sep₀ : ∀ i j, i ≠ j → ∀ y ∈ J, 2 * w₂ ≤ ‖q₀ i y - q₀ j y‖
  /-- The tubes about the centre lines lie in the cylinder. -/
  inside₀ : ∀ i, ∀ y ∈ J, ‖q₀ i y‖ + w₂ ≤ R
  /-- Outside `J` nothing moves. -/
  ends : ∀ i y, y ∉ J → q i y = q₀ i y ∧ exp (φ i y * I) = 1
  /-- The moved tubes lie in the cylinder. -/
  inside : ∀ i, ∀ y ∈ J, ‖q i y‖ + w₂ ≤ R
  /-- The moved strips are pairwise disjoint. -/
  sep : ∀ i j, i ≠ j → ∀ y ∈ J, ‖d₀ i y‖ + ‖d₀ j y‖ < ‖q i y - q j y‖

namespace IsStripMove

variable {J : Set ℝ} {R w₁ w₂ : ℝ} {q₀ d₀ q : Fin m → ℝ → ℂ} {φ : Fin m → ℝ → ℝ}

/-- The rigid motion of the cross-sections which the map performs near the `i`-th strip. -/
def rigid (q₀ q : Fin m → ℝ → ℂ) (φ : Fin m → ℝ → ℝ) (i : Fin m)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  pt (p 0) (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)))

/-- Off the tubes of radius `w₂` the map is the identity. -/
theorem stripMap_of_forall_le (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ∈ J → ∀ i, w₂ ≤ ‖cx p - q₀ i (p 0)‖) :
    stripMap w₁ w₂ q₀ q φ p = p := by
  refine stripMap_eq_self fun i => ?_
  by_cases hJ : p 0 ∈ J
  · refine Or.inl (cutoff_of_ge h.pos h.lt ?_)
    have h1 := hp hJ i
    have h2 : 0 < w₂ := h.pos.trans h.lt
    nlinarith
  · exact Or.inr (h.ends i _ hJ)

/-- Outside the cylinder the map is the identity. -/
theorem stripMap_of_notMem_cyl (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ cyl J R) : stripMap w₁ w₂ q₀ q φ p = p := by
  refine h.stripMap_of_forall_le fun hJ i => ?_
  have h1 : R < ‖cx p‖ := not_le.1 fun hle => hp ⟨hJ, hle⟩
  have h2 := h.inside₀ i _ hJ
  have h3 : ‖cx p‖ ≤ ‖cx p - q₀ i (p 0)‖ + ‖q₀ i (p 0)‖ := by
    have := norm_add_le (cx p - q₀ i (p 0)) (q₀ i (p 0))
    rwa [sub_add_cancel] at this
  linarith

/-- Within the radius `w₁` of the `i`-th centre line the map is the rigid motion. -/
theorem stripMap_of_le (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) {i : Fin m}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖cx p - q₀ i (p 0)‖ ≤ w₁) :
    stripMap w₁ w₂ q₀ q φ p = rigid q₀ q φ i p := by
  by_cases hJ : p 0 ∈ J
  · have hsum : ∑ j, (cutoff w₁ w₂ (‖cx p - q₀ j (p 0)‖ ^ 2) : ℂ) *
        (q j (p 0) + exp (φ j (p 0) * I) * (cx p - q₀ j (p 0)) - cx p) =
        q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)) - cx p := by
      rw [Finset.sum_eq_single i]
      · rw [cutoff_of_le h.pos h.lt (by nlinarith [norm_nonneg (cx p - q₀ i (p 0))]),
          Complex.ofReal_one, one_mul]
      · intro j _ hji
        have h1 := h.sep₀ i j (Ne.symm hji) _ hJ
        have h2 : ‖q₀ i (p 0) - q₀ j (p 0)‖ ≤ ‖cx p - q₀ j (p 0)‖ + ‖cx p - q₀ i (p 0)‖ := by
          have h3 : q₀ i (p 0) - q₀ j (p 0) = (cx p - q₀ j (p 0)) - (cx p - q₀ i (p 0)) := by
            ring
          rw [h3]
          exact norm_sub_le _ _
        have h4 : w₂ ≤ ‖cx p - q₀ j (p 0)‖ := by linarith [h.lt]
        have h5 : 0 < w₂ := h.pos.trans h.lt
        rw [cutoff_of_ge h.pos h.lt (by nlinarith), Complex.ofReal_zero, zero_mul]
      · exact fun hi => absurd (Finset.mem_univ i) hi
    rw [stripMap, hsum, rigid]
    congr 1
    ring
  · rw [stripMap_eq_self fun j => Or.inr (h.ends j _ hJ), rigid, (h.ends i _ hJ).1,
      (h.ends i _ hJ).2, one_mul, add_sub_cancel, pt_cx]

/-- The map on a point of the `i`-th strip: the centre line is replaced by the new one and the
half-width vector is turned, the parameter of the point across the strip being kept. -/
theorem stripMap_strip (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) (i : Fin m) {y : ℝ} (hy : y ∈ J)
    {t : ℝ} (ht : |t| ≤ 1) :
    stripMap w₁ w₂ q₀ q φ (pt y (q₀ i y + t * d₀ i y)) =
      pt y (q i y + t * (exp (φ i y * I) * d₀ i y)) := by
  have h1 : ‖(t : ℂ) * d₀ i y‖ ≤ w₁ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.width i y hy).le
  rw [h.stripMap_of_le (i := i) (by simpa using h1), rigid]
  simp only [pt_apply_zero, cx_pt, add_sub_cancel_left]
  congr 1
  ring

/-- The map keeps the cylinder. -/
theorem stripMap_mem_cyl (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ cyl J R) : stripMap w₁ w₂ q₀ q φ p ∈ cyl J R := by
  obtain ⟨hJ, hR⟩ := hp
  have hw₂ : 0 < w₂ := h.pos.trans h.lt
  by_cases hex : ∃ i, ‖cx p - q₀ i (p 0)‖ < w₂
  · obtain ⟨i, hi⟩ := hex
    -- only the `i`-th strip is not cut off
    have hsum : ∑ j, (cutoff w₁ w₂ (‖cx p - q₀ j (p 0)‖ ^ 2) : ℂ) *
        (q j (p 0) + exp (φ j (p 0) * I) * (cx p - q₀ j (p 0)) - cx p) =
        (cutoff w₁ w₂ (‖cx p - q₀ i (p 0)‖ ^ 2) : ℂ) *
          (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)) - cx p) := by
      rw [Finset.sum_eq_single i]
      · intro j _ hji
        have h1 := h.sep₀ i j (Ne.symm hji) _ hJ
        have h2 : ‖q₀ i (p 0) - q₀ j (p 0)‖ ≤ ‖cx p - q₀ j (p 0)‖ + ‖cx p - q₀ i (p 0)‖ := by
          have h3 : q₀ i (p 0) - q₀ j (p 0) = (cx p - q₀ j (p 0)) - (cx p - q₀ i (p 0)) := by
            ring
          rw [h3]
          exact norm_sub_le _ _
        have h4 : w₂ ≤ ‖cx p - q₀ j (p 0)‖ := by linarith
        rw [cutoff_of_ge h.pos h.lt (by nlinarith), Complex.ofReal_zero, zero_mul]
      · exact fun hi' => absurd (Finset.mem_univ i) hi'
    refine ⟨hJ, ?_⟩
    set χ : ℝ := cutoff w₁ w₂ (‖cx p - q₀ i (p 0)‖ ^ 2) with hχ
    have hχ0 : 0 ≤ χ := cutoff_nonneg _ _ _
    have hχ1 : χ ≤ 1 := cutoff_le_one _ _ _
    have hT : ‖q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0))‖ ≤ R := by
      have h1 : ‖exp (φ i (p 0) * I) * (cx p - q₀ i (p 0))‖ = ‖cx p - q₀ i (p 0)‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h2 := norm_add_le (q i (p 0)) (exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)))
      have h3 := h.inside i _ hJ
      linarith
    have hcx : cx (stripMap w₁ w₂ q₀ q φ p) = ((1 - χ : ℝ) : ℂ) * cx p +
        (χ : ℂ) * (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0))) := by
      rw [stripMap, cx_pt, hsum]
      push_cast
      ring
    rw [hcx]
    calc ‖((1 - χ : ℝ) : ℂ) * cx p +
          (χ : ℂ) * (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)))‖
        ≤ ‖((1 - χ : ℝ) : ℂ) * cx p‖ +
          ‖(χ : ℂ) * (q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0)))‖ :=
          norm_add_le _ _
      _ = (1 - χ) * ‖cx p‖ + χ * ‖q i (p 0) + exp (φ i (p 0) * I) * (cx p - q₀ i (p 0))‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hχ0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - χ)]
      _ ≤ (1 - χ) * R + χ * R :=
          add_le_add (mul_le_mul_of_nonneg_left hR (by linarith))
            (mul_le_mul_of_nonneg_left hT hχ0)
      _ = R := by ring
  · rw [h.stripMap_of_forall_le fun _ i => not_lt.1 fun hi => hex ⟨i, hi⟩]
    exact ⟨hJ, hR⟩

/-- The map keeps every set which contains the cylinder. -/
theorem mapsTo_stripMap (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : cyl J R ⊆ Z) :
    MapsTo (stripMap w₁ w₂ q₀ q φ) Z Z := by
  intro p hp
  by_cases hc : p ∈ cyl J R
  · exact hZ (h.stripMap_mem_cyl hc)
  · rw [h.stripMap_of_notMem_cyl hc]
    exact hp

/-- The `i`-th moved strip: the strip with the new centre line and the turned half-width
vectors. -/
def moved (d₀ q : Fin m → ℝ → ℂ) (φ : Fin m → ℝ → ℝ) (i : Fin m) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  strip (q i) fun y => exp (φ i y * I) * d₀ i y

/-- The rigid motion carries the strip over `J` onto the moved strip over `J`. -/
theorem rigid_image_strip (q₀ d₀ q : Fin m → ℝ → ℂ) (φ : Fin m → ℝ → ℝ) (i : Fin m)
    (J : Set ℝ) : rigid q₀ q φ i '' (strip (q₀ i) (d₀ i) ∩ slab J) = moved d₀ q φ i ∩ slab J := by
  ext p
  constructor
  · rintro ⟨p', ⟨⟨t, ht, htp⟩, hJ⟩, rfl⟩
    refine ⟨⟨t, ht, ?_⟩, hJ⟩
    simp only [rigid, cx_pt, pt_apply_zero, htp]
    ring
  · rintro ⟨⟨t, ht, htp⟩, hJ⟩
    refine ⟨pt (p 0) (q₀ i (p 0) + t * d₀ i (p 0)), ⟨⟨t, ht, rfl⟩, hJ⟩, ?_⟩
    rw [ext_iff]
    refine ⟨rfl, ?_⟩
    simp only [rigid, cx_pt, pt_apply_zero, htp]
    ring

/-- On the `i`-th strip over `J` the map is the rigid motion. -/
theorem stripMap_eq_rigid_of_mem (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) {i : Fin m}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ strip (q₀ i) (d₀ i) ∩ slab J) :
    stripMap w₁ w₂ q₀ q φ p = rigid q₀ q φ i p := by
  obtain ⟨⟨t, ht, htp⟩, hJ⟩ := hp
  refine h.stripMap_of_le ?_
  rw [htp, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (h.width i _ hJ).le

/-- **The image of a union of strips.**  The map carries the union of the strips over `J`,
together with a set `Y` away from the tubes about the strips, to the union of the moved strips
over `J` together with `Y`. -/
theorem stripMap_image (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : ∀ p ∈ Y, p 0 ∈ J → ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖) :
    stripMap w₁ w₂ q₀ q φ '' (Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab J) =
      Y ∪ (⋃ i, moved d₀ q φ i) ∩ slab J := by
  rw [image_union, iUnion_inter, iUnion_inter, image_iUnion]
  congr 1
  · refine (image_congr fun p hp => ?_).trans (image_id _)
    exact h.stripMap_of_forall_le fun hJ i => (hY p hp hJ i).le
  · refine iUnion_congr fun i => ?_
    rw [← rigid_image_strip q₀ d₀ q φ i J]
    exact image_congr fun p hp => h.stripMap_eq_rigid_of_mem hp

/-- **Injectivity on a union of strips.**  The map is injective on the union of the strips
over `J` together with a set `Y` away from the tubes about the strips and disjoint from the
moved strips. -/
theorem injOn_stripMap (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ)
    {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : ∀ p ∈ Y, p 0 ∈ J → ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖)
    (hYq : ∀ p ∈ Y, p 0 ∈ J → ∀ i, p ∉ moved d₀ q φ i) :
    InjOn (stripMap w₁ w₂ q₀ q φ) (Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab J) := by
  have hfix : ∀ p ∈ Y, stripMap w₁ w₂ q₀ q φ p = p := fun p hp =>
    h.stripMap_of_forall_le fun hJ i => (hY p hp hJ i).le
  have hmov : ∀ p ∈ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab J,
      ∃ i, p ∈ strip (q₀ i) (d₀ i) ∩ slab J ∧ stripMap w₁ w₂ q₀ q φ p = rigid q₀ q φ i p ∧
        rigid q₀ q φ i p ∈ moved d₀ q φ i ∩ slab J := by
    rintro p ⟨hp, hJ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    refine ⟨i, ⟨hi, hJ⟩, h.stripMap_eq_rigid_of_mem ⟨hi, hJ⟩, ?_⟩
    rw [← rigid_image_strip q₀ d₀ q φ i J]
    exact mem_image_of_mem _ ⟨hi, hJ⟩
  have hrigid : ∀ i p p', p 0 = p' 0 → rigid q₀ q φ i p = rigid q₀ q φ i p' → p = p' := by
    intro i p p' h0 hpp
    have h1 : cx (rigid q₀ q φ i p) = cx (rigid q₀ q φ i p') := by rw [hpp]
    simp only [rigid, cx_pt] at h1
    rw [← h0] at h1
    have h2 : exp (φ i (p 0) * I) ≠ 0 := Complex.exp_ne_zero _
    have h3 : cx p - q₀ i (p 0) = cx p' - q₀ i (p 0) :=
      mul_left_cancel₀ h2 (add_left_cancel h1)
    exact ext_iff.2 ⟨h0, sub_left_inj.1 h3⟩
  intro p hp p' hp' hpp
  have h0 : p 0 = p' 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hpp
    simpa using this
  rcases hp with hp | hp <;> rcases hp' with hp' | hp'
  · rwa [hfix p hp, hfix p' hp'] at hpp
  · obtain ⟨i, -, h1, h2⟩ := hmov p' hp'
    rw [hfix p hp, h1] at hpp
    rw [← hpp] at h2
    exact absurd h2.1 (hYq p hp h2.2 i)
  · obtain ⟨i, -, h1, h2⟩ := hmov p hp
    rw [hfix p' hp', h1] at hpp
    rw [hpp] at h2
    exact absurd h2.1 (hYq p' hp' h2.2 i)
  · obtain ⟨i, hi, h1, h2⟩ := hmov p hp
    obtain ⟨j, hj, h1', h2'⟩ := hmov p' hp'
    rw [h1, h1'] at hpp
    by_cases hij : i = j
    · subst hij
      exact hrigid i p p' h0 hpp
    · exfalso
      have hd := disjoint_strip (J := J) (q := q i) (q' := q j)
        (d := fun y => exp (φ i y * I) * d₀ i y) (d' := fun y => exp (φ j y * I) * d₀ j y)
        (fun y hy => by
          simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact h.sep i j hij y hy)
      exact Set.disjoint_left.1 hd h2 (hpp ▸ h2')

/-- The rigid motion is smooth when the data are. -/
theorem contDiff_rigid {q₀ q : Fin m → ℝ → ℂ} {φ : Fin m → ℝ → ℝ} (i : Fin m)
    (hq₀ : ContDiff ℝ ∞ (q₀ i)) (hq : ContDiff ℝ ∞ (q i)) (hφ : ContDiff ℝ ∞ (φ i)) :
    ContDiff ℝ ∞ (rigid q₀ q φ i) := by
  have hE : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => exp ((φ i (p 0) : ℂ) * I) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (hφ.comp contDiff_apply_zero)).mul contDiff_const)
  exact contDiff_pt.comp (contDiff_apply_zero.prodMk ((hq.comp contDiff_apply_zero).add
    (hE.mul (contDiff_cx.sub (hq₀.comp contDiff_apply_zero)))))

/-- The rigid motion back undoes the rigid motion. -/
theorem rigid_rigid (q₀ q : Fin m → ℝ → ℂ) (φ : Fin m → ℝ → ℝ) (i : Fin m)
    (p : EuclideanSpace ℝ (Fin 3)) :
    rigid q q₀ (fun j y => -φ j y) i (rigid q₀ q φ i p) = p := by
  rw [ext_iff]
  refine ⟨rfl, ?_⟩
  simp only [rigid, cx_pt, pt_apply_zero, add_sub_cancel_left]
  have h1 : exp (((-φ i (p 0) : ℝ) : ℂ) * I) * exp (φ i (p 0) * I) = 1 := by
    rw [← Complex.exp_add]
    push_cast
    rw [show -(φ i (p 0) : ℂ) * I + φ i (p 0) * I = 0 by ring, Complex.exp_zero]
  linear_combination (cx p - q₀ i (p 0)) * h1

/-- **Injectivity of the derivative.**  The derivative of the map is injective at the points
of the strips over `J` and at the points of a set away from the tubes about the strips. -/
theorem injective_fderiv_stripMap (h : IsStripMove J R w₁ w₂ q₀ d₀ q φ) (hJ : IsClosed J)
    (hq₀ : ∀ i, ContDiff ℝ ∞ (q₀ i)) (hq : ∀ i, ContDiff ℝ ∞ (q i))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) {Y : Set (EuclideanSpace ℝ (Fin 3))}
    (hY : ∀ p ∈ Y, p 0 ∈ J → ∀ i, w₂ < ‖cx p - q₀ i (p 0)‖)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ Y ∪ (⋃ i, strip (q₀ i) (d₀ i)) ∩ slab J) :
    Injective (fderiv ℝ (stripMap w₁ w₂ q₀ q φ) p) := by
  have hdist : ∀ i, Continuous fun x : EuclideanSpace ℝ (Fin 3) => ‖cx x - q₀ i (x 0)‖ :=
    fun i => (contDiff_cx.continuous.sub
      ((hq₀ i).continuous.comp contDiff_apply_zero.continuous)).norm
  rcases hp with hp | ⟨hp, hpJ⟩
  · -- near a point of `Y` the map is the identity
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 0 ∉ J ∨
        ∀ i, w₂ < ‖cx x - q₀ i (x 0)‖} := by
      have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 0 ∉ J} :=
        hJ.isOpen_compl.preimage contDiff_apply_zero.continuous
      have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | ∀ i, w₂ < ‖cx x - q₀ i (x 0)‖} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hdist i)
      exact h1.union h2
    have hmem : p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 ∉ J ∨
        ∀ i, w₂ < ‖cx x - q₀ i (x 0)‖} := by
      by_cases hpJ : p 0 ∈ J
      · exact Or.inr (hY p hp hpJ)
      · exact Or.inl hpJ
    have hev : stripMap w₁ w₂ q₀ q φ =ᶠ[𝓝 p] id := by
      filter_upwards [hopen.mem_nhds hmem] with x hx
      refine h.stripMap_of_forall_le fun hxJ i => ?_
      rcases hx with hx | hx
      · exact absurd hxJ hx
      · exact (hx i).le
    rw [hev.fderiv_eq, fderiv_id]
    exact fun v w hvw => hvw
  · -- near a point of a strip the map is the rigid motion
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨t, ht, htp⟩ := hi
    have hlt : ‖cx p - q₀ i (p 0)‖ < w₁ := by
      rw [htp, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt (h.width i _ hpJ)
    have hev : stripMap w₁ w₂ q₀ q φ =ᶠ[𝓝 p] rigid q₀ q φ i := by
      filter_upwards [(isOpen_lt (hdist i) continuous_const).mem_nhds hlt] with x hx
      exact h.stripMap_of_le (le_of_lt hx)
    rw [hev.fderiv_eq]
    have hd1 : DifferentiableAt ℝ (rigid q₀ q φ i) p :=
      ((contDiff_rigid i (hq₀ i) (hq i) (hφ i)).differentiable (by simp)).differentiableAt
    have hd2 : DifferentiableAt ℝ (rigid q q₀ (fun j y => -φ j y) i) (rigid q₀ q φ i p) :=
      ((contDiff_rigid (φ := fun j y => -φ j y) i (hq i) (hq₀ i)
        (hφ i).neg).differentiable (by simp)).differentiableAt
    exact Skein.injective_fderiv_of_eventually_leftInverse hd1 hd2
      (Eventually.of_forall (rigid_rigid q₀ q φ i))

end IsStripMove

end Skein.StripTube
