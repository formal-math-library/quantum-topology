/-
The arcs of the two smoothings of a crossing, read through a chart of the plane.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Punctured.CrossCone
import Canon.Lemmas.Skein.Punctured.CornerArc

/-!
# The arcs of the smoothings of a crossing in a chart of the plane

Let `g` be an injective continuous map of the square `[-4, 4]²` into a ball about the point `X`
of the plane which sends the centre to `X` and exactly the two axes into the two lines through
`X` of directions `d₁` and `d₂`.  The standard `0`-smoothing and `∞`-smoothing of the crossing
of the two axes each consist of two arcs, which lie in two opposite closed quadrants.  So `g`
sends the two arcs of one smoothing into the two closed cones between the rays of directions
`d₁`, `σ d₂` and `-d₁`, `-σ d₂`, where they join the two rays of the cone, and the two arcs of
the other smoothing into the two other closed cones.

## Main definitions

* `Skein.Punctured.cornerArc`: the arc of a smoothing in a closed quadrant.

## Main results

* `Skein.Punctured.cornerArc_union`: the two arcs in opposite quadrants form a smoothing.
* `Skein.Punctured.exists_isCornerArc_of_frame`: the image of an arc of a smoothing is a corner
  arc in the frame of the chart.
* `Skein.Punctured.exists_arcs_of_cross`: the images of the arcs of the two smoothings.
-/

open Set

noncomputable section

namespace Skein.Punctured

/-! ### Corner arcs and squares -/

/-- A corner arc between two rays is a corner arc between the same rays in the other order. -/
theorem IsCornerArc.symm {X ν ν' : ℝ × ℝ} {ρ : ℝ} {G Y : Set (ℝ × ℝ)} {t t' : ℝ}
    (h : IsCornerArc X ν ν' ρ G Y t t') : IsCornerArc X ν' ν ρ G Y t' t where
  isCompact := h.isCompact
  isConnected := h.isConnected
  subset_ball := h.subset_ball
  pos := h.pos'
  pos' := h.pos
  mem := h.mem'
  mem' := h.mem
  cone := fun z hz => by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := h.cone z hz
    exact ⟨b, a, hb, ha, fun h' => hab ⟨h'.2, h'.1⟩, by rw [add_assoc, add_assoc, add_comm (a • ν)]⟩
  ray := h.ray'
  ray' := h.ray

/-- The square of half side `r` is a box. -/
theorem sqBox_eq_Icc (r : ℝ) : sqBox r = Icc (-r, -r) (r, r) := by
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(abs_le.1 h1).1, (abs_le.1 h2).1⟩, ⟨(abs_le.1 h1).2, (abs_le.1 h2).2⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨abs_le.2 ⟨h1, h3⟩, abs_le.2 ⟨h2, h4⟩⟩

/-- The squares about the origin grow with their half side. -/
theorem sqBox_subset_sqBox {r r' : ℝ} (h : r ≤ r') : sqBox r ⊆ sqBox r' :=
  fun _ hq => ⟨hq.1.trans h, hq.2.trans h⟩

/-! ### The arcs of the smoothings in the four quadrants -/

/-- The rounded absolute value does not change when its argument is multiplied by a sign. -/
theorem smoothAbs_sign_mul {s : ℝ} (hs : s = 1 ∨ s = -1) (u : ℝ) :
    smoothAbs (s * u) = smoothAbs u := by
  rcases hs with rfl | rfl
  · rw [one_mul]
  · rw [neg_one_mul, smoothAbs_neg]

/-- The arc of a smoothing in the closed quadrant of the signs `s₁`, `s₂`, as a curve: the
points `(s₁ x, s₂ y)` with `x, y ≥ 0` and `x + y = smoothAbs (y - x)`, with parameter
`u = y - x`. -/
def cornerCurve (s₁ s₂ : ℝ) (u : ℝ) : ℝ × ℝ :=
  (s₁ * ((smoothAbs u - u) / 2), s₂ * ((smoothAbs u + u) / 2))

/-- The arc of a smoothing in the closed quadrant of the signs `s₁`, `s₂`, inside the square of
half side `3`. -/
def cornerArc (s₁ s₂ : ℝ) : Set (ℝ × ℝ) :=
  cornerCurve s₁ s₂ '' Icc (-3) 3

/-- The two arcs `|x + τ y| = smoothAbs (y - τ x)`: the arcs of the `∞`-smoothing for `τ = 1`
and of the `0`-smoothing for `τ = -1`. -/
def signedArcs (τ : ℝ) : Set (ℝ × ℝ) :=
  {q | |q.1 + τ * q.2| = smoothAbs (q.2 - τ * q.1)}

/-- The arcs of sign `1` are the arcs of the `∞`-smoothing. -/
theorem signedArcs_one : signedArcs 1 = inftyArcs2 := by
  ext q
  change |q.1 + 1 * q.2| = smoothAbs (q.2 - 1 * q.1) ↔ |q.1 + q.2| = smoothAbs (q.2 - q.1)
  rw [one_mul, one_mul]

/-- The arcs of sign `-1` are the arcs of the `0`-smoothing. -/
theorem signedArcs_neg_one : signedArcs (-1) = zeroArcs2 := by
  ext q
  change |q.1 + -1 * q.2| = smoothAbs (q.2 - -1 * q.1) ↔ |q.2 - q.1| = smoothAbs (q.1 + q.2)
  rw [neg_one_mul, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, abs_sub_comm, add_comm q.2]

/-- The arcs of a sign and of the opposite sign are the arcs of the two smoothings, in one of
the two orders. -/
theorem signedArcs_cases {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) :
    (signedArcs (-τ) = zeroArcs2 ∧ signedArcs τ = inftyArcs2) ∨
      (signedArcs (-τ) = inftyArcs2 ∧ signedArcs τ = zeroArcs2) := by
  rcases hτ with rfl | rfl
  · exact Or.inl ⟨signedArcs_neg_one, signedArcs_one⟩
  · exact Or.inr ⟨by rw [neg_neg, signedArcs_one], signedArcs_neg_one⟩

/-- The points of the arc of a smoothing in a closed quadrant. -/
theorem mem_cornerArc_iff {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    {q : ℝ × ℝ} :
    q ∈ cornerArc s₁ s₂ ↔ q ∈ sqBox 3 ∧ 0 ≤ s₁ * q.1 ∧ 0 ≤ s₂ * q.2 ∧
      s₁ * q.1 + s₂ * q.2 = smoothAbs (s₂ * q.2 - s₁ * q.1) := by
  have h₁ : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have h₂ : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have ha₁ : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have ha₂ : |s₂| = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    have hS := abs_le.1 (abs_le_smoothAbs u)
    have hS3 : smoothAbs u ≤ 3 := by
      rcases le_or_gt (3 / 2) |u| with h | h
      · rw [smoothAbs_eq_abs_of_le h]
        exact abs_le.2 ⟨hu1, hu2⟩
      · linarith [smoothAbs_le u]
    have e₁ : s₁ * (cornerCurve s₁ s₂ u).1 = (smoothAbs u - u) / 2 := by
      change s₁ * (s₁ * ((smoothAbs u - u) / 2)) = _
      rw [← mul_assoc, h₁, one_mul]
    have e₂ : s₂ * (cornerCurve s₁ s₂ u).2 = (smoothAbs u + u) / 2 := by
      change s₂ * (s₂ * ((smoothAbs u + u) / 2)) = _
      rw [← mul_assoc, h₂, one_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · change |s₁ * ((smoothAbs u - u) / 2)| ≤ 3
      rw [abs_mul, ha₁, one_mul, abs_le]
      constructor <;> linarith
    · change |s₂ * ((smoothAbs u + u) / 2)| ≤ 3
      rw [abs_mul, ha₂, one_mul, abs_le]
      constructor <;> linarith
    · rw [e₁]
      linarith
    · rw [e₂]
      linarith
    · rw [e₁, e₂, show (smoothAbs u + u) / 2 - (smoothAbs u - u) / 2 = u by ring]
      ring
  · rintro ⟨⟨hq1, hq2⟩, hx, hy, h⟩
    have hx3 : s₁ * q.1 ≤ 3 := (le_abs_self _).trans (by rw [abs_mul, ha₁, one_mul]; exact hq1)
    have hy3 : s₂ * q.2 ≤ 3 := (le_abs_self _).trans (by rw [abs_mul, ha₂, one_mul]; exact hq2)
    refine ⟨s₂ * q.2 - s₁ * q.1, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩
    · change s₁ * ((smoothAbs (s₂ * q.2 - s₁ * q.1) - (s₂ * q.2 - s₁ * q.1)) / 2) = q.1
      rw [← h]
      calc s₁ * ((s₁ * q.1 + s₂ * q.2 - (s₂ * q.2 - s₁ * q.1)) / 2) = s₁ * s₁ * q.1 := by ring
        _ = q.1 := by rw [h₁, one_mul]
    · change s₂ * ((smoothAbs (s₂ * q.2 - s₁ * q.1) + (s₂ * q.2 - s₁ * q.1)) / 2) = q.2
      rw [← h]
      calc s₂ * ((s₁ * q.1 + s₂ * q.2 + (s₂ * q.2 - s₁ * q.1)) / 2) = s₂ * s₂ * q.2 := by ring
        _ = q.2 := by rw [h₂, one_mul]

/-- The arc of a smoothing in a closed quadrant lies in the square of half side `3`. -/
theorem cornerArc_subset_sqBox {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    cornerArc s₁ s₂ ⊆ sqBox 3 :=
  fun _ hq => ((mem_cornerArc_iff hs₁ hs₂).1 hq).1

/-- The arcs of a smoothing in a closed quadrant are curves. -/
theorem continuous_cornerCurve (s₁ s₂ : ℝ) : Continuous (cornerCurve s₁ s₂) :=
  (continuous_const.mul ((contDiff_smoothAbs.continuous.sub continuous_id).div_const 2)).prodMk
    (continuous_const.mul ((contDiff_smoothAbs.continuous.add continuous_id).div_const 2))

/-- The arc of a smoothing in a closed quadrant is compact. -/
theorem isCompact_cornerArc (s₁ s₂ : ℝ) : IsCompact (cornerArc s₁ s₂) :=
  isCompact_Icc.image (continuous_cornerCurve s₁ s₂)

/-- The arc of a smoothing in a closed quadrant is connected. -/
theorem isConnected_cornerArc (s₁ s₂ : ℝ) : IsConnected (cornerArc s₁ s₂) :=
  (isConnected_Icc (by norm_num : (-3 : ℝ) ≤ 3)).image _
    (continuous_cornerCurve s₁ s₂).continuousOn

/-- The arc of a smoothing in a closed quadrant starts on the first axis. -/
theorem mk_mul_three_zero_mem_cornerArc (s₁ s₂ : ℝ) : (s₁ * 3, 0) ∈ cornerArc s₁ s₂ := by
  refine ⟨-3, ⟨le_refl _, by norm_num⟩, ?_⟩
  have h : smoothAbs (-3) = 3 := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_neg, abs_of_pos] <;> norm_num), abs_neg, abs_of_pos]
    norm_num
  rw [cornerCurve, h]
  norm_num

/-- The arc of a smoothing in a closed quadrant ends on the second axis. -/
theorem mk_zero_mul_three_mem_cornerArc (s₁ s₂ : ℝ) : (0, s₂ * 3) ∈ cornerArc s₁ s₂ := by
  refine ⟨3, ⟨by norm_num, le_refl _⟩, ?_⟩
  have h : smoothAbs 3 = 3 := by
    rw [smoothAbs_eq_abs_of_le (by rw [abs_of_pos] <;> norm_num), abs_of_pos]
    norm_num
  rw [cornerCurve, h]
  norm_num

/-- **The two arcs of a smoothing.**  The arcs in two opposite closed quadrants are the part in
the square of half side `3` of the arcs of one of the two smoothings. -/
theorem cornerArc_union {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    cornerArc s₁ s₂ ∪ cornerArc (-s₁) (-s₂) = signedArcs (s₁ * s₂) ∩ sqBox 3 := by
  have h₁ : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have h₂ : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  have ha₁ : |s₁| = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hn₁ : -s₁ = 1 ∨ -s₁ = -1 := by rcases hs₁ with rfl | rfl <;> simp
  have hn₂ : -s₂ = 1 ∨ -s₂ = -1 := by rcases hs₂ with rfl | rfl <;> simp
  ext q
  rw [mem_union, mem_cornerArc_iff hs₁ hs₂, mem_cornerArc_iff hn₁ hn₂]
  have e1 : q.1 + s₁ * s₂ * q.2 = s₁ * (s₁ * q.1 + s₂ * q.2) := by
    calc q.1 + s₁ * s₂ * q.2 = s₁ * s₁ * q.1 + s₁ * s₂ * q.2 := by rw [h₁, one_mul]
      _ = s₁ * (s₁ * q.1 + s₂ * q.2) := by ring
  have e2 : q.2 - s₁ * s₂ * q.1 = s₂ * (s₂ * q.2 - s₁ * q.1) := by
    calc q.2 - s₁ * s₂ * q.1 = s₂ * s₂ * q.2 - s₁ * s₂ * q.1 := by rw [h₂, one_mul]
      _ = s₂ * (s₂ * q.2 - s₁ * q.1) := by ring
  have hmem : q ∈ signedArcs (s₁ * s₂) ↔
      |s₁ * q.1 + s₂ * q.2| = smoothAbs (s₂ * q.2 - s₁ * q.1) := by
    change |q.1 + s₁ * s₂ * q.2| = smoothAbs (q.2 - s₁ * s₂ * q.1) ↔ _
    rw [e1, e2, abs_mul, ha₁, one_mul, smoothAbs_sign_mul hs₂]
  have e3 : -s₂ * q.2 - -s₁ * q.1 = -(s₂ * q.2 - s₁ * q.1) := by ring
  rw [mem_inter_iff, hmem, e3, smoothAbs_neg]
  have hS := abs_le.1 (abs_le_smoothAbs (s₂ * q.2 - s₁ * q.1))
  have hpos := smoothAbs_pos (s₂ * q.2 - s₁ * q.1)
  constructor
  · rintro (⟨hq, hx, hy, h⟩ | ⟨hq, hx, hy, h⟩)
    · exact ⟨by rw [abs_of_nonneg (by linarith)]; exact h, hq⟩
    · refine ⟨?_, hq⟩
      rw [abs_of_nonpos (by linarith), ← h]
      ring
  · rintro ⟨h, hq⟩
    rcases le_or_gt 0 (s₁ * q.1 + s₂ * q.2) with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact Or.inl ⟨hq, by linarith, by linarith, h⟩
    · rw [abs_of_neg h0] at h
      exact Or.inr ⟨hq, by linarith, by linarith, by rw [← h]; ring⟩

/-! ### The image of a half axis -/

/-- Let the functions `A` and `B` on the square of half side `4` have the signs of the two
coordinates and together separate the points of the square, and let `A` be continuous.  Then the
values of `A` on the part of the half axis of sign `s` in the square of half side `3` are the
numbers `s r` with `0 ≤ r ≤ s A (3 s, 0)`. -/
theorem exists_mem_sqBox_iff_le {A B : ℝ × ℝ → ℝ} (hA : ContinuousOn A (sqBox 4))
    (hinj : InjOn (fun q => (A q, B q)) (sqBox 4))
    (hA0 : ∀ q ∈ sqBox 4, (0 < q.1 → 0 < A q) ∧ (q.1 < 0 → A q < 0) ∧ (q.1 = 0 → A q = 0))
    (hB0 : ∀ q ∈ sqBox 4, (0 < q.2 → 0 < B q) ∧ (q.2 < 0 → B q < 0) ∧ (q.2 = 0 → B q = 0))
    {s : ℝ} (hs : s = 1 ∨ s = -1) {r : ℝ} (hr : 0 ≤ r) :
    (∃ q ∈ sqBox 3, A q = s * r ∧ B q = 0) ↔ r ≤ s * A (s * 3, 0) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmem : ∀ x ∈ Icc (0 : ℝ) 4, (s * x, (0 : ℝ)) ∈ sqBox 4 := fun x hx =>
    ⟨by rw [abs_mul, habs, one_mul, abs_of_nonneg hx.1]; exact hx.2, by simp⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ x, φ x = s * A (s * x, 0) := ⟨_, fun _ => rfl⟩
  have hφc : ContinuousOn φ (Icc 0 4) := by
    have h1 : ContinuousOn (fun x : ℝ => (s * x, (0 : ℝ))) (Icc 0 4) :=
      ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
    exact (continuousOn_const.mul (hA.comp h1 hmem)).congr fun x _ => hφ x
  have hφpos : ∀ x ∈ Icc (0 : ℝ) 4, 0 < x → 0 < φ x := by
    intro x hx hx0
    have h := hA0 _ (hmem x hx)
    rw [hφ]
    rcases hs with rfl | rfl
    · have := h.1 (by simpa using hx0)
      linarith
    · have := h.2.1 (by simpa using hx0)
      linarith
  have hφ0 : φ 0 = 0 := by
    rw [hφ, (hA0 _ (hmem 0 ⟨le_refl _, by norm_num⟩)).2.2 (by simp), mul_zero]
  have hφi : InjOn φ (Icc 0 4) := by
    intro x hx x' hx' h
    rw [hφ, hφ] at h
    have h1 : A (s * x, 0) = A (s * x', 0) := by
      have := congrArg (fun z => s * z) h
      simpa only [← mul_assoc, hss, one_mul] using this
    have h2 : B (s * x, 0) = B (s * x', 0) := by
      rw [(hB0 _ (hmem x hx)).2.2 rfl, (hB0 _ (hmem x' hx')).2.2 rfl]
    have h3 : s * x = s * x' :=
      congrArg Prod.fst (hinj (hmem x hx) (hmem x' hx') (Prod.ext h1 h2))
    have := congrArg (fun z => s * z) h3
    simpa only [← mul_assoc, hss, one_mul] using this
  have hmono : StrictMonoOn φ (Icc 0 4) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' (by norm_num) hφi with h | h
    · exact h
    · exfalso
      have h4 := h (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
        (by norm_num : (0 : ℝ) < 4)
      rw [hφ0] at h4
      linarith [hφpos 4 (right_mem_Icc.2 (by norm_num)) (by norm_num)]
  rw [← hφ 3]
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, hAq, hBq⟩
    have hq4 : q ∈ sqBox 4 := ⟨hq1.trans (by norm_num), hq2.trans (by norm_num)⟩
    have hq20 : q.2 = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact ((hB0 q hq4).2.1 h).ne hBq
      · exact ((hB0 q hq4).1 h).ne' hBq
    have hsr : s * A q = r := by rw [hAq, ← mul_assoc, hss, one_mul]
    have hx0 : 0 ≤ s * q.1 := by
      by_contra hneg
      rw [not_le] at hneg
      have : s * A q < 0 := by
        rcases hs with rfl | rfl
        · have := (hA0 q hq4).2.1 (by linarith)
          linarith
        · have := (hA0 q hq4).1 (by linarith)
          linarith
      linarith
    have hx3 : s * q.1 ≤ 3 := (le_abs_self _).trans (by rw [abs_mul, habs, one_mul]; exact hq1)
    have hq : q = (s * (s * q.1), 0) := Prod.ext (by rw [← mul_assoc, hss, one_mul]) hq20
    have hrφ : r = φ (s * q.1) := by
      rw [hφ, ← hq, hsr]
    rw [hrφ]
    exact hmono.monotoneOn ⟨hx0, hx3.trans (by norm_num)⟩ ⟨by norm_num, by norm_num⟩ hx3
  · intro hle
    have h03 : Icc (φ 0) (φ 3) ⊆ φ '' Icc 0 3 :=
      intermediate_value_Icc (by norm_num) (hφc.mono (Icc_subset_Icc_right (by norm_num)))
    obtain ⟨x, hx, hxr⟩ := h03 ⟨by rw [hφ0]; exact hr, hle⟩
    have hx4 : x ∈ Icc (0 : ℝ) 4 := ⟨hx.1, hx.2.trans (by norm_num)⟩
    refine ⟨(s * x, 0), ⟨by rw [abs_mul, habs, one_mul, abs_of_nonneg hx.1]; exact hx.2,
      by simp⟩, ?_, (hB0 _ (hmem x hx4)).2.2 rfl⟩
    rw [← hxr, hφ, ← mul_assoc, hss, one_mul]

/-! ### The image of an arc in the frame of the chart -/

/-- **The image of an arc of a smoothing.**  Let `g` be an injective continuous map of the square
of half side `4` into the ball about `X` such that the two coordinates of `g q - X` in the frame
`f₁`, `f₂` have the signs of the two coordinates of `q`.  Then the image of the arc of a
smoothing in the closed quadrant of the signs `s₁`, `s₂` is a corner arc between the rays of
directions `s₁ f₁` and `s₂ f₂`, and the coordinates of its points have these signs. -/
theorem exists_isCornerArc_of_frame {X f₁ f₂ : ℝ × ℝ} {ρ : ℝ} {g : ℝ × ℝ → ℝ × ℝ}
    (hD : f₁.1 * f₂.2 - f₁.2 * f₂.1 ≠ 0)
    (hcont : ContinuousOn g (sqBox 4)) (hinj : InjOn g (sqBox 4))
    (hball : ∀ q ∈ sqBox 4, g q ∈ Metric.ball X ρ)
    (hq : ∀ q ∈ sqBox 4, ∃ a b : ℝ, g q = X + a • f₁ + b • f₂ ∧
      (0 < q.1 → 0 < a) ∧ (q.1 < 0 → a < 0) ∧ (q.1 = 0 → a = 0) ∧
      (0 < q.2 → 0 < b) ∧ (q.2 < 0 → b < 0) ∧ (q.2 = 0 → b = 0))
    {s₁ s₂ : ℝ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (∃ t t' : ℝ,
        IsCornerArc X (s₁ • f₁) (s₂ • f₂) ρ (g '' sqBox 3) (g '' cornerArc s₁ s₂) t t') ∧
      ∀ z ∈ g '' cornerArc s₁ s₂, z ≠ X ∧
        ∃ a b : ℝ, z = X + a • f₁ + b • f₂ ∧ 0 ≤ s₁ * a ∧ 0 ≤ s₂ * b := by
  have h₁ : s₁ * s₁ = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have h₂ : s₂ * s₂ = 1 := by rcases hs₂ with rfl | rfl <;> norm_num
  -- the coordinates in the frame
  obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ → ℝ, ∀ q, A q =
      ((g q - X).1 * f₂.2 - (g q - X).2 * f₂.1) / (f₁.1 * f₂.2 - f₁.2 * f₂.1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ × ℝ → ℝ, ∀ q, B q =
      (f₁.1 * (g q - X).2 - f₁.2 * (g q - X).1) / (f₁.1 * f₂.2 - f₁.2 * f₂.1) :=
    ⟨_, fun _ => rfl⟩
  have hAD : ∀ q, A q * (f₁.1 * f₂.2 - f₁.2 * f₂.1) =
      (g q - X).1 * f₂.2 - (g q - X).2 * f₂.1 := fun q => by
    rw [hA, div_mul_cancel₀ _ hD]
  have hBD : ∀ q, B q * (f₁.1 * f₂.2 - f₁.2 * f₂.1) =
      f₁.1 * (g q - X).2 - f₁.2 * (g q - X).1 := fun q => by
    rw [hB, div_mul_cancel₀ _ hD]
  have hdec : ∀ q, g q = X + A q • f₁ + B q • f₂ := by
    intro q
    have e1 := hAD q
    have e2 := hBD q
    simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
    ext
    · apply mul_right_cancel₀ hD
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination (-f₁.1) * e1 - f₂.1 * e2
    · apply mul_right_cancel₀ hD
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (-f₁.2) * e1 - f₂.2 * e2
  have huniq : ∀ q a b, g q = X + a • f₁ + b • f₂ → A q = a ∧ B q = b := by
    intro q a b h
    have e1 := hAD q
    have e2 := hBD q
    rw [h] at e1 e2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub] at e1 e2
    exact ⟨mul_right_cancel₀ hD (by linear_combination e1),
      mul_right_cancel₀ hD (by linear_combination e2)⟩
  have hsign : ∀ q ∈ sqBox 4,
      ((0 < q.1 → 0 < A q) ∧ (q.1 < 0 → A q < 0) ∧ (q.1 = 0 → A q = 0)) ∧
        ((0 < q.2 → 0 < B q) ∧ (q.2 < 0 → B q < 0) ∧ (q.2 = 0 → B q = 0)) := by
    intro q hq4
    obtain ⟨a, b, hab, ha1, ha2, ha3, hb1, hb2, hb3⟩ := hq q hq4
    obtain ⟨rfl, rfl⟩ := huniq q a b hab
    exact ⟨⟨ha1, ha2, ha3⟩, hb1, hb2, hb3⟩
  have hgX : ContinuousOn (fun q => g q - X) (sqBox 4) := hcont.sub continuousOn_const
  have hAc : ContinuousOn A (sqBox 4) :=
    (((hgX.fst.mul continuousOn_const).sub (hgX.snd.mul continuousOn_const)).div_const _).congr
      fun q _ => hA q
  have hBc : ContinuousOn B (sqBox 4) :=
    (((continuousOn_const.mul hgX.snd).sub (continuousOn_const.mul hgX.fst)).div_const _).congr
      fun q _ => hB q
  have hABinj : InjOn (fun q => (A q, B q)) (sqBox 4) := by
    intro q hq q' hq' h
    have hA' : A q = A q' := congrArg Prod.fst h
    have hB' : B q = B q' := congrArg Prod.snd h
    exact hinj hq hq' (by rw [hdec q, hdec q', hA', hB'])
  -- signs
  have hnn₁ : ∀ q ∈ sqBox 4, 0 ≤ s₁ * q.1 → 0 ≤ s₁ * A q := by
    intro q hq4 h
    rcases eq_or_lt_of_le h with h0 | hpos
    · have hq0 : q.1 = 0 := by rcases hs₁ with rfl | rfl <;> linarith
      rw [(hsign q hq4).1.2.2 hq0, mul_zero]
    · rcases hs₁ with rfl | rfl
      · have := (hsign q hq4).1.1 (by linarith)
        linarith
      · have := (hsign q hq4).1.2.1 (by linarith)
        linarith
  have hnn₂ : ∀ q ∈ sqBox 4, 0 ≤ s₂ * q.2 → 0 ≤ s₂ * B q := by
    intro q hq4 h
    rcases eq_or_lt_of_le h with h0 | hpos
    · have hq0 : q.2 = 0 := by rcases hs₂ with rfl | rfl <;> linarith
      rw [(hsign q hq4).2.2.2 hq0, mul_zero]
    · rcases hs₂ with rfl | rfl
      · have := (hsign q hq4).2.1 (by linarith)
        linarith
      · have := (hsign q hq4).2.2.1 (by linarith)
        linarith
  have hz₁ : ∀ q ∈ sqBox 4, A q = 0 → q.1 = 0 := by
    intro q hq4 h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ((hsign q hq4).1.2.1 h').ne h
    · exact ((hsign q hq4).1.1 h').ne' h
  have hz₂ : ∀ q ∈ sqBox 4, B q = 0 → q.2 = 0 := by
    intro q hq4 h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ((hsign q hq4).2.2.1 h').ne h
    · exact ((hsign q hq4).2.1 h').ne' h
  have hc₁ : ∀ a : ℝ, s₁ * a = 0 → a = 0 := by
    intro a h
    have := congrArg (fun z => s₁ * z) h
    simpa only [← mul_assoc, h₁, one_mul, mul_zero] using this
  have hc₂ : ∀ a : ℝ, s₂ * a = 0 → a = 0 := by
    intro a h
    have := congrArg (fun z => s₂ * z) h
    simpa only [← mul_assoc, h₂, one_mul, mul_zero] using this
  have hsub4 : cornerArc s₁ s₂ ⊆ sqBox 4 :=
    (cornerArc_subset_sqBox hs₁ hs₂).trans (sqBox_subset_sqBox (by norm_num))
  have harc : ∀ q ∈ cornerArc s₁ s₂, 0 ≤ s₁ * A q ∧ 0 ≤ s₂ * B q ∧ ¬ (A q = 0 ∧ B q = 0) := by
    intro q hqa
    obtain ⟨-, hx, hy, hS⟩ := (mem_cornerArc_iff hs₁ hs₂).1 hqa
    refine ⟨hnn₁ q (hsub4 hqa) hx, hnn₂ q (hsub4 hqa) hy, fun ⟨hA0, hB0⟩ => ?_⟩
    have hpos := smoothAbs_pos (s₂ * q.2 - s₁ * q.1)
    rw [← hS, hz₁ q (hsub4 hqa) hA0, hz₂ q (hsub4 hqa) hB0, mul_zero, mul_zero, add_zero] at hpos
    exact lt_irrefl _ hpos
  have hv₁ : ∀ a : ℝ, (s₁ * a) • s₁ • f₁ = a • f₁ := by
    intro a
    rw [smul_smul, mul_comm s₁ a, mul_assoc, h₁, mul_one]
  have hv₂ : ∀ a : ℝ, (s₂ * a) • s₂ • f₂ = a • f₂ := by
    intro a
    rw [smul_smul, mul_comm s₂ a, mul_assoc, h₂, mul_one]
  have hswap : ∀ q : ℝ × ℝ, q ∈ sqBox 4 → (q.2, q.1) ∈ sqBox 4 := fun q hq => ⟨hq.2, hq.1⟩
  refine ⟨⟨s₁ * A (s₁ * 3, 0), s₂ * B (0, s₂ * 3), ?_⟩, ?_⟩
  · have hP : (s₁ * 3, (0 : ℝ)) ∈ cornerArc s₁ s₂ := mk_mul_three_zero_mem_cornerArc s₁ s₂
    have hQ : ((0 : ℝ), s₂ * 3) ∈ cornerArc s₁ s₂ := mk_zero_mul_three_mem_cornerArc s₁ s₂
    have hBP : B (s₁ * 3, 0) = 0 := (hsign _ (hsub4 hP)).2.2.2 rfl
    have hAQ : A (0, s₂ * 3) = 0 := (hsign _ (hsub4 hQ)).1.2.2 rfl
    refine ⟨(isCompact_cornerArc s₁ s₂).image_of_continuousOn (hcont.mono hsub4),
      (isConnected_cornerArc s₁ s₂).image _ (hcont.mono hsub4), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hball q (hsub4 hq)
    · obtain ⟨ha, -, hne⟩ := harc _ hP
      exact lt_of_le_of_ne ha fun h => hne ⟨hc₁ _ h.symm, hBP⟩
    · obtain ⟨-, hb, hne⟩ := harc _ hQ
      exact lt_of_le_of_ne hb fun h => hne ⟨hAQ, hc₂ _ h.symm⟩
    · refine ⟨(s₁ * 3, 0), hP, ?_⟩
      rw [hdec, hBP, zero_smul, add_zero, hv₁]
    · refine ⟨(0, s₂ * 3), hQ, ?_⟩
      rw [hdec, hAQ, zero_smul, add_zero, hv₂]
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨ha, hb, hne⟩ := harc q hq
      refine ⟨s₁ * A q, s₂ * B q, ha, hb, fun ⟨h1, h2⟩ => hne ⟨hc₁ _ h1, hc₂ _ h2⟩, ?_⟩
      rw [hv₁, hv₂]
      exact hdec q
    · intro r hr _
      rw [← exists_mem_sqBox_iff_le hAc hABinj (fun q hq => (hsign q hq).1)
        (fun q hq => (hsign q hq).2) hs₁ hr]
      constructor
      · rintro ⟨q, hq, h⟩
        have := huniq q (s₁ * r) 0 (by rw [h, zero_smul, add_zero, smul_smul, mul_comm r s₁])
        exact ⟨q, hq, this.1, this.2⟩
      · rintro ⟨q, hq, hAq, hBq⟩
        exact ⟨q, hq, by rw [hdec q, hAq, hBq, zero_smul, add_zero, smul_smul, mul_comm r s₁]⟩
    · intro r hr _
      have hinj' : InjOn (fun q : ℝ × ℝ => (B (q.2, q.1), A (q.2, q.1))) (sqBox 4) := by
        intro q hq q' hq' h
        have h' : (A (q.2, q.1), B (q.2, q.1)) = (A (q'.2, q'.1), B (q'.2, q'.1)) :=
          Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        have h'' := hABinj (hswap q hq) (hswap q' hq') h'
        exact Prod.ext (congrArg Prod.snd h'') (congrArg Prod.fst h'')
      refine Iff.trans ?_ (exists_mem_sqBox_iff_le (A := fun q => B (q.2, q.1))
        (B := fun q => A (q.2, q.1)) (hBc.comp continuous_swap.continuousOn hswap) hinj'
        (fun q hq => (hsign _ (hswap q hq)).2) (fun q hq => (hsign _ (hswap q hq)).1) hs₂ hr)
      constructor
      · rintro ⟨q, hq, h⟩
        have := huniq q 0 (s₂ * r) (by rw [h, zero_smul, add_zero, smul_smul, mul_comm r s₂])
        exact ⟨(q.2, q.1), ⟨hq.2, hq.1⟩, this.2, this.1⟩
      · rintro ⟨q, hq, hBq, hAq⟩
        have hBq' : B (q.2, q.1) = s₂ * r := hBq
        have hAq' : A (q.2, q.1) = 0 := hAq
        refine ⟨(q.2, q.1), ⟨hq.2, hq.1⟩, ?_⟩
        rw [hdec (q.2, q.1), hAq', hBq', zero_smul, add_zero, smul_smul, mul_comm r s₂]
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨ha, hb, hne⟩ := harc q hq
    refine ⟨fun h => hne ?_, A q, B q, hdec q, ha, hb⟩
    exact huniq q 0 0 (by rw [h, zero_smul, zero_smul, add_zero, add_zero])

/-! ### The arcs of the two smoothings -/

/-- The product of two signs is a sign. -/
theorem sign_mul_sign {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

/-- The opposite of a sign is a sign. -/
theorem neg_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : -s = 1 ∨ -s = -1 := by
  rcases hs with rfl | rfl <;> norm_num

/-- Two independent vectors stay independent when each is multiplied by a sign. -/
theorem det_sign_smul_ne_zero {u v : ℝ × ℝ} (h : u.1 * v.2 - u.2 * v.1 ≠ 0) {ε₁ ε₂ : ℝ}
    (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) :
    (ε₁ • u).1 * (ε₂ • v).2 - (ε₁ • u).2 * (ε₂ • v).1 ≠ 0 := by
  have hε : ε₁ * ε₂ ≠ 0 := by
    rcases sign_mul_sign h₁ h₂ with h' | h' <;> rw [h'] <;> norm_num
  have e : (ε₁ • u).1 * (ε₂ • v).2 - (ε₁ • u).2 * (ε₂ • v).1 =
      ε₁ * ε₂ * (u.1 * v.2 - u.2 * v.1) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero hε h

/-- **The arcs of the two smoothings in a chart.**  Let `g` be an injective continuous map of
the square of half side `4` into the ball of radius `ρ` about `X` which sends the centre to `X`
and exactly the two axes into the two lines through `X` of the independent directions `d₁`,
`d₂`, and let `σ` be a sign.  Then the two arcs of one of the two smoothings, in the square of
half side `3`, go to corner arcs between the rays of directions `d₁`, `σ d₂` and between the
rays of directions `-d₁`, `-σ d₂`, and the arcs of the other smoothing go into the two other
closed cones, off `X`. -/
theorem exists_arcs_of_cross {X d₁ d₂ : ℝ × ℝ} {ρ : ℝ}
    (hd : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0) {g : ℝ × ℝ → ℝ × ℝ}
    (hcont : ContinuousOn g (sqBox 4)) (hinj : InjOn g (sqBox 4)) (h0 : g (0, 0) = X)
    (hball : ∀ q ∈ sqBox 4, g q ∈ Metric.ball X ρ)
    (hcross : ∀ q ∈ sqBox 4,
      ((∃ t : ℝ, g q = X + t • d₁) ∨ ∃ t : ℝ, g q = X + t • d₂) ↔ q.1 = 0 ∨ q.2 = 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (Ae Ap : Set (ℝ × ℝ)) (Y₁ Y₂ : Set (ℝ × ℝ)) (t₁ t₁' t₂ t₂' : ℝ),
      ((Ae = zeroArcs2 ∧ Ap = inftyArcs2) ∨ (Ae = inftyArcs2 ∧ Ap = zeroArcs2)) ∧
      (∀ z ∈ g '' (Ae ∩ sqBox 3), z ≠ X ∧ ∃ a b : ℝ, z = X + a • d₁ + b • d₂ ∧ σ * (a * b) ≤ 0) ∧
      g '' (Ap ∩ sqBox 3) = Y₁ ∪ Y₂ ∧
      IsCornerArc X d₁ (σ • d₂) ρ (g '' sqBox 3) Y₁ t₁ t₁' ∧
      IsCornerArc X (-d₁) (-(σ • d₂)) ρ (g '' sqBox 3) Y₂ t₂ t₂' := by
  have h4 : sqBox 4 = Icc ((-4 : ℝ), (-4 : ℝ)) (4, 4) := by
    rw [sqBox_eq_Icc]
  obtain ⟨f₁, f₂, hf, hq⟩ :=
    exists_cone_of_cross hd (h4 ▸ hcont) (h4 ▸ hinj) h0 (h4 ▸ hcross)
  rw [← h4] at hq
  have hsgn : ∀ {f d : ℝ × ℝ}, f = d ∨ f = -d → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ f = ε • d := by
    rintro f d (rfl | rfl)
    · exact ⟨1, Or.inl rfl, (one_smul _ _).symm⟩
    · exact ⟨-1, Or.inr rfl, (neg_one_smul _ _).symm⟩
  have hsq : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → ε * ε = 1 := by
    rintro ε (rfl | rfl) <;> norm_num
  rcases hf with ⟨hf₁, hf₂⟩ | ⟨hf₁, hf₂⟩
  · -- the frame is `ε₁ d₁`, `ε₂ d₂`
    obtain ⟨ε₁, hε₁, rfl⟩ := hsgn hf₁
    obtain ⟨ε₂, hε₂, rfl⟩ := hsgn hf₂
    have hD := det_sign_smul_ne_zero hd hε₁ hε₂
    have hs₂ : σ * ε₂ = 1 ∨ σ * ε₂ = -1 := sign_mul_sign hσ hε₂
    have hn₁ := neg_sign hε₁
    have hn₂ := neg_sign hs₂
    have hnn₂ := neg_sign hn₂
    obtain ⟨⟨t₁, t₁', hY₁⟩, -⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hε₁ hs₂
    obtain ⟨⟨t₂, t₂', hY₂⟩, -⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hn₁ hn₂
    obtain ⟨-, hz₃⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hε₁ hn₂
    obtain ⟨-, hz₄⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hn₁ hnn₂
    have hv₁ : ε₁ • ε₁ • d₁ = d₁ := by rw [smul_smul, hsq hε₁, one_smul]
    have hv₂ : (σ * ε₂) • ε₂ • d₂ = σ • d₂ := by rw [smul_smul, mul_assoc, hsq hε₂, mul_one]
    rw [hv₁, hv₂] at hY₁
    rw [neg_smul, neg_smul, hv₁, hv₂] at hY₂
    refine ⟨signedArcs (ε₁ * -(σ * ε₂)), signedArcs (ε₁ * (σ * ε₂)), _, _, t₁, t₁', t₂, t₂',
      ?_, ?_, (by rw [← cornerArc_union hε₁ hs₂, image_union]), hY₁, hY₂⟩
    · rw [mul_neg]
      exact signedArcs_cases (sign_mul_sign hε₁ hs₂)
    · rw [← cornerArc_union hε₁ hn₂, image_union]
      rintro z (hz | hz)
      · obtain ⟨hzX, a, b, rfl, ha, hb⟩ := hz₃ z hz
        refine ⟨hzX, ε₁ * a, ε₂ * b, by rw [smul_smul, smul_smul, mul_comm a, mul_comm b], ?_⟩
        have e : σ * (ε₁ * a * (ε₂ * b)) = -(ε₁ * a * (-(σ * ε₂) * b)) := by ring
        rw [e]
        exact neg_nonpos.2 (mul_nonneg ha hb)
      · obtain ⟨hzX, a, b, rfl, ha, hb⟩ := hz₄ z hz
        refine ⟨hzX, ε₁ * a, ε₂ * b, by rw [smul_smul, smul_smul, mul_comm a, mul_comm b], ?_⟩
        have e : σ * (ε₁ * a * (ε₂ * b)) = -(-ε₁ * a * (- -(σ * ε₂) * b)) := by ring
        rw [e]
        exact neg_nonpos.2 (mul_nonneg ha hb)
  · -- the frame is `ε₁ d₂`, `ε₂ d₁`
    obtain ⟨ε₁, hε₁, rfl⟩ := hsgn hf₁
    obtain ⟨ε₂, hε₂, rfl⟩ := hsgn hf₂
    have hd' : d₂.1 * d₁.2 - d₂.2 * d₁.1 ≠ 0 := fun h => hd (by linear_combination -h)
    have hD := det_sign_smul_ne_zero hd' hε₁ hε₂
    have hs₁ : σ * ε₁ = 1 ∨ σ * ε₁ = -1 := sign_mul_sign hσ hε₁
    have hn₁ := neg_sign hs₁
    have hn₂ := neg_sign hε₂
    have hnn₂ := neg_sign hn₂
    obtain ⟨⟨t₁, t₁', hY₁⟩, -⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hs₁ hε₂
    obtain ⟨⟨t₂, t₂', hY₂⟩, -⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hn₁ hn₂
    obtain ⟨-, hz₃⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hs₁ hn₂
    obtain ⟨-, hz₄⟩ := exists_isCornerArc_of_frame hD hcont hinj hball hq hn₁ hnn₂
    have hv₁ : (σ * ε₁) • ε₁ • d₂ = σ • d₂ := by rw [smul_smul, mul_assoc, hsq hε₁, mul_one]
    have hv₂ : ε₂ • ε₂ • d₁ = d₁ := by rw [smul_smul, hsq hε₂, one_smul]
    rw [hv₁, hv₂] at hY₁
    rw [neg_smul, neg_smul, hv₁, hv₂] at hY₂
    refine ⟨signedArcs (σ * ε₁ * -ε₂), signedArcs (σ * ε₁ * ε₂), _, _, t₁', t₁, t₂', t₂,
      ?_, ?_, (by rw [← cornerArc_union hs₁ hε₂, image_union]), hY₁.symm, hY₂.symm⟩
    · rw [mul_neg]
      exact signedArcs_cases (sign_mul_sign hs₁ hε₂)
    · rw [← cornerArc_union hs₁ hn₂, image_union]
      rintro z (hz | hz)
      · obtain ⟨hzX, a, b, rfl, ha, hb⟩ := hz₃ z hz
        refine ⟨hzX, ε₂ * b, ε₁ * a,
          by rw [smul_smul, smul_smul, mul_comm a, mul_comm b, add_right_comm], ?_⟩
        have e : σ * (ε₂ * b * (ε₁ * a)) = -(σ * ε₁ * a * (-ε₂ * b)) := by ring
        rw [e]
        exact neg_nonpos.2 (mul_nonneg ha hb)
      · obtain ⟨hzX, a, b, rfl, ha, hb⟩ := hz₄ z hz
        refine ⟨hzX, ε₂ * b, ε₁ * a,
          by rw [smul_smul, smul_smul, mul_comm a, mul_comm b, add_right_comm], ?_⟩
        have e : σ * (ε₂ * b * (ε₁ * a)) = -(-(σ * ε₁) * a * (- -ε₂ * b)) := by ring
        rw [e]
        exact neg_nonpos.2 (mul_nonneg ha hb)

end Skein.Punctured
