import Canon.Skein.Surface.DehnThurstonParameter

/-!
# The ends of the canonical pants diagrams

For lengths `n` with an even sum, the canonical diagram `DehnThurston.pantsDiagram n` of the model
pair of pants meets the boundary circle `k` exactly in the `n k` points at the angles
`2π (m + 1/2) / n k`, `m < n k`. The pushes along the collars move these ends to the marked points
at which the elementary multicurves of the annuli begin. So the pieces of an elementary multicurve
on a surface glued from pairs of pants and annuli match along the seams.

## Main results

* `DehnThurston.hasEnds_pantsDiagram`: the ends of the canonical diagrams.
* `DehnThurston.joinedIn_pantsDiagram`: which ends the arcs join when the lengths satisfy the
  triangle inequalities.
* `DehnThurston.standardPantsBoundary_mem_elementaryPantsMulticurve_iff`: the ends of the
  elementary multicurves of a pair of pants are the marked points.
* `PantsGluing.mk_mem_dehnMulticurve_iff`: a multicurve on the glued surface meets every pair of
  pants and every annulus in the elementary multicurve there.
-/

open Set Real

namespace DehnThurston

/-- The radius of the boundary circle `k` of the model pair of pants. -/
noncomputable abbrev pantsRadius (k : Fin 3) : ℝ := ![4, 1, 1] k

/-- The centre of the boundary circle `k` of the model pair of pants. -/
noncomputable abbrev pantsCentre (k : Fin 3) : ℂ := ![0, -2, 2] k

/-- The end number `m` of a diagram with `n` ends on the boundary circle `k`. -/
noncomputable def pantsEnd (n : Fin 3 → ℕ) (k : Fin 3) (m : ℕ) : ℂ :=
  pantsCircle k (pantsRadius k) (2 * π * ((m : ℝ) + 1 / 2) / n k)

theorem norm_pantsCircle_sub (k : Fin 3) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖pantsCircle k r θ - pantsCentre k‖ = r := by
  rw [pantsCircle, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hr]

/-- A point near the boundary circle `k` is on no other boundary circle. -/
theorem eq_of_norm_sub_eq {k k' : Fin 3} {z : ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : ‖z - pantsCentre k‖ = (1 - s) * pantsRadius k + s * ![15 / 4, 5 / 4, 5 / 4] k)
    (hk : ‖z - pantsCentre k'‖ = pantsRadius k') : k = k' ∧ s = 0 := by
  obtain ⟨h0, h1⟩ := hs
  have h01 : ‖z - 0‖ ≤ ‖z - -2‖ + 2 := by
    have := norm_sub_le (z - -2) 2
    simpa using this
  have h02 : ‖z - 0‖ ≤ ‖z - 2‖ + 2 := by
    have := norm_add_le (z - 2) 2
    simpa using this
  have h12 : 4 ≤ ‖z - -2‖ + ‖z - 2‖ := by
    have := norm_sub_le (z - -2) (z - 2)
    rw [show z - -2 - (z - 2) = (4 : ℂ) by ring] at this
    simpa using this
  fin_cases k <;> fin_cases k' <;> simp [pantsCentre, pantsRadius] at hz hk h01 h02 h12 ⊢ <;>
    linarith

/-- The part `A` of a diagram meets the boundary circles in the ends which are listed in `E`. -/
def HasEnds (n : Fin 3 → ℕ) (A : Set ℂ) (E : Set (Fin 3 × ℕ)) : Prop :=
  ∀ k, ∀ z, ‖z - pantsCentre k‖ = pantsRadius k → (z ∈ A ↔ ∃ m, (k, m) ∈ E ∧ z = pantsEnd n k m)

variable {n : Fin 3 → ℕ}

theorem HasEnds.union {A B : Set ℂ} {E F : Set (Fin 3 × ℕ)} (hA : HasEnds n A E)
    (hB : HasEnds n B F) : HasEnds n (A ∪ B) (E ∪ F) := by
  intro k z hz
  rw [mem_union, hA k z hz, hB k z hz]
  simp only [mem_union, or_and_right, exists_or]

theorem HasEnds.iUnion {ι : Type*} {A : ι → Set ℂ} {E : ι → Set (Fin 3 × ℕ)}
    (h : ∀ i, HasEnds n (A i) (E i)) : HasEnds n (⋃ i, A i) (⋃ i, E i) := by
  intro k z hz
  simp only [mem_iUnion, h _ k z hz]
  constructor
  · rintro ⟨i, m, hm, rfl⟩
    exact ⟨m, ⟨i, hm⟩, rfl⟩
  · rintro ⟨m, ⟨i, hm⟩, rfl⟩
    exact ⟨i, m, hm, rfl⟩

/-- An arc whose core stays off the boundary circles has its two ends. -/
theorem hasEnds_pantsArc {k₁ k₂ : Fin 3} {m₁ m₂ : ℕ} {l : List ℂ}
    (hl : ∀ i < l.length - 1, ∀ w ∈ segment ℝ (l.getD i 0) (l.getD (i + 1) 0), ∀ k,
      ‖w - pantsCentre k‖ ≠ pantsRadius k) :
    HasEnds n (pantsArc n k₁ m₁ l k₂ m₂) {(k₁, m₁), (k₂, m₂)} := by
  have hcol : ∀ (k' : Fin 3) (m : ℕ) (φ : ℝ) (k : Fin 3) (z : ℂ),
      ‖z - pantsCentre k‖ = pantsRadius k →
      (z ∈ (fun s : ℝ ↦ pantsCircle k'
        ((1 - s) * ![4, 1, 1] k' + s * ![15 / 4, 5 / 4, 5 / 4] k')
        ((1 - s) * (2 * π * ((m : ℝ) + 1 / 2) / n k') + s * φ)) '' Icc 0 1 ↔
        k = k' ∧ z = pantsEnd n k m) := by
    intro k' m φ k z hz
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hpos : (0 : ℝ) ≤ (1 - s) * pantsRadius k' + s * ![15 / 4, 5 / 4, 5 / 4] k' := by
        have h1 : (0 : ℝ) ≤ pantsRadius k' := by fin_cases k' <;> norm_num [pantsRadius]
        have h2 : (0 : ℝ) ≤ ![15 / 4, 5 / 4, 5 / 4] k' := by fin_cases k' <;> norm_num
        exact add_nonneg (mul_nonneg (by linarith [hs.2]) h1) (mul_nonneg hs.1 h2)
      obtain ⟨rfl, rfl⟩ := eq_of_norm_sub_eq hs (norm_pantsCircle_sub k' hpos _) hz
      refine ⟨rfl, ?_⟩
      simp only [pantsEnd, pantsRadius]
      congr 1 <;> ring
    · rintro ⟨rfl, rfl⟩
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [pantsEnd, pantsRadius]
      congr 1 <;> ring
  intro k z hz
  simp only [pantsArc, mem_union, mem_iUnion]
  rw [hcol k₁ m₁ _ k z hz, hcol k₂ m₂ _ k z hz]
  have hmid : ¬ ∃ i : Fin (l.length - 1),
      z ∈ segment ℝ (l.getD i 0) (l.getD ((i : ℕ) + 1) 0) := by
    rintro ⟨i, hi⟩
    exact hl i i.2 z hi k hz
  simp only [hmid, or_false, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨m₁, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨m₂, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · rintro ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

theorem norm_sub_pantsCentre_ne {w : ℂ} (h0 : w.re ^ 2 + w.im ^ 2 < 16)
    (h1 : 1 < (w.re + 2) ^ 2 + w.im ^ 2) (h2 : 1 < (w.re - 2) ^ 2 + w.im ^ 2) (k : Fin 3) :
    ‖w - pantsCentre k‖ ≠ pantsRadius k := by
  intro h
  have h3 : ‖w - pantsCentre k‖ ^ 2 = pantsRadius k ^ 2 := by rw [h]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
  fin_cases k <;> simp [pantsCentre, pantsRadius] at h3 <;> nlinarith

/-- A segment in a rectangle. -/
theorem mem_rectangle_of_mem_segment {a b w : ℂ} {x₁ x₂ y₁ y₂ : ℝ} (hw : w ∈ segment ℝ a b)
    (ha : a.re ∈ Icc x₁ x₂ ∧ a.im ∈ Icc y₁ y₂) (hb : b.re ∈ Icc x₁ x₂ ∧ b.im ∈ Icc y₁ y₂) :
    w.re ∈ Icc x₁ x₂ ∧ w.im ∈ Icc y₁ y₂ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hw
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, mem_Icc] at ha hb ⊢
  obtain rfl : s = 1 - t := by linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [ha.1.1, ha.1.2, ha.2.1, ha.2.2, hb.1.1, hb.1.2,
    hb.2.1, hb.2.2]

section Cores

/-- The core `l` of an arc stays off the boundary circles. -/
def IsCore (l : List ℂ) : Prop :=
  ∀ i < l.length - 1, ∀ w ∈ segment ℝ (l.getD i 0) (l.getD (i + 1) 0), ∀ k,
    ‖w - pantsCentre k‖ ≠ pantsRadius k

theorem sqrt_outer {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    √((15 / 4) ^ 2 - h ^ 2) ^ 2 = (15 / 4) ^ 2 - h ^ 2 ∧ 13 / 4 ≤ √((15 / 4) ^ 2 - h ^ 2) :=
  ⟨Real.sq_sqrt (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith)⟩

theorem sqrt_inner {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    √((5 / 4) ^ 2 - h ^ 2) ^ 2 = (5 / 4) ^ 2 - h ^ 2 ∧ 3 / 4 ≤ √((5 / 4) ^ 2 - h ^ 2) ∧
      √((5 / 4) ^ 2 - h ^ 2) ≤ 5 / 4 :=
  ⟨Real.sq_sqrt (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith),
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩⟩

/-- A segment in a rectangle which misses the boundary circles. -/
theorem norm_sub_pantsCentre_ne_of_segment {a b w : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hw : w ∈ segment ℝ a b)
    (ha : (x₁ ≤ a.re ∧ a.re ≤ x₂) ∧ y₁ ≤ a.im ∧ a.im ≤ y₂)
    (hb : (x₁ ≤ b.re ∧ b.re ≤ x₂) ∧ y₁ ≤ b.im ∧ b.im ≤ y₂)
    (h : ∀ x y : ℝ, x₁ ≤ x → x ≤ x₂ → y₁ ≤ y → y ≤ y₂ →
      x ^ 2 + y ^ 2 < 16 ∧ 1 < (x + 2) ^ 2 + y ^ 2 ∧ 1 < (x - 2) ^ 2 + y ^ 2) (k : Fin 3) :
    ‖w - pantsCentre k‖ ≠ pantsRadius k := by
  obtain ⟨⟨hx1, hx2⟩, hy1, hy2⟩ := mem_rectangle_of_mem_segment hw ha hb
  obtain ⟨h0, h1, h2⟩ := h _ _ hx1 hx2 hy1 hy2
  exact norm_sub_pantsCentre_ne h0 h1 h2 k

theorem isCore_left {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    IsCore [⟨-√((15 / 4) ^ 2 - h ^ 2), h⟩, ⟨-2 - √((5 / 4) ^ 2 - h ^ 2), h⟩] := by
  obtain ⟨hR, hR'⟩ := sqrt_outer h0 h1
  obtain ⟨hr, hr', hr''⟩ := sqrt_inner h0 h1
  set R := √((15 / 4) ^ 2 - h ^ 2)
  set r := √((5 / 4) ^ 2 - h ^ 2)
  intro i hi w hw
  obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
  refine norm_sub_pantsCentre_ne_of_segment (x₁ := -R) (x₂ := -2 - r) (y₁ := h) (y₂ := h) hw
    (by simp; linarith) (by simp; linarith) fun x y hx1 hx2 hy1 hy2 ↦ ?_
  obtain rfl := le_antisymm hy2 hy1
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem isCore_right {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    IsCore [⟨2 + √((5 / 4) ^ 2 - h ^ 2), h⟩, ⟨√((15 / 4) ^ 2 - h ^ 2), h⟩] := by
  obtain ⟨hR, hR'⟩ := sqrt_outer h0 h1
  obtain ⟨hr, hr', hr''⟩ := sqrt_inner h0 h1
  set R := √((15 / 4) ^ 2 - h ^ 2)
  set r := √((5 / 4) ^ 2 - h ^ 2)
  intro i hi w hw
  obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
  refine norm_sub_pantsCentre_ne_of_segment (x₁ := 2 + r) (x₂ := R) (y₁ := h) (y₂ := h) hw
    (by simp; linarith) (by simp; linarith) fun x y hx1 hx2 hy1 hy2 ↦ ?_
  obtain rfl := le_antisymm hy2 hy1
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem isCore_bottom {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    IsCore [⟨-2 + √((5 / 4) ^ 2 - h ^ 2), -h⟩, ⟨2 - √((5 / 4) ^ 2 - h ^ 2), -h⟩] := by
  obtain ⟨hr, hr', hr''⟩ := sqrt_inner h0 h1
  set r := √((5 / 4) ^ 2 - h ^ 2)
  intro i hi w hw
  obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
  refine norm_sub_pantsCentre_ne_of_segment (x₁ := -2 + r) (x₂ := 2 - r) (y₁ := -h) (y₂ := -h) hw
    (by simp; linarith) (by simp; linarith) fun x y hx1 hx2 hy1 hy2 ↦ ?_
  obtain rfl := le_antisymm hy2 hy1
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem isCore_chord {x : ℝ} (h0 : 0 < x) (h1 : x < 3 / 4) :
    IsCore [⟨-x, √((15 / 4) ^ 2 - x ^ 2)⟩, ⟨-x, -√((15 / 4) ^ 2 - x ^ 2)⟩] := by
  obtain ⟨hR, hR'⟩ := sqrt_outer h0 (by linarith)
  set R := √((15 / 4) ^ 2 - x ^ 2)
  intro i hi w hw
  obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
  refine norm_sub_pantsCentre_ne_of_segment (x₁ := -x) (x₂ := -x) (y₁ := -R) (y₂ := R) hw
    (by simp; linarith) (by simp; linarith) fun x' y hx1 hx2 hy1 hy2 ↦ ?_
  obtain rfl := le_antisymm hx2 hx1
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- A segment in a rectangle beside, above or below both inner boundary circles. -/
theorem norm_sub_pantsCentre_ne_of_rectangle {a b w : ℂ} (x₁ x₂ y₁ y₂ : ℝ)
    (hw : w ∈ segment ℝ a b)
    (ha : (x₁ ≤ a.re ∧ a.re ≤ x₂) ∧ y₁ ≤ a.im ∧ a.im ≤ y₂)
    (hb : (x₁ ≤ b.re ∧ b.re ≤ x₂) ∧ y₁ ≤ b.im ∧ b.im ≤ y₂)
    (h : (-(27 / 8) ≤ x₁ ∧ x₂ ≤ 27 / 8) ∧ -(11 / 8) ≤ y₁ ∧ y₂ ≤ 11 / 8)
    (h₁ : -1 < x₁ ∨ x₂ < -3 ∨ 1 < y₁ ∨ y₂ < -1) (h₂ : 3 < x₁ ∨ x₂ < 1 ∨ 1 < y₁ ∨ y₂ < -1)
    (k : Fin 3) : ‖w - pantsCentre k‖ ≠ pantsRadius k := by
  refine norm_sub_pantsCentre_ne_of_segment hw ha hb (fun x y hx1 hx2 hy1 hy2 ↦ ⟨?_, ?_, ?_⟩) k
  · nlinarith [h.1.1, h.1.2, h.2.1, h.2.2]
  · rcases h₁ with h | h | h | h <;> nlinarith [sq_nonneg (x + 2), sq_nonneg y]
  · rcases h₂ with h | h | h | h <;> nlinarith [sq_nonneg (x - 2), sq_nonneg y]

/-- A horizontal segment which starts near the left inner boundary circle. -/
theorem norm_sub_pantsCentre_ne_of_left {h y c : ℝ} {w : ℂ} (h0 : 0 < h) (h1 : h < 1)
    (hy : y ^ 2 = h ^ 2) (c0 : -(3 / 4) ≤ c) (c1 : c < 1)
    (hw : w ∈ segment ℝ (⟨-2 + √((5 / 4) ^ 2 - h ^ 2), y⟩ : ℂ) ⟨c, y⟩) (k : Fin 3) :
    ‖w - pantsCentre k‖ ≠ pantsRadius k := by
  obtain ⟨hr, hr', hr''⟩ := sqrt_inner h0 h1
  set r := √((5 / 4) ^ 2 - h ^ 2)
  refine norm_sub_pantsCentre_ne_of_segment (x₁ := -2 + r) (x₂ := c) (y₁ := y) (y₂ := y) hw
    ⟨⟨le_rfl, by linarith⟩, le_rfl, le_rfl⟩ ⟨⟨by linarith, le_rfl⟩, le_rfl, le_rfl⟩
    (fun x y' hx1 hx2 hy1 hy2 ↦ ?_) k
  obtain rfl := le_antisymm hy2 hy1
  rw [hy]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- A horizontal segment which starts near the right inner boundary circle. -/
theorem norm_sub_pantsCentre_ne_of_right {h y c : ℝ} {w : ℂ} (h0 : 0 < h) (h1 : h < 1)
    (hy : y ^ 2 = h ^ 2) (c0 : -1 < c) (c1 : c ≤ 3 / 4)
    (hw : w ∈ segment ℝ (⟨2 - √((5 / 4) ^ 2 - h ^ 2), y⟩ : ℂ) ⟨c, y⟩) (k : Fin 3) :
    ‖w - pantsCentre k‖ ≠ pantsRadius k := by
  obtain ⟨hr, hr', hr''⟩ := sqrt_inner h0 h1
  set r := √((5 / 4) ^ 2 - h ^ 2)
  refine norm_sub_pantsCentre_ne_of_segment (x₁ := c) (x₂ := 2 - r) (y₁ := y) (y₂ := y) hw
    ⟨⟨by linarith, le_rfl⟩, le_rfl, le_rfl⟩ ⟨⟨le_rfl, by linarith⟩, le_rfl, le_rfl⟩
    (fun x y' hx1 hx2 hy1 hy2 ↦ ?_) k
  obtain rfl := le_antisymm hy2 hy1
  rw [hy]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem isCore_hairpin_right {u w a v : ℝ} (u0 : 0 < u) (u1 : u < 1) (w0 : 0 < w) (w1 : w < 1)
    (a0 : 5 / 4 < a) (a1 : a < 11 / 8) (v0 : 0 < v) (v1 : v < 3 / 4) :
    IsCore [⟨-2 + √((5 / 4) ^ 2 - u ^ 2), -u⟩, ⟨2 - a, -u⟩, ⟨2 - a, a⟩, ⟨2 + a, a⟩, ⟨2 + a, -a⟩,
      ⟨-v, -a⟩, ⟨-v, -w⟩, ⟨-2 + √((5 / 4) ^ 2 - w ^ 2), -w⟩] := by
  intro i hi z hz
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact norm_sub_pantsCentre_ne_of_left u0 u1 (neg_sq u) (by linarith) (by linarith) hz
  · exact norm_sub_pantsCentre_ne_of_rectangle (2 - a) (2 - a) (-u) a hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inr (.inl (by linarith)))
  · exact norm_sub_pantsCentre_ne_of_rectangle (2 - a) (2 + a) a a hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inr (.inr (.inl (by linarith))))
  · exact norm_sub_pantsCentre_ne_of_rectangle (2 + a) (2 + a) (-a) a hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inl (by linarith))
  · exact norm_sub_pantsCentre_ne_of_rectangle (-v) (2 + a) (-a) (-a) hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inr (.inr (.inr (by linarith))))
  · exact norm_sub_pantsCentre_ne_of_rectangle (-v) (-v) (-a) (-w) hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inr (.inl (by linarith)))
  · rw [segment_symm] at hz
    exact norm_sub_pantsCentre_ne_of_left w0 w1 (neg_sq w) (by linarith) (by linarith) hz

theorem isCore_hairpin_left {u w a v : ℝ} (u0 : 0 < u) (u1 : u < 1) (w0 : 0 < w) (w1 : w < 1)
    (a0 : 5 / 4 < a) (a1 : a < 11 / 8) (v0 : 0 < v) (v1 : v < 3 / 4) :
    IsCore [⟨2 - √((5 / 4) ^ 2 - u ^ 2), u⟩, ⟨-2 + a, u⟩, ⟨-2 + a, a⟩, ⟨-2 - a, a⟩, ⟨-2 - a, -a⟩,
      ⟨v, -a⟩, ⟨v, -w⟩, ⟨2 - √((5 / 4) ^ 2 - w ^ 2), -w⟩] := by
  intro i hi z hz
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact norm_sub_pantsCentre_ne_of_right u0 u1 rfl (by linarith) (by linarith) hz
  · exact norm_sub_pantsCentre_ne_of_rectangle (-2 + a) (-2 + a) u a hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inr (.inl (by linarith)))
  · exact norm_sub_pantsCentre_ne_of_rectangle (-2 - a) (-2 + a) a a hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith)
      (.inr (.inr (.inl (by linarith)))) (.inr (.inl (by linarith)))
  · exact norm_sub_pantsCentre_ne_of_rectangle (-2 - a) (-2 - a) (-a) a hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inr (.inl (by linarith)))
      (.inr (.inl (by linarith)))
  · exact norm_sub_pantsCentre_ne_of_rectangle (-2 - a) v (-a) (-a) hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith)
      (.inr (.inr (.inr (by linarith)))) (.inr (.inl (by linarith)))
  · exact norm_sub_pantsCentre_ne_of_rectangle v v (-a) (-w) hz (by simp; linarith)
      (by simp; linarith) (by constructor <;> constructor <;> linarith) (.inl (by linarith))
      (.inr (.inl (by linarith)))
  · rw [segment_symm] at hz
    exact norm_sub_pantsCentre_ne_of_right w0 w1 (neg_sq w) (by linarith) (by linarith) hz

end Cores

/-- The relative heights of the parallel arcs of a diagram lie strictly between `0` and `1`. -/
theorem height_mem {j N : ℕ} (hj : j < N) :
    0 < ((j : ℝ) + 1) / (N + 1) ∧ ((j : ℝ) + 1) / (N + 1) < 1 := by
  have h : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem HasEnds.congr {A : Set ℂ} {E F : Set (Fin 3 × ℕ)} (h : HasEnds n A E)
    (hEF : ∀ k m, (k, m) ∈ E ↔ (k, m) ∈ F) : HasEnds n A F :=
  (Set.ext fun p ↦ hEF p.1 p.2 : E = F) ▸ h

theorem mem_iUnion_pair_iff {N : ℕ} {k₁ k₂ k : Fin 3} {f g : ℕ → ℕ} {m : ℕ} :
    ((k, m) ∈ ⋃ j : Fin N, ({(k₁, f j), (k₂, g j)} : Set (Fin 3 × ℕ))) ↔
      ∃ j < N, k = k₁ ∧ m = f j ∨ k = k₂ ∧ m = g j := by
  simp only [mem_iUnion, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, j.2, h⟩, fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩⟩

/-- The canonical diagram of lengths `n` with an even sum meets the boundary circle `k` exactly in
its `n k` ends. -/
theorem hasEnds_pantsDiagram (hn : Even (n 0 + n 1 + n 2)) :
    HasEnds n (pantsDiagram n) {p | p.2 < n p.1} := by
  have hodd : ¬ Odd (n 0 + n 1 + n 2) := Nat.not_odd_iff_even.2 hn
  obtain ⟨t, ht⟩ := hn
  unfold pantsDiagram
  dsimp only
  rw [if_neg hodd]
  split_ifs with h₁ h₂ h₃
  · obtain ⟨a₀, ha₀⟩ : ∃ a, a = (n 1 + n 2 - n 0) / 2 := ⟨_, rfl⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a, a = (n 2 + n 0 - n 1) / 2 := ⟨_, rfl⟩
    obtain ⟨a₂, ha₂⟩ : ∃ a, a = (n 0 + n 1 - n 2) / 2 := ⟨_, rfl⟩
    rw [← ha₀, ← ha₁, ← ha₂]
    refine (((HasEnds.iUnion fun j ↦ hasEnds_pantsArc
      (isCore_left (height_mem j.2).1 (height_mem j.2).2)).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_bottom (height_mem j.2).1 (height_mem j.2).2))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_right (height_mem j.2).1 (height_mem j.2).2))).congr fun k m ↦ ?_
    rw [mem_union, mem_union, mem_iUnion_pair_iff (f := fun j ↦ a₂ - 1 - j)
      (g := fun j ↦ a₂ - 1 - j), mem_iUnion_pair_iff (f := fun j ↦ a₂ + a₀ - 1 - j)
      (g := fun j ↦ j), mem_iUnion_pair_iff (f := fun j ↦ a₀ + j) (g := fun j ↦ a₂ + j)]
    constructor
    · rintro ((⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
        ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> simp only [mem_ofPred_eq] <;> omega
    · intro h
      replace h : m < n k := h
      fin_cases k
      · replace h : m < n 0 := h
        by_cases hm : m < a₂
        · exact .inl (.inl ⟨a₂ - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩)
        · exact .inr ⟨m - a₂, by omega, .inr ⟨rfl, by omega⟩⟩
      · replace h : m < n 1 := h
        by_cases hm : m < a₂
        · exact .inl (.inl ⟨a₂ - 1 - m, by omega, .inr ⟨rfl, by omega⟩⟩)
        · exact .inl (.inr ⟨a₂ + a₀ - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩)
      · replace h : m < n 2 := h
        by_cases hm : m < a₀
        · exact .inl (.inr ⟨m, hm, .inr ⟨rfl, rfl⟩⟩)
        · exact .inr ⟨m - a₀, by omega, .inl ⟨rfl, by omega⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = (n 0 - n 1 - n 2) / 2 := ⟨_, rfl⟩
    rw [← hN]
    refine (((HasEnds.iUnion fun j ↦ hasEnds_pantsArc
      (isCore_chord (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2]))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_left (height_mem j.2).1 (height_mem j.2).2))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_right (height_mem j.2).1 (height_mem j.2).2))).congr fun k m ↦ ?_
    rw [mem_union, mem_union, mem_iUnion_pair_iff (f := fun j ↦ j)
      (g := fun j ↦ 2 * N + n 1 - 1 - j), mem_iUnion_pair_iff (f := fun j ↦ N + n 1 - 1 - j)
      (g := fun j ↦ n 1 - 1 - j), mem_iUnion_pair_iff (f := fun j ↦ j)
      (g := fun j ↦ 2 * N + n 1 + j)]
    constructor
    · rintro ((⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
        ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> simp only [mem_ofPred_eq] <;> omega
    · intro h
      replace h : m < n k := h
      fin_cases k
      · replace h : m < n 0 := h
        by_cases hm : m < N
        · exact .inl (.inl ⟨m, hm, .inl ⟨rfl, rfl⟩⟩)
        by_cases hm : m < N + n 1
        · exact .inl (.inr ⟨N + n 1 - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩)
        by_cases hm : m < 2 * N + n 1
        · exact .inl (.inl ⟨2 * N + n 1 - 1 - m, by omega, .inr ⟨rfl, by omega⟩⟩)
        · exact .inr ⟨m - (2 * N + n 1), by omega, .inr ⟨rfl, by omega⟩⟩
      · replace h : m < n 1 := h
        exact .inl (.inr ⟨n 1 - 1 - m, by omega, .inr ⟨rfl, by omega⟩⟩)
      · exact .inr ⟨m, h, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = (n 1 - n 0 - n 2) / 2 := ⟨_, rfl⟩
    rw [← hN]
    refine (((HasEnds.iUnion fun j ↦ hasEnds_pantsArc
      (isCore_hairpin_right (by linarith [(height_mem j.2).2]) (by linarith [(height_mem j.2).1])
        (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2])
        (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2])
        (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2]))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_left (height_mem j.2).1 (height_mem j.2).2))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_bottom (by linarith [(height_mem j.2).1])
          (by linarith [(height_mem j.2).2])))).congr fun k m ↦ ?_
    rw [mem_union, mem_union, mem_iUnion_pair_iff (f := fun j ↦ n 0 + N + n 2 + j)
      (g := fun j ↦ n 0 + N - 1 - j), mem_iUnion_pair_iff (f := fun j ↦ n 0 - 1 - j)
      (g := fun j ↦ n 0 - 1 - j), mem_iUnion_pair_iff (f := fun j ↦ n 0 + N + n 2 - 1 - j)
      (g := fun j ↦ j)]
    constructor
    · rintro ((⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
        ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> simp only [mem_ofPred_eq] <;> omega
    · intro h
      replace h : m < n k := h
      fin_cases k
      · replace h : m < n 0 := h
        exact .inl (.inr ⟨n 0 - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩)
      · replace h : m < n 1 := h
        by_cases hm : m < n 0
        · exact .inl (.inr ⟨n 0 - 1 - m, by omega, .inr ⟨rfl, by omega⟩⟩)
        by_cases hm : m < n 0 + N
        · exact .inl (.inl ⟨n 0 + N - 1 - m, by omega, .inr ⟨rfl, by omega⟩⟩)
        by_cases hm : m < n 0 + N + n 2
        · exact .inr ⟨n 0 + N + n 2 - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩
        · exact .inl (.inl ⟨m - (n 0 + N + n 2), by omega, .inl ⟨rfl, by omega⟩⟩)
      · exact .inr ⟨m, h, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = (n 2 - n 0 - n 1) / 2 := ⟨_, rfl⟩
    rw [← hN]
    refine (((HasEnds.iUnion fun j ↦ hasEnds_pantsArc
      (isCore_hairpin_left (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2])
        (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2])
        (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2])
        (by linarith [(height_mem j.2).1]) (by linarith [(height_mem j.2).2]))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_bottom (by linarith [(height_mem j.2).1])
          (by linarith [(height_mem j.2).2])))).union
      (HasEnds.iUnion fun j ↦ hasEnds_pantsArc
        (isCore_right (height_mem j.2).1 (height_mem j.2).2))).congr fun k m ↦ ?_
    rw [mem_union, mem_union, mem_iUnion_pair_iff (f := fun j ↦ n 1 + N + n 0 + N - 1 - j)
      (g := fun j ↦ n 1 + j), mem_iUnion_pair_iff (f := fun j ↦ n 1 - 1 - j)
      (g := fun j ↦ j), mem_iUnion_pair_iff (f := fun j ↦ n 1 + N + j) (g := fun j ↦ j)]
    constructor
    · rintro ((⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
        ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) <;> simp only [mem_ofPred_eq] <;> omega
    · intro h
      replace h : m < n k := h
      fin_cases k
      · exact .inr ⟨m, h, .inr ⟨rfl, rfl⟩⟩
      · replace h : m < n 1 := h
        exact .inl (.inr ⟨n 1 - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩)
      · replace h : m < n 2 := h
        by_cases hm : m < n 1
        · exact .inl (.inr ⟨m, hm, .inr ⟨rfl, rfl⟩⟩)
        by_cases hm : m < n 1 + N
        · exact .inl (.inl ⟨m - n 1, by omega, .inr ⟨rfl, by omega⟩⟩)
        by_cases hm : m < n 1 + N + n 0
        · exact .inr ⟨m - (n 1 + N), by omega, .inl ⟨rfl, by omega⟩⟩
        · exact .inl (.inl ⟨n 1 + N + n 0 + N - 1 - m, by omega, .inl ⟨rfl, by omega⟩⟩)

/-! ### The arcs join their ends -/

/-- The inner radius of the collar of the boundary circle `k`. -/
noncomputable abbrev collarRadius (k : Fin 3) : ℝ := ![15 / 4, 5 / 4, 5 / 4] k

/-- The spiral of an arc through the collar of the boundary circle `k`, from the end number `m` to
the point `z` on the inner circle of the collar. -/
theorem joinedIn_collar {k : Fin 3} {m : ℕ} {z : ℂ} (hz : ‖z - pantsCentre k‖ = collarRadius k) :
    JoinedIn ((fun s : ℝ ↦ pantsCircle k
      ((1 - s) * ![4, 1, 1] k + s * ![15 / 4, 5 / 4, 5 / 4] k)
      ((1 - s) * (2 * π * ((m : ℝ) + 1 / 2) / n k) +
        s * toIcoMod two_pi_pos 0 (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k))) ''
          Icc 0 1) (pantsEnd n k m) z := by
  set f : ℝ → ℂ := fun s ↦ pantsCircle k
    ((1 - s) * ![4, 1, 1] k + s * ![15 / 4, 5 / 4, 5 / 4] k)
    ((1 - s) * (2 * π * ((m : ℝ) + 1 / 2) / n k) +
      s * toIcoMod two_pi_pos 0 (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k)) with hf
  have hcont : Continuous f := by
    simp only [hf, pantsCircle]
    fun_prop
  have h0 : f 0 = pantsEnd n k m := by
    simp only [hf, pantsEnd, pantsRadius]
    congr 1 <;> ring
  have h1 : f 1 = z := by
    have hq : toIcoMod two_pi_pos 0 (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k) =
        Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k -
          toIcoDiv two_pi_pos 0 (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k) • (2 * π) :=
      rfl
    simp only [hf, pantsCircle, hq, zsmul_eq_mul]
    set q := toIcoDiv two_pi_pos 0 (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k)
    have he : Complex.exp (((![π / 2, 0, π] k + ((1 - 1) * (2 * π * ((m : ℝ) + 1 / 2) / n k) +
        1 * (Complex.arg (z - ![0, -2, 2] k) - ![π / 2, 0, π] k - q * (2 * π))) : ℝ) : ℂ) *
          Complex.I) = Complex.exp (Complex.arg (z - ![0, -2, 2] k) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨-q, by push_cast; ring⟩
    rw [he, show (1 - 1) * ![4, 1, 1] k + 1 * ![15 / 4, 5 / 4, 5 / 4] k =
      ‖z - ![0, -2, 2] k‖ by rw [hz]; ring, Complex.norm_mul_exp_arg_mul_I]
    ring
  rw [← h0, ← h1]
  exact ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩).image hcont |>.joinedIn
    _ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- An arc joins its two ends. -/
theorem joinedIn_pantsArc {k₁ k₂ : Fin 3} {m₁ m₂ : ℕ} {l : List ℂ} (hl : l ≠ [])
    (h₁ : ‖l.headD 0 - pantsCentre k₁‖ = collarRadius k₁)
    (h₂ : ‖l.getLastD 0 - pantsCentre k₂‖ = collarRadius k₂) :
    JoinedIn (pantsArc n k₁ m₁ l k₂ m₂) (pantsEnd n k₁ m₁) (pantsEnd n k₂ m₂) := by
  have hlen := List.length_pos_iff.2 hl
  have hpath : ∀ i < l.length, JoinedIn ({l.getD 0 0} ∪ ⋃ i : Fin (l.length - 1),
      segment ℝ (l.getD i 0) (l.getD (i + 1) 0)) (l.getD 0 0) (l.getD i 0) := by
    intro i
    induction i with
    | zero => exact fun _ ↦ .refl (.inl rfl)
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      exact (JoinedIn.of_segment_subset Subset.rfl).mono
        ((subset_iUnion (fun i : Fin (l.length - 1) ↦ segment ℝ (l.getD i 0) (l.getD (i + 1) 0))
          ⟨i, by omega⟩).trans subset_union_right)
  have hmid := hpath (l.length - 1) (by omega)
  have hhead : l.getD 0 0 = l.headD 0 := by cases l <;> simp at hl ⊢
  have hlast : l.getD (l.length - 1) 0 = l.getLastD 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  have hc₁ := joinedIn_collar (n := n) (m := m₁) h₁
  have hc₂ := joinedIn_collar (n := n) (m := m₂) h₂
  rw [hhead, hlast] at hmid
  refine ((hc₁.mono ?_).trans (hmid.mono ?_)).trans (hc₂.symm.mono ?_)
  · exact subset_union_left.trans subset_union_left
  · refine union_subset (singleton_subset_iff.2 ?_) (subset_union_right.trans subset_union_left)
    exact .inl (.inl hc₁.target_mem)
  · exact subset_union_right

theorem norm_eq_of_sq {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : z.re ^ 2 + z.im ^ 2 = c ^ 2) : ‖z‖ = c := by
  rw [← Real.sqrt_sq hc, ← h, Complex.norm_def, Complex.normSq_apply, sq, sq]

theorem collarRadius_nonneg (k : Fin 3) : 0 ≤ collarRadius k := by
  fin_cases k <;> norm_num [collarRadius]

theorem joinedIn_left {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (m₁ m₂ : ℕ) :
    JoinedIn (pantsArc n 0 m₁ [⟨-√((15 / 4) ^ 2 - h ^ 2), h⟩, ⟨-2 - √((5 / 4) ^ 2 - h ^ 2), h⟩]
      1 m₂) (pantsEnd n 0 m₁) (pantsEnd n 1 m₂) := by
  refine joinedIn_pantsArc (by simp) (norm_eq_of_sq (collarRadius_nonneg _) ?_)
    (norm_eq_of_sq (collarRadius_nonneg _) ?_)
  · simp [pantsCentre, collarRadius, (sqrt_outer h0 h1).1]
  · have := (sqrt_inner h0 h1).1
    simp [pantsCentre, collarRadius]
    linarith

theorem joinedIn_right {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (m₁ m₂ : ℕ) :
    JoinedIn (pantsArc n 2 m₁ [⟨2 + √((5 / 4) ^ 2 - h ^ 2), h⟩, ⟨√((15 / 4) ^ 2 - h ^ 2), h⟩]
      0 m₂) (pantsEnd n 2 m₁) (pantsEnd n 0 m₂) := by
  refine joinedIn_pantsArc (by simp) (norm_eq_of_sq (collarRadius_nonneg _) ?_)
    (norm_eq_of_sq (collarRadius_nonneg _) ?_)
  · simp [pantsCentre, collarRadius, (sqrt_inner h0 h1).1]
  · simp [pantsCentre, collarRadius, (sqrt_outer h0 h1).1]

theorem joinedIn_bottom {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (m₁ m₂ : ℕ) :
    JoinedIn (pantsArc n 1 m₁ [⟨-2 + √((5 / 4) ^ 2 - h ^ 2), -h⟩, ⟨2 - √((5 / 4) ^ 2 - h ^ 2), -h⟩]
      2 m₂) (pantsEnd n 1 m₁) (pantsEnd n 2 m₂) := by
  refine joinedIn_pantsArc (by simp) (norm_eq_of_sq (collarRadius_nonneg _) ?_)
    (norm_eq_of_sq (collarRadius_nonneg _) ?_)
  · simp [pantsCentre, collarRadius, (sqrt_inner h0 h1).1]
  · simp [pantsCentre, collarRadius, (sqrt_inner h0 h1).1]

/-- When the lengths satisfy the triangle inequalities, the arcs of the canonical diagram join
different boundary circles: the first ends of the circles `0` and `1` with each other, the first
ends of the circle `2` with the last of the circle `1`, and the last of the circles `2` and `0`. -/
theorem joinedIn_pantsDiagram (hn : Even (n 0 + n 1 + n 2)) (h₀ : n 0 ≤ n 1 + n 2)
    (h₁ : n 1 ≤ n 0 + n 2) (h₂ : n 2 ≤ n 0 + n 1) :
    (∀ j, 2 * j + n 2 < n 0 + n 1 →
      JoinedIn (pantsDiagram n) (pantsEnd n 0 j) (pantsEnd n 1 j)) ∧
    (∀ j, 2 * j + n 0 < n 1 + n 2 →
      JoinedIn (pantsDiagram n) (pantsEnd n 2 j) (pantsEnd n 1 (n 1 - 1 - j))) ∧
    ∀ j, 2 * j + n 1 < n 2 + n 0 →
      JoinedIn (pantsDiagram n) (pantsEnd n 2 (n 2 - 1 - j)) (pantsEnd n 0 (n 0 - 1 - j)) := by
  have hodd : ¬ Odd (n 0 + n 1 + n 2) := Nat.not_odd_iff_even.2 hn
  obtain ⟨t, ht⟩ := hn
  unfold pantsDiagram
  dsimp only
  rw [if_neg hodd, if_pos ⟨h₀, h₁, h₂⟩]
  obtain ⟨a₀, ha₀⟩ : ∃ a, a = (n 1 + n 2 - n 0) / 2 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = (n 2 + n 0 - n 1) / 2 := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = (n 0 + n 1 - n 2) / 2 := ⟨_, rfl⟩
  rw [← ha₀, ← ha₁, ← ha₂]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hj' : a₂ - 1 - j < a₂ := by omega
    have he : a₂ - 1 - (a₂ - 1 - j) = j := by omega
    have h := joinedIn_left (n := n) (height_mem hj').1 (height_mem hj').2 (a₂ - 1 - (a₂ - 1 - j))
      (a₂ - 1 - (a₂ - 1 - j))
    rw [he] at h
    refine h.mono fun z hz ↦ .inl (.inl (mem_iUnion.2 ⟨⟨a₂ - 1 - j, hj'⟩, ?_⟩))
    simpa only [he] using hz
  · have hj' : j < a₀ := by omega
    have he : a₂ + a₀ - 1 - j = n 1 - 1 - j := by omega
    refine (joinedIn_bottom (n := n) (height_mem hj').1 (height_mem hj').2 (n 1 - 1 - j)
      j).symm.mono fun z hz ↦ .inl (.inr (mem_iUnion.2 ⟨⟨j, hj'⟩, ?_⟩))
    simpa only [he] using hz
  · have hj' : a₁ - 1 - j < a₁ := by omega
    have he : a₀ + (a₁ - 1 - j) = n 2 - 1 - j := by omega
    have he' : a₂ + (a₁ - 1 - j) = n 0 - 1 - j := by omega
    refine (joinedIn_right (n := n) (height_mem hj').1 (height_mem hj').2 (n 2 - 1 - j)
      (n 0 - 1 - j)).mono fun z hz ↦ .inr (mem_iUnion.2 ⟨⟨a₁ - 1 - j, hj'⟩, ?_⟩)
    simpa only [he, he'] using hz

/-! ### The elementary multicurve of a pair of pants -/

/-- The centre of the boundary circle `k` of the standard pair of pants. -/
noncomputable abbrev standardCentre (k : Fin 3) : ℂ := ![1 / 2, -(1 / 2), 0] k

/-- The radius of the boundary circle `k` of the standard pair of pants. -/
noncomputable abbrev standardRadius (k : Fin 3) : ℝ := ![1 / 4, 1 / 4, 1] k

/-- The push along the collar of a boundary circle turns about its centre. -/
theorem norm_standardPantsCollarPush_sub (N : ℕ) (k : Fin 3) (z : ℂ) :
    ‖standardPantsCollarPush N k z - standardCentre k‖ = ‖z - standardCentre k‖ := by
  rw [standardPantsCollarPush]
  split_ifs with h
  · rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
  · rfl

/-- The push along the collar of a boundary circle moves no point of another boundary circle, and
moves no point to it. -/
theorem standardPantsCollarPush_eq_iff (N : ℕ) {k k' : Fin 3} (hk : k ≠ k') {z w : ℂ}
    (hw : ‖w - standardCentre k'‖ = standardRadius k') :
    standardPantsCollarPush N k z = w ↔ z = w := by
  have hfar : ∀ z : ℂ, ‖z - standardCentre k‖ = ‖w - standardCentre k‖ →
      standardPantsCollarPush N k z = z := by
    intro z hz
    rw [standardPantsCollarPush, if_neg]
    rintro ⟨h0, h1⟩
    rw [hz] at h0 h1
    have h01 : 1 ≤ ‖w - 1 / 2‖ + ‖w - -(1 / 2)‖ := by
      have := norm_sub_le (w - -(1 / 2)) (w - 1 / 2)
      rw [show w - -(1 / 2) - (w - 1 / 2) = (1 : ℂ) by ring, norm_one] at this
      linarith
    have h02 : ‖w - 0‖ ≤ ‖w - 1 / 2‖ + 1 / 2 := by
      have := norm_add_le (w - 1 / 2) (1 / 2)
      simpa using this
    have h12 : ‖w - 0‖ ≤ ‖w - -(1 / 2)‖ + 1 / 2 := by
      have := norm_sub_le (w - -(1 / 2)) (1 / 2)
      simpa using this
    fin_cases k <;> fin_cases k' <;>
      simp [standardCentre, standardRadius] at hk hw h0 h1 h01 h02 h12 <;> linarith
  constructor
  · intro h
    rw [← h, hfar z]
    rw [← h, norm_standardPantsCollarPush_sub]
  · rintro rfl
    exact hfar z rfl

/-- The foot angle of the boundary circle `k` of the standard pair of pants. -/
noncomputable abbrev standardFoot (k : Fin 3) : ℝ := ![π, 0, π / 2] k

theorem standardRadius_pos (k : Fin 3) : 0 < standardRadius k := by
  fin_cases k <;> norm_num [standardRadius]

theorem standardPantsBoundary_eq (k : Fin 3) (θ : ℝ) :
    standardPantsBoundary k (Circle.exp θ) = standardCentre k +
      standardRadius k * Complex.exp ((standardFoot k + θ : ℝ) * Complex.I) := by
  fin_cases k
  · have h : Complex.exp ((π + θ : ℝ) * Complex.I) = -Complex.exp (θ * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
    simp [standardPantsBoundary, standardCentre, standardRadius, standardFoot, -Complex.ofReal_add,
      h, Circle.coe_exp]
    ring
  · simp [standardPantsBoundary, standardCentre, standardRadius, standardFoot, Circle.coe_exp]
    ring
  · have h : Complex.exp ((π / 2 + θ : ℝ) * Complex.I) =
        Complex.I * Complex.exp (θ * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat,
        Complex.exp_pi_div_two_mul_I]
    simp [standardPantsBoundary, standardCentre, standardRadius, standardFoot, -Complex.ofReal_add,
      h, Circle.coe_exp]

theorem norm_standardPantsBoundary_sub (k : Fin 3) (θ : Circle) :
    ‖standardPantsBoundary k θ - standardCentre k‖ = standardRadius k := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective θ
  rw [standardPantsBoundary_eq, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (standardRadius_pos k).le]

theorem markingAngle_sub_mul {N : ℕ} (hN : N ≠ 0) (j q : ℤ) :
    markingAngle N (j - q * N) = markingAngle N j - 2 * π * q := by
  have hNZ : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  rw [markingAngle, markingAngle, Int.sub_mul_emod_self_right, Int.sub_mul_ediv_right _ _ hNZ]
  push_cast; ring

/-- The push along the collar moves the end number `j` of a diagram to the marked point number
`j`. -/
theorem standardPantsCollarPush_boundary {N : ℕ} (hN : N ≠ 0) (k : Fin 3) (j : ℤ) :
    standardPantsCollarPush N k
        (standardPantsBoundary k (Circle.exp (2 * π * ((j : ℝ) + 1 / 2) / N))) =
      standardPantsBoundary k (Circle.exp (markingAngle N j)) := by
  set θ : ℝ := 2 * π * ((j : ℝ) + 1 / 2) / N with hθ
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hr := standardRadius_pos k
  have hsub : standardPantsBoundary k (Circle.exp θ) - standardCentre k =
      standardRadius k * Complex.exp ((standardFoot k + θ : ℝ) * Complex.I) := by
    rw [standardPantsBoundary_eq, add_sub_cancel_left]
  have hnorm := norm_standardPantsBoundary_sub k (Circle.exp θ)
  -- the angle of the point, up to full turns
  obtain ⟨q, hq⟩ : ∃ q : ℤ, Complex.arg (standardPantsBoundary k (Circle.exp θ) -
      standardCentre k) = standardFoot k + θ - q * (2 * π) := by
    rw [hsub, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    refine ⟨toIocDiv two_pi_pos (-π) (standardFoot k + θ), ?_⟩
    rw [toIocMod, zsmul_eq_mul]
  have hα : collarAngle N (standardFoot k + θ - q * (2 * π) - standardFoot k) =
      markingAngle N j - 2 * π * q := by
    have hfl : (N : ℝ) * (standardFoot k + θ - q * (2 * π) - standardFoot k) / (2 * π) - 1 / 2 =
        ((j - q * N : ℤ) : ℝ) := by
      rw [hθ]
      push_cast
      field_simp
      ring
    rw [collarAngle, if_neg hN, hfl, Int.floor_intCast]
    dsimp only
    have h0 : standardFoot k + θ - q * (2 * π) - standardFoot k -
        2 * π * (((j - q * N : ℤ) : ℝ) + 1 / 2) / N = 0 := by
      rw [hθ]
      push_cast
      field_simp
      ring
    rw [h0, markingAngle_sub_mul hN]
    ring
  have hs : ![4, 4, -16] k * (‖standardPantsBoundary k (Circle.exp θ) - standardCentre k‖ /
      standardRadius k - 1) = (0 : ℝ) := by
    rw [hnorm, div_self hr.ne', sub_self, mul_zero]
  rw [standardPantsCollarPush, if_pos (by rw [hs]; exact ⟨le_rfl, zero_le_one⟩), hs, hq, hα, hsub,
    standardPantsBoundary_eq, Circle.coe_exp, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- On the boundary circle `k` only the push along its own collar matters. -/
theorem mem_elementaryPantsMulticurve_iff_exists {m : Fin 3 → ℕ} {k : Fin 3} {w : ℂ}
    (hw : ‖w - standardCentre k‖ = standardRadius k) :
    w ∈ elementaryPantsMulticurve m ↔
      ∃ z ∈ pantsDiagram ![m 2, m 1, m 0], standardPantsCollarPush (m k) k (z / 4) = w := by
  have key : ∀ z, (standardPantsCollarPush (m 0) 0 ∘ standardPantsCollarPush (m 1) 1 ∘
      standardPantsCollarPush (m 2) 2) z = w ↔ standardPantsCollarPush (m k) k z = w := by
    intro z
    simp only [Function.comp_apply]
    fin_cases k
    · constructor
      · intro h
        have h1 : ‖standardPantsCollarPush (m 1) 1 (standardPantsCollarPush (m 2) 2 z) -
            standardCentre 0‖ = standardRadius 0 := by
          rw [← norm_standardPantsCollarPush_sub (m 0), h]; exact hw
        have h2 := (standardPantsCollarPush_eq_iff (m 1) (by decide) h1).1 rfl
        have h3 := (standardPantsCollarPush_eq_iff (m 2) (by decide) h1).1 h2
        rw [h3]; exact h
      · intro h
        have h1 : ‖z - standardCentre 0‖ = standardRadius 0 := by
          rw [← norm_standardPantsCollarPush_sub (m 0) 0 z]
          exact (congrArg (fun x ↦ ‖x - standardCentre 0‖) h).trans hw
        rw [(standardPantsCollarPush_eq_iff (m 2) (by decide) h1).2 rfl,
          (standardPantsCollarPush_eq_iff (m 1) (by decide) h1).2 rfl]
        exact h
    · rw [standardPantsCollarPush_eq_iff (m 0) (by decide) hw]
      constructor
      · intro h
        have h1 : ‖standardPantsCollarPush (m 2) 2 z - standardCentre 1‖ = standardRadius 1 := by
          rw [← norm_standardPantsCollarPush_sub (m 1), h]; exact hw
        rw [(standardPantsCollarPush_eq_iff (m 2) (by decide) h1).1 rfl]; exact h
      · intro h
        have h1 : ‖z - standardCentre 1‖ = standardRadius 1 := by
          rw [← norm_standardPantsCollarPush_sub (m 1) 1 z]
          exact (congrArg (fun x ↦ ‖x - standardCentre 1‖) h).trans hw
        rw [(standardPantsCollarPush_eq_iff (m 2) (by decide) h1).2 rfl]
        exact h
    · rw [standardPantsCollarPush_eq_iff (m 0) (by decide) hw,
        standardPantsCollarPush_eq_iff (m 1) (by decide) hw]
      exact Iff.rfl
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨z, hz, (key _).1 h⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (key _).2 h⟩

/-- The boundary circle `k` of the standard pair of pants is the boundary circle `k.rev` of the
model, scaled by `4`. -/
theorem norm_div_four_sub_eq_iff (k : Fin 3) (z : ℂ) :
    ‖z / 4 - standardCentre k‖ = standardRadius k ↔
      ‖z - pantsCentre k.rev‖ = pantsRadius k.rev := by
  have h : standardCentre k = pantsCentre k.rev / 4 ∧ standardRadius k = pantsRadius k.rev / 4 := by
    fin_cases k <;> norm_num [standardCentre, standardRadius, pantsCentre, pantsRadius, Fin.rev]
  rw [h.1, h.2, ← sub_div, norm_div]
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4, div_left_inj' (by norm_num)]

theorem pantsEnd_div_four (m : Fin 3 → ℕ) (k : Fin 3) (j : ℕ) :
    pantsEnd ![m 2, m 1, m 0] k.rev j / 4 =
      standardPantsBoundary k (Circle.exp (2 * π * (((j : ℤ) : ℝ) + 1 / 2) / m k)) := by
  have hk : (![m 2, m 1, m 0] : Fin 3 → ℕ) k.rev = m k := by fin_cases k <;> rfl
  have hf : (![π / 2, 0, π] : Fin 3 → ℝ) k.rev = standardFoot k := by fin_cases k <;> rfl
  have hc : pantsCentre k.rev / 4 = standardCentre k := by
    fin_cases k <;> norm_num [standardCentre, pantsCentre, Fin.rev]
  have hr : ((pantsRadius k.rev : ℝ) : ℂ) / 4 = (standardRadius k : ℝ) := by
    fin_cases k <;> norm_num [standardRadius, pantsRadius, Fin.rev]
  rw [standardPantsBoundary_eq, pantsEnd, pantsCircle, hk, hf, add_div, hc, mul_div_right_comm, hr,
    Int.cast_natCast]

theorem injective_standardPantsBoundary (k : Fin 3) :
    Function.Injective (standardPantsBoundary k) := by
  intro θ θ' h
  apply Circle.ext
  fin_cases k
  · have h' : (1 / 2 - (θ : ℂ) / 4 : ℂ) = 1 / 2 - (θ' : ℂ) / 4 := h
    linear_combination -4 * h'
  · have h' : (-(1 / 2) + (θ : ℂ) / 4 : ℂ) = -(1 / 2) + (θ' : ℂ) / 4 := h
    linear_combination 4 * h'
  · exact mul_left_cancel₀ Complex.I_ne_zero h

/-- The elementary multicurve of lengths `m` with an even sum ends on the boundary circle `k` of
the pair of pants exactly in the marked points of length `m k`. -/
theorem standardPantsBoundary_mem_elementaryPantsMulticurve_iff {m : Fin 3 → ℕ}
    (hm : Even (m 0 + m 1 + m 2)) (k : Fin 3) (θ : Circle) :
    standardPantsBoundary k θ ∈ elementaryPantsMulticurve m ↔ θ ∈ markingSet (m k) := by
  have hn : Even ((![m 2, m 1, m 0] : Fin 3 → ℕ) 0 + ![m 2, m 1, m 0] 1 + ![m 2, m 1, m 0] 2) := by
    have h : m 2 + m 1 + m 0 = m 0 + m 1 + m 2 := by ring
    show Even (m 2 + m 1 + m 0)
    rwa [h]
  have hk : (![m 2, m 1, m 0] : Fin 3 → ℕ) k.rev = m k := by fin_cases k <;> rfl
  rw [mem_elementaryPantsMulticurve_iff_exists (norm_standardPantsBoundary_sub k θ)]
  constructor
  · rintro ⟨z, hz, h⟩
    have h1 : ‖z / 4 - standardCentre k‖ = standardRadius k := by
      rw [← norm_standardPantsCollarPush_sub (m k), h, norm_standardPantsBoundary_sub]
    obtain ⟨j, hj, rfl⟩ := (hasEnds_pantsDiagram hn k.rev z
      ((norm_div_four_sub_eq_iff k z).1 h1)).1 hz
    replace hj : j < m k := hk ▸ hj
    rw [pantsEnd_div_four, standardPantsCollarPush_boundary (by omega)] at h
    exact ⟨⟨j, hj⟩, injective_standardPantsBoundary k h⟩
  · rintro ⟨j, rfl⟩
    have hj : (j : ℕ) < (![m 2, m 1, m 0] : Fin 3 → ℕ) k.rev := by rw [hk]; exact j.2
    refine ⟨pantsEnd ![m 2, m 1, m 0] k.rev j, (hasEnds_pantsDiagram hn k.rev _ ?_).2
      ⟨j, hj, rfl⟩, ?_⟩
    · exact norm_pantsCircle_sub _ (by fin_cases k <;> norm_num [pantsRadius, Fin.rev]) _
    · rw [pantsEnd_div_four, standardPantsCollarPush_boundary (by omega)]

/-! ### The pieces match along the seams -/

/-- The marked points depend on their number modulo the length only. -/
theorem exists_exp_markingAngle_eq {N : ℕ} (hN : N ≠ 0) (j t : ℤ) :
    ∃ k : Fin N, Circle.exp (markingAngle N (((k : ℕ) : ℤ) + t)) =
      Circle.exp (markingAngle N j) := by
  have hNZ : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h0 := Int.emod_nonneg (j - t) hNZ.ne'
  have h1 := Int.emod_lt_of_pos (j - t) hNZ
  refine ⟨⟨((j - t) % N).toNat, by omega⟩, ?_⟩
  have h2 : ((((j - t) % N).toNat : ℕ) : ℤ) + t = j - (j - t) / N * N := by
    rw [Int.toNat_of_nonneg h0]
    linarith [Int.emod_add_mul_ediv (j - t) N, mul_comm ((j - t) / (N : ℤ)) N]
  simp only [h2, markingAngle_sub_mul hN]
  exact Circle.exp_eq_exp.2 ⟨-((j - t) / N), by push_cast; ring⟩

theorem exp_markingAngle_mem {N : ℕ} (hN : N ≠ 0) (j : ℤ) :
    Circle.exp (markingAngle N j) ∈ markingSet N := by
  obtain ⟨k, hk⟩ := exists_exp_markingAngle_eq hN j 0
  exact ⟨k, by simpa using hk⟩

theorem inv_mem_markingSet_iff {N : ℕ} {θ : Circle} : θ⁻¹ ∈ markingSet N ↔ θ ∈ markingSet N := by
  have h : ∀ θ, θ ∈ markingSet N → θ⁻¹ ∈ markingSet N := by
    rintro _ ⟨j, rfl⟩
    have hN : N ≠ 0 := by have := j.2; omega
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hj := j.2
    have he : ∀ i : ℕ, i < N → markingAngle N i = π / 8 * (2 * (i : ℝ) + 1 - N) / N := by
      intro i hi
      rw [markingAngle, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi),
        Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hi)]
      push_cast; ring
    refine ⟨⟨N - 1 - j, by omega⟩, ?_⟩
    simp only
    rw [← Circle.exp_neg, he _ (by omega), he _ hj, Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  exact ⟨fun hθ ↦ inv_inv θ ▸ h _ hθ, h θ⟩

/-- The elementary multicurve of an annulus ends in the marked points, on both sides. -/
theorem end_mem_elementaryAnnulusMulticurve_iff {N : ℕ} {t : ℤ} {θ : Circle} {s : unitInterval}
    (hs : s = 0 ∨ s = 1) : (θ, s) ∈ elementaryAnnulusMulticurve N t ↔ θ ∈ markingSet N := by
  rw [elementaryAnnulusMulticurve]
  split_ifs with hN
  · subst hN
    have h0 : θ ∉ markingSet 0 := fun ⟨j, _⟩ ↦ j.elim0
    refine iff_of_false ?_ h0
    simp only [mem_iUnion, not_exists]
    rintro k ⟨-, hk⟩
    have hk' : (s : ℝ) = (((k : ℕ) : ℝ) + 1) / (t.toNat + 1) := hk
    obtain ⟨h1, h2⟩ := height_mem k.2
    rcases hs with rfl | rfl
    · rw [← hk'] at h1; simp at h1
    · rw [← hk'] at h2; simp at h2
  · simp only [mem_iUnion, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨k, s', rfl, rfl⟩
      rcases hs with rfl | rfl
      · simpa using exp_markingAngle_mem hN (k : ℕ)
      · simpa using exp_markingAngle_mem hN (((k : ℕ) : ℤ) + t)
    · rintro ⟨j, rfl⟩
      rcases hs with rfl | rfl
      · exact ⟨j, 0, by simp, rfl⟩
      · obtain ⟨k, hk⟩ := exists_exp_markingAngle_eq hN j t
        exact ⟨k, 1, by simpa using hk, rfl⟩

end DehnThurston

namespace PantsGluing

open DehnThurston

variable {G : PantsGluing} {v : (G.Annuli → ℕ) × (G.Annuli → ℤ)}

/-- The pieces of an elementary multicurve match along the seams: a point of a pair of pants or of
an annulus lies on the multicurve exactly when it lies on the piece there. -/
theorem mk_mem_dehnMulticurve_iff (hv : v ∈ G.dehnParameters)
    (x : (Σ _ : G.Pants, standardPants) ⊕ (Σ _ : G.Annuli, Circle × unitInterval)) :
    Quot.mk G.Rel x ∈ G.dehnMulticurve v ↔ Sum.elim
      (fun p ↦ (p.2 : ℂ) ∈ elementaryPantsMulticurve fun k ↦ v.1 (G.glue (p.1, k)).1)
      (fun a ↦ a.2 ∈ elementaryAnnulusMulticurve (v.1 a.1) (v.2 a.1)) x := by
  refine ⟨?_, fun h ↦ ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  have key : ∀ a b, Relation.EqvGen G.Rel a b →
      (Sum.elim (fun p ↦ (p.2 : ℂ) ∈ elementaryPantsMulticurve fun k ↦ v.1 (G.glue (p.1, k)).1)
        (fun a ↦ a.2 ∈ elementaryAnnulusMulticurve (v.1 a.1) (v.2 a.1)) a ↔
      Sum.elim (fun p ↦ (p.2 : ℂ) ∈ elementaryPantsMulticurve fun k ↦ v.1 (G.glue (p.1, k)).1)
        (fun a ↦ a.2 ∈ elementaryAnnulusMulticurve (v.1 a.1) (v.2 a.1)) b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      rcases a with ⟨i, w⟩ | a <;> rcases b with b | ⟨j, q⟩ <;> try exact h.elim
      obtain ⟨k, e, θ, hg, hw, rfl⟩ := h
      simp only [Sum.elim_inl, Sum.elim_inr, hw]
      rw [standardPantsBoundary_mem_elementaryPantsMulticurve_iff (hv.1 i), hg,
        end_mem_elementaryAnnulusMulticurve_iff (by split_ifs <;> simp)]
      split_ifs
      · exact inv_mem_markingSet_iff.symm
      · exact Iff.rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i₁ i₂ => exact i₁.trans i₂
  exact (key _ _ (Quot.eqvGen_exact he)).1 hy

end PantsGluing
