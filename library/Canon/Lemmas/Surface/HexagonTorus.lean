/-
The torus with a hexagonal fundamental domain and one hole, as a quotient of the annulus.
-/
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.HoledTorus
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A torus with one hole as a folded annulus

The torus is the quotient of the plane by the hexagonal lattice, with fundamental domain a regular
hexagon whose opposite sides are glued by translations.  Removing a round open disc about the
centre of the hexagon leaves a surface of genus one with one boundary circle, and radial
projection from the centre presents it as a quotient of the annulus `Circle × [0, 1]`: the circle
`ρ = 0` is the boundary of the hole, the circle `ρ = 1` is folded onto the boundary of the
hexagon, each of its six arcs onto a side, opposite sides being identified.

The main result turns this around: any Hausdorff quotient of the annulus by the same folding is
a surface of type `(1, 1, 0)`.

* `Surface.HexFold`: the folding of the unit circle, in terms of angles.
* `Surface.hexTorus`, `Surface.hexGauge`: the projection of the plane onto the torus `Circle ×
  Circle` with kernel the hexagonal lattice, and the gauge of the hexagon.
* `Surface.hexTorus_eq_cases`, `Surface.exists_hexGauge_le_one_hexTorus_eq`: the closed hexagon is
  a fundamental domain, with identifications on the boundary only, by the six shortest vectors of
  the lattice.
* `Surface.hexModel`, `Surface.hexModel_eq_iff`: the map of the annulus onto the torus with a
  hole, and its fibres.
* `Surface.isOfType_hexHole_compl`: the torus with a hole has type `(1, 1, 0)`.
* `Surface.isOfType_of_hexFold`: a Hausdorff space which is the image of the annulus under a
  continuous map with the fibres of the hexagonal folding has type `(1, 1, 0)`.
-/

noncomputable section

namespace Surface

open Real

/-- The oblique coordinate `x / √3` of the point `x + i y` of the plane. -/
def hexX (p : ℂ) : ℝ := p.re / √3

/-- The square root of three is not zero. -/
theorem sqrt_three_ne_zero : (√3 : ℝ) ≠ 0 := by positivity

/-- The oblique coordinate of the origin. -/
@[simp] theorem hexX_zero : hexX 0 = 0 := by simp [hexX]

/-- The oblique coordinate of a real multiple. -/
theorem hexX_smul (r : ℝ) (p : ℂ) : hexX (r • p) = r * hexX p := by
  simp [hexX, mul_div_assoc]

/-- The oblique coordinate of a difference. -/
theorem hexX_sub (p q : ℂ) : hexX (p - q) = hexX p - hexX q := by
  simp [hexX, sub_div]

/-- The oblique coordinate is continuous. -/
theorem continuous_hexX : Continuous hexX := by
  unfold hexX
  fun_prop

/-- The squared norm in the oblique coordinates. -/
theorem three_mul_hexX_sq_add (p : ℂ) : 3 * hexX p ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.sq_norm, Complex.normSq_apply, hexX, div_pow, h3]
  ring

/-- A point of the plane is determined by its oblique coordinates. -/
theorem ext_hexX {p q : ℂ} (h1 : hexX p = hexX q) (h2 : p.im = q.im) : p = q := by
  refine Complex.ext ?_ h2
  unfold hexX at h1
  field_simp at h1
  exact h1

/-- The gauge of the regular hexagon with inradius one, two of whose sides are parallel to the
real axis: the largest of `|(√3 x + y) / 2|`, `|y|` and `|(√3 x - y) / 2|` at `x + i y`. -/
def hexGauge (p : ℂ) : ℝ :=
  max (|3 * hexX p + p.im| / 2) (max |p.im| (|3 * hexX p - p.im| / 2))

/-- The gauge of the hexagon is continuous. -/
theorem continuous_hexGauge : Continuous hexGauge := by
  unfold hexGauge
  have h := continuous_hexX
  fun_prop

/-- A point has gauge at most `M` when the three linear forms are at most `M` in absolute
value. -/
theorem hexGauge_le_iff {p : ℂ} {M : ℝ} : hexGauge p ≤ M ↔
    |3 * hexX p + p.im| ≤ 2 * M ∧ |p.im| ≤ M ∧ |3 * hexX p - p.im| ≤ 2 * M := by
  unfold hexGauge
  rw [max_le_iff, max_le_iff, div_le_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h2, by linarith⟩

/-- The gauge of the hexagon is non-negative. -/
theorem hexGauge_nonneg (p : ℂ) : 0 ≤ hexGauge p :=
  le_max_of_le_right (le_max_of_le_left (abs_nonneg _))

/-- The gauge of the hexagon is positively homogeneous. -/
theorem hexGauge_smul {r : ℝ} (hr : 0 ≤ r) (p : ℂ) : hexGauge (r • p) = r * hexGauge p := by
  unfold hexGauge
  have h1 : 3 * hexX (r • p) + (r • p).im = r * (3 * hexX p + p.im) := by
    rw [hexX_smul, Complex.smul_im, smul_eq_mul]
    ring
  have h2 : 3 * hexX (r • p) - (r • p).im = r * (3 * hexX p - p.im) := by
    rw [hexX_smul, Complex.smul_im, smul_eq_mul]
    ring
  rw [h1, h2, Complex.smul_im, smul_eq_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr,
    mul_div_assoc, mul_div_assoc, ← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr]

/-- The gauge of the hexagon is at most the Euclidean norm: the hexagon contains the unit
disc. -/
theorem hexGauge_le_norm (p : ℂ) : hexGauge p ≤ ‖p‖ := by
  have h := three_mul_hexX_sq_add p
  rw [hexGauge_le_iff]
  refine ⟨abs_le_of_sq_le_sq ?_ (by positivity), abs_le_of_sq_le_sq ?_ (norm_nonneg _),
    abs_le_of_sq_le_sq ?_ (by positivity)⟩
  · nlinarith [sq_nonneg (hexX p - p.im)]
  · nlinarith [sq_nonneg (hexX p)]
  · nlinarith [sq_nonneg (hexX p + p.im)]

/-- The gauge of the hexagon is positive away from the origin. -/
theorem hexGauge_pos {p : ℂ} (hp : p ≠ 0) : 0 < hexGauge p := by
  refine lt_of_le_of_ne (hexGauge_nonneg p) fun h => hp ?_
  have h' := (hexGauge_le_iff (p := p) (M := 0)).1 h.symm.le
  have h2 : p.im = 0 := abs_nonpos_iff.1 h'.2.1
  have h1 : 3 * hexX p + p.im = 0 := abs_nonpos_iff.1 (by linarith [h'.1])
  exact ext_hexX (by rw [hexX_zero]; linarith) (by rw [h2]; rfl)


/-- The two oblique coordinates whose integer translations generate the hexagonal lattice: the
map `x + i y ↦ (e ^ (2 π i x / √3), e ^ (π i (y - x / √3)))` of the plane onto the torus, whose
fibres are the translates of the lattice spanned by `√3 + i` and `2 i`. -/
def hexTorus (p : ℂ) : Circle × Circle :=
  (Circle.exp (2 * π * hexX p), Circle.exp (π * (p.im - hexX p)))

/-- The map of the plane onto the torus is continuous. -/
theorem continuous_hexTorus : Continuous hexTorus := by
  unfold hexTorus
  have h := continuous_hexX
  exact (Circle.exp.continuous.comp (by fun_prop)).prodMk (Circle.exp.continuous.comp (by fun_prop))

/-- Two points of the plane have the same image in the torus exactly when they differ by a vector
of the hexagonal lattice: their first oblique coordinates differ by an integer `m` and the second
ones by an integer `n`. -/
def HexDiff (p q : ℂ) (m n : ℤ) : Prop :=
  hexX p - hexX q = m ∧ (p.im - hexX p) - (q.im - hexX q) = 2 * n

/-- Two points of the plane have the same image in the torus exactly when they differ by a
vector of the lattice. -/
theorem hexTorus_eq_iff {p q : ℂ} : hexTorus p = hexTorus q ↔ ∃ m n : ℤ, HexDiff p q m n := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  unfold hexTorus HexDiff
  rw [Prod.mk.injEq, Circle.exp_eq_exp, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_, ?_⟩
    · have : 2 * π * (hexX p - hexX q - m) = 0 := by linarith
      have h2 : hexX p - hexX q - m = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (by positivity)
        · exact h
      linarith
    · have : π * (p.im - hexX p - (q.im - hexX q) - 2 * n) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpi
      · linarith
  · rintro ⟨m, n, hm, hn⟩
    refine ⟨⟨m, ?_⟩, ⟨n, ?_⟩⟩
    · have : hexX p = hexX q + m := by linarith
      rw [this]
      ring
    · have : p.im - hexX p = q.im - hexX q + 2 * n := by linarith
      rw [this]
      ring

/-- The six shortest vectors of the hexagonal lattice, in the order of the sides of the hexagon:
`(1, 0)`, `(0, 1)`, `(-1, 1)`, `(-1, 0)`, `(0, -1)`, `(1, -1)` in lattice coordinates, each
obtained from the one before by a sixth of a turn. -/
def hexStep : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | j + 1 => (-(hexStep j).2, (hexStep j).1 + (hexStep j).2)

/-- **The hexagon is a fundamental domain.**  Two distinct points of the closed hexagon with the
same image in the torus lie on its boundary, and differ by one of the six shortest vectors of the
lattice. -/
theorem hexTorus_eq_cases {p q : ℂ} (hp : hexGauge p ≤ 1) (hq : hexGauge q ≤ 1)
    (h : hexTorus p = hexTorus q) :
    p = q ∨ (hexGauge p = 1 ∧ hexGauge q = 1 ∧
      ∃ j < 6, HexDiff p q (hexStep j).1 (hexStep j).2) := by
  obtain ⟨m, n, hm, hn⟩ := hexTorus_eq_iff.1 h
  obtain ⟨hp0, hp1, hp2⟩ := hexGauge_le_iff.1 hp
  obtain ⟨hq0, hq1, hq2⟩ := hexGauge_le_iff.1 hq
  rw [abs_le] at hp0 hp1 hp2 hq0 hq1 hq2
  -- the three bounds on the integers
  have e0 : ((2 * m + n : ℤ) : ℝ) = ((3 * hexX p + p.im) - (3 * hexX q + q.im)) / 2 := by
    push_cast
    linarith
  have e1 : ((m + 2 * n : ℤ) : ℝ) = p.im - q.im := by
    push_cast
    linarith
  have e2 : ((n - m : ℤ) : ℝ) = ((3 * hexX q - q.im) - (3 * hexX p - p.im)) / 2 := by
    push_cast
    linarith
  have b0 : ((2 * m + n : ℤ) : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ ((2 * m + n : ℤ) : ℝ) := by
    rw [e0]; constructor <;> linarith
  have b1 : ((m + 2 * n : ℤ) : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ ((m + 2 * n : ℤ) : ℝ) := by
    rw [e1]; constructor <;> linarith
  have b2 : ((n - m : ℤ) : ℝ) ≤ 2 ∧ (-2 : ℝ) ≤ ((n - m : ℤ) : ℝ) := by
    rw [e2]; constructor <;> linarith
  have c0 : 2 * m + n ≤ 2 ∧ -2 ≤ 2 * m + n := ⟨by exact_mod_cast b0.1, by exact_mod_cast b0.2⟩
  have c1 : m + 2 * n ≤ 2 ∧ -2 ≤ m + 2 * n := ⟨by exact_mod_cast b1.1, by exact_mod_cast b1.2⟩
  have c2 : n - m ≤ 2 ∧ -2 ≤ n - m := ⟨by exact_mod_cast b2.1, by exact_mod_cast b2.2⟩
  have hm1 : -1 ≤ m ∧ m ≤ 1 := by constructor <;> omega
  have hn1 : -1 ≤ n ∧ n ≤ 1 := by constructor <;> omega
  have key : ∀ {r : ℂ}, hexGauge r ≤ 1 →
      (3 * hexX r + r.im = 2 ∨ 3 * hexX r + r.im = -2 ∨ r.im = 1 ∨ r.im = -1 ∨
        3 * hexX r - r.im = 2 ∨ 3 * hexX r - r.im = -2) → hexGauge r = 1 := by
    intro r hr hcase
    refine le_antisymm hr ?_
    unfold hexGauge
    rcases hcase with h | h | h | h | h | h
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_left (by rw [h]; norm_num)
    · exact le_max_of_le_right (le_max_of_le_left (by rw [h]; norm_num))
    · exact le_max_of_le_right (le_max_of_le_left (by rw [h]; norm_num))
    · exact le_max_of_le_right (le_max_of_le_right (by rw [h]; norm_num))
    · exact le_max_of_le_right (le_max_of_le_right (by rw [h]; norm_num))
  obtain ⟨hm1, hm2⟩ := hm1
  obtain ⟨hn1, hn2⟩ := hn1
  interval_cases m <;> interval_cases n
  all_goals first
    | omega
    | (left
       refine ext_hexX ?_ ?_
       · push_cast at hm; linarith
       · push_cast at hm hn; linarith)
    | skip
  all_goals right
  all_goals push_cast at hm hn e0 e1 e2
  · -- (-1, 0)
    refine ⟨key hp (Or.inr (Or.inl (by linarith))), key hq (Or.inl (by linarith)), 3, by norm_num,
      ?_⟩
    simp only [hexStep, HexDiff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · -- (-1, 1)
    refine ⟨key hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))),
      key hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))), 2, by norm_num, ?_⟩
    simp only [hexStep, HexDiff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · -- (0, -1)
    refine ⟨key hp (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))),
      key hq (Or.inr (Or.inr (Or.inl (by linarith)))), 4, by norm_num, ?_⟩
    simp only [hexStep, HexDiff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · -- (0, 1)
    refine ⟨key hp (Or.inr (Or.inr (Or.inl (by linarith)))),
      key hq (Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))), 1, by norm_num, ?_⟩
    simp only [hexStep, HexDiff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · -- (1, -1)
    refine ⟨key hp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by linarith)))))),
      key hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith)))))), 5, by norm_num, ?_⟩
    simp only [hexStep, HexDiff]
    push_cast
    exact ⟨by linarith, by linarith⟩
  · -- (1, 0)
    refine ⟨key hp (Or.inl (by linarith)), key hq (Or.inr (Or.inl (by linarith))), 0, by norm_num,
      ?_⟩
    simp only [hexStep, HexDiff]
    push_cast
    exact ⟨by linarith, by linarith⟩


/-- Every point of the unit square centred at the origin, in lattice coordinates, can be moved
into the closed hexagon by a vector of the lattice. -/
theorem exists_int_hexagon {α β : ℝ} (hα : |α| ≤ 1 / 2) (hβ : |β| ≤ 1 / 2) :
    ∃ m n : ℤ, |2 * (α - m) + (β - n)| ≤ 1 ∧ |(α - m) + 2 * (β - n)| ≤ 1 ∧
      |(β - n) - (α - m)| ≤ 1 := by
  rw [abs_le] at hα hβ
  by_cases h1 : 1 < 2 * α + β
  · by_cases h2 : β ≤ α
    · refine ⟨1, 0, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    · refine ⟨0, 1, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  by_cases h2 : 1 < α + 2 * β
  · refine ⟨0, 1, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  by_cases h3 : 2 * α + β < -1
  · by_cases h4 : α ≤ β
    · refine ⟨-1, 0, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
    · refine ⟨0, -1, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  by_cases h4 : α + 2 * β < -1
  · refine ⟨0, -1, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith
  · refine ⟨0, 0, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> linarith


/-- **The hexagon covers the torus.**  Every point of the torus is the image of a point of the
closed hexagon. -/
theorem exists_hexGauge_le_one_hexTorus_eq (x : Circle × Circle) :
    ∃ p : ℂ, hexGauge p ≤ 1 ∧ hexTorus p = x := by
  have hpi : 0 < π := Real.pi_pos
  have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
  have hα : |Complex.arg (x.1 : ℂ) / (2 * π)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 := Complex.neg_pi_lt_arg (x.1 : ℂ)
    have h2 := Complex.arg_le_pi (x.1 : ℂ)
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  have hβ : |Complex.arg (x.2 : ℂ) / (2 * π)| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 := Complex.neg_pi_lt_arg (x.2 : ℂ)
    have h2 := Complex.arg_le_pi (x.2 : ℂ)
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨m, n, h0, h1, h2⟩ := exists_int_hexagon hα hβ
  set α : ℝ := Complex.arg (x.1 : ℂ) / (2 * π) - m with hαdef
  set β : ℝ := Complex.arg (x.2 : ℂ) / (2 * π) - n with hβdef
  refine ⟨⟨√3 * α, α + 2 * β⟩, ?_, ?_⟩
  · have hX : hexX ⟨√3 * α, α + 2 * β⟩ = α := by
      simp only [hexX]
      field_simp
    rw [hexGauge_le_iff, hX]
    refine ⟨?_, h1, ?_⟩
    · have : 3 * α + (α + 2 * β) = 2 * (2 * α + β) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have : 3 * α - (α + 2 * β) = -(2 * (β - α)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  · have hX : hexX ⟨√3 * α, α + 2 * β⟩ = α := by
      simp only [hexX]
      field_simp
    refine Prod.ext ?_ ?_
    · change Circle.exp (2 * π * hexX ⟨√3 * α, α + 2 * β⟩) = x.1
      rw [hX]
      conv_rhs => rw [← Circle.exp_arg x.1]
      rw [Circle.exp_eq_exp]
      refine ⟨-m, ?_⟩
      rw [hαdef]
      push_cast
      field_simp
      ring
    · change Circle.exp (π * ((⟨√3 * α, α + 2 * β⟩ : ℂ).im - hexX ⟨√3 * α, α + 2 * β⟩)) = x.2
      rw [hX]
      conv_rhs => rw [← Circle.exp_arg x.2]
      rw [Circle.exp_eq_exp]
      refine ⟨-n, ?_⟩
      change π * (α + 2 * β - α) = _
      rw [hβdef]
      push_cast
      field_simp
      ring

/-- The oblique coordinates of the plane, scaled to the periods of `Circle.exp`, as a
homeomorphism onto `ℝ × ℝ`. -/
def hexCoord : ℂ ≃ₜ ℝ × ℝ where
  toFun p := (2 * π * hexX p, π * (p.im - hexX p))
  invFun q := ((√3 * (q.1 / (2 * π)) : ℝ) : ℂ) + ((q.2 / π + q.1 / (2 * π) : ℝ) : ℂ) * Complex.I
  left_inv p := by
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
    apply Complex.ext
    · simp only [hexX, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      field_simp
    · simp only [hexX, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      field_simp
      ring
  right_inv q := by
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
    refine Prod.ext ?_ ?_
    · simp only [hexX, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      field_simp
    · simp only [hexX, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      field_simp
      ring
  continuous_toFun := by
    have h := continuous_hexX
    fun_prop
  continuous_invFun := by fun_prop

/-- The map of the plane onto the torus is open. -/
theorem isOpenMap_hexTorus : IsOpenMap hexTorus := by
  have h : hexTorus = Prod.map Circle.exp Circle.exp ∘ hexCoord := rfl
  rw [h]
  exact (isLocalHomeomorph_circleExp.isOpenMap.prodMap
    isLocalHomeomorph_circleExp.isOpenMap).comp hexCoord.isOpenMap


/-- The equation of the unit circle in the oblique coordinates. -/
theorem three_mul_hexX_sq_add_circle (u : Circle) : 3 * hexX u ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  rw [three_mul_hexX_sq_add, Circle.norm_coe, one_pow]

/-- The gauge of a point of the unit circle is positive. -/
theorem hexGauge_circle_pos (u : Circle) : 0 < hexGauge u := hexGauge_pos (Circle.coe_ne_zero u)

/-- The gauge of a point of the unit circle is at most one. -/
theorem hexGauge_circle_le_one (u : Circle) : hexGauge u ≤ 1 := by
  have h := hexGauge_le_norm (u : ℂ)
  rwa [Circle.norm_coe] at h

/-- The point of the boundary of the hexagon in the direction `u`. -/
def hexEdge (u : Circle) : ℂ := (1 / hexGauge u) • (u : ℂ)

/-- The oblique coordinate of the boundary point of the hexagon in the direction `u`. -/
theorem hexX_hexEdge (u : Circle) : hexX (hexEdge u) = hexX u / hexGauge u := by
  rw [hexEdge, hexX_smul]
  ring

/-- The imaginary part of the boundary point of the hexagon in the direction `u`. -/
theorem im_hexEdge (u : Circle) : (hexEdge u).im = (u : ℂ).im / hexGauge u := by
  rw [hexEdge, Complex.smul_im, smul_eq_mul]
  ring

/-- The boundary point of the hexagon in the direction `u` has gauge one. -/
theorem hexGauge_hexEdge (u : Circle) : hexGauge (hexEdge u) = 1 := by
  have h := hexGauge_circle_pos u
  rw [hexEdge, hexGauge_smul (by positivity), one_div, inv_mul_cancel₀ h.ne']

/-- Distinct directions give distinct boundary points of the hexagon. -/
theorem hexEdge_injective : Function.Injective hexEdge := by
  intro v w h
  have hv := hexGauge_circle_pos v
  have hw := hexGauge_circle_pos w
  have hn : 1 / hexGauge v = 1 / hexGauge w := by
    have h1 := congrArg (fun z : ℂ => ‖z‖) h
    simp only [hexEdge, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs] at h1
    rwa [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h1
  apply Circle.ext
  unfold hexEdge at h
  rw [hn] at h
  exact smul_right_injective ℂ (by positivity : (1 / hexGauge w) ≠ 0) h

/-- The sixth of a turn `e ^ (i π / 3)`. -/
def hexRot : Circle := Circle.exp (π / 3)

/-- The real part of `e ^ (i π / 3)`. -/
theorem coe_hexRot_re : (hexRot : ℂ).re = 1 / 2 := by
  rw [hexRot, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

/-- The imaginary part of `e ^ (i π / 3)`. -/
theorem coe_hexRot_im : (hexRot : ℂ).im = √3 / 2 := by
  rw [hexRot, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

/-- The oblique coordinate of a point turned by a sixth of a turn. -/
theorem hexX_hexRot_mul (p : ℂ) : hexX (hexRot * p) = (hexX p - p.im) / 2 := by
  have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
  rw [hexX, Complex.mul_re, coe_hexRot_re, coe_hexRot_im, hexX]
  field_simp

/-- The imaginary part of a point turned by a sixth of a turn. -/
theorem im_hexRot_mul (p : ℂ) : ((hexRot : ℂ) * p).im = (3 * hexX p + p.im) / 2 := by
  have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
  have h3' : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.mul_im, coe_hexRot_re, coe_hexRot_im, hexX]
  field_simp
  linear_combination p.re * h3'

/-- The gauge of the hexagon is invariant under the sixth of a turn. -/
theorem hexGauge_hexRot_mul (p : ℂ) : hexGauge (hexRot * p) = hexGauge p := by
  unfold hexGauge
  rw [hexX_hexRot_mul, im_hexRot_mul]
  have e1 : 3 * ((hexX p - p.im) / 2) + (3 * hexX p + p.im) / 2 = 3 * hexX p - p.im := by ring
  have e2 : 3 * ((hexX p - p.im) / 2) - (3 * hexX p + p.im) / 2 = -(2 * p.im) := by ring
  have e3 : |(3 * hexX p + p.im) / 2| = |3 * hexX p + p.im| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have e4 : |-(2 * p.im)| / 2 = |p.im| := by
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [e1, e2, e3, e4, max_left_comm, max_comm (|3 * hexX p - p.im| / 2)]

/-- Turning the direction by a sixth of a turn turns the boundary point of the hexagon. -/
theorem hexEdge_hexRot_mul (u : Circle) : hexEdge (hexRot * u) = hexRot * hexEdge u := by
  rw [hexEdge, hexEdge, Circle.coe_mul, hexGauge_hexRot_mul, Complex.real_smul, Complex.real_smul]
  ring

/-- Rotating two points by a sixth of a turn rotates their lattice difference. -/
theorem hexDiff_hexRot_mul_iff {p q : ℂ} {m n : ℤ} :
    HexDiff (hexRot * p) (hexRot * q) (-n) (m + n) ↔ HexDiff p q m n := by
  unfold HexDiff
  rw [hexX_hexRot_mul, hexX_hexRot_mul, im_hexRot_mul, im_hexRot_mul]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩


/-- The reflection of the unit circle in the line through `e ^ (2 π i / 3)`: the map
`u ↦ e ^ (4 π i / 3) / u`. -/
def hexRefl (u : Circle) : Circle := Circle.exp (4 * (π / 3)) * u⁻¹

/-- The real part of `e ^ (4 π i / 3)`. -/
theorem coe_exp_four_pi_div_three_re : (Circle.exp (4 * (π / 3)) : ℂ).re = -(1 / 2) := by
  have h : 4 * (π / 3) = π / 3 + π := by ring
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h, Real.cos_add_pi, Real.cos_pi_div_three]

/-- The imaginary part of `e ^ (4 π i / 3)`. -/
theorem coe_exp_four_pi_div_three_im : (Circle.exp (4 * (π / 3)) : ℂ).im = -(√3 / 2) := by
  have h : 4 * (π / 3) = π / 3 + π := by ring
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, h, Real.sin_add_pi, Real.sin_pi_div_three]

/-- The oblique coordinate of the mirror image of a point of the unit circle. -/
theorem hexX_hexRefl (u : Circle) : hexX (hexRefl u) = -(hexX u + (u : ℂ).im) / 2 := by
  have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
  rw [hexX, hexRefl, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re,
    coe_exp_four_pi_div_three_re, coe_exp_four_pi_div_three_im, Complex.conj_re, Complex.conj_im,
    hexX]
  field_simp
  ring

/-- The imaginary part of the mirror image of a point of the unit circle. -/
theorem im_hexRefl (u : Circle) :
    (hexRefl u : ℂ).im = ((u : ℂ).im - 3 * hexX u) / 2 := by
  have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
  have h3' : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hexRefl, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im,
    coe_exp_four_pi_div_three_re, coe_exp_four_pi_div_three_im, Complex.conj_re, Complex.conj_im,
    hexX]
  field_simp
  linear_combination (-(u : ℂ).re) * h3'

/-- On the arc of the unit circle between `1` and `e ^ (i π / 3)` the gauge is the linear form
`(√3 x + y) / 2`. -/
theorem hexGauge_of_sector {u : Circle} (h1 : 0 ≤ (u : ℂ).im)
    (h2 : 0 ≤ 3 * hexX u - (u : ℂ).im) : hexGauge u = (3 * hexX u + (u : ℂ).im) / 2 := by
  unfold hexGauge
  rw [abs_of_nonneg (by linarith), abs_of_nonneg h1, abs_of_nonneg h2]
  exact max_eq_left (max_le (by linarith) (by linarith))

/-- The reflection preserves the gauge on the arc between `1` and `e ^ (i π / 3)`. -/
theorem hexGauge_hexRefl_of_sector {u : Circle} (h1 : 0 ≤ (u : ℂ).im)
    (h2 : 0 ≤ 3 * hexX u - (u : ℂ).im) :
    hexGauge (hexRefl u) = (3 * hexX u + (u : ℂ).im) / 2 := by
  unfold hexGauge
  rw [hexX_hexRefl, im_hexRefl]
  have e1 : 3 * (-(hexX u + (u : ℂ).im) / 2) + ((u : ℂ).im - 3 * hexX u) / 2 =
      -(3 * hexX u + (u : ℂ).im) := by ring
  have e2 : 3 * (-(hexX u + (u : ℂ).im) / 2) - ((u : ℂ).im - 3 * hexX u) / 2 =
      -(2 * (u : ℂ).im) := by ring
  have e3 : ((u : ℂ).im - 3 * hexX u) / 2 = -((3 * hexX u - (u : ℂ).im) / 2) := by ring
  rw [e1, e2, e3, abs_neg, abs_neg, abs_neg, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact max_eq_left (max_le (by linarith) (by linarith))

/-- A point of the side of the hexagon over the arc between `1` and `e ^ (i π / 3)` and its
mirror image on the opposite side differ by the lattice vector `(1, 0)`. -/
theorem hexDiff_hexEdge_hexRefl {u : Circle} (h1 : 0 ≤ (u : ℂ).im)
    (h2 : 0 ≤ 3 * hexX u - (u : ℂ).im) : HexDiff (hexEdge u) (hexEdge (hexRefl u)) 1 0 := by
  have hc := hexGauge_circle_pos u
  have hg := hexGauge_of_sector h1 h2
  unfold HexDiff
  rw [hexX_hexEdge, hexX_hexEdge, im_hexEdge, im_hexEdge, hexGauge_hexRefl_of_sector h1 h2, ← hg,
    hexX_hexRefl, im_hexRefl]
  push_cast
  constructor
  · field_simp
    rw [hg]
    ring
  · field_simp
    ring

/-- If the boundary points of the hexagon in the directions `u` and `v` differ by the lattice
vector `(1, 0)`, then `u` lies on the arc between `1` and `e ^ (i π / 3)`. -/
theorem sector_of_hexDiff {u v : Circle} (h : HexDiff (hexEdge u) (hexEdge v) 1 0) :
    0 ≤ (u : ℂ).im ∧ 0 ≤ 3 * hexX u - (u : ℂ).im := by
  have hc := hexGauge_circle_pos u
  obtain ⟨hx, hy⟩ := h
  push_cast at hx hy
  obtain ⟨-, q1, q2⟩ := (hexGauge_le_iff (p := hexEdge v) (M := 1)).1 (hexGauge_hexEdge v).le
  rw [abs_le] at q1 q2
  have a1 : 0 ≤ (hexEdge u).im := by linarith
  have a2 : 0 ≤ 3 * hexX (hexEdge u) - (hexEdge u).im := by linarith
  rw [im_hexEdge] at a1
  rw [hexX_hexEdge, im_hexEdge] at a2
  constructor
  · have := mul_nonneg a1 hc.le
    rwa [div_mul_cancel₀ _ hc.ne'] at this
  · have := mul_nonneg a2 hc.le
    have e : (3 * (hexX u / hexGauge u) - (u : ℂ).im / hexGauge u) * hexGauge u =
        3 * hexX u - (u : ℂ).im := by
      field_simp
    rwa [e] at this

/-- If the boundary points of the hexagon in the directions `u` and `v` differ by the lattice
vector `(1, 0)`, then `v` is the mirror image of `u`. -/
theorem eq_hexRefl_of_hexDiff {u v : Circle} (h : HexDiff (hexEdge u) (hexEdge v) 1 0) :
    v = hexRefl u := by
  obtain ⟨h1, h2⟩ := sector_of_hexDiff h
  have h' := hexDiff_hexEdge_hexRefl h1 h2
  refine hexEdge_injective (ext_hexX ?_ ?_)
  · have a := h.1
    have b := h'.1
    linarith
  · have a := h.1
    have b := h'.1
    have c := h.2
    have d := h'.2
    linarith

/-- The arc of the unit circle between `1` and `e ^ (i π / 3)`, by inequalities and by the
angle. -/
theorem sector_iff_exists_exp (u : Circle) :
    (0 ≤ (u : ℂ).im ∧ 0 ≤ 3 * hexX u - (u : ℂ).im) ↔
      ∃ t ∈ Set.Icc (0 : ℝ) (π / 3), u = Circle.exp t := by
  have h3 : (√3 : ℝ) ≠ 0 := sqrt_three_ne_zero
  have h3' : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi := Real.pi_pos
  have key : ∀ t : ℝ, 3 * hexX (Circle.exp t) - (Circle.exp t : ℂ).im =
      2 * Real.sin (π / 3 - t) := by
    intro t
    rw [hexX, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]
    field_simp
    linear_combination (-Real.cos t) * h3'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Complex.arg (u : ℂ), ⟨Complex.arg_nonneg_iff.2 h1, ?_⟩, (Circle.exp_arg u).symm⟩
    by_contra hlt
    rw [not_le] at hlt
    have hle := Complex.arg_le_pi (u : ℂ)
    have hneg : Real.sin (π / 3 - Complex.arg (u : ℂ)) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hk := key (Complex.arg (u : ℂ))
    rw [Circle.exp_arg] at hk
    linarith
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
    · rw [key]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π / 3 - t) (by linarith) (by linarith)
      linarith


/-- **The hexagonal folding of the circle.**  Cut the unit circle into the six arcs between
consecutive sixth roots of unity.  The point at the angle `t` from the start of the arc `k` is
folded onto the point at the angle `t` before the end of the opposite arc `k + 3`: the relation
which glues the opposite sides of a hexagon by translations. -/
def HexFold (u v : Circle) : Prop :=
  ∃ k : ℤ, ∃ t ∈ Set.Icc (0 : ℝ) (π / 3),
    u = Circle.exp (k * (π / 3) + t) ∧ v = Circle.exp ((k + 4) * (π / 3) - t)

/-- Adding `π / 3` to the angle turns a point of the unit circle by a sixth of a turn. -/
theorem exp_add_pi_div_three (x : ℝ) : Circle.exp (x + π / 3) = hexRot * Circle.exp x := by
  rw [hexRot, ← Circle.exp_add, add_comm]

/-- The boundary points of the hexagon in two directions which are folded onto each other differ
by a vector of the lattice. -/
theorem exists_hexDiff_of_fold (k : ℤ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (π / 3)) :
    ∃ m n : ℤ, HexDiff (hexEdge (Circle.exp (k * (π / 3) + t)))
      (hexEdge (Circle.exp ((k + 4) * (π / 3) - t))) m n := by
  induction k using Int.induction_on with
  | zero =>
    obtain ⟨h1, h2⟩ := (sector_iff_exists_exp (Circle.exp t)).2 ⟨t, ht, rfl⟩
    refine ⟨1, 0, ?_⟩
    have e1 : ((0 : ℤ) : ℝ) * (π / 3) + t = t := by push_cast; ring
    have e2 : Circle.exp ((((0 : ℤ) : ℝ) + 4) * (π / 3) - t) = hexRefl (Circle.exp t) := by
      rw [hexRefl, ← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    exact hexDiff_hexEdge_hexRefl h1 h2
  | succ k ih =>
    obtain ⟨m, n, h⟩ := ih
    refine ⟨-n, m + n, ?_⟩
    have e1 : Circle.exp (((k + 1 : ℤ) : ℝ) * (π / 3) + t) =
        hexRot * Circle.exp ((k : ℝ) * (π / 3) + t) := by
      rw [← exp_add_pi_div_three]
      congr 1
      push_cast
      ring
    have e2 : Circle.exp ((((k + 1 : ℤ) : ℝ) + 4) * (π / 3) - t) =
        hexRot * Circle.exp (((k : ℝ) + 4) * (π / 3) - t) := by
      rw [← exp_add_pi_div_three]
      congr 1
      push_cast
      ring
    rw [e1, e2, hexEdge_hexRot_mul, hexEdge_hexRot_mul, hexDiff_hexRot_mul_iff]
    exact_mod_cast h
  | pred k ih =>
    obtain ⟨m, n, h⟩ := ih
    refine ⟨m + n, -m, ?_⟩
    have e1 : Circle.exp (((-(k : ℤ) : ℤ) : ℝ) * (π / 3) + t) =
        hexRot * Circle.exp (((-(k : ℤ) - 1 : ℤ) : ℝ) * (π / 3) + t) := by
      rw [← exp_add_pi_div_three]
      congr 1
      push_cast
      ring
    have e2 : Circle.exp ((((-(k : ℤ) : ℤ) : ℝ) + 4) * (π / 3) - t) =
        hexRot * Circle.exp ((((-(k : ℤ) - 1 : ℤ) : ℝ) + 4) * (π / 3) - t) := by
      rw [← exp_add_pi_div_three]
      congr 1
      push_cast
      ring
    rw [e1, e2, hexEdge_hexRot_mul, hexEdge_hexRot_mul] at h
    have h' : HexDiff (hexRot * hexEdge (Circle.exp (((-(k : ℤ) - 1 : ℤ) : ℝ) * (π / 3) + t)))
        (hexRot * hexEdge (Circle.exp ((((-(k : ℤ) - 1 : ℤ) : ℝ) + 4) * (π / 3) - t)))
        (-(-m)) ((m + n) + (-m)) := by
      rw [neg_neg, add_neg_cancel_comm]
      exact h
    exact hexDiff_hexRot_mul_iff.1 h'

/-- If the boundary points of the hexagon in the directions `u` and `v` differ by the `j`-th of
the six shortest lattice vectors, then `u` lies on the arc `j` and `v` is its folded image. -/
theorem exists_fold_of_hexDiff (j : ℕ) {u v : Circle}
    (h : HexDiff (hexEdge u) (hexEdge v) (hexStep j).1 (hexStep j).2) :
    ∃ t ∈ Set.Icc (0 : ℝ) (π / 3), u = Circle.exp ((j : ℤ) * (π / 3) + t) ∧
      v = Circle.exp (((j : ℤ) + 4) * (π / 3) - t) := by
  induction j generalizing u v with
  | zero =>
    have h' : HexDiff (hexEdge u) (hexEdge v) 1 0 := h
    obtain ⟨t, ht, rfl⟩ := (sector_iff_exists_exp u).1 (sector_of_hexDiff h')
    refine ⟨t, ht, ?_, ?_⟩
    · congr 1
      push_cast
      ring
    · rw [eq_hexRefl_of_hexDiff h', hexRefl, ← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      push_cast
      ring
  | succ j ih =>
    have hu : u = hexRot * (hexRot⁻¹ * u) := by rw [mul_inv_cancel_left]
    have hv : v = hexRot * (hexRot⁻¹ * v) := by rw [mul_inv_cancel_left]
    have h' : HexDiff (hexRot * hexEdge (hexRot⁻¹ * u)) (hexRot * hexEdge (hexRot⁻¹ * v))
        (-(hexStep j).2) ((hexStep j).1 + (hexStep j).2) := by
      rw [← hexEdge_hexRot_mul, ← hexEdge_hexRot_mul, ← hu, ← hv]
      exact h
    obtain ⟨t, ht, h1, h2⟩ := ih (hexDiff_hexRot_mul_iff.1 h')
    refine ⟨t, ht, ?_, ?_⟩
    · rw [hu, h1, ← exp_add_pi_div_three]
      congr 1
      push_cast
      ring
    · rw [hv, h2, ← exp_add_pi_div_three]
      congr 1
      push_cast
      ring


/-- The radius `(1 - ρ) / 2 + ρ / N(u)` at which the annulus map puts the point `(u, ρ)`: it
grows from `1 / 2` to the distance `1 / N(u)` of the boundary of the hexagon. -/
def hexRadius (a : Circle × unitInterval) : ℝ :=
  (1 - (a.2 : ℝ)) / 2 + (a.2 : ℝ) / hexGauge a.1

/-- The annulus map puts every point at distance at least `1 / 2` from the origin. -/
theorem half_le_hexRadius (a : Circle × unitInterval) : 1 / 2 ≤ hexRadius a := by
  have hN := hexGauge_circle_pos a.1
  have hN1 := hexGauge_circle_le_one a.1
  have h0 : 0 ≤ (a.2 : ℝ) := a.2.2.1
  have h1 : (a.2 : ℝ) ≤ 1 := a.2.2.2
  have h2 : (a.2 : ℝ) ≤ (a.2 : ℝ) / hexGauge a.1 := by
    rw [le_div_iff₀ hN]
    nlinarith
  unfold hexRadius
  linarith

/-- The map of the annulus `Circle × [0, 1]` onto the closed hexagon minus the open disc of
radius `1 / 2`: radial in each direction `u`, from the circle of radius `1 / 2` at `ρ = 0` to the
boundary of the hexagon at `ρ = 1`. -/
def hexAnnulus (a : Circle × unitInterval) : ℂ := hexRadius a • (a.1 : ℂ)

/-- The distance from the origin of a point of the image of the annulus map. -/
theorem norm_hexAnnulus (a : Circle × unitInterval) : ‖hexAnnulus a‖ = hexRadius a := by
  have h := half_le_hexRadius a
  rw [hexAnnulus, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]

/-- The gauge of a point of the image of the annulus map. -/
theorem hexGauge_hexAnnulus (a : Circle × unitInterval) :
    hexGauge (hexAnnulus a) = (1 - (a.2 : ℝ)) * hexGauge a.1 / 2 + (a.2 : ℝ) := by
  have h := half_le_hexRadius a
  have hN := hexGauge_circle_pos a.1
  rw [hexAnnulus, hexGauge_smul (by linarith), hexRadius]
  field_simp

/-- The annulus map takes its values in the closed hexagon. -/
theorem hexGauge_hexAnnulus_le_one (a : Circle × unitInterval) :
    hexGauge (hexAnnulus a) ≤ 1 := by
  have hN1 := hexGauge_circle_le_one a.1
  have h0 : 0 ≤ (a.2 : ℝ) := a.2.2.1
  have h1 : (a.2 : ℝ) ≤ 1 := a.2.2.2
  rw [hexGauge_hexAnnulus]
  nlinarith

/-- The annulus map sends exactly the circle `ρ = 1` to the boundary of the hexagon. -/
theorem hexGauge_hexAnnulus_eq_one_iff (a : Circle × unitInterval) :
    hexGauge (hexAnnulus a) = 1 ↔ a.2 = 1 := by
  have hN1 := hexGauge_circle_le_one a.1
  have hN := hexGauge_circle_pos a.1
  have h1 : (a.2 : ℝ) ≤ 1 := a.2.2.2
  rw [hexGauge_hexAnnulus]
  constructor
  · intro h
    apply Subtype.ext
    change (a.2 : ℝ) = 1
    by_contra hne
    have hlt : (a.2 : ℝ) < 1 := lt_of_le_of_ne h1 hne
    nlinarith
  · intro h
    have h' : (a.2 : ℝ) = 1 := congrArg Subtype.val h
    rw [h']
    ring

/-- On the circle `ρ = 1` the annulus map is the boundary point of the hexagon in the direction
`u`. -/
theorem hexAnnulus_of_eq_one {a : Circle × unitInterval} (h : a.2 = 1) :
    hexAnnulus a = hexEdge a.1 := by
  have h' : (a.2 : ℝ) = 1 := congrArg Subtype.val h
  rw [hexAnnulus, hexRadius, hexEdge, h']
  norm_num

/-- The annulus map is injective. -/
theorem hexAnnulus_injective : Function.Injective hexAnnulus := by
  intro a b h
  have ha := half_le_hexRadius a
  have hb := half_le_hexRadius b
  have hr : hexRadius a = hexRadius b := by
    rw [← norm_hexAnnulus, ← norm_hexAnnulus, h]
  have hu : a.1 = b.1 := by
    apply Circle.ext
    unfold hexAnnulus at h
    rw [hr] at h
    exact smul_right_injective ℂ (by linarith : hexRadius b ≠ 0) h
  refine Prod.ext hu (Subtype.ext ?_)
  have hN := hexGauge_circle_pos b.1
  have hN1 := hexGauge_circle_le_one b.1
  unfold hexRadius at hr
  rw [hu] at hr
  have h2 : ((a.2 : ℝ) - (b.2 : ℝ)) * (1 / hexGauge b.1 - 1 / 2) = 0 := by
    field_simp at hr ⊢
    linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exfalso
    have : 1 ≤ 1 / hexGauge b.1 := by
      rw [le_div_iff₀ hN]
      linarith
    linarith

/-- The annulus map is continuous. -/
theorem continuous_hexAnnulus : Continuous hexAnnulus := by
  unfold hexAnnulus hexRadius
  have h1 : Continuous fun a : Circle × unitInterval => hexGauge a.1 :=
    continuous_hexGauge.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun a : Circle × unitInterval => (a.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h3 : Continuous fun a : Circle × unitInterval => (a.1 : ℂ) :=
    continuous_subtype_val.comp continuous_fst
  exact (((continuous_const.sub h2).div_const 2).add
    (h2.div h1 fun a => (hexGauge_circle_pos a.1).ne')).smul h3

/-- The annulus map covers the closed hexagon minus the open disc of radius `1 / 2`. -/
theorem exists_hexAnnulus_eq {p : ℂ} (h1 : 1 / 2 ≤ ‖p‖) (h2 : hexGauge p ≤ 1) :
    ∃ a, hexAnnulus a = p := by
  have hp : 0 < ‖p‖ := by linarith
  have hp0 : p ≠ 0 := norm_pos_iff.1 hp
  set u : Circle := ⟨(1 / ‖p‖) • p, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
      inv_mul_cancel₀ hp.ne'])⟩ with hu
  have hucoe : (u : ℂ) = (1 / ‖p‖) • p := rfl
  have hN := hexGauge_circle_pos u
  have hN1 := hexGauge_circle_le_one u
  have hNp : hexGauge p = ‖p‖ * hexGauge u := by
    rw [hucoe, hexGauge_smul (by positivity)]
    field_simp
  have hle : ‖p‖ ≤ 1 / hexGauge u := by
    rw [le_div_iff₀ hN, ← hNp]
    exact h2
  have hone : 1 ≤ 1 / hexGauge u := by
    rw [le_div_iff₀ hN]
    linarith
  have hden : 0 < 1 / hexGauge u - 1 / 2 := by linarith
  set ρ : ℝ := (‖p‖ - 1 / 2) / (1 / hexGauge u - 1 / 2) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hden.le
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hden]
    linarith
  refine ⟨(u, ⟨ρ, hρ0, hρ1⟩), ?_⟩
  have hr : hexRadius (u, ⟨ρ, hρ0, hρ1⟩) = ‖p‖ := by
    unfold hexRadius
    change (1 - ρ) / 2 + ρ / hexGauge u = ‖p‖
    have : ρ * (1 / hexGauge u - 1 / 2) = ‖p‖ - 1 / 2 := by
      rw [hρ, div_mul_cancel₀ _ hden.ne']
    have e : ρ / hexGauge u = ρ * (1 / hexGauge u) := by ring
    rw [e]
    linarith
  rw [hexAnnulus, hr]
  change ‖p‖ • ((1 / ‖p‖) • p) = p
  rw [smul_smul, mul_one_div_cancel hp.ne', one_smul]


/-- The hole of the model: the image in the torus of the open disc of radius `1 / 2`. -/
def hexHole : Set (Circle × Circle) := hexTorus '' Metric.ball 0 (1 / 2)

/-- The image of the annulus in the torus misses the hole. -/
theorem hexTorus_hexAnnulus_not_mem (a : Circle × unitInterval) :
    hexTorus (hexAnnulus a) ∉ hexHole := by
  rintro ⟨q, hq, hqa⟩
  have hq' : ‖q‖ < 1 / 2 := mem_ball_zero_iff.1 hq
  have hgq : hexGauge q < 1 := lt_of_le_of_lt (hexGauge_le_norm q) (by linarith)
  rcases hexTorus_eq_cases hgq.le (hexGauge_hexAnnulus_le_one a) hqa with h | ⟨h, -, -⟩
  · have := half_le_hexRadius a
    rw [← norm_hexAnnulus, ← h] at this
    linarith
  · linarith

/-- The map of the annulus `Circle × [0, 1]` onto the torus with a hole: the annulus map into the
hexagon followed by the projection of the plane onto the torus. -/
def hexModel (a : Circle × unitInterval) : ↥(hexHoleᶜ) :=
  ⟨hexTorus (hexAnnulus a), hexTorus_hexAnnulus_not_mem a⟩

/-- The map of the annulus onto the torus with a hole is continuous. -/
theorem continuous_hexModel : Continuous hexModel :=
  Continuous.subtype_mk (continuous_hexTorus.comp continuous_hexAnnulus) _

/-- The map of the annulus onto the torus with a hole is surjective. -/
theorem surjective_hexModel : Function.Surjective hexModel := by
  rintro ⟨x, hx⟩
  obtain ⟨p, hp, rfl⟩ := exists_hexGauge_le_one_hexTorus_eq x
  have h1 : 1 / 2 ≤ ‖p‖ := by
    by_contra h
    rw [not_le] at h
    exact hx ⟨p, mem_ball_zero_iff.2 h, rfl⟩
  obtain ⟨a, rfl⟩ := exists_hexAnnulus_eq h1 hp
  exact ⟨a, rfl⟩

/-- The map of the annulus onto the torus with a hole identifies exactly the points of the circle
`ρ = 1` which are folded onto each other. -/
theorem hexModel_eq_iff (a b : Circle × unitInterval) :
    hexModel a = hexModel b ↔ a = b ∨ (a.2 = 1 ∧ b.2 = 1 ∧ HexFold a.1 b.1) := by
  constructor
  · intro h
    have h' : hexTorus (hexAnnulus a) = hexTorus (hexAnnulus b) := congrArg Subtype.val h
    rcases hexTorus_eq_cases (hexGauge_hexAnnulus_le_one a) (hexGauge_hexAnnulus_le_one b) h'
      with h1 | ⟨ha, hb, j, -, hd⟩
    · exact Or.inl (hexAnnulus_injective h1)
    · have ha1 := (hexGauge_hexAnnulus_eq_one_iff a).1 ha
      have hb1 := (hexGauge_hexAnnulus_eq_one_iff b).1 hb
      rw [hexAnnulus_of_eq_one ha1, hexAnnulus_of_eq_one hb1] at hd
      obtain ⟨t, ht, hu, hv⟩ := exists_fold_of_hexDiff j hd
      exact Or.inr ⟨ha1, hb1, (j : ℤ), t, ht, hu, hv⟩
  · rintro (rfl | ⟨ha1, hb1, k, t, ht, hu, hv⟩)
    · rfl
    · apply Subtype.ext
      change hexTorus (hexAnnulus a) = hexTorus (hexAnnulus b)
      rw [hexAnnulus_of_eq_one ha1, hexAnnulus_of_eq_one hb1, hu, hv]
      exact hexTorus_eq_iff.2 (exists_hexDiff_of_fold k ht)

/-- A parametrization of a neighbourhood of the closed hole by the plane, which carries the open
unit disc onto the hole. -/
def hexDisc (v : EuclideanSpace ℝ (Fin 2)) : Circle × Circle :=
  hexTorus ((1 / 2 : ℝ) • Complex.orthonormalBasisOneI.repr.symm (radialShrink v))

/-- The norm of the point of the plane that the parametrization of the hole sends to the
torus. -/
theorem norm_hexDisc_arg (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(1 / 2 : ℝ) • Complex.orthonormalBasisOneI.repr.symm (radialShrink v)‖ =
      ‖radialShrink v‖ / 2 := by
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-- The parametrization of a neighbourhood of the closed hole is an open embedding of the
plane into the torus. -/
theorem isOpenEmbedding_hexDisc : Topology.IsOpenEmbedding hexDisc := by
  have hrs : Topology.IsOpenEmbedding
      (radialShrink : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    isOpenEmbedding_of_continuousOn_leftInverse (g := radialStretch)
      (W := {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ < 3 / 2})
      (isOpen_lt continuous_norm continuous_const) continuous_radialShrink
      continuousOn_radialStretch norm_radialShrink_lt radialStretch_radialShrink
      fun v hv => radialShrink_radialStretch hv
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) =>
        Complex.orthonormalBasisOneI.repr.symm (radialShrink v) :=
      Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_radialShrink
    exact continuous_hexTorus.comp (h1.const_smul (1 / 2 : ℝ))
  · intro v w h
    have hv : hexGauge ((1 / 2 : ℝ) • Complex.orthonormalBasisOneI.repr.symm (radialShrink v))
        < 1 := by
      refine lt_of_le_of_lt (hexGauge_le_norm _) ?_
      rw [norm_hexDisc_arg]
      linarith [norm_radialShrink_lt v]
    have hw : hexGauge ((1 / 2 : ℝ) • Complex.orthonormalBasisOneI.repr.symm (radialShrink w))
        < 1 := by
      refine lt_of_le_of_lt (hexGauge_le_norm _) ?_
      rw [norm_hexDisc_arg]
      linarith [norm_radialShrink_lt w]
    rcases hexTorus_eq_cases hv.le hw.le h with h1 | ⟨h1, -, -⟩
    · have h2 := smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1
      have h3 := Complex.orthonormalBasisOneI.repr.symm.injective h2
      rw [← radialStretch_radialShrink v, h3, radialStretch_radialShrink]
    · linarith
  · exact isOpenMap_hexTorus.comp ((isOpenMap_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)).comp
      (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.isOpenMap.comp hrs.isOpenMap))

/-- The parametrization carries the open unit disc onto the hole. -/
theorem image_hexDisc_ball : hexDisc '' Metric.ball 0 1 = hexHole := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_hexDisc_arg]
    have := (norm_radialShrink_lt_one_iff v).2 (mem_ball_zero_iff.1 hv)
    linarith
  · rintro ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff] at hq
    set w : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr ((2 : ℝ) • q) with hw
    have hwn : ‖w‖ < 1 := by
      rw [hw, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hw' : ‖w‖ < 3 / 2 := by linarith
    refine ⟨radialStretch w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, ← norm_radialShrink_lt_one_iff, radialShrink_radialStretch hw']
      exact hwn
    · rw [hexDisc, radialShrink_radialStretch hw', hw, LinearIsometryEquiv.symm_apply_apply,
        smul_smul]
      norm_num

/-- **The torus with a hexagonal fundamental domain and a hole.**  The complement in the torus
`Circle × Circle` of the image of the open disc of radius `1 / 2` is a surface of genus one with
one boundary circle. -/
theorem isOfType_hexHole_compl : IsOfType ↥(hexHoleᶜ) 1 1 0 := by
  refine ⟨fun _ v => torusHomeomorphStandard (hexDisc v), ∅,
    fun _ => torusHomeomorphStandard.isOpenEmbedding.comp isOpenEmbedding_hexDisc,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => by simp, rfl,
    ⟨torusHomeomorphStandard.subtype fun x => ?_⟩⟩
  rw [Set.iUnion_const, Finset.coe_empty, Set.union_empty, Set.mem_compl_iff, Set.mem_compl_iff,
    ← image_hexDisc_ball]
  have : (fun v => torusHomeomorphStandard (hexDisc v)) '' Metric.ball 0 1 =
      torusHomeomorphStandard '' (hexDisc '' Metric.ball 0 1) := (Set.image_image _ _ _).symm
  rw [this, torusHomeomorphStandard.injective.mem_set_image]


/-- **A quotient of the annulus by the hexagonal folding is a torus with one hole.**  Let `Φ` be
a continuous map of the annulus `Circle × [0, 1]` onto a Hausdorff space which is injective except
that it folds the circle `ρ = 1` like the boundary of a hexagon whose opposite sides are glued by
translations.  Then the image is a surface of genus one with one boundary circle, the image of
the circle `ρ = 0`. -/
theorem isOfType_of_hexFold {F : Type*} [TopologicalSpace F] [T2Space F]
    (Φ : Circle × unitInterval → F) (hΦ : Continuous Φ) (hsurj : Function.Surjective Φ)
    (hfib : ∀ a b, Φ a = Φ b ↔ a = b ∨ (a.2 = 1 ∧ b.2 = 1 ∧ HexFold a.1 b.1)) :
    IsOfType F 1 1 0 := by
  exact isOfType_hexHole_compl.of_homeomorph
    (Topology.IsQuotientMap.homeomorphOfKerEq (Topology.IsQuotientMap.of_compact_t2 hΦ hsurj)
      (Topology.IsQuotientMap.of_compact_t2 continuous_hexModel surjective_hexModel)
      fun a b => (hfib a b).trans (hexModel_eq_iff a b).symm).symm

end Surface
