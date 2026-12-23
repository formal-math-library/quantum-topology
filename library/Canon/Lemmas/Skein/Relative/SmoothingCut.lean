/-
The outside of a flat crossing of a system of bands with ends: the four strips which leave the
box of the crossing.
-/
import Canon.Lemmas.Skein.RibbonSurgery.Cut
import Canon.Lemmas.Skein.Kauffman.SmoothingBands

/-!
# The four strips which leave a flat crossing

Let a system of bands (closed bands and rectangles with ends on the boundary) of a manifold meet
the ball of a chart `φ` in the standard crossing, the two bands of the crossing being lengthwise
pieces of bands of the system.  Outside the box of the crossing, the bands which carry the two
bands of the crossing are cut into four strips, one from each face of the box: a strip ends at
an end of a rectangle, or it comes back to the box at another face.  This file describes these
strips by the parameters of the bands.

The parameters of the two bands of the crossing, read from the four faces, form a port line
(`Skein.RibbonSurgery.IsPortLine`); the lengths and the returns of the strips are those of the
port line (`Skein.RibbonSurgery.IsPortLine.exists_cut`), measured from the faces of the box.

## Main definitions

* `Skein.RelSmoothing.IsPortStrips I b a φ k τ ε lam len e π`: the four strips which leave the
  box of a flat crossing of the bands `b`, `a` in the chart `φ`.

## Main results

* `Skein.RelSmoothing.isPortLine_of_crossing`: the port line of a flat crossing.
* `Skein.RelSmoothing.exists_isPortStrips`: the four strips of a flat crossing.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

namespace RelSmoothing

open KauffmanSphere KRel RibbonSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {φ : E3 → W}

/-! ### The flat ends of the standard crossing -/

/-- Beyond its hill the upper band of the standard crossing is the flat strip along the first
axis. -/
theorem overStrip_eq_flatEnd {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    overStrip (r, t) = flatEnd (axis 0) r t := by
  have h0 : hill r = 0 := hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; exact hr)
  refine ext3 ?_ ?_ ?_ <;> simp [overStrip, flatEnd, axis, h0]

/-- Before its hill the upper band of the standard crossing is the flat strip along the first
axis, run through backwards. -/
theorem overStrip_neg_eq_flatEnd {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    overStrip (-r, t) = flatEnd (axis 2) r (-t) := by
  have h0 : hill (-r) = 0 :=
    hill_of_one_le (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hr)
  refine ext3 ?_ ?_ ?_ <;> simp [overStrip, flatEnd, axis, h0]
  ring

/-- Beyond its hill the lower band of the standard crossing is the flat strip along the second
axis. -/
theorem underStrip_eq_flatEnd {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    underStrip (r, t) = flatEnd (axis 1) r (-t) := by
  have h0 : hill r = 0 := hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; exact hr)
  refine ext3 ?_ ?_ ?_ <;> simp [underStrip, flatEnd, axis, h0]
  ring

/-- Before its hill the lower band of the standard crossing is the flat strip along the second
axis, run through backwards. -/
theorem underStrip_neg_eq_flatEnd {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    underStrip (-r, t) = flatEnd (axis 3) r t := by
  have h0 : hill (-r) = 0 :=
    hill_of_one_le (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hr)
  refine ext3 ?_ ?_ ?_ <;> simp [underStrip, flatEnd, axis, h0]

/-! ### The two bands of the crossing as pieces of the system -/

omit [TopologicalSpace W] in
/-- A band of a crossing which is a lengthwise piece of a band of the system, with the
transversal variable of the band of the system. -/
theorem sumElim_eq_of_strip {x₀ : Fin n ⊕ Fin m} {s₀ c₀ e₀ : ℝ} (he₀ : |e₀| = 1)
    {ρ : ℝ × ℝ → E3}
    (hρ : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      s₀ + c₀ * x ∈ coreDom (n := n) (m := m) x₀ ∧
        Sum.elim b a x₀ (s₀ + c₀ * x, e₀ * s) = φ (ρ (x, s)))
    {x : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3) {t : ℝ} (ht : |t| ≤ 1) :
    Sum.elim b a x₀ (s₀ + c₀ * x, t) = φ (ρ (x, e₀ * t)) := by
  have hs : e₀ * t ∈ Icc (-1 : ℝ) 1 := by
    rw [mem_Icc, ← abs_le, abs_mul, he₀, one_mul]
    exact ht
  have h := (hρ x hx (e₀ * t) hs).2
  rwa [← mul_assoc, ← abs_mul_abs_self, he₀, one_mul, one_mul] at h

variable {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

omit [TopologicalSpace W] in
/-- **The strips at the ports.**  Near the port at the distance `9/4` on a half-axis, each of the
four strips which leave a flat crossing is the flat strip along the half-axis. -/
theorem sumElim_eq_flatEnd_of_crossing (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (d : Fin 4) (ξ t : ℝ) (hξ : |ξ| ≤ 3 * (![|c₁|, |c₂|, |c₁|, |c₂|] : Fin 4 → ℝ) d / 4)
    (ht : |t| ≤ 1) :
    Sum.elim b a ((![x₁, x₂, x₁, x₂] : Fin 4 → Fin n ⊕ Fin m) d)
        ((![t₁ + 9 / 4 * c₁, t₂ + 9 / 4 * c₂, t₁ - 9 / 4 * c₁, t₂ - 9 / 4 * c₂] : Fin 4 → ℝ) d +
          (![c₁ / |c₁|, c₂ / |c₂|, -(c₁ / |c₁|), -(c₂ / |c₂|)] : Fin 4 → ℝ) d * ξ, t) =
      φ (flatEnd (axis d) (9 / 4 + ξ / (![|c₁|, |c₂|, |c₁|, |c₂|] : Fin 4 → ℝ) d)
        ((![e₁, -e₂, -e₁, e₂] : Fin 4 → ℝ) d * t)) := by
  have key : ∀ {c₀ : ℝ}, c₀ ≠ 0 → |ξ| ≤ 3 * |c₀| / 4 →
      -(3 / 4) ≤ ξ / |c₀| ∧ ξ / |c₀| ≤ 3 / 4 := by
    intro c₀ hc₀ h
    have hpos : 0 < |c₀| := abs_pos.2 hc₀
    have h' := abs_le.1 h
    exact ⟨by rw [le_div_iff₀ hpos]; linarith [h'.1], by rw [div_le_iff₀ hpos]; linarith [h'.2]⟩
  fin_cases d
  · have hr := key hc₁ hξ
    have h1 : t₁ + 9 / 4 * c₁ + c₁ / |c₁| * ξ = t₁ + c₁ * (9 / 4 + ξ / |c₁|) := by ring
    change Sum.elim b a x₁ (t₁ + 9 / 4 * c₁ + c₁ / |c₁| * ξ, t) =
      φ (flatEnd (axis 0) (9 / 4 + ξ / |c₁|) (e₁ * t))
    rw [h1, sumElim_eq_of_strip he₁ hover ⟨by linarith [hr.1], by linarith [hr.2]⟩ ht,
      overStrip_eq_flatEnd (by linarith [hr.1])]
  · have hr := key hc₂ hξ
    have h1 : t₂ + 9 / 4 * c₂ + c₂ / |c₂| * ξ = t₂ + c₂ * (9 / 4 + ξ / |c₂|) := by ring
    change Sum.elim b a x₂ (t₂ + 9 / 4 * c₂ + c₂ / |c₂| * ξ, t) =
      φ (flatEnd (axis 1) (9 / 4 + ξ / |c₂|) (-e₂ * t))
    rw [h1, sumElim_eq_of_strip he₂ hunder ⟨by linarith [hr.1], by linarith [hr.2]⟩ ht,
      underStrip_eq_flatEnd (by linarith [hr.1]), neg_mul]
  · have hr := key hc₁ hξ
    have h1 : t₁ - 9 / 4 * c₁ + -(c₁ / |c₁|) * ξ = t₁ + c₁ * -(9 / 4 + ξ / |c₁|) := by ring
    change Sum.elim b a x₁ (t₁ - 9 / 4 * c₁ + -(c₁ / |c₁|) * ξ, t) =
      φ (flatEnd (axis 2) (9 / 4 + ξ / |c₁|) (-e₁ * t))
    rw [h1, sumElim_eq_of_strip he₁ hover ⟨by linarith [hr.2], by linarith [hr.1]⟩ ht,
      overStrip_neg_eq_flatEnd (by linarith [hr.1]), neg_mul]
  · have hr := key hc₂ hξ
    have h1 : t₂ - 9 / 4 * c₂ + -(c₂ / |c₂|) * ξ = t₂ + c₂ * -(9 / 4 + ξ / |c₂|) := by ring
    change Sum.elim b a x₂ (t₂ - 9 / 4 * c₂ + -(c₂ / |c₂|) * ξ, t) =
      φ (flatEnd (axis 3) (9 / 4 + ξ / |c₂|) (e₂ * t))
    rw [h1, sumElim_eq_of_strip he₂ hunder ⟨by linarith [hr.2], by linarith [hr.1]⟩ ht,
      underStrip_neg_eq_flatEnd (by linarith [hr.1])]

omit [TopologicalSpace W] in
/-- The point of the core of the system at the parameter of the signed distance `r` from the
centre of the crossing on the band through the port `d`. -/
theorem sumElim_portParam_of_crossing (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (d : Fin 4) {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) :
    portParam ![t₁ + 9 / 4 * c₁, t₂ + 9 / 4 * c₂, t₁ - 9 / 4 * c₁, t₂ - 9 / 4 * c₂]
        ![c₁ / |c₁|, c₂ / |c₂|, -(c₁ / |c₁|), -(c₂ / |c₂|)] ![|c₁|, |c₂|, |c₁|, |c₂|] d r ∈
        coreDom (n := n) (m := m) ((![x₁, x₂, x₁, x₂] : Fin 4 → Fin n ⊕ Fin m) d) ∧
      Sum.elim b a ((![x₁, x₂, x₁, x₂] : Fin 4 → Fin n ⊕ Fin m) d)
          (portParam ![t₁ + 9 / 4 * c₁, t₂ + 9 / 4 * c₂, t₁ - 9 / 4 * c₁, t₂ - 9 / 4 * c₂]
            ![c₁ / |c₁|, c₂ / |c₂|, -(c₁ / |c₁|), -(c₂ / |c₂|)] ![|c₁|, |c₂|, |c₁|, |c₂|] d r,
            0) =
        φ ((![overStrip (r, 0), underStrip (r, 0), overStrip (-r, 0), underStrip (-r, 0)] :
          Fin 4 → E3) d) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr' : -r ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rw [portParam_of_crossing hc₁ hc₂]
  fin_cases d
  · simpa using hover r hr 0 h0
  · simpa using hunder r hr 0 h0
  · simpa using hover (-r) hr' 0 h0
  · simpa using hunder (-r) hr' 0 h0

/-- **The port line of a flat crossing.**  The parameters of the two bands of a flat crossing of
a system of bands, read from the four ports, form a port line: the ball of the crossing is
embedded, so that two parameters of the two bands are the same point of the system only if they
are the same point of one band, and it consists of interior points, so that a band of the
crossing on a rectangle does not reach the ends of the rectangle. -/
theorem isPortLine_of_crossing (hsys : IsBandSystem I b a) (hinj : InjOn φ standardBall)
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) :
    IsPortLine ![x₁, x₂, x₁, x₂]
      ![t₁ + 9 / 4 * c₁, t₂ + 9 / 4 * c₂, t₁ - 9 / 4 * c₁, t₂ - 9 / 4 * c₂]
      ![c₁ / |c₁|, c₂ / |c₂|, -(c₁ / |c₁|), -(c₂ / |c₂|)] ![|c₁|, |c₂|, |c₁|, |c₂|] := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpt := fun (d : Fin 4) {r : ℝ} (hr : r ∈ Icc (-3 : ℝ) 3) =>
    sumElim_portParam_of_crossing (b := b) (a := a) (φ := φ) (e₁ := e₁) (e₂ := e₂)
      hc₁ hc₂ hover hunder d hr
  have hball : ∀ (d : Fin 4) {r : ℝ}, r ∈ Icc (-3 : ℝ) 3 →
      (![overStrip (r, 0), underStrip (r, 0), overStrip (-r, 0), underStrip (-r, 0)] :
          Fin 4 → E3) d ∈ standardBall := by
    intro d r hr
    have hr' : -r ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    fin_cases d
    · exact overStrip_mem_standardBall ⟨hr, h0⟩
    · exact underStrip_mem_standardBall ⟨hr, h0⟩
    · exact overStrip_mem_standardBall ⟨hr', h0⟩
    · exact underStrip_mem_standardBall ⟨hr', h0⟩
  have h1 : c₁ / |c₁| * |c₁| = c₁ := div_mul_cancel₀ _ (abs_ne_zero.2 hc₁)
  have h2 : c₂ / |c₂| * |c₂| = c₂ := div_mul_cancel₀ _ (abs_ne_zero.2 hc₂)
  have h3 : |(c₁ / |c₁|)| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hc₁)]
  have h4 : |(c₂ / |c₂|)| = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hc₂)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    fin_cases d <;> simp [h3, h4]
  · intro d
    fin_cases d <;> simp [hc₁, hc₂]
  · intro d
    fin_cases d <;> rfl
  · intro d
    fin_cases d <;> simp
  · intro d
    fin_cases d <;> rfl
  · intro d
    fin_cases d
    · change t₁ - 9 / 4 * c₁ = t₁ + 9 / 4 * c₁ - 9 / 2 * (c₁ / |c₁| * |c₁|)
      linear_combination 9 / 2 * h1
    · change t₂ - 9 / 4 * c₂ = t₂ + 9 / 4 * c₂ - 9 / 2 * (c₂ / |c₂| * |c₂|)
      linear_combination 9 / 2 * h2
    · change t₁ + 9 / 4 * c₁ = t₁ - 9 / 4 * c₁ - 9 / 2 * (-(c₁ / |c₁|) * |c₁|)
      linear_combination -9 / 2 * h1
    · change t₂ + 9 / 4 * c₂ = t₂ - 9 / 4 * c₂ - 9 / 2 * (-(c₂ / |c₂|) * |c₂|)
      linear_combination -9 / 2 * h2
  · intro d j hk r hr
    obtain ⟨hdom, heq⟩ := hpt d hr
    have hnot : ∀ {z : ℝ}, z = 0 ∨ z = 1 →
        portParam ![t₁ + 9 / 4 * c₁, t₂ + 9 / 4 * c₂, t₁ - 9 / 4 * c₁, t₂ - 9 / 4 * c₂]
          ![c₁ / |c₁|, c₂ / |c₂|, -(c₁ / |c₁|), -(c₂ / |c₂|)] ![|c₁|, |c₂|, |c₁|, |c₂|] d r ≠
          z := by
      rintro z hz rfl
      refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ (hball d hr)) ?_
      rw [← heq]
      exact (hsys.elim_mem_boundary_iff hdom h0).2 ⟨j, hk, hz⟩
    rw [hk, coreDom_inr] at hdom
    exact ⟨lt_of_le_of_ne hdom.1 (hnot (Or.inl rfl)).symm,
      lt_of_le_of_ne hdom.2 (hnot (Or.inr rfl))⟩
  · intro d d' r r' hr hr' hsame
    obtain ⟨hdom, heq⟩ := hpt d hr
    obtain ⟨hdom', heq'⟩ := hpt d' hr'
    have hQ := hinj (hball d hr) (hball d' hr') (by
      rw [← heq, ← heq']
      exact (hsys.elim_eq_iff hdom hdom' h0 h0).2 ⟨hsame, rfl⟩)
    have e0 := congrArg (fun v : E3 => v 0) hQ
    have e1 := congrArg (fun v : E3 => v 1) hQ
    have e2 := congrArg (fun v : E3 => v 2) hQ
    fin_cases d <;> fin_cases d'
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        overStrip_apply_zero, overStrip_apply_one, overStrip_apply_two,
        underStrip_apply_zero, underStrip_apply_one, underStrip_apply_two, zero_div] at e0 e1 e2
    all_goals
      first
      | exact Or.inl ⟨rfl, by linarith⟩
      | exact Or.inr ⟨rfl, by linarith⟩
      | (exfalso
         obtain rfl : r = 0 := by linarith
         obtain rfl : r' = 0 := by linarith
         norm_num [hill_zero] at e2)

/-! ### The points of the bands in the ball and in the box -/

/-- **The points of the bands in a cube about the crossing.**  A point of a band of the system
lies in the image of the cube of half-side `c`, for `1 ≤ c ≤ 3`, exactly when its lengthwise
parameter is a parameter of one of the two bands of the crossing at a distance at most `c` from
the centre; in particular this does not depend on the transversal variable.  For `c = 3` the
cube is the standard ball, for `c = 5/2` the box of the crossing. -/
theorem sumElim_mem_image_cube_iff (hsys : IsBandSystem I b a) (hinj : InjOn φ standardBall)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSystemSet b a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {c : ℝ} (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (x : Fin n ⊕ Fin m) {s t : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    Sum.elim b a x (s, t) ∈ φ '' {p : E3 | ∀ i, |p i| ≤ c} ↔
      ∃ d, ∃ r ∈ Icc (-c) c, SameParam x ((![x₁, x₂, x₁, x₂] : Fin 4 → Fin n ⊕ Fin m) d) s
        (portParam ![t₁ + 9 / 4 * c₁, t₂ + 9 / 4 * c₂, t₁ - 9 / 4 * c₁, t₂ - 9 / 4 * c₂]
          ![c₁ / |c₁|, c₂ / |c₂|, -(c₁ / |c₁|), -(c₂ / |c₂|)] ![|c₁|, |c₂|, |c₁|, |c₂|] d r) := by
  have hta : |t| ≤ 1 := abs_le.2 ht
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsign : ∀ {e₀ σ : ℝ}, |e₀| = 1 → |σ| ≤ 1 → e₀ * σ ∈ Icc (-1 : ℝ) 1 := by
    intro e₀ σ he hσ
    rw [mem_Icc, ← abs_le, abs_mul, he, one_mul]
    exact hσ
  have hsub : ∀ r ∈ Icc (-c) c, r ∈ Icc (-3 : ℝ) 3 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  constructor
  · -- a point of the bands in the cube is a point of one of the two bands of the crossing
    rintro ⟨q, hq, hφq⟩
    have hqball : q ∈ standardBall := fun i => (hq i).trans hc3
    have hband : Sum.elim b a x (s, t) ∈ bandSystemSet b a := by
      rcases x with i | j
      · exact Or.inl ⟨i, s, t, hta, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨j, (s, t), ⟨hs, ht⟩, rfl⟩)
    have h1 : Sum.elim b a x (s, t) ∈ φ '' (crossingTangle ∩ standardBall) :=
      hinter ▸ ⟨hband, ⟨q, hqball, hφq⟩⟩
    rw [crossingTangle_inter_standardBall] at h1
    obtain ⟨q', hq' | hq', hφq'⟩ := h1
    · obtain ⟨⟨r, σ⟩, ⟨hr, hσ⟩, rfl⟩ := hq'
      obtain ⟨hdom, heq⟩ := hover r hr σ hσ
      have hqq : q = overStrip (r, σ) :=
        hinj hqball (overStrip_mem_standardBall ⟨hr, hσ⟩) (hφq.trans hφq'.symm)
      have hrc : |r| ≤ c := by
        have := hq 0
        rwa [hqq, overStrip_apply_zero] at this
      have hsame := ((hsys.elim_eq_iff hs hdom ht (hsign he₁ (abs_le.2 hσ))).1
        (hφq'.symm.trans heq.symm)).1
      refine ⟨0, r, abs_le.1 hrc, ?_⟩
      rw [portParam_of_crossing hc₁ hc₂]
      exact hsame
    · obtain ⟨⟨r, σ⟩, ⟨hr, hσ⟩, rfl⟩ := hq'
      obtain ⟨hdom, heq⟩ := hunder r hr σ hσ
      have hqq : q = underStrip (r, σ) :=
        hinj hqball (underStrip_mem_standardBall ⟨hr, hσ⟩) (hφq.trans hφq'.symm)
      have hrc : |r| ≤ c := by
        have := hq 1
        rwa [hqq, underStrip_apply_one] at this
      have hsame := ((hsys.elim_eq_iff hs hdom ht (hsign he₂ (abs_le.2 hσ))).1
        (hφq'.symm.trans heq.symm)).1
      refine ⟨1, r, abs_le.1 hrc, ?_⟩
      rw [portParam_of_crossing hc₁ hc₂]
      exact hsame
  · -- a parameter of a band of the crossing gives a point of it, whatever the transversal
    rintro ⟨d, r, hr, hsame⟩
    rw [portParam_of_crossing hc₁ hc₂] at hsame
    have hr' : -r ∈ Icc (-c) c := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hquarter : ∀ {e₀ : ℝ}, |e₀| = 1 → |e₀ * t / 4| ≤ c := by
      intro e₀ he
      rw [abs_div, abs_mul, he, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hov : ∀ {r : ℝ}, r ∈ Icc (-c) c → SameParam x x₁ s (t₁ + c₁ * r) →
        Sum.elim b a x (s, t) ∈ φ '' {p : E3 | ∀ i, |p i| ≤ c} := by
      intro r hr hsame
      rw [(hsys.elim_eq_iff hs (hover r (hsub r hr) 0 h0).1 ht ht).2 ⟨hsame, rfl⟩,
        sumElim_eq_of_strip he₁ hover (hsub r hr) hta]
      refine mem_image_of_mem φ fun i => ?_
      fin_cases i
      · simpa [overStrip_apply_zero] using abs_le.2 hr
      · simpa [overStrip_apply_one] using hquarter he₁
      · have h1 := hill_nonneg r
        have h2 := hill_le_one r
        simp only [Fin.reduceFinMk, overStrip_apply_two]
        rw [abs_of_nonneg h1]
        linarith
    have hun : ∀ {r : ℝ}, r ∈ Icc (-c) c → SameParam x x₂ s (t₂ + c₂ * r) →
        Sum.elim b a x (s, t) ∈ φ '' {p : E3 | ∀ i, |p i| ≤ c} := by
      intro r hr hsame
      rw [(hsys.elim_eq_iff hs (hunder r (hsub r hr) 0 h0).1 ht ht).2 ⟨hsame, rfl⟩,
        sumElim_eq_of_strip he₂ hunder (hsub r hr) hta]
      refine mem_image_of_mem φ fun i => ?_
      fin_cases i
      · simpa [underStrip_apply_zero] using hquarter he₂
      · simpa [underStrip_apply_one] using abs_le.2 hr
      · have h1 := hill_nonneg r
        have h2 := hill_le_one r
        simp only [Fin.reduceFinMk, underStrip_apply_two]
        rw [abs_neg, abs_of_nonneg h1]
        linarith
    fin_cases d
    · exact hov hr hsame
    · exact hun hr hsame
    · exact hov hr' hsame
    · exact hun hr' hsame

/-! ### The four strips -/

/-- **The four strips which leave a flat crossing.**  The bands `b`, `a` cross in the box of the
chart `φ`, and the strip which leaves the box at the face `d` is the band `k d`, run through
from the parameter `τ d` in the direction `ε d = ±1` at unit speed: near the face it is the flat
strip along the half-axis of direction `axis d`, run through at speed `1 / lam d`, with the
transverse sign `e d`.  The strip has length `len d`; it ends at an end of a rectangle
(`π d = none`), or at the middle of a piece of a band which comes back to the box at the face
`d'` (`π d = some d'`), where it meets the strip of the face `d'`.  Before its end a strip does
not reach an end of a rectangle; two bands of the crossing on one band, or on two rectangles,
have the same side up; the strips have no common parameters except for the common ends of two
strips which meet; they are outside the box; and together with the box they contain the bands
that pass through the box, while the other bands miss the ball. -/
structure IsPortStrips (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (φ : E3 → W)
    (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam len e : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)) :
    Prop where
  /-- The transverse signs are signs. -/
  abs_e : ∀ d, |e d| = 1
  /-- The directions are signs. -/
  abs_eps : ∀ d, |ε d| = 1
  /-- The inverse speeds at the faces are positive. -/
  lam_pos : ∀ d, 0 < lam d
  /-- The lengths of the strips are positive. -/
  len_pos : ∀ d, 0 < len d
  /-- Near its face a strip is the flat strip along the half-axis. -/
  start : ∀ d x t, |x| ≤ lam d / 2 → |t| ≤ 1 →
    Sum.elim b a (k d) (τ d + ε d * x, t) = φ (flatEnd (axis d) (5 / 2 + x / lam d) (e d * t))
  /-- The parameters of a strip are parameters of its band. -/
  mem_coreDom : ∀ d x, -(lam d / 2) ≤ x → x ≤ len d →
    τ d + ε d * x ∈ coreDom (n := n) (m := m) (k d)
  /-- A strip reaches an end of a rectangle at most at its end, and then it does not come
  back. -/
  mem_interior : ∀ d x, -(lam d / 2) ≤ x → x ≤ len d → (x = len d → π d ≠ none) →
    τ d + ε d * x ∈ interior (coreDom (n := n) (m := m) (k d))
  /-- A strip which does not come back ends at an end of a rectangle. -/
  terminal : ∀ d, π d = none →
    ∃ j, k d = Sum.inr j ∧ (τ d + ε d * len d = 0 ∨ τ d + ε d * len d = 1)
  /-- A strip which comes back meets, at its end, the end of the strip of the face of return,
  which runs through the same band in the other direction. -/
  returns : ∀ d d', π d = some d' → d' ≠ d ∧ π d' = some d ∧ k d' = k d ∧ ε d' = -ε d ∧
    len d' = len d ∧ SameParam (k d) (k d) (τ d') (τ d + ε d * (2 * len d))
  /-- Two bands of the crossing on one band, or on two rectangles, have the same side up. -/
  side : ∀ d d', (k d = k d' ∨ ((k d).isRight ∧ (k d').isRight)) → ε d * e d = ε d' * e d'
  /-- Two strips have a common parameter only if they are equal or meet at their ends. -/
  sameParam : ∀ d d' x x', x ∈ Icc 0 (len d) → x' ∈ Icc 0 (len d') →
    SameParam (k d) (k d') (τ d + ε d * x) (τ d' + ε d' * x') →
    (d = d' ∧ x = x') ∨ (π d = some d' ∧ x = len d ∧ x' = len d')
  /-- Beyond its face a strip is outside the box. -/
  notMem_crossBox : ∀ d x t, 0 < x → x ≤ len d → |t| ≤ 1 →
    Sum.elim b a (k d) (τ d + ε d * x, t) ∉ φ '' crossBox
  /-- The points outside the box of the bands which pass through the box are points of the
  strips. -/
  cover : ∀ x s t, s ∈ coreDom (n := n) (m := m) x → |t| ≤ 1 → (∃ d, k d = x) →
    Sum.elim b a x (s, t) ∉ φ '' crossBox →
    ∃ d ξ, ξ ∈ Ioc 0 (len d) ∧ SameParam x (k d) s (τ d + ε d * ξ)
  /-- The bands which do not pass through the box miss the ball. -/
  spectator : ∀ x s t, s ∈ coreDom (n := n) (m := m) x → |t| ≤ 1 → (∀ d, k d ≠ x) →
    Sum.elim b a x (s, t) ∉ φ '' standardBall

namespace IsPortStrips

variable {k : Fin 4 → Fin n ⊕ Fin m} {τ ε lam len e : Fin 4 → ℝ} {π : Fin 4 → Option (Fin 4)}

omit [TopologicalSpace W] in
/-- The square of a direction is `1`. -/
theorem eps_mul_eps (h : IsPortStrips b a φ k τ ε lam len e π) (d : Fin 4) : ε d * ε d = 1 := by
  rw [← abs_mul_abs_self, h.abs_eps d, one_mul]

omit [TopologicalSpace W] in
/-- The square of a transverse sign is `1`. -/
theorem e_mul_e (h : IsPortStrips b a φ k τ ε lam len e π) (d : Fin 4) : e d * e d = 1 := by
  rw [← abs_mul_abs_self, h.abs_e d, one_mul]

omit [TopologicalSpace W] in
/-- Two strips which meet at their ends have opposite transverse signs at their faces. -/
theorem e_of_some (h : IsPortStrips b a φ k τ ε lam len e π) {d d' : Fin 4}
    (hπ : π d = some d') : e d' = -e d := by
  obtain ⟨-, -, hk, hε, -, -⟩ := h.returns d d' hπ
  have h1 := h.side d d' (Or.inl hk.symm)
  rw [hε] at h1
  have h2 := h.eps_mul_eps d
  have h3 : ε d * (e d' + e d) = 0 := by linarith
  have h4 : ε d ≠ 0 := fun h0 => by simp [h0] at h2
  linarith [(mul_eq_zero.1 h3).resolve_left h4]

omit [TopologicalSpace W] in
/-- Along a piece of a band which comes back to the box, the parameters of the strip of the
face of departure are parameters of the strip of the face of return, run through backwards. -/
theorem sameParam_of_some (h : IsPortStrips b a φ k τ ε lam len e π) {d d' : Fin 4}
    (hπ : π d = some d') (y : ℝ) :
    SameParam (k d) (k d') (τ d + ε d * y) (τ d' + ε d' * (2 * len d - y)) := by
  obtain ⟨-, -, hk, hε, -, hs⟩ := h.returns d d' hπ
  have h1 := (hs.add_right (ε d * (y - 2 * len d))).symm
  have e1 : τ d + ε d * (2 * len d) + ε d * (y - 2 * len d) = τ d + ε d * y := by ring
  have e2 : τ d' + ε d * (y - 2 * len d) = τ d' + ε d' * (2 * len d - y) := by
    rw [hε]
    ring
  rw [e1, e2] at h1
  rw [hk]
  exact h1

omit [TopologicalSpace W] in
/-- A piece of a band which comes back to the box consists of parameters of the band, up to
the flat part beyond the face of return. -/
theorem mem_coreDom_of_some (h : IsPortStrips b a φ k τ ε lam len e π) {d d' : Fin 4}
    (hπ : π d = some d') {x : ℝ} (h1 : -(lam d / 2) ≤ x) (h2 : x ≤ 2 * len d + lam d' / 2) :
    τ d + ε d * x ∈ coreDom (n := n) (m := m) (k d) := by
  rcases le_or_gt x (len d) with hx | hx
  · exact h.mem_coreDom d x h1 hx
  · obtain ⟨-, -, -, -, hl, -⟩ := h.returns d d' hπ
    exact (h.sameParam_of_some hπ x).mem_coreDom
      (h.mem_coreDom d' _ (by linarith) (by linarith))

end IsPortStrips

omit [TopologicalSpace W] in
/-- **The strips of a port line, measured from the faces of the box.**  If the parameters of
the two bands of a flat crossing form a port line, the bands being flat strips near the ports
and meeting the cubes about the crossing in the two bands of the crossing only, then the outside
of the box is cut into four strips. -/
theorem _root_.Skein.RibbonSurgery.IsPortLine.exists_isPortStrips
    {k : Fin 4 → Fin n ⊕ Fin m} {τ₀ ε lam e : Fin 4 → ℝ} (hline : IsPortLine k τ₀ ε lam)
    (habs : ∀ d, |e d| = 1)
    (hstart : ∀ d ξ t, |ξ| ≤ 3 * lam d / 4 → |t| ≤ 1 →
      Sum.elim b a (k d) (τ₀ d + ε d * ξ, t) =
        φ (flatEnd (axis d) (9 / 4 + ξ / lam d) (e d * t)))
    (hcube : ∀ c : ℝ, 1 ≤ c → c ≤ 3 → ∀ (x : Fin n ⊕ Fin m) (s t : ℝ),
      s ∈ coreDom (n := n) (m := m) x → |t| ≤ 1 →
      (Sum.elim b a x (s, t) ∈ φ '' {p : E3 | ∀ i, |p i| ≤ c} ↔
        ∃ d, ∃ r ∈ Icc (-c) c, SameParam x (k d) s (portParam τ₀ ε lam d r)))
    (hO : ∀ d d', (k d = k d' ∨ ((k d).isRight ∧ (k d').isRight)) → ε d * e d = ε d' * e d') :
    ∃ (τ len : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)),
      IsPortStrips b a φ k τ ε lam len e π := by
  obtain ⟨L, π, hdom, hlen, hterm, hret, hsame, hball, hcover, -, -⟩ := hline.exists_cut
  have hlam := hline.lam_pos
  obtain ⟨len, hlenN, hlenS⟩ : ∃ len : Fin 4 → ℝ,
      (∀ d, π d = none → len d = L d - lam d / 4) ∧
      ∀ d d', π d = some d' → len d = (L d - lam d / 4 - lam d' / 4) / 2 :=
    ⟨fun d => (π d).elim (L d - lam d / 4) fun d' => (L d - lam d / 4 - lam d' / 4) / 2,
      fun d hd => by simp [hd], fun d d' hd => by simp [hd]⟩
  -- the parameters of a strip, measured from the face and from the port
  have hτ : ∀ d x, τ₀ d + ε d * (lam d / 4) + ε d * x = τ₀ d + ε d * (x + lam d / 4) :=
    fun d x => by ring
  -- the lengths
  have hlenpos : ∀ d, 0 < len d := by
    intro d
    rcases hπ : π d with _ | d'
    · rw [hlenN d hπ]
      linarith [hlen d, hlam d]
    · obtain ⟨-, -, -, -, -, h6, -⟩ := hret d d' hπ
      rw [hlenS d d' hπ]
      linarith [hlam d, hlam d']
  have hlenL : ∀ d, len d + lam d / 4 ≤ L d := by
    intro d
    rcases hπ : π d with _ | d'
    · rw [hlenN d hπ]
      linarith
    · rw [hlenS d d' hπ]
      linarith [hlen d, hlam d, hlam d']
  have hlenLt : ∀ d, π d ≠ none → len d + lam d / 4 < L d := by
    intro d hne
    obtain ⟨d', hπ⟩ := Option.ne_none_iff_exists'.1 hne
    rw [hlenS d d' hπ]
    linarith [hlen d, hlam d, hlam d']
  have htwo : ∀ d d', π d = some d' → L d = 2 * len d + lam d / 4 + lam d' / 4 := by
    intro d d' hπ
    rw [hlenS d d' hπ]
    ring
  have hlen' : ∀ d d', π d = some d' → len d' = len d := by
    intro d d' hπ
    obtain ⟨-, hπ', -, -, hL, -, -⟩ := hret d d' hπ
    rw [hlenS d' d hπ', hlenS d d' hπ, hL]
    ring
  -- a piece of a band which comes back, read from the port of return
  have hflip : ∀ d d', π d = some d' → ∀ y,
      SameParam (k d) (k d') (τ₀ d + ε d * y) (τ₀ d' + ε d' * (L d - y)) := by
    intro d d' hπ y
    obtain ⟨-, -, hk, hε', -, -, hs⟩ := hret d d' hπ
    have h1 := (hs.add_right (ε d * (y - L d))).symm
    have e1 : τ₀ d + ε d * L d + ε d * (y - L d) = τ₀ d + ε d * y := by ring
    have e2 : τ₀ d' + ε d * (y - L d) = τ₀ d' + ε d' * (L d - y) := by
      rw [hε']
      ring
    rw [e1, e2] at h1
    rw [hk]
    exact h1
  -- between the face and the ball a strip has no parameter of the box
  have hnear : ∀ d ξ, lam d / 4 < ξ → ξ ≤ 3 * lam d / 4 → ∀ d₀ r₀,
      r₀ ∈ Icc (-(5 / 2) : ℝ) (5 / 2) →
      ¬ SameParam (k d) (k d₀) (τ₀ d + ε d * ξ) (portParam τ₀ ε lam d₀ r₀) := by
    intro d ξ h1 h2 d₀ r₀ hr₀ hs
    rw [← portParam_nine_fourths_add τ₀ ε d (hlam d).ne' ξ] at hs
    have h3 : 1 / 4 < ξ / lam d := by
      rw [lt_div_iff₀ (hlam d)]
      linarith
    have h4 : ξ / lam d ≤ 3 / 4 := by
      rw [div_le_iff₀ (hlam d)]
      linarith
    rcases hline.inj d d₀ _ r₀ ⟨by linarith, by linarith⟩
      ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩ hs with ⟨-, h5⟩ | ⟨-, h5⟩
    · linarith [hr₀.2]
    · linarith [hr₀.1]
  -- outside the box a strip has no parameter of the box
  have hnot : ∀ d ξ, lam d / 4 < ξ → ξ ≤ len d + lam d / 4 → ∀ d₀ r₀,
      r₀ ∈ Icc (-(5 / 2) : ℝ) (5 / 2) →
      ¬ SameParam (k d) (k d₀) (τ₀ d + ε d * ξ) (portParam τ₀ ε lam d₀ r₀) := by
    intro d ξ h1 h2 d₀ r₀ hr₀ hs
    rcases le_or_gt ξ (3 * lam d / 4) with h3 | h3
    · exact hnear d ξ h1 h3 d₀ r₀ hr₀ hs
    · have hξ : ξ ∈ Icc 0 (L d) := ⟨by linarith [hlam d], by linarith [hlenL d]⟩
      have hmem : τ₀ d + ε d * ξ ∈ ribbonParams k τ₀ ε lam (k d) :=
        ⟨d₀, r₀, ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩, hs⟩
      rcases (hball d ξ hξ).1 hmem with h4 | ⟨d', hπ, h4⟩
      · linarith
      · obtain ⟨-, -, -, -, -, h6, -⟩ := hret d d' hπ
        have h7 := htwo d d' hπ
        exact hnear d' (L d - ξ) (by linarith) (by linarith) d₀ r₀ hr₀
          ((hflip d d' hπ ξ).symm.trans hs)
  refine ⟨fun d => τ₀ d + ε d * (lam d / 4), len, π, habs, hline.abs_eps, hlam, hlenpos,
    fun d x t hx ht => ?_, fun d x h1 h2 => ?_, fun d x h1 h2 h3 => ?_, fun d hπ => ?_,
    fun d d' hπ => ?_, hO, fun d d' x x' hx hx' hs => ?_, fun d x t hx0 hx ht hmem => ?_,
    fun x s t hs ht hx hnb => ?_, fun x s t hs ht hx hmem => ?_⟩
  · -- near its face a strip is flat
    rw [hτ, hstart d (x + lam d / 4) t
      (abs_le.2 ⟨by linarith [(abs_le.1 hx).1, hlam d], by linarith [(abs_le.1 hx).2]⟩) ht]
    have hl := (hlam d).ne'
    congr 2
    field_simp
    ring
  · rw [hτ]
    exact hdom d _ (by linarith [hlam d]) (by linarith [hlenL d])
  · -- a strip stays off the ends of a rectangle
    rw [hτ]
    rcases hkd : k d with i | j
    · rw [coreDom_inl, interior_univ]
      exact mem_univ _
    · rw [coreDom_inr, interior_Icc]
      have hA := hdom d (-(3 * lam d / 4)) le_rfl (by linarith [hlen d, hlam d])
      have hB := hdom d (L d) (by linarith [hlen d, hlam d]) le_rfl
      rw [hkd, coreDom_inr] at hA hB
      have hξ : x + lam d / 4 < L d := by
        rcases eq_or_lt_of_le h2 with rfl | h4
        · exact hlenLt d (h3 rfl)
        · linarith [hlenL d]
      rcases hline.eps_eq d with h5 | h5 <;> rw [h5] at hA hB ⊢
      · exact ⟨by linarith [hA.1, hlam d], by linarith [hB.2]⟩
      · exact ⟨by linarith [hB.1], by linarith [hA.2, hlam d]⟩
  · obtain ⟨j, hj, h⟩ := hterm d hπ
    refine ⟨j, hj, ?_⟩
    have e1 : τ₀ d + ε d * (lam d / 4) + ε d * len d = τ₀ d + ε d * L d := by
      rw [hlenN d hπ]
      ring
    rwa [e1]
  · obtain ⟨hne, hπ', hk, hε', hL, h6, hs⟩ := hret d d' hπ
    refine ⟨hne, hπ', hk, hε', hlen' d d' hπ, ?_⟩
    have h1 := (hflip d d' hπ (2 * len d + lam d / 4)).symm
    have e1 : L d - (2 * len d + lam d / 4) = lam d' / 4 := by
      rw [htwo d d' hπ]
      ring
    have e2 : τ₀ d + ε d * (2 * len d + lam d / 4) =
        τ₀ d + ε d * (lam d / 4) + ε d * (2 * len d) := by ring
    rw [e1, e2, hk] at h1
    exact h1
  · -- common parameters of two strips
    rw [hτ, hτ] at hs
    rcases hsame d d' (x + lam d / 4) (x' + lam d' / 4)
      ⟨by linarith [hx.1, hlam d], by linarith [hx.2, hlenL d]⟩
      ⟨by linarith [hx'.1, hlam d'], by linarith [hx'.2, hlenL d']⟩ hs with ⟨rfl, h⟩ | ⟨hπ, h⟩
    · exact Or.inl ⟨rfl, by linarith⟩
    · have h1 := htwo d d' hπ
      have h2 := hlen' d d' hπ
      exact Or.inr ⟨hπ, by linarith [hx.2, hx'.2], by linarith [hx.2, hx'.2]⟩
  · -- a strip is outside the box
    have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ht
    obtain ⟨d₀, r₀, hr₀, hs⟩ := (hcube (5 / 2) (by norm_num) (by norm_num) (k d) _ t
      (by
        have := hdom d (x + lam d / 4) (by linarith [hlam d]) (by linarith [hlenL d])
        rwa [← hτ] at this) ht).1 hmem
    rw [hτ] at hs
    exact hnot d (x + lam d / 4) (by linarith) (by linarith) d₀ r₀ hr₀ hs
  · -- the strips cover the outside of the box
    obtain ⟨d₁, hk₁⟩ := hx
    have hnb' : ¬ ∃ d₀, ∃ r₀ ∈ Icc (-(5 / 2) : ℝ) (5 / 2),
        SameParam x (k d₀) s (portParam τ₀ ε lam d₀ r₀) :=
      fun h => hnb ((hcube (5 / 2) (by norm_num) (by norm_num) x s t hs ht).2 h)
    -- a parameter of a strip between the face and the face of return
    have hC : ∀ d ξ, lam d / 4 < ξ → ξ ≤ L d →
        (π d = none ∨ ∃ d', π d = some d' ∧ ξ < L d - lam d' / 4) →
        SameParam x (k d) s (τ₀ d + ε d * ξ) →
        ∃ d ξ, ξ ∈ Ioc 0 (len d) ∧
          SameParam x (k d) s (τ₀ d + ε d * (lam d / 4) + ε d * ξ) := by
      intro d ξ h1 h2 h3 hsm
      rcases le_or_gt ξ (len d + lam d / 4) with h4 | h4
      · refine ⟨d, ξ - lam d / 4, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hτ]
        simpa using hsm
      · rcases h3 with hπ | ⟨d', hπ, h5⟩
        · rw [hlenN d hπ] at h4
          linarith
        · have h6 := htwo d d' hπ
          have h7 := hlen' d d' hπ
          refine ⟨d', L d - ξ - lam d' / 4, ⟨by linarith, by linarith⟩, ?_⟩
          rw [hτ]
          have h8 := hsm.trans (hflip d d' hπ ξ)
          have e1 : L d - ξ - lam d' / 4 + lam d' / 4 = L d - ξ := by ring
          rwa [e1]
    by_cases hrib : s ∈ ribbonParams k τ₀ ε lam x
    · obtain ⟨d₀, r₀, hr₀, hs₀⟩ := hrib
      -- the parameter lies beyond a face
      obtain ⟨d₂, r₂, hr₂, hr₂', hs₂⟩ : ∃ d₂ r₂, 5 / 2 < r₂ ∧ r₂ ≤ 3 ∧
          SameParam x (k d₂) s (portParam τ₀ ε lam d₂ r₂) := by
        rcases lt_or_ge (5 / 2) r₀ with h1 | h1
        · exact ⟨d₀, r₀, h1, hr₀.2, hs₀⟩
        · have h2 : r₀ < -(5 / 2) := by
            by_contra hcon
            exact hnb' ⟨d₀, r₀, ⟨not_lt.1 hcon, h1⟩, hs₀⟩
          refine ⟨d₀ + 2, -r₀, by linarith, by linarith [hr₀.1], ?_⟩
          rw [hline.portParam_add_two, neg_neg, hline.k_add]
          exact hs₀
      have h3 : 3 * lam d₂ / 4 < L d₂ := hlen d₂
      have e1 : portParam τ₀ ε lam d₂ r₂ = τ₀ d₂ + ε d₂ * (lam d₂ * (r₂ - 9 / 4)) := rfl
      rw [e1] at hs₂
      have h4 : lam d₂ / 4 < lam d₂ * (r₂ - 9 / 4) := by nlinarith [hlam d₂]
      have h5 : lam d₂ * (r₂ - 9 / 4) ≤ 3 * lam d₂ / 4 := by nlinarith [hlam d₂]
      refine hC d₂ _ h4 (by linarith) ?_ hs₂
      rcases hπ : π d₂ with _ | d'
      · exact Or.inl rfl
      · obtain ⟨-, -, -, -, -, h6, -⟩ := hret d₂ d' hπ
        exact Or.inr ⟨d', rfl, by linarith [hlam d']⟩
    · obtain ⟨d, ξ, hξ, hsm⟩ := hcover x s hs ⟨d₁, hk₁⟩ hrib
      have hn : τ₀ d + ε d * ξ ∉ ribbonParams k τ₀ ε lam (k d) := fun h =>
        hrib (mem_ribbonParams_of_sameParam hsm h)
      have h1 := (not_congr (hball d ξ hξ)).1 hn
      rw [not_or, not_le] at h1
      refine hC d ξ (by linarith [hlam d]) hξ.2 ?_ hsm
      rcases hπ : π d with _ | d'
      · exact Or.inl rfl
      · refine Or.inr ⟨d', rfl, ?_⟩
        have h2 : ¬ L d - 3 * lam d' / 4 ≤ ξ := fun h => h1.2 ⟨d', hπ, h⟩
        linarith [hlam d']
  · -- the other bands miss the ball
    obtain ⟨d, r, -, hsm⟩ := (hcube 3 (by norm_num) le_rfl x s t hs ht).1 hmem
    exact hx d hsm.1.symm

/-- **The four strips of a flat crossing.**  Let a system of bands meet the ball of the chart
`φ` in the standard crossing, the two bands of the crossing being lengthwise pieces of bands of
the system, with the same side up if they lie on one band or on two rectangles.  Then the
outside of the box of the crossing is cut into four strips. -/
theorem exists_isPortStrips (hsys : IsBandSystem I b a) (hinj : InjOn φ standardBall)
    (hint : ∀ p ∈ standardBall, I.IsInteriorPoint (φ p)) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : bandSystemSet b a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0) :
    ∃ (k : Fin 4 → Fin n ⊕ Fin m) (τ ε lam len e : Fin 4 → ℝ) (π : Fin 4 → Option (Fin 4)),
      IsPortStrips b a φ k τ ε lam len e π := by
  have hline := isPortLine_of_crossing (e₁ := e₁) (e₂ := e₂) hsys hinj hint hc₁ hc₂ hover hunder
  -- the two bands of the crossing have the same side up
  have hsgn : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) →
      c₁ / |c₁| * e₁ = -(c₂ / |c₂| * e₂) := by
    intro h
    have h1 := hside h
    have hA : |c₁ / |c₁| * e₁| = 1 := by
      rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hc₁), he₁, one_mul]
    have hB : |c₂ / |c₂| * e₂| = 1 := by
      rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hc₂), he₂, one_mul]
    have hAB : c₁ / |c₁| * e₁ * (c₂ / |c₂| * e₂) < 0 := by
      have e1 : c₁ / |c₁| * e₁ * (c₂ / |c₂| * e₂) = c₁ * e₁ * (c₂ * e₂) / (|c₁| * |c₂|) := by
        field_simp
      rw [e1]
      exact div_neg_of_neg_of_pos h1 (mul_pos (abs_pos.2 hc₁) (abs_pos.2 hc₂))
    rcases eq_or_eq_neg_of_abs_eq hA with h2 | h2 <;>
      rcases eq_or_eq_neg_of_abs_eq hB with h3 | h3 <;> rw [h2, h3] at hAB ⊢ <;> linarith
  obtain ⟨τ, len, π, h⟩ := hline.exists_isPortStrips (b := b) (a := a) (φ := φ)
    (e := ![e₁, -e₂, -e₁, e₂]) (fun d => by fin_cases d <;> simp [he₁, he₂])
    (fun d ξ t hξ ht => sumElim_eq_flatEnd_of_crossing hc₁ hc₂ he₁ he₂ hover hunder d ξ t hξ ht)
    (fun c hc1 hc3 x s t hs ht =>
      sumElim_mem_image_cube_iff hsys hinj hc₁ hc₂ he₁ he₂ hover hunder hinter hc1 hc3 x hs
        (abs_le.1 ht))
    (fun d d' hdd => by
      have hsgn' : (x₂ = x₁ ∨ (x₂.isRight ∧ x₁.isRight)) →
          c₁ / |c₁| * e₁ = -(c₂ / |c₂| * e₂) := fun h =>
        hsgn (h.imp Eq.symm And.symm)
      fin_cases d <;> fin_cases d' <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at hdd ⊢ <;>
        first
        | rfl
        | ring1
        | (have h1 := hsgn hdd
           linarith)
        | (have h1 := hsgn' hdd
           linarith))
  exact ⟨_, τ, _, _, len, _, π, h⟩

end RelSmoothing

end Skein
