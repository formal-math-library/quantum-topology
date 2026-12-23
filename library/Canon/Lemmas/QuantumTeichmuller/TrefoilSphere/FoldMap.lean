/-
A map of a tetrahedron to the 3-sphere that folds it onto the complement of a Möbius band.
-/
import Canon.TuraevViro.GluedTetrahedra
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The folded prism in the 3-sphere

A point `x` of the tetrahedron has the prism coordinates `p = (x₀ + x₃, x₁, x₂)` in the triangle
and the height `ψ = x₁ + 2 x₂ + 3 x₃`.  Gluing the side opposite to `3` to the one opposite to
`0` in the order of the vertices is then the shift `(p, ψ) ↦ (rot p, ψ + 1)`, and the two other
sides fill the boundary of the prism.  The map `spherePoint` sends `(p, ψ)` to the sphere in
`ℂ²`, constant on the orbits of the shift; the boundary of the prism goes two to one onto a
Möbius band bounded by the trefoil `(√3/2 e(2a), 1/2 e(3a))`, `e(a) = exp(2πia)`.

## Main definitions

* `QuantumTeichmuller.TrefoilSphere.rot`, `prism`, `height`: the coordinates.
* `QuantumTeichmuller.TrefoilSphere.spherePoint`: the map to the sphere.
-/

noncomputable section

open scoped Real

namespace QuantumTeichmuller.TrefoilSphere

/-- The point `exp (2πit)` of the unit circle. -/
def turn (t : ℝ) : ℂ :=
  Complex.exp ((2 * π * t : ℝ) * Complex.I)

theorem norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_ne_zero (t : ℝ) : turn t ≠ 0 := Complex.exp_ne_zero _

theorem turn_add (s t : ℝ) : turn (s + t) = turn s * turn t := by
  rw [turn, turn, turn, ← Complex.exp_add]
  push_cast
  ring_nf

theorem turn_eq_iff {s t : ℝ} : turn s = turn t ↔ ∃ n : ℤ, s = t + n := by
  rw [turn, turn, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨n, h⟩ => ⟨n, ?_⟩, fun ⟨n, h⟩ => ⟨n, by subst h; push_cast; ring⟩⟩
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : ((s : ℝ) : ℂ) = ((t + n : ℝ) : ℂ) := by
    refine mul_left_cancel₀ h2 ?_
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast this

theorem turn_add_intCast (t : ℝ) (n : ℤ) : turn (t + n) = turn t :=
  turn_eq_iff.2 ⟨n, rfl⟩

theorem continuous_turn : Continuous turn := by unfold turn; fun_prop

theorem turn_re (t : ℝ) : (turn t).re = Real.cos (2 * π * t) := Complex.exp_ofReal_mul_I_re _

theorem turn_im (t : ℝ) : (turn t).im = Real.sin (2 * π * t) := Complex.exp_ofReal_mul_I_im _

/-- Every point of the unit circle is a turn. -/
theorem exists_turn_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ t, turn t = z := by
  refine ⟨z.arg / (2 * π), ?_⟩
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [turn, hz, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
  simp

/-! ## The prism -/

/-- The rotation of the triangle. -/
def rot (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![p 2, p 0, p 1]

theorem rot_apply (p : Fin 3 → ℝ) : rot p 0 = p 2 ∧ rot p 1 = p 0 ∧ rot p 2 = p 1 :=
  ⟨rfl, rfl, rfl⟩

theorem rot_three (p : Fin 3 → ℝ) : rot^[3] p = p := by
  funext i; fin_cases i <;> rfl

theorem rot_iterate_mod (n : ℕ) (p : Fin 3 → ℝ) : rot^[n] p = rot^[n % 3] p := by
  conv_lhs => rw [← Nat.mod_add_div n 3, Function.iterate_add_apply, Function.iterate_mul]
  congr 1
  exact Function.iterate_fixed (rot_three p) _

/-- The point of the triangle of a point of the tetrahedron. -/
def prism (x : Fin 4 → ℝ) : Fin 3 → ℝ := ![x 0 + x 3, x 1, x 2]

/-- The height of a point of the tetrahedron. -/
def height (x : Fin 4 → ℝ) : ℝ := x 1 + 2 * x 2 + 3 * x 3

theorem prism_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    prism x ∈ stdSimplex ℝ (Fin 3) := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [add_nonneg (hx.1 0) (hx.1 3), hx.1 1, hx.1 2]
  · simp [Fin.sum_univ_three, prism]
    linarith

theorem rot_mem {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) :
    rot p ∈ stdSimplex ℝ (Fin 3) := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    exacts [hp.1 2, hp.1 0, hp.1 1]
  · simp [Fin.sum_univ_three, rot]
    linarith

theorem height_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    0 ≤ height x ∧ height x ≤ 3 := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have := hx.1 0; have := hx.1 1; have := hx.1 2; have := hx.1 3
  constructor <;> simp only [height] <;> linarith

/-- The size of the homothetic triangle about the centre through a point. -/
def size (p : Fin 3 → ℝ) : ℝ := 1 - 3 * min (p 0) (min (p 1) (p 2))

/-- The radial coordinate: `0` at the centre and `1` on the sides. -/
def rad (p : Fin 3 → ℝ) : ℝ := 1 - 27 * (p 0 * p 1 * p 2)

/-- The angular coordinate, in turns: linear on each side of the homothetic triangle. -/
def ang (p : Fin 3 → ℝ) : ℝ :=
  if min (p 1) (p 2) ≤ p 0 then (p 1 - p 2) / (3 * size p)
  else 1 / 2 - (p 1 - p 2) / (6 * size p)

theorem size_rot (p : Fin 3 → ℝ) : size (rot p) = size p := by
  simp only [size, rot, Matrix.cons_val]
  rw [min_comm (p 2), min_assoc]

theorem rad_rot (p : Fin 3 → ℝ) : rad (rot p) = rad p := by
  simp only [rad, rot, Matrix.cons_val]; ring

theorem size_nonneg {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) : 0 ≤ size p := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  have := min_le_left (p 0) (min (p 1) (p 2))
  have h2 := min_le_right (p 0) (min (p 1) (p 2))
  have := h2.trans (min_le_left _ _); have := h2.trans (min_le_right _ _)
  simp only [size]; linarith

theorem size_le_one {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) : size p ≤ 1 := by
  have := le_min (hp.1 0) (le_min (hp.1 1) (hp.1 2))
  simp only [size]; linarith

/-- Only the centre has size zero. -/
theorem eq_centre_of_size_eq_zero {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3))
    (h : size p = 0) : p = fun _ => 1 / 3 := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  have := min_le_left (p 0) (min (p 1) (p 2))
  have h2 := min_le_right (p 0) (min (p 1) (p 2))
  have := h2.trans (min_le_left _ _); have := h2.trans (min_le_right _ _)
  simp only [size] at h
  funext i; fin_cases i <;> simp <;> linarith

/-- The point of size `ρ` at `t` on the side opposite to `2`. -/
def std (ρ t : ℝ) : Fin 3 → ℝ :=
  ![(1 - ρ) / 3 + ρ * (1 - t), (1 - ρ) / 3 + ρ * t, (1 - ρ) / 3]

theorem std_values {ρ t : ℝ} (h0 : 0 < ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    size (std ρ t) = ρ ∧ ang (std ρ t) = t / 3 ∧
      rad (std ρ t) = 1 - 27 * (((1 - ρ) / 3 + ρ * (1 - t)) * ((1 - ρ) / 3 + ρ * t) *
        ((1 - ρ) / 3)) := by
  have h1 : (1 - ρ) / 3 ≤ (1 - ρ) / 3 + ρ * t := by nlinarith
  have h2 : (1 - ρ) / 3 ≤ (1 - ρ) / 3 + ρ * (1 - t) := by nlinarith
  have hs : size (std ρ t) = ρ := by
    simp only [size, std, Matrix.cons_val, min_eq_right h1, min_eq_right h2]; ring
  refine ⟨hs, ?_, by simp [rad, std]⟩
  rw [ang, hs, if_pos]
  · simp only [std, Matrix.cons_val]
    field_simp
    ring
  · simp [std, h2]

/-- Away from the centre every point is a rotated standard point. -/
theorem exists_std {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (h : 0 < size p) :
    ∃ (k : ℕ) (t : ℝ), 0 ≤ t ∧ t < 1 ∧ p = rot^[k] (std (size p) t) := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  have main : ∀ (a b c : ℝ), a + b + c = 1 → c ≤ b → c < a → size p = 1 - 3 * c →
      0 ≤ (b - c) / size p ∧ (b - c) / size p < 1 ∧
        std (size p) ((b - c) / size p) = ![a, b, c] := by
    intro a b c hsum hb ha hρ
    refine ⟨div_nonneg (by linarith) h.le, (div_lt_one h).2 (by linarith), ?_⟩
    have e : size p * ((b - c) / size p) = b - c := mul_div_cancel₀ _ h.ne'
    funext i
    fin_cases i <;> simp [std, mul_sub, e] <;> linarith
  by_cases h2 : p 2 ≤ p 1 ∧ p 2 < p 0
  · obtain ⟨t0, t1, e⟩ := main (p 0) (p 1) (p 2) hs h2.1 h2.2
      (by rw [size, min_eq_right h2.1, min_eq_right h2.2.le])
    exact ⟨0, _, t0, t1, by rw [e]; funext i; fin_cases i <;> rfl⟩
  by_cases h1 : p 1 ≤ p 0 ∧ p 1 < p 2
  · obtain ⟨t0, t1, e⟩ := main (p 2) (p 0) (p 1) (by linarith) h1.1 h1.2
      (by rw [size, min_eq_left h1.2.le, min_eq_right h1.1])
    exact ⟨2, _, t0, t1, by rw [e]; funext i; fin_cases i <;> rfl⟩
  have h0 : p 0 ≤ p 2 ∧ p 0 < p 1 := by
    by_contra hc
    rcases lt_trichotomy (p 1) (p 2) with hlt | heq | hgt
    · grind
    · have : size p = 0 := by
        have : p 0 = p 1 := by grind
        simp only [size, this, heq, min_self]; linarith
      linarith
    · grind
  obtain ⟨t0, t1, e⟩ := main (p 1) (p 2) (p 0) (by linarith) h0.1 h0.2
    (by rw [size, min_eq_left (le_min h0.2.le h0.1)])
  exact ⟨1, _, t0, t1, by rw [e]; funext i; fin_cases i <;> rfl⟩

theorem turn_ang_rot {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (h : 0 < size p) :
    turn (ang (rot p)) = turn (ang p + 1 / 3) := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  rw [turn_eq_iff]
  have e := h.ne'
  simp only [ang, size_rot, (rot_apply p).1, (rot_apply p).2.1, (rot_apply p).2.2]
  split_ifs with ha hb hb
  · rcases le_total (p 1) (p 2) with h12 | h12
    · refine ⟨0, ?_⟩
      have : size p = 1 - 3 * p 1 := by
        rw [min_eq_left h12] at hb; rw [size, min_eq_left h12, min_eq_right hb]
      field_simp
      push_cast
      linarith
    · have h20 : p 2 = p 0 ∨ p 2 = p 1 := by
        rw [min_eq_right h12] at hb
        rcases min_le_iff.1 ha with hh | hh
        · exact Or.inl (le_antisymm hb hh)
        · exact Or.inr (le_antisymm h12 hh)
      have hρ : size p = 1 - 3 * p 2 := by
        rw [min_eq_right h12] at hb; rw [size, min_eq_right h12, min_eq_right hb]
      refine ⟨if p 2 = p 0 then -1 else 0, ?_⟩
      field_simp
      split_ifs with hc <;> push_cast <;> rcases h20 with h20 | h20 <;> grind
  · refine ⟨-1, ?_⟩
    have hb' := (not_le.1 hb)
    have : size p = 1 - 3 * p 0 := by rw [size, min_eq_left hb'.le]
    field_simp
    push_cast
    linarith
  · refine ⟨0, ?_⟩
    have ha' := lt_min_iff.1 (not_le.1 ha)
    have : size p = 1 - 3 * p 2 := by
      rw [size, min_eq_right (ha'.2.le : p 2 ≤ p 1), min_eq_right ha'.1.le]
    field_simp
    push_cast
    linarith
  · exfalso
    have ha' := lt_min_iff.1 (not_le.1 ha)
    exact hb ((min_le_right _ _).trans ha'.1.le)

/-! ## The map to the sphere -/

/-- The second complex coordinate. -/
def wPart (p : Fin 3 → ℝ) (ψ : ℝ) : ℂ :=
  turn ψ * ((1 - 3 / 4 * rad p : ℝ) + (rad p / 4 : ℝ) * turn (3 * ang p))

/-- The first complex coordinate. -/
def zPart (p : Fin 3 → ℝ) (ψ : ℝ) : ℂ :=
  Real.sqrt (1 - ‖wPart p ψ‖ ^ 2) * turn (ang p + 2 * ψ / 3)

theorem rad_mem {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) : 0 ≤ rad p ∧ rad p ≤ 1 := by
  have hs := hp.2
  rw [Fin.sum_univ_three] at hs
  have := hp.1 0; have := hp.1 1; have := hp.1 2
  have h : 0 ≤ p 0 * p 1 * p 2 := by positivity
  refine ⟨?_, by simp only [rad]; linarith⟩
  have key : 27 * (p 0 * p 1 * p 2) ≤ (p 0 + p 1 + p 2) ^ 3 := by
    nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 1 - p 2), sq_nonneg (p 0 - p 2),
      mul_nonneg (hp.1 0) (sq_nonneg (p 1 - p 2)), mul_nonneg (hp.1 1) (sq_nonneg (p 0 - p 2)),
      mul_nonneg (hp.1 2) (sq_nonneg (p 0 - p 1))]
  rw [hs, one_pow] at key
  simp only [rad]; linarith

theorem norm_wPart_le {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (ψ : ℝ) :
    ‖wPart p ψ‖ ≤ 1 - rad p / 2 := by
  obtain ⟨h0, h1⟩ := rad_mem hp
  rw [wPart, norm_mul, norm_turn, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_turn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- The point of the sphere. -/
def spherePoint (p : Fin 3 → ℝ) (ψ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(zPart p ψ).re, (zPart p ψ).im, (wPart p ψ).re, (wPart p ψ).im]

theorem norm_spherePoint {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (ψ : ℝ) :
    ‖spherePoint p ψ‖ = 1 := by
  have hw := norm_wPart_le hp ψ
  have h0 := (rad_mem hp).1
  have hz : ‖zPart p ψ‖ ^ 2 = 1 - ‖wPart p ψ‖ ^ 2 := by
    rw [zPart, norm_mul, norm_turn, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by nlinarith [norm_nonneg (wPart p ψ)])]
  have h : ‖spherePoint p ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spherePoint, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hz
    nlinarith
  simpa [pow_eq_one_iff_of_nonneg] using h

theorem spherePoint_eq_iff {p p' : Fin 3 → ℝ} {ψ ψ' : ℝ} :
    spherePoint p ψ = spherePoint p' ψ' ↔
      zPart p ψ = zPart p' ψ' ∧ wPart p ψ = wPart p' ψ' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by simp [spherePoint, h1, h2]⟩
  have hc (i : Fin 4) := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  exact ⟨Complex.ext (hc 0) (hc 1), Complex.ext (hc 2) (hc 3)⟩

/-- The shift does not move the point of the sphere. -/
theorem spherePoint_rot {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (ψ : ℝ) :
    spherePoint (rot p) (ψ + 1) = spherePoint p ψ := by
  rcases (size_nonneg hp).eq_or_lt with h | h
  · have e := eq_centre_of_size_eq_zero hp h.symm
    have er : rot p = p := by subst e; funext i; fin_cases i <;> rfl
    have hr : rad p = 0 := by subst e; norm_num [rad]
    have hw : ∀ s, wPart p s = turn s := fun s => by simp [wPart, hr]
    rw [er, spherePoint_eq_iff]
    constructor
    · simp [zPart, hw, norm_turn]
    · rw [hw, hw]; exact_mod_cast turn_add_intCast ψ 1
  · obtain ⟨n, hn⟩ := turn_eq_iff.1 (turn_ang_rot hp h)
    have e3 : turn (3 * ang (rot p)) = turn (3 * ang p) :=
      turn_eq_iff.2 ⟨1 + 3 * n, by rw [hn]; push_cast; ring⟩
    have e1 : turn (ψ + 1) = turn ψ := turn_eq_iff.2 ⟨1, by simp⟩
    have hw : wPart (rot p) (ψ + 1) = wPart p ψ := by rw [wPart, wPart, rad_rot, e3, e1]
    rw [spherePoint_eq_iff, zPart, zPart, hw]
    refine ⟨?_, rfl⟩
    congr 1
    exact turn_eq_iff.2 ⟨1 + n, by rw [hn]; push_cast; ring⟩

theorem spherePoint_rot_iterate {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (ψ : ℝ)
    (k : ℕ) : spherePoint (rot^[k] p) (ψ + k) = spherePoint p ψ := by
  induction k generalizing p ψ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← spherePoint_rot hp ψ, ← ih (rot_mem hp) (ψ + 1)]
    congr 1
    push_cast; ring

theorem spherePoint_add_three (p : Fin 3 → ℝ) (ψ : ℝ) (n : ℤ) :
    spherePoint p (ψ + 3 * n) = spherePoint p ψ := by
  have hw : wPart p (ψ + 3 * n) = wPart p ψ := by
    rw [wPart, wPart, show turn (ψ + 3 * n) = turn ψ from turn_eq_iff.2 ⟨3 * n, by push_cast; ring⟩]
  rw [spherePoint_eq_iff, zPart, zPart, hw]
  exact ⟨by rw [show turn (ang p + 2 * (ψ + 3 * n) / 3) = turn (ang p + 2 * ψ / 3) from
    turn_eq_iff.2 ⟨2 * n, by push_cast; ring⟩], rfl⟩

/-- The two sides of the boundary of the prism are folded onto each other. -/
theorem spherePoint_fold {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : x 1 = 0) :
    spherePoint (prism ![x 0, x 2, 0, x 3]) (height ![x 0, x 2, 0, x 3]) =
      spherePoint (prism x) (height x) := by
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have := hx.1 0; have := hx.1 2; have := hx.1 3
  have hp : prism x = ![x 0 + x 3, 0, x 2] := by simp [prism, h]
  have hq : prism ![x 0, x 2, 0, x 3] = ![x 0 + x 3, x 2, 0] := by simp [prism]
  have m : min 0 (x 2) = 0 := min_eq_left (hx.1 2)
  have m' : min (x 2) 0 = 0 := min_eq_right (hx.1 2)
  have hp0 : (0 : ℝ) ≤ x 0 + x 3 := add_nonneg (hx.1 0) (hx.1 3)
  have a1 : ang (prism x) = -(x 2) / 3 := by
    simp [hp, ang, size, m, hp0]
  have a2 : ang (prism ![x 0, x 2, 0, x 3]) = x 2 / 3 := by
    simp [hq, ang, size, m', hp0]
  have r1 : rad (prism x) = 1 := by simp [hp, rad]
  have r2 : rad (prism ![x 0, x 2, 0, x 3]) = 1 := by simp [hq, rad]
  have hh : height x = height ![x 0, x 2, 0, x 3] + x 2 := by simp [height, h]; ring
  have hw : wPart (prism ![x 0, x 2, 0, x 3]) (height ![x 0, x 2, 0, x 3]) =
      wPart (prism x) (height x) := by
    have c1 : turn (height ![x 0, x 2, 0, x 3]) * turn (3 * (x 2 / 3)) = turn (height x) := by
      rw [← turn_add, hh]; ring_nf
    have c2 : turn (height x) * turn (3 * (-(x 2) / 3)) = turn (height ![x 0, x 2, 0, x 3]) := by
      rw [← turn_add, hh]; ring_nf
    rw [wPart, wPart, r1, r2, a1, a2, show (1 - 3 / 4 * 1 : ℝ) = 1 / 4 by norm_num]
    linear_combination ((1 / 4 : ℝ) : ℂ) * c1 - ((1 / 4 : ℝ) : ℂ) * c2
  rw [spherePoint_eq_iff, zPart, zPart, hw]
  refine ⟨?_, rfl⟩
  rw [a1, a2, hh]
  congr 2
  ring

end QuantumTeichmuller.TrefoilSphere

end
