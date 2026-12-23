/-
Homeomorphisms of the 3-sphere in suspension coordinates.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Suspension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Straightening an arc over the diagram

A map of the cube of suspension coordinates that respects their identifications gives a map of
`S³`.  Bending the coordinates piecewise linearly, one homeomorphism of `S³` takes an arc
`θ ↦ (θ, γ θ, η θ)` to the equator of a quarter sphere and keeps the poles, the vertical arcs over
the graph of `γ` and the outer meridian.

## Main results

* `QuantumHyperbolic.BraidComplex.exists_continuous_descend`: maps of the cube give maps of `S³`.
* `QuantumHyperbolic.BraidComplex.exists_straighten`: the homeomorphism.
-/

noncomputable section

open Metric Real Set Function
open scoped Topology

namespace QuantumHyperbolic.BraidComplex

/-- The hat of a point `u` of `(-1, 1)`: one at `u`, zero at `± 1`, linear on both sides. -/
def hat (u x : ℝ) : ℝ := min ((x + 1) / (u + 1)) ((1 - x) / (1 - u))

/-- The piecewise linear map that fixes `± 1` and takes `u` to `v`. -/
def bend (u v x : ℝ) : ℝ := x + (v - u) * hat u x

variable {u v x : ℝ}

theorem hat_of_le (hu : |u| < 1) (hx : x ≤ u) : hat u x = (x + 1) / (u + 1) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  refine min_eq_left ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem hat_of_ge (hu : |u| < 1) (hx : u ≤ x) : hat u x = (1 - x) / (1 - u) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  refine min_eq_right ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem bend_add_one (hu : |u| < 1) (hx : x ≤ u) :
    bend u v x + 1 = (x + 1) * ((v + 1) / (u + 1)) := by
  have : u + 1 ≠ 0 := by linarith [(abs_lt.1 hu).1]
  rw [bend, hat_of_le hu hx]
  field_simp
  ring

theorem one_sub_bend (hu : |u| < 1) (hx : u ≤ x) :
    1 - bend u v x = (1 - x) * ((1 - v) / (1 - u)) := by
  have : (1 : ℝ) - u ≠ 0 := by linarith [(abs_lt.1 hu).2]
  rw [bend, hat_of_ge hu hx]
  field_simp
  ring

theorem bend_le (hu : |u| < 1) (hv : |v| < 1) (hx : x ≤ u) : bend u v x ≤ v := by
  obtain ⟨a, b⟩ := abs_lt.1 hu
  obtain ⟨c, d⟩ := abs_lt.1 hv
  have := bend_add_one (v := v) hu hx
  have h : (x + 1) * ((v + 1) / (u + 1)) ≤ (u + 1) * ((v + 1) / (u + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by linarith))
  rw [mul_div_cancel₀ _ (by linarith : u + 1 ≠ 0)] at h
  linarith

theorem le_bend (hu : |u| < 1) (hv : |v| < 1) (hx : u ≤ x) : v ≤ bend u v x := by
  obtain ⟨a, b⟩ := abs_lt.1 hu
  obtain ⟨c, d⟩ := abs_lt.1 hv
  have := one_sub_bend (v := v) hu hx
  have h : (1 - x) * ((1 - v) / (1 - u)) ≤ (1 - u) * ((1 - v) / (1 - u)) :=
    mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by linarith))
  rw [mul_div_cancel₀ _ (by linarith : 1 - u ≠ 0)] at h
  linarith

theorem bend_bend (hu : |u| < 1) (hv : |v| < 1) (x : ℝ) : bend v u (bend u v x) = x := by
  rcases le_total x u with hx | hx
  · have h := bend_add_one (v := u) hv (bend_le hu hv hx)
    rw [bend_add_one hu hx] at h
    have h1 : u + 1 ≠ 0 := by linarith [(abs_lt.1 hu).1]
    have h2 : v + 1 ≠ 0 := by linarith [(abs_lt.1 hv).1]
    field_simp at h
    linarith
  · have h := one_sub_bend (v := u) hv (le_bend hu hv hx)
    rw [one_sub_bend hu hx] at h
    have h1 : (1 : ℝ) - u ≠ 0 := by linarith [(abs_lt.1 hu).2]
    have h2 : (1 : ℝ) - v ≠ 0 := by linarith [(abs_lt.1 hv).2]
    field_simp at h
    linarith

theorem bend_apply_self (hu : |u| < 1) : bend u v u = v := by
  have : u + 1 ≠ 0 := by linarith [(abs_lt.1 hu).1]
  rw [bend, hat_of_le hu le_rfl, div_self this]
  ring

theorem bend_of_abs_eq_one (hu : |u| < 1) (hx : |x| = 1) : bend u v x = x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  rcases (abs_eq zero_le_one).1 hx with rfl | rfl
  · rw [bend, hat_of_ge hu h2.le]
    simp
  · rw [bend, hat_of_le hu h1.le]
    simp

theorem bend_zero_zero (x : ℝ) : bend 0 0 x = x := by simp [bend]

theorem abs_bend_le_one (hu : |u| < 1) (hv : |v| < 1) (hx : |x| ≤ 1) : |bend u v x| ≤ 1 := by
  obtain ⟨a, b⟩ := abs_lt.1 hu
  obtain ⟨c, d⟩ := abs_lt.1 hv
  obtain ⟨e, f⟩ := abs_le.1 hx
  rw [abs_le]
  rcases le_total x u with h | h
  · have h1 := bend_le hu hv h
    have h2 := bend_add_one (v := v) hu h
    have h3 : 0 ≤ (x + 1) * ((v + 1) / (u + 1)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    constructor <;> linarith
  · have h1 := le_bend hu hv h
    have h2 := one_sub_bend (v := v) hu h
    have h3 : 0 ≤ (1 - x) * ((1 - v) / (1 - u)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    constructor <;> linarith

theorem continuousOn_bend {α : Type*} [TopologicalSpace α] {s : Set α} {f g h : α → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s)
    (hlt : ∀ a ∈ s, |f a| < 1) : ContinuousOn (fun a => bend (f a) (g a) (h a)) s := by
  refine hh.add ((hg.sub hf).mul ?_)
  refine ((hh.add continuousOn_const).div (hf.add continuousOn_const) fun a ha => ?_).inf
    ((continuousOn_const.sub hh).div (continuousOn_const.sub hf) fun a ha => ?_)
  · have := (abs_lt.1 (hlt a ha)).1; simp; linarith
  · have := (abs_lt.1 (hlt a ha)).2; simp; linarith

/-- The odd piecewise linear function on `[-π, π]` that is one at `β` and zero at `± π`. -/
def oddHat (β ψ : ℝ) : ℝ := max (min (ψ / β) ((π - ψ) / (π - β))) ((-π - ψ) / (π - β))

/-- The odd piecewise linear map of `[-π, π]` that fixes `± π` and takes `β` to `β'`. -/
def turn (β β' ψ : ℝ) : ℝ := ψ + (β' - β) * oddHat β ψ

variable {β β' ψ : ℝ}

theorem turn_inner (h0 : 0 < β) (h1 : β < π) (hψ : |ψ| ≤ β) : turn β β' ψ = ψ * (β' / β) := by
  obtain ⟨a, b⟩ := abs_le.1 hψ
  have e1 : min (ψ / β) ((π - ψ) / (π - β)) = ψ / β := by
    refine min_eq_left ?_
    rw [div_le_div_iff₀ h0 (by linarith)]
    nlinarith
  have e2 : max (ψ / β) ((-π - ψ) / (π - β)) = ψ / β := by
    refine max_eq_left ?_
    rw [div_le_div_iff₀ (by linarith) h0]
    nlinarith
  rw [turn, oddHat, e1, e2]
  field_simp
  ring

theorem turn_right (h0 : 0 < β) (h1 : β < π) (ha : β ≤ ψ) :
    π - turn β β' ψ = (π - ψ) * ((π - β') / (π - β)) := by
  have e1 : min (ψ / β) ((π - ψ) / (π - β)) = (π - ψ) / (π - β) := by
    refine min_eq_right ?_
    rw [div_le_div_iff₀ (by linarith) h0]
    nlinarith
  have e2 : max ((π - ψ) / (π - β)) ((-π - ψ) / (π - β)) = (π - ψ) / (π - β) :=
    max_eq_left ((div_le_div_iff_of_pos_right (by linarith)).2 (by linarith))
  have : π - β ≠ 0 := by linarith
  rw [turn, oddHat, e1, e2]
  field_simp
  ring

theorem turn_left (h0 : 0 < β) (h1 : β < π) (ha : ψ ≤ -β) :
    turn β β' ψ + π = (ψ + π) * ((π - β') / (π - β)) := by
  have hneg : ψ / β ≤ (-π - ψ) / (π - β) := by
    rw [div_le_div_iff₀ h0 (by linarith)]
    nlinarith
  have e2 : max (min (ψ / β) ((π - ψ) / (π - β))) ((-π - ψ) / (π - β)) =
      (-π - ψ) / (π - β) :=
    max_eq_right ((min_le_left _ _).trans hneg)
  have : π - β ≠ 0 := by linarith
  rw [turn, oddHat, e2]
  field_simp
  ring

theorem turn_mem (h0 : 0 < β) (h1 : β < π) (h0' : 0 < β') (h1' : β' < π) (hψ : |ψ| ≤ π) :
    |turn β β' ψ| ≤ π ∧ (|ψ| ≤ β → |turn β β' ψ| ≤ β') ∧
      turn β' β (turn β β' ψ) = ψ := by
  obtain ⟨a, b⟩ := abs_le.1 hψ
  have hr : 0 ≤ (π - β') / (π - β) := div_nonneg (by linarith) (by linarith)
  rcases le_or_gt |ψ| β with hi | ho
  · have hle : |turn β β' ψ| ≤ β' := by
      rw [turn_inner h0 h1 hi, abs_mul, abs_of_pos (div_pos h0' h0)]
      calc |ψ| * (β' / β) ≤ β * (β' / β) :=
            mul_le_mul_of_nonneg_right hi (div_pos h0' h0).le
        _ = β' := mul_div_cancel₀ _ h0.ne'
    refine ⟨hle.trans h1'.le, fun _ => hle, ?_⟩
    rw [turn_inner h0' h1' hle, turn_inner h0 h1 hi]
    field_simp
  · have hd : π - β ≠ 0 := by linarith
    have hd' : π - β' ≠ 0 := by linarith
    rcases lt_abs.1 ho with hp | hn
    · have h := turn_right (β' := β') h0 h1 hp.le
      have hle : 0 ≤ (π - ψ) * ((π - β') / (π - β)) := mul_nonneg (by linarith) hr
      have hge : β' ≤ turn β β' ψ := by
        have : (π - ψ) * ((π - β') / (π - β)) ≤ (π - β) * ((π - β') / (π - β)) :=
          mul_le_mul_of_nonneg_right (by linarith) hr
        rw [mul_div_cancel₀ _ hd] at this
        linarith
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hc => absurd hc (not_le.2 ho), ?_⟩
      have h' := turn_right (β' := β) h0' h1' hge
      rw [h] at h'
      field_simp at h'
      linarith
    · have h := turn_left (β' := β') h0 h1 (show ψ ≤ -β by linarith)
      have hle : 0 ≤ (ψ + π) * ((π - β') / (π - β)) := mul_nonneg (by linarith) hr
      have hge : turn β β' ψ ≤ -β' := by
        have : (ψ + π) * ((π - β') / (π - β)) ≤ (π - β) * ((π - β') / (π - β)) :=
          mul_le_mul_of_nonneg_right (by linarith) hr
        rw [mul_div_cancel₀ _ hd] at this
        linarith
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun hc => absurd hc (not_le.2 ho), ?_⟩
      have h' := turn_left (β' := β) h0' h1' hge
      rw [h] at h'
      field_simp at h'
      linarith

theorem turn_pi (h0 : 0 < β) (h1 : β < π) : turn β β' π = π ∧ turn β β' (-π) = -π := by
  have := turn_right (β' := β') h0 h1 h1.le
  have := turn_left (β' := β') h0 h1 (neg_le_neg h1.le)
  constructor <;> simp at * <;> linarith

theorem continuous_turn : Continuous (turn β β') := by unfold turn oddHat; fun_prop

/-- The cube of the suspension coordinates around a middle angle. -/
def cube : Set (ℝ × ℝ × ℝ) := Icc (-π) π ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)

/-- The point with given coordinates, the angle counted from `m`. -/
def cubePoint (m : ℝ) (x : ℝ × ℝ × ℝ) : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  suspensionPoint (m + x.1) x.2.1 x.2.2

theorem mem_cube {x : ℝ × ℝ × ℝ} :
    x ∈ cube ↔ |x.1| ≤ π ∧ |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1 := by
  simp only [cube, Set.mem_prod, mem_Icc, abs_le]

theorem suspensionPoint_val {c h : ℝ} (hc : |c| ≤ 1) (hh : |h| ≤ 1) (θ : ℝ) :
    (suspensionPoint θ c h).1 = suspensionVec θ c h := by
  obtain ⟨a, b⟩ := abs_le.1 hc
  obtain ⟨d, e⟩ := abs_le.1 hh
  simp [suspensionPoint, min_eq_left b, max_eq_right a, min_eq_left e, max_eq_right d]

theorem suspensionPoint_eq_of_abs_height {c c' h : ℝ} (hc : |c| ≤ 1) (hc' : |c'| ≤ 1)
    (hh : |h| = 1) (θ θ' : ℝ) : suspensionPoint θ c h = suspensionPoint θ' c' h := by
  have : h ^ 2 = 1 := by rw [← sq_abs, hh, one_pow]
  apply Subtype.ext
  rw [suspensionPoint_val hc hh.le, suspensionPoint_val hc' hh.le]
  simp [suspensionVec, this]

theorem suspensionPoint_eq_of_abs_colat {c h : ℝ} (hc : |c| = 1) (hh : |h| ≤ 1) (θ θ' : ℝ) :
    suspensionPoint θ c h = suspensionPoint θ' c h := by
  have : c ^ 2 = 1 := by rw [← sq_abs, hc, one_pow]
  apply Subtype.ext
  rw [suspensionPoint_val hc.le hh, suspensionPoint_val hc.le hh]
  simp [suspensionVec, this]

theorem suspensionPoint_add_two_pi (θ c h : ℝ) :
    suspensionPoint (θ + 2 * π) c h = suspensionPoint θ c h := by
  apply Subtype.ext
  simp [suspensionPoint, suspensionVec]

theorem sqrt_one_sub_sq_pos {c : ℝ} (hc : |c| < 1) : 0 < √(1 - c ^ 2) :=
  sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one c).2 hc))

/-- Every point of `S³` has coordinates in the cube. -/
theorem exists_cubePoint_eq (m : ℝ) (y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ x ∈ cube, cubePoint m x = y := by
  have hn : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
    have h : ‖y.1‖ = 1 := by simp
    rw [EuclideanSpace.norm_eq, sqrt_eq_one] at h
    simpa [Fin.sum_univ_four] using h
  have hh : |y.1 2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
  set r := √(1 - y.1 2 ^ 2) with hr
  have hr2 : r ^ 2 = 1 - y.1 2 ^ 2 := sq_sqrt (by nlinarith)
  rcases eq_or_ne r 0 with hr0 | hr0
  · refine ⟨(0, 0, y.1 2), mem_cube.2 ⟨by simp [pi_nonneg], by simp, hh⟩, ?_⟩
    rw [hr0] at hr2
    have h01 : y.1 0 = 0 ∧ y.1 1 = 0 ∧ y.1 3 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    apply Subtype.ext
    rw [cubePoint, suspensionPoint_val (by simp) hh]
    ext i
    fin_cases i <;> simp [suspensionVec, ← hr, hr0, h01]
  · set c := y.1 3 / r
    have hc2 : c ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity), hr2]
      nlinarith
    have hc : |c| ≤ 1 := (sq_le_one_iff_abs_le_one c).1 hc2
    set z : ℂ := ⟨y.1 0, y.1 1⟩
    have hz : r * √(1 - c ^ 2) = ‖z‖ := by
      rw [Complex.norm_def, ← sqrt_sq (show (0 : ℝ) ≤ r from sqrt_nonneg _),
        ← sqrt_mul (sq_nonneg r), mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hr0),
        hr2, Complex.normSq_apply]
      congr 1
      simp only [z]
      linarith
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |z.arg - m - k * (2 * π)| ≤ π := by
      refine ⟨round ((z.arg - m) / (2 * π)), ?_⟩
      have h := abs_sub_round ((z.arg - m) / (2 * π))
      have e : z.arg - m - round ((z.arg - m) / (2 * π)) * (2 * π) =
          ((z.arg - m) / (2 * π) - round ((z.arg - m) / (2 * π))) * (2 * π) := by
        field_simp
      rw [e, abs_mul, abs_of_pos two_pi_pos]
      nlinarith [pi_pos]
    refine ⟨(z.arg - m - k * (2 * π), c, y.1 2), mem_cube.2 ⟨hk, hc, hh⟩, ?_⟩
    apply Subtype.ext
    rw [cubePoint, suspensionPoint_val hc hh]
    simp only [suspensionVec, ← hr]
    have e : m + (z.arg - m - k * (2 * π)) = z.arg - k * (2 * π) := by ring
    rw [e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
    ext i
    fin_cases i
    · simp [hz, Complex.norm_mul_cos_arg]
      rfl
    · simp [hz, Complex.norm_mul_sin_arg]
      rfl
    · simp
    · simp [c, mul_div_cancel₀ _ hr0]

/-- Coordinates of one point differ by the identifications only. -/
theorem cubePoint_congr {m m' : ℝ} {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : MapsTo f cube cube)
    (hheight : ∀ x ∈ cube, |x.2.2| = 1 → (f x).2.2 = x.2.2)
    (hcolat : ∀ x ∈ cube, |x.2.1| = 1 → (f x).2 = x.2)
    (hπ : ∀ c h, (π, c, h) ∈ cube → cubePoint m' (f (π, c, h)) = cubePoint m' (f (-π, c, h)))
    {x y : ℝ × ℝ × ℝ} (hx : x ∈ cube) (hy : y ∈ cube) (hxy : cubePoint m x = cubePoint m y) :
    cubePoint m' (f x) = cubePoint m' (f y) := by
  obtain ⟨hx1, hx2, hx3⟩ := mem_cube.1 hx
  obtain ⟨hy1, hy2, hy3⟩ := mem_cube.1 hy
  obtain ⟨-, hfx, -⟩ := mem_cube.1 (hf hx)
  obtain ⟨-, hfy, -⟩ := mem_cube.1 (hf hy)
  have hv := congrArg Subtype.val hxy
  simp only [cubePoint, suspensionPoint_val hx2 hx3, suspensionPoint_val hy2 hy3] at hv
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) hv
  have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) hv
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) hv
  have e3 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) hv
  simp [suspensionVec] at e0 e1 e2 e3
  rw [← e2] at e0 e1 e3
  rcases hx3.eq_or_lt with hh | hh
  · have a := hheight x hx hh
    have b := hheight y hy (by rw [← e2, hh])
    rw [cubePoint, cubePoint, a, b, ← e2]
    exact suspensionPoint_eq_of_abs_height hfx hfy hh _ _
  have hsh := sqrt_one_sub_sq_pos hh
  have ec : x.2.1 = y.2.1 := mul_left_cancel₀ hsh.ne' e3
  rcases hx2.eq_or_lt with hc | hc
  · rw [cubePoint, cubePoint, hcolat x hx hc, hcolat y hy (by rw [← ec, hc]), ← ec, ← e2]
    exact suspensionPoint_eq_of_abs_colat hc hx3 _ _
  have hsc := sqrt_one_sub_sq_pos hc
  rw [← ec] at e0 e1
  have hcos : cos (m + x.1) = cos (m + y.1) :=
    mul_left_cancel₀ (mul_pos hsh hsc).ne' e0
  have hsin : sin (m + x.1) = sin (m + y.1) :=
    mul_left_cancel₀ (mul_pos hsh hsc).ne' e1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have hk' : x.1 - y.1 = 2 * π * k := by linarith
  obtain ⟨a, b⟩ := abs_le.1 hx1
  obtain ⟨d, e⟩ := abs_le.1 hy1
  have hkle : (k : ℝ) ≤ 1 := by nlinarith [pi_pos]
  have hkge : (-1 : ℝ) ≤ k := by nlinarith [pi_pos]
  have hkle' : k ≤ 1 := by exact_mod_cast hkle
  have hkge' : -1 ≤ k := by exact_mod_cast hkge
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl | rfl | rfl
  · push_cast at hk'
    rw [show x = (-π, x.2.1, x.2.2) from Prod.ext (show x.1 = -π by linarith) rfl,
      show y = (π, x.2.1, x.2.2) from Prod.ext (show y.1 = π by linarith)
        (Prod.ext ec.symm e2.symm)]
    exact (hπ _ _ (mem_cube.2 ⟨(abs_of_pos pi_pos).le, hx2, hx3⟩)).symm
  · push_cast at hk'
    rw [show x = y from Prod.ext (by linarith) (Prod.ext ec e2)]
  · push_cast at hk'
    rw [show x = (π, x.2.1, x.2.2) from Prod.ext (show x.1 = π by linarith) rfl,
      show y = (-π, x.2.1, x.2.2) from Prod.ext (show y.1 = -π by linarith)
        (Prod.ext ec.symm e2.symm)]
    exact hπ _ _ (mem_cube.2 ⟨(abs_of_pos pi_pos).le, hx2, hx3⟩)

/-- **A map of the cube that respects the identifications gives a map of the sphere.** -/
theorem exists_continuous_descend (m m' : ℝ) {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hc : ContinuousOn f cube) (hf : MapsTo f cube cube)
    (hheight : ∀ x ∈ cube, |x.2.2| = 1 → (f x).2.2 = x.2.2)
    (hcolat : ∀ x ∈ cube, |x.2.1| = 1 → (f x).2 = x.2)
    (hπ : ∀ c h, (π, c, h) ∈ cube → cubePoint m' (f (π, c, h)) = cubePoint m' (f (-π, c, h))) :
    ∃ F : C((sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∀ x ∈ cube, F (cubePoint m x) = cubePoint m' (f x) := by
  choose sec hsec hsec' using exists_cubePoint_eq m
  let F : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      fun y => cubePoint m' (f (sec y))
  have hF : ∀ x ∈ cube, F (cubePoint m x) = cubePoint m' (f x) := fun x hx =>
    cubePoint_congr hf hheight hcolat hπ (hsec _) hx (hsec' _)
  have hq : ∀ k : ℝ, Continuous (cubePoint k) := fun k =>
    continuous_suspensionPoint.comp (show Continuous fun x : ℝ × ℝ × ℝ => (k + x.1, x.2.1, x.2.2) by
      fun_prop)
  have : CompactSpace cube :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hc' : Continuous fun x : cube => cubePoint m x := (hq m).comp continuous_subtype_val
  have hquot : Topology.IsQuotientMap fun x : cube => cubePoint m x :=
    hc'.isClosedMap.isQuotientMap hc' fun y => ⟨⟨sec y, hsec y⟩, hsec' y⟩
  refine ⟨⟨F, hquot.continuous_iff.2 ?_⟩, hF⟩
  have : F ∘ (fun x : cube => cubePoint m x) = fun x : cube => cubePoint m' (f x) :=
    funext fun x => hF x x.2
  rw [this]
  exact (hq m').comp (continuousOn_iff_continuous_domRestrict.1 hc)

/-- The value of a function of the angle near the arc, tapered to zero at the opposite angle. -/
def tapered (γ : ℝ → ℝ) (m β ψ : ℝ) : ℝ :=
  γ (m + max (-β) (min ψ β)) * max 0 (min 1 ((π - |ψ|) / (π - β)))

theorem tapered_spec {γ : ℝ → ℝ} (hγ : Continuous γ) (hγ1 : ∀ θ, |γ θ| < 1) (m : ℝ)
    (h1 : β < π) :
    Continuous (tapered γ m β) ∧ (∀ ψ, |tapered γ m β ψ| < 1) ∧
      (∀ ψ, |ψ| ≤ β → tapered γ m β ψ = γ (m + ψ)) ∧ (∀ ψ, |ψ| = π → tapered γ m β ψ = 0) := by
  refine ⟨by unfold tapered; fun_prop, fun ψ => ?_, fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · rw [tapered, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans_lt
      (hγ1 _)
  · obtain ⟨a, b⟩ := abs_le.1 hψ
    have : 1 ≤ (π - |ψ|) / (π - β) := by rw [one_le_div (by linarith)]; linarith
    rw [tapered, min_eq_left b, max_eq_right a, min_eq_left this, max_eq_right zero_le_one, mul_one]
  · rw [tapered, hψ]
    simp

/-- **Straightening.** A homeomorphism of `S³` takes the graph of `γ` over `[m - β, m + β]` to the
equator over `[-π/2, π/2]`, the heights over it linearly with `η` to `0`, fixes the outer
meridian, and is onto the quarter sphere only from the region over the graph. -/
theorem exists_straighten {m β : ℝ} (hβ : 0 < β) (hβπ : β < π) {γ η : ℝ → ℝ} (hγ : Continuous γ)
    (hη : Continuous η) (hγ1 : ∀ θ, |γ θ| < 1) (hη1 : ∀ θ, |η θ| < 1) :
    ∃ Ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ ψ h, |ψ| ≤ β → |h| ≤ 1 → Ψ (suspensionPoint (m + ψ) (γ (m + ψ)) h) =
        suspensionPoint (ψ * (π / 2 / β)) 0 (bend (η (m + ψ)) 0 h)) ∧
      (∀ p ∈ outerMeridian, Ψ p = p) ∧
      ∀ y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), 0 ≤ y.1 0 → 0 ≤ y.1 3 →
        ∃ ψ c h, |ψ| ≤ β ∧ γ (m + ψ) ≤ c ∧ c ≤ 1 ∧ |h| ≤ 1 ∧
        Ψ.symm y = suspensionPoint (m + ψ) c h := by
  obtain ⟨hu, hu1, hui, huπ⟩ := tapered_spec hγ hγ1 m hβπ
  obtain ⟨hv, hv1, hvi, hvπ⟩ := tapered_spec hη hη1 m hβπ
  set u := tapered γ m β
  set v := tapered η m β
  have h2 : 0 < π / 2 := by positivity
  have h2' : π / 2 < π := by linarith [pi_pos]
  let fc : ℝ × ℝ × ℝ → ℝ := fun x => bend (u x.1) 0 x.2.1
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (turn β (π / 2) x.1, fc x, bend (v x.1 * (1 - |fc x|)) 0 x.2.2)
  let gθ : ℝ × ℝ × ℝ → ℝ := fun x => turn (π / 2) β x.1
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (gθ x, bend 0 (u (gθ x)) x.2.1, bend 0 (v (gθ x) * (1 - |x.2.1|)) x.2.2)
  have h0 : |(0 : ℝ)| < 1 := by simp
  have hfc : ∀ x ∈ cube, |fc x| ≤ 1 := fun x hx =>
    abs_bend_le_one (hu1 _) h0 (mem_cube.1 hx).2.1
  have hvc : ∀ ψ c, |c| ≤ 1 → |v ψ * (1 - |c|)| < 1 := fun ψ c hc => by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hc)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [abs_nonneg c])).trans_lt (hv1 ψ)
  have hf : MapsTo f cube cube := fun x hx => by
    obtain ⟨a, b, c⟩ := mem_cube.1 hx
    exact mem_cube.2 ⟨(turn_mem hβ hβπ h2 h2' a).1, hfc x hx,
      abs_bend_le_one (hvc _ _ (hfc x hx)) h0 c⟩
  have hg : MapsTo g cube cube := fun x hx => by
    obtain ⟨a, b, c⟩ := mem_cube.1 hx
    exact mem_cube.2 ⟨(turn_mem h2 h2' hβ hβπ a).1, abs_bend_le_one h0 (hu1 _) b,
      abs_bend_le_one h0 (hvc _ _ b) c⟩
  have hfcont : ContinuousOn f cube := by
    have hfcc : ContinuousOn fc cube :=
      continuousOn_bend (hu.comp continuous_fst).continuousOn continuousOn_const
        (continuous_fst.comp continuous_snd).continuousOn fun x _ => hu1 _
    exact (continuous_turn.comp continuous_fst).continuousOn.prodMk (hfcc.prodMk
      (continuousOn_bend ((hv.comp continuous_fst).continuousOn.mul
        (continuousOn_const.sub hfcc.abs)) continuousOn_const
        (continuous_snd.comp continuous_snd).continuousOn fun x hx => hvc _ _ (hfc x hx)))
  have hgθ : Continuous gθ := continuous_turn.comp continuous_fst
  have hgcont : ContinuousOn g cube :=
    hgθ.continuousOn.prodMk ((continuousOn_bend continuousOn_const (hu.comp hgθ).continuousOn
      (continuous_fst.comp continuous_snd).continuousOn fun _ _ => h0).prodMk
      (continuousOn_bend continuousOn_const
        ((hv.comp hgθ).mul (continuous_const.sub
          (continuous_fst.comp continuous_snd).abs)).continuousOn
        (continuous_snd.comp continuous_snd).continuousOn fun _ _ => h0))
  have hfh : ∀ x ∈ cube, |x.2.2| = 1 → (f x).2.2 = x.2.2 := fun x hx h =>
    bend_of_abs_eq_one (hvc _ _ (hfc x hx)) h
  have hgh : ∀ x ∈ cube, |x.2.2| = 1 → (g x).2.2 = x.2.2 := fun x hx h =>
    bend_of_abs_eq_one h0 h
  have hfc1 : ∀ x ∈ cube, |x.2.1| = 1 → (f x).2 = x.2 := fun x hx h => by
    have e : fc x = x.2.1 := bend_of_abs_eq_one (hu1 _) h
    simp [f, e, h, bend_zero_zero]
  have hgc1 : ∀ x ∈ cube, |x.2.1| = 1 → (g x).2 = x.2 := fun x hx h => by
    simp [g, bend_of_abs_eq_one h0 h, h, bend_zero_zero]
  have hseam : ∀ k c h, cubePoint k (π, c, h) = cubePoint k (-π, c, h) := fun k c h => by
    rw [cubePoint, cubePoint, show k + π = k + -π + 2 * π by ring, suspensionPoint_add_two_pi]
  have hfπ : ∀ c h, (π, c, h) ∈ cube →
      cubePoint 0 (f (π, c, h)) = cubePoint 0 (f (-π, c, h)) := fun c h _ => by
    have e1 := huπ π (abs_of_pos pi_pos)
    have e2 := huπ (-π) (by rw [abs_neg, abs_of_pos pi_pos])
    have e3 := hvπ π (abs_of_pos pi_pos)
    have e4 := hvπ (-π) (by rw [abs_neg, abs_of_pos pi_pos])
    simp only [f, fc, e1, e2, e3, e4, zero_mul, bend_zero_zero, turn_pi hβ hβπ]
    exact hseam 0 c h
  have hgπ : ∀ c h, (π, c, h) ∈ cube →
      cubePoint m (g (π, c, h)) = cubePoint m (g (-π, c, h)) := fun c h _ => by
    have e1 := huπ π (abs_of_pos pi_pos)
    have e2 := huπ (-π) (by rw [abs_neg, abs_of_pos pi_pos])
    have e3 := hvπ π (abs_of_pos pi_pos)
    have e4 := hvπ (-π) (by rw [abs_neg, abs_of_pos pi_pos])
    simp only [g, gθ, turn_pi h2 h2', e1, e2, e3, e4, zero_mul, bend_zero_zero]
    exact hseam m c h
  obtain ⟨F, hF⟩ := exists_continuous_descend m 0 hfcont hf hfh hfc1 hfπ
  obtain ⟨G, hG⟩ := exists_continuous_descend 0 m hgcont hg hgh hgc1 hgπ
  have hgf : ∀ x ∈ cube, g (f x) = x := fun x hx => by
    obtain ⟨a, b, c⟩ := mem_cube.1 hx
    have e : gθ (f x) = x.1 := (turn_mem hβ hβπ h2 h2' a).2.2
    have e' : bend 0 (u (gθ (f x))) (f x).2.1 = x.2.1 := by
      rw [e]; exact bend_bend (hu1 _) h0 _
    refine Prod.ext e (Prod.ext e' ?_)
    show bend 0 (v (gθ (f x)) * (1 - |(f x).2.1|)) (f x).2.2 = _
    rw [e]
    exact bend_bend (hvc _ _ (hfc x hx)) h0 _
  have hfg : ∀ x ∈ cube, f (g x) = x := fun x hx => by
    obtain ⟨a, b, c⟩ := mem_cube.1 hx
    have e : fc (g x) = x.2.1 := bend_bend h0 (hu1 _) _
    refine Prod.ext (turn_mem h2 h2' hβ hβπ a).2.2 (Prod.ext e ?_)
    show bend (v (gθ x) * (1 - |fc (g x)|)) 0 _ = _
    rw [e]
    exact bend_bend h0 (hvc _ _ b) _
  refine ⟨{ toFun := F, invFun := G, left_inv := fun y => ?_, right_inv := fun y => ?_,
            continuous_toFun := F.continuous, continuous_invFun := G.continuous }, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq m y
    rw [hF x hx, hG _ (hf hx), hgf x hx]
  · obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq 0 y
    rw [hG x hx, hF _ (hg hx), hfg x hx]
  · intro ψ h hψ hh
    have hm : (ψ, γ (m + ψ), h) ∈ cube :=
      mem_cube.2 ⟨hψ.trans hβπ.le, (hγ1 _).le, hh⟩
    have e : fc (ψ, γ (m + ψ), h) = 0 := by
      simp only [fc, hui ψ hψ]
      exact bend_apply_self (hγ1 _)
    change F (cubePoint m (ψ, γ (m + ψ), h)) = _
    rw [hF _ hm]
    simp [f, cubePoint, e, hvi ψ hψ, turn_inner hβ hβπ hψ]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq m p
    obtain ⟨a, b, c⟩ := mem_cube.1 hx
    obtain ⟨hp0, hp1, hp3⟩ := hp
    have hv' : (cubePoint m x).1 = suspensionVec (m + x.1) x.2.1 x.2.2 :=
      suspensionPoint_val b c _
    rw [hv'] at hp0 hp1 hp3
    change F _ = _
    rw [hF x hx]
    rcases c.eq_or_lt with hc | hc
    · rw [cubePoint, cubePoint, hfh x hx hc]
      exact suspensionPoint_eq_of_abs_height (mem_cube.1 (hf hx)).2.1 b hc _ _
    have hsh := sqrt_one_sub_sq_pos hc
    rcases b.eq_or_lt with hb | hb
    · rw [cubePoint, cubePoint, hfc1 x hx hb]
      exact suspensionPoint_eq_of_abs_colat hb c _ _
    exfalso
    have hsc := sqrt_one_sub_sq_pos hb
    simp [suspensionVec, hsh.ne', hsc.ne'] at hp0 hp1
    have := cos_sq_add_sin_sq (m + x.1)
    rw [hp0, hp1] at this
    norm_num at this
  · intro y hy0 hy3
    obtain ⟨x, hx, hxy⟩ := exists_cubePoint_eq 0 y
    obtain ⟨a, b, c⟩ := mem_cube.1 hx
    obtain ⟨x', hx', hψ', hc', hxy'⟩ :
        ∃ x' ∈ cube, |x'.1| ≤ π / 2 ∧ 0 ≤ x'.2.1 ∧ cubePoint 0 x' = y := by
      subst hxy
      rw [cubePoint, suspensionPoint_val b c] at hy0 hy3
      simp [suspensionVec] at hy0 hy3
      rcases c.eq_or_lt with hc | hc
      · exact ⟨(0, 0, x.2.2), mem_cube.2 ⟨by simp [pi_nonneg], by simp, c⟩, by simp [h2.le],
          le_rfl, suspensionPoint_eq_of_abs_height (by simp) b hc _ _⟩
      have hsh := sqrt_one_sub_sq_pos hc
      have hxc : 0 ≤ x.2.1 := nonneg_of_mul_nonneg_right hy3 hsh
      rcases b.eq_or_lt with hb | hb
      · exact ⟨(0, x.2.1, x.2.2), mem_cube.2 ⟨by simp [pi_nonneg], b, c⟩, by simp [h2.le],
          hxc, suspensionPoint_eq_of_abs_colat hb c _ _⟩
      have hsc := sqrt_one_sub_sq_pos hb
      refine ⟨x, hx, ?_, hxc, rfl⟩
      by_contra hlt
      rw [not_le] at hlt
      have hcos : 0 ≤ cos x.1 := nonneg_of_mul_nonneg_right hy0 (mul_pos hsh hsc)
      rw [← cos_abs] at hcos
      linarith [cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [pi_pos] : |x.1| < π + π / 2)]
    subst hxy'
    obtain ⟨a', b', c'⟩ := mem_cube.1 hx'
    refine ⟨gθ x', (g x').2.1, (g x').2.2, (turn_mem h2 h2' hβ hβπ a').2.1 hψ', ?_,
      (abs_le.1 (mem_cube.1 (hg hx')).2.1).2, (mem_cube.1 (hg hx')).2.2, hG x' hx'⟩
    rw [← hui _ ((turn_mem h2 h2' hβ hβπ a').2.1 hψ')]
    exact le_bend h0 (hu1 _) hc'

end QuantumHyperbolic.BraidComplex

end
