/-
Straight moves of lifted curves of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Core
import Canon.Lemmas.Skein.Fibred.CoreFamily

/-!
# Straight moves of lifted curves of the once-punctured torus

A straight move (`Skein.Punctured.LMove`) joins two lifts of simple closed curves of the
once-punctured torus by the straight-line homotopy of the plane.  During the move the curve may
pass through itself and through its translates by the lattice; only the lattice itself, which
covers the puncture, is an obstacle.  The class in the skein algebra does not change, up to a
scalar: over the moving plane curve `H t` one runs the curve `s ↦ (proj (H t s), 10 i + z s)` of
the thickened surface, whose height `z` takes every value at most twice in a period, and then
once at a parameter in a short window round the marked parameter of the move.  Two points of
the lifted curve at the same height are therefore a point of the window and a point outside it,
and these never lie over the same point of the surface: far from the marked parameter by the
anchor condition of the move and compactness, near it because a linear form is monotone along
the curve.

## Main definitions

* `Skein.Punctured.StraightMove.moveHeight`: the height profile
  `(1 - κ) sin x / (2 (1 - κ cos x))`, `x = 2π (s - s₀)`.
* `Skein.Punctured.StraightMove.lineMove`: the straight-line homotopy between two plane curves.

## Main results

* `Skein.Punctured.StraightMove.moveHeight_eq_imp`: the height profile takes a value twice only
  at a parameter with `cos x > κ` and a parameter with `cos x < κ`.
* `Skein.Punctured.StraightMove.exists_window`: the window of a straight move.
* `Skein.Punctured.StraightMove.isCoreSystem_liftCore_of_heights`: curves over plane curves, at
  heights which separate their multiple points, form a core system.
* `Skein.Punctured.StraightMove.exists_isCoreFamily`: the family of cores of a straight move.
* `Skein.Punctured.exists_smul_pClass_of_lMove`: straight moves multiply the class of a system
  of curves by a scalar.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

namespace StraightMove

/-! ### The height profile -/

/-- The height profile of a straight move: a smooth function of period `1` which takes every
value at most twice in a period, once at a parameter near `s₀` modulo `1`. -/
def moveHeight (κ s₀ s : ℝ) : ℝ :=
  (1 - κ) / 2 * (Real.sin (2 * Real.pi * (s - s₀)) / (1 - κ * Real.cos (2 * Real.pi * (s - s₀))))

/-- The denominator of the height profile is at least `1 - κ`. -/
theorem one_sub_le_one_sub_mul_cos {κ : ℝ} (h0 : 0 ≤ κ) (x : ℝ) :
    1 - κ ≤ 1 - κ * Real.cos x := by
  have := Real.cos_le_one x
  nlinarith

/-- The height profile is smooth. -/
theorem contDiff_moveHeight {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (s₀ : ℝ) :
    ContDiff ℝ ∞ (moveHeight κ s₀) := by
  have hx : ContDiff ℝ ∞ fun s : ℝ => 2 * Real.pi * (s - s₀) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hden : ContDiff ℝ ∞ fun s : ℝ => 1 - κ * Real.cos (2 * Real.pi * (s - s₀)) :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp hx))
  refine contDiff_const.mul ((Real.contDiff_sin.comp hx).div hden fun s => ?_)
  have := one_sub_le_one_sub_mul_cos h0 (2 * Real.pi * (s - s₀))
  linarith

/-- The height profile has period `1`. -/
theorem moveHeight_add_one (κ s₀ s : ℝ) : moveHeight κ s₀ (s + 1) = moveHeight κ s₀ s := by
  have h : 2 * Real.pi * (s + 1 - s₀) = 2 * Real.pi * (s - s₀) + 2 * Real.pi := by ring
  simp only [moveHeight, h, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The height profile is smaller than `1` in absolute value. -/
theorem abs_moveHeight_lt_one {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (s₀ s : ℝ) :
    |moveHeight κ s₀ s| < 1 := by
  have hden := one_sub_le_one_sub_mul_cos h0 (2 * Real.pi * (s - s₀))
  have hpos : 0 < 1 - κ * Real.cos (2 * Real.pi * (s - s₀)) := by linarith
  have hsin : |Real.sin (2 * Real.pi * (s - s₀))| ≤ 1 := Real.abs_sin_le_one _
  have h2 : moveHeight κ s₀ s = (1 - κ) / 2 * Real.sin (2 * Real.pi * (s - s₀)) /
      (1 - κ * Real.cos (2 * Real.pi * (s - s₀))) := by
    unfold moveHeight
    rw [mul_div_assoc]
  have h3 : |(1 - κ) / 2 * Real.sin (2 * Real.pi * (s - s₀))| ≤ (1 - κ) / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (1 - κ) / 2)]
    nlinarith
  rw [h2, abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

/-- The derivative of the height profile. -/
theorem hasDerivAt_moveHeight {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) (s₀ s : ℝ) :
    HasDerivAt (moveHeight κ s₀)
      ((1 - κ) / 2 * (2 * Real.pi * (Real.cos (2 * Real.pi * (s - s₀)) - κ) /
        (1 - κ * Real.cos (2 * Real.pi * (s - s₀))) ^ 2)) s := by
  have hden := one_sub_le_one_sub_mul_cos h0 (2 * Real.pi * (s - s₀))
  have hne : 1 - κ * Real.cos (2 * Real.pi * (s - s₀)) ≠ 0 := by linarith
  have hxd : HasDerivAt (fun s : ℝ => 2 * Real.pi * (s - s₀)) (2 * Real.pi) s := by
    simpa using ((hasDerivAt_id s).sub_const s₀).const_mul (2 * Real.pi)
  have hs := hxd.sin
  have hc := (hxd.cos.const_mul κ).const_sub 1
  have hq := (hs.div hc hne).const_mul ((1 - κ) / 2)
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * (s - s₀))
  refine hq.congr_deriv ?_
  congr 1
  rw [div_left_inj' (pow_ne_zero 2 hne)]
  linear_combination (-2 * Real.pi * κ) * hsq

/-- Where the derivative of the height profile vanishes, the cosine takes the value `κ`. -/
theorem cos_eq_of_deriv_moveHeight_eq_zero {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) {s₀ s : ℝ}
    (h : deriv (moveHeight κ s₀) s = 0) : Real.cos (2 * Real.pi * (s - s₀)) = κ := by
  rw [(hasDerivAt_moveHeight h0 h1 s₀ s).deriv] at h
  have hden := one_sub_le_one_sub_mul_cos h0 (2 * Real.pi * (s - s₀))
  have hne : (1 - κ * Real.cos (2 * Real.pi * (s - s₀))) ^ 2 ≠ 0 := by
    have : 0 < 1 - κ * Real.cos (2 * Real.pi * (s - s₀)) := by linarith
    positivity
  have hk : (1 - κ) / 2 ≠ 0 := by
    have : 0 < 1 - κ := by linarith
    positivity
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hk
  · rcases div_eq_zero_iff.mp h with h | h
    · have hpi : 2 * Real.pi ≠ 0 := by positivity
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hpi
      · linarith
    · exact absurd h hne

/-- The height profile takes the same value at two parameters only if they differ by an integer
or if the cosine is larger than `κ` at exactly one of them. -/
theorem moveHeight_eq_imp {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) {s₀ s s' : ℝ}
    (h : moveHeight κ s₀ s = moveHeight κ s₀ s') :
    (∃ k : ℤ, s' = s + k) ∨
      (κ < Real.cos (2 * Real.pi * (s - s₀)) ∧ Real.cos (2 * Real.pi * (s' - s₀)) < κ) ∨
      (Real.cos (2 * Real.pi * (s - s₀)) < κ ∧ κ < Real.cos (2 * Real.pi * (s' - s₀))) := by
  set x := 2 * Real.pi * (s - s₀) with hx
  set y := 2 * Real.pi * (s' - s₀) with hy
  set u := (x + y) / 2 with hu
  set v := (x - y) / 2 with hv
  have hxu : x = u + v := by
    rw [hu, hv]
    ring
  have hyu : y = u - v := by
    rw [hu, hv]
    ring
  have hdx := one_sub_le_one_sub_mul_cos h0 x
  have hdy := one_sub_le_one_sub_mul_cos h0 y
  have hk : (1 - κ) / 2 ≠ 0 := by
    have : 0 < 1 - κ := by linarith
    positivity
  have hq : Real.sin x / (1 - κ * Real.cos x) = Real.sin y / (1 - κ * Real.cos y) :=
    mul_left_cancel₀ hk h
  rw [div_eq_div_iff (by linarith) (by linarith)] at hq
  have hsu : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hsv : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  rw [hxu, hyu, Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub] at hq
  have key : Real.sin v * (Real.cos u - κ * Real.cos v) = 0 := by
    linear_combination (1 / 2) * hq + (κ * Real.sin v * Real.cos v) * hsu
  by_cases hv0 : Real.sin v = 0
  · left
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hv0
    refine ⟨-k, ?_⟩
    have h2 : Real.pi * (s - s') = Real.pi * k := by
      have h3 : 2 * Real.pi * (s - s') = 2 * (k * Real.pi) := by
        rw [hk, hv, hx, hy]
        ring
      linarith
    have h3 : s - s' = k := mul_left_cancel₀ Real.pi_ne_zero h2
    push_cast
    linarith
  · right
    have hcu : Real.cos u = κ * Real.cos v := by
      have := (mul_eq_zero.mp key).resolve_left hv0
      linarith
    have hprod : (Real.cos x - κ) * (Real.cos y - κ) = (κ ^ 2 - 1) * Real.sin v ^ 2 := by
      rw [hxu, hyu, Real.cos_add, Real.cos_sub, hcu]
      rw [hcu] at hsu
      linear_combination (κ ^ 2 * (Real.cos v ^ 2 - 1)) * hsv - Real.sin v ^ 2 * hsu
    have hneg : (Real.cos x - κ) * (Real.cos y - κ) < 0 := by
      rw [hprod]
      have hs2 : 0 < Real.sin v ^ 2 := by positivity
      have hk2 : κ ^ 2 - 1 < 0 := by nlinarith
      exact mul_neg_of_neg_of_pos hk2 hs2
    rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      exact ⟨by linarith, by linarith⟩
    · right
      exact ⟨by linarith, by linarith⟩

/-- A real number at which the cosine of `2π ·` is at least `cos (2πδ)` lies within `δ` of an
integer. -/
theorem exists_int_abs_sub_le_of_cos_le {δ d : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h : Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * d)) : ∃ k : ℤ, |d - k| ≤ δ := by
  refine ⟨round d, ?_⟩
  set e := d - round d with he
  have habs : |e| ≤ 1 / 2 := abs_sub_round d
  have hcos : Real.cos (2 * Real.pi * d) = Real.cos (2 * Real.pi * |e|) := by
    have h1 : 2 * Real.pi * d = 2 * Real.pi * e + (round d : ℤ) * (2 * Real.pi) := by
      rw [he]
      ring
    rw [h1, Real.cos_add_int_mul_two_pi, ← Real.cos_abs (2 * Real.pi * e), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  rw [hcos] at h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm1 : 2 * Real.pi * |e| ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by nlinarith [abs_nonneg e]⟩
  have hm2 : 2 * Real.pi * δ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by nlinarith⟩
  have := (Real.strictAntiOn_cos.le_iff_ge hm2 hm1).mp h
  have h2 : 0 < 2 * Real.pi := by positivity
  exact le_of_mul_le_mul_left this h2

/-! ### The lattice -/

/-- The points of the lattice are the points with integer coordinates. -/
theorem mem_lattice_iff {p : ℝ × ℝ} : p ∈ lattice ↔ ∃ a b : ℤ, p = ((a : ℝ), (b : ℝ)) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1, x.2, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨(a, b), rfl⟩

/-- The lattice is closed in the plane. -/
theorem isClosed_lattice : IsClosed (lattice : Set (ℝ × ℝ)) := by
  have h : (lattice : Set (ℝ × ℝ)) = Set.range ((↑) : ℤ → ℝ) ×ˢ Set.range ((↑) : ℤ → ℝ) := by
    ext p
    simp only [SetLike.mem_coe, mem_lattice_iff, mem_prod, mem_range]
    constructor
    · rintro ⟨a, b, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a, b, Prod.ext ha.symm hb.symm⟩
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.prod
    Int.isClosedEmbedding_coe_real.isClosed_range

/-- A lattice vector of norm smaller than `1` is zero. -/
theorem eq_zero_of_mem_lattice_of_norm_lt_one {p : ℝ × ℝ} (hp : p ∈ lattice) (h : ‖p‖ < 1) :
    p = 0 := by
  obtain ⟨a, b, rfl⟩ := mem_lattice_iff.mp hp
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h1 : |(a : ℝ)| < 1 := h.1
  have h2 : |(b : ℝ)| < 1 := h.2
  have ha : a = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h1)
  have hb : b = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast h2)
  simp [ha, hb]

/-- The integer multiples of an integer vector lie in the lattice. -/
theorem intCast_smul_mem_lattice (k : ℤ) (w : ℤ × ℤ) :
    (k : ℝ) • (((w.1 : ℝ), (w.2 : ℝ)) : ℝ × ℝ) ∈ lattice :=
  mem_lattice_iff.mpr ⟨k * w.1, k * w.2, by simp⟩

/-! ### Curves which advance by a vector in one turn -/

/-- A curve which advances by the vector `v` in one turn advances by `k • v` in `k` turns. -/
theorem apply_add_intCast_of_advance {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hf : ∀ s, f (s + 1) = f s + v) (s : ℝ) (k : ℤ) : f (s + k) = f s + (k : ℝ) • v := by
  have hper : Function.Periodic (fun s => f s - s • v) 1 := by
    intro s
    simp only [hf s, add_smul, one_smul]
    abel
  have h := hper.int_mul k s
  simp only [mul_one] at h
  have h' : f (s + k) = f s - s • v + (s + k) • v := by
    rw [← h]
    abel
  rw [h', add_smul]
  abel

/-- The velocity of a curve which advances by a fixed vector in one turn has period `1`. -/
theorem deriv_add_intCast_of_advance {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ}
    (hf : ∀ s, f (s + 1) = f s + v) (s : ℝ) (k : ℤ) : deriv f (s + k) = deriv f s := by
  rw [← deriv_comp_add_const f (k : ℝ) s]
  have h : (fun x => f (x + k)) = fun x => f x + (k : ℝ) • v :=
    funext fun x => apply_add_intCast_of_advance hf x k
  rw [h, deriv_add_const]

/-! ### The straight-line homotopy -/

/-- The straight-line homotopy between two curves of the plane. -/
def lineMove (c c' : ℝ → ℝ × ℝ) (t s : ℝ) : ℝ × ℝ :=
  AffineMap.lineMap (k := ℝ) (c s) (c' s) t

/-- The straight-line homotopy as a combination of the two curves. -/
theorem lineMove_eq (c c' : ℝ → ℝ × ℝ) (t s : ℝ) :
    lineMove c c' t s = (1 - t) • c s + t • c' s :=
  AffineMap.lineMap_apply_module _ _ _

/-- The straight-line homotopy starts at the first curve. -/
theorem lineMove_zero (c c' : ℝ → ℝ × ℝ) : lineMove c c' 0 = c :=
  funext fun _ => AffineMap.lineMap_apply_zero _ _

/-- The straight-line homotopy ends at the second curve. -/
theorem lineMove_one (c c' : ℝ → ℝ × ℝ) : lineMove c c' 1 = c' :=
  funext fun _ => AffineMap.lineMap_apply_one _ _

/-- The straight-line homotopy between continuous curves is continuous in time and parameter. -/
theorem continuous_lineMove {c c' : ℝ → ℝ × ℝ} (hc : Continuous c) (hc' : Continuous c')
    {X : Type*} [TopologicalSpace X] {τ σ : X → ℝ} (hτ : Continuous τ) (hσ : Continuous σ) :
    Continuous fun q => lineMove c c' (τ q) (σ q) := by
  simp only [lineMove_eq]
  exact ((continuous_const.sub hτ).smul (hc.comp hσ)).add (hτ.smul (hc'.comp hσ))

/-- The straight-line homotopy between smooth curves is smooth in time and parameter. -/
theorem contDiff_lineMove {c c' : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (hc' : ContDiff ℝ ∞ c')
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {τ σ : X → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hσ : ContDiff ℝ ∞ σ) : ContDiff ℝ ∞ fun q => lineMove c c' (τ q) (σ q) := by
  simp only [lineMove_eq]
  exact ((contDiff_const.sub hτ).smul (hc.comp hσ)).add (hτ.smul (hc'.comp hσ))

/-- The velocity of the straight-line homotopy is the straight-line homotopy of the
velocities. -/
theorem hasDerivAt_lineMove {c c' : ℝ → ℝ × ℝ} (hc : Differentiable ℝ c)
    (hc' : Differentiable ℝ c') (t s : ℝ) :
    HasDerivAt (lineMove c c' t) (lineMove (deriv c) (deriv c') t s) s := by
  have h := ((hc s).hasDerivAt.const_smul (1 - t)).add ((hc' s).hasDerivAt.const_smul t)
  have e : lineMove c c' t = fun y => (1 - t) • c y + t • c' y :=
    funext fun y => lineMove_eq c c' t y
  rw [e, lineMove_eq]
  exact h

/-- If both curves advance by the vector `v` in one turn, so does the straight-line homotopy at
every time. -/
theorem lineMove_add_one {c c' : ℝ → ℝ × ℝ} {v : ℝ × ℝ} (hc : ∀ s, c (s + 1) = c s + v)
    (hc' : ∀ s, c' (s + 1) = c' s + v) (t s : ℝ) :
    lineMove c c' t (s + 1) = lineMove c c' t s + v := by
  simp only [lineMove_eq, hc, hc']
  module

/-! ### Compactness -/

/-- An open condition which holds at the parameter `s₀` for all points of a compact set holds at
all parameters near `s₀` for all points of the compact set. -/
theorem exists_pos_forall_mem_of_isCompact {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} (hK : IsCompact K) {f : ℝ × Y → Z} (hf : Continuous f)
    {U : Set Z} (hU : IsOpen U) {s₀ : ℝ} (h : ∀ y ∈ K, f (s₀, y) ∈ U) :
    ∃ η > 0, ∀ s, |s - s₀| ≤ η → ∀ y ∈ K, f (s, y) ∈ U := by
  have hn : IsOpen (f ⁻¹' U) := hU.preimage hf
  have hsub : ({s₀} : Set ℝ) ×ˢ K ⊆ f ⁻¹' U := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hs' : s = s₀ := hs
    rw [hs']
    exact h y hy
  obtain ⟨u, v, hu, -, hsu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton hK hn hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu s₀ (hsu rfl)
  refine ⟨ε / 2, by positivity, fun s hs y hy => ?_⟩
  have hsu' : s ∈ u := hball (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  exact huv (mk_mem_prod hsu' (hKv hy))

/-! ### The window of a straight move -/

/-- Near the marked parameter `s₀` of a straight move the linear form of the move is positive on
the velocity of the moving curve, and the moving curve meets no translate of itself by the
lattice. -/
theorem exists_pos_forall_eq_of_sub_mem_lattice {c c' : ℝ → ℝ × ℝ} {s₀ : ℝ}
    {ν : ℝ × ℝ →L[ℝ] ℝ} (hcs : ContDiff ℝ ∞ c) (hcs' : ContDiff ℝ ∞ c')
    (hν : 0 < ν (deriv c s₀)) (hν' : 0 < ν (deriv c' s₀)) :
    ∃ η > 0, η ≤ 1 / 4 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - s₀| ≤ η → 0 < ν (lineMove (deriv c) (deriv c') t s)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, |a - s₀| ≤ η → |b - s₀| ≤ η →
        lineMove c c' t a - lineMove c c' t b ∈ lattice → a = b := by
  have hcd : Differentiable ℝ c := hcs.differentiable (by simp)
  have hcd' : Differentiable ℝ c' := hcs'.differentiable (by simp)
  -- the linear form is positive on the velocities near `s₀`
  obtain ⟨η₁, hη₁, h1⟩ := exists_pos_forall_mem_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (f := fun q : ℝ × ℝ => ν (lineMove (deriv c) (deriv c') q.2 q.1))
    (ν.continuous.comp (continuous_lineMove (hcs.continuous_deriv (by simp))
      (hcs'.continuous_deriv (by simp)) continuous_snd continuous_fst))
    (U := Ioi 0) isOpen_Ioi (s₀ := s₀) (fun t ht => by
      show 0 < ν (lineMove (deriv c) (deriv c') t s₀)
      rw [lineMove_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]
        simpa using hν
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hν.le) (mul_pos h0 hν'))
  -- the curve stays close to its marked point near `s₀`
  obtain ⟨η₂, hη₂, h2⟩ := exists_pos_forall_mem_of_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (f := fun q : ℝ × ℝ => lineMove c c' q.2 q.1 - lineMove c c' q.2 s₀)
    ((continuous_lineMove hcs.continuous hcs'.continuous continuous_snd continuous_fst).sub
      (continuous_lineMove hcs.continuous hcs'.continuous continuous_snd continuous_const))
    (U := Metric.ball 0 (1 / 2)) Metric.isOpen_ball (s₀ := s₀) (fun t _ => by simp)
  have hηle1 : min (min η₁ η₂) (1 / 4) ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hηle2 : min (min η₁ η₂) (1 / 4) ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨min (min η₁ η₂) (1 / 4), lt_min (lt_min hη₁ hη₂) (by norm_num), min_le_right _ _,
    fun t ht s hs => h1 s (hs.trans hηle1) t ht, fun t ht a b ha hb hL => ?_⟩
  -- two points near `s₀` which differ by a lattice vector coincide
  have hz : lineMove c c' t a - lineMove c c' t b = 0 := by
    refine eq_zero_of_mem_lattice_of_norm_lt_one hL ?_
    have e1 := h2 a (ha.trans hηle2) t ht
    have e2 := h2 b (hb.trans hηle2) t ht
    rw [mem_ball_zero_iff] at e1 e2
    calc ‖lineMove c c' t a - lineMove c c' t b‖
        = ‖(lineMove c c' t a - lineMove c c' t s₀) -
            (lineMove c c' t b - lineMove c c' t s₀)‖ := by
          congr 1
          abel
      _ ≤ ‖lineMove c c' t a - lineMove c c' t s₀‖ +
            ‖lineMove c c' t b - lineMove c c' t s₀‖ := norm_sub_le _ _
      _ < 1 := by linarith
  -- and the linear form is strictly monotone along the curve near `s₀`
  have hmono : StrictMonoOn (fun s => ν (lineMove c c' t s))
      (Icc (s₀ - min (min η₁ η₂) (1 / 4)) (s₀ + min (min η₁ η₂) (1 / 4))) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx => ?_
    · exact (ν.continuous.comp (continuous_lineMove hcs.continuous hcs'.continuous
        continuous_const continuous_id)).continuousOn
    · rw [interior_Icc] at hx
      have hd : HasDerivAt (fun s => ν (lineMove c c' t s))
          (ν (lineMove (deriv c) (deriv c') t x)) x :=
        ν.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_lineMove hcd hcd' t x)
      rw [hd.deriv]
      refine h1 x ?_ t ht
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
  have hma : a ∈ Icc (s₀ - min (min η₁ η₂) (1 / 4)) (s₀ + min (min η₁ η₂) (1 / 4)) := by
    rw [abs_le] at ha
    constructor <;> linarith [ha.1, ha.2]
  have hmb : b ∈ Icc (s₀ - min (min η₁ η₂) (1 / 4)) (s₀ + min (min η₁ η₂) (1 / 4)) := by
    rw [abs_le] at hb
    constructor <;> linarith [hb.1, hb.2]
  refine hmono.injOn hma hmb ?_
  show ν (lineMove c c' t a) = ν (lineMove c c' t b)
  rw [sub_eq_zero.mp hz]

/-- **The window of a straight move.**  For the data of a straight move there is a threshold
`κ` such that at the parameters `s` of the window `cos (2π (s - s₀)) ≥ κ` the moving curve has
nonzero velocity at all times, and its point of parameter `s` differs by a lattice vector from
its point of parameter `s'` only if `s' - s` is an integer. -/
theorem exists_window {c c' : ℝ → ℝ × ℝ} {w : ℤ × ℤ} {s₀ : ℝ} {ν : ℝ × ℝ →L[ℝ] ℝ}
    (hc : IsPLoop c w) (hc' : IsPLoop c' w) (hν : 0 < ν (deriv c s₀))
    (hν' : 0 < ν (deriv c' s₀))
    (hanchor : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      lineMove c c' t s - lineMove c c' t s₀ ∈ lattice → ∃ k : ℤ, s = s₀ + k) :
    ∃ κ, 0 ≤ κ ∧ κ < 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, κ ≤ Real.cos (2 * Real.pi * (s - s₀)) →
        deriv (lineMove c c' t) s ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s s', κ ≤ Real.cos (2 * Real.pi * (s - s₀)) →
        lineMove c c' t s - lineMove c c' t s' ∈ lattice → ∃ k : ℤ, s' = s + k := by
  obtain ⟨hcs, hcp, -, -, -⟩ := hc
  obtain ⟨hcs', hcp', -, -, -⟩ := hc'
  have hadv : ∀ t s, lineMove c c' t (s + 1) = lineMove c c' t s + ((w.1 : ℝ), (w.2 : ℝ)) :=
    lineMove_add_one hcp hcp'
  have hder : ∀ t s, deriv (lineMove c c' t) s = lineMove (deriv c) (deriv c') t s :=
    fun t s => (hasDerivAt_lineMove (hcs.differentiable (by simp))
      (hcs'.differentiable (by simp)) t s).deriv
  obtain ⟨η, hη, hη4, h1, hN⟩ := exists_pos_forall_eq_of_sub_mem_lattice hcs hcs' hν hν'
  -- the points near `s₀` stay apart from the translates of the far points
  obtain ⟨δ₀, hδ₀, h3⟩ := exists_pos_forall_mem_of_isCompact
    (K := Icc (0 : ℝ) 1 ×ˢ Icc (s₀ + η) (s₀ + 1 - η)) (isCompact_Icc.prod isCompact_Icc)
    (f := fun q : ℝ × (ℝ × ℝ) => lineMove c c' q.2.1 q.1 - lineMove c c' q.2.1 q.2.2)
    ((continuous_lineMove hcs.continuous hcs'.continuous (continuous_fst.comp continuous_snd)
      continuous_fst).sub (continuous_lineMove hcs.continuous hcs'.continuous
        (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
    (U := (lattice : Set (ℝ × ℝ))ᶜ) isClosed_lattice.isOpen_compl (s₀ := s₀) (by
      rintro ⟨t, b⟩ ⟨ht, hb⟩ hL
      have hL' : lineMove c c' t b - lineMove c c' t s₀ ∈ lattice := by
        have := lattice.neg_mem hL
        rwa [neg_sub] at this
      obtain ⟨k, hk⟩ := hanchor t ht b hL'
      have hb1 : s₀ + η ≤ b := hb.1
      have hb2 : b ≤ s₀ + 1 - η := hb.2
      have hk1 : (0 : ℝ) < k := by linarith
      have hk2 : (k : ℝ) < 1 := by linarith
      have hk1' : (0 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < 1 := by exact_mod_cast hk2
      omega)
  set δ := min δ₀ η
  have hδ : 0 < δ := lt_min hδ₀ hη
  have hδle0 : δ ≤ δ₀ := min_le_left _ _
  have hδleη : δ ≤ η := min_le_right _ _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      ∃ k : ℤ, |s - k - s₀| ≤ δ := by
    intro s hs
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le_of_cos_le hδ.le (by linarith) hs
    exact ⟨k, by rwa [sub_right_comm]⟩
  refine ⟨Real.cos (2 * Real.pi * δ), ?_, ?_, fun t ht s hs => ?_, fun t ht s s' hs hL => ?_⟩
  · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  · have h0 : Real.cos (2 * Real.pi * δ) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by nlinarith) (by positivity)
    rwa [Real.cos_zero] at h0
  · -- the velocity at a parameter of the window
    obtain ⟨k, hk⟩ := hwin s hs
    have hpos : 0 < ν (lineMove (deriv c) (deriv c') t (s - k)) :=
      h1 t ht (s - k) (hk.trans hδleη)
    have hper : deriv (lineMove c c' t) s = deriv (lineMove c c' t) (s - k) := by
      have := deriv_add_intCast_of_advance (hadv t) (s - k) k
      rwa [sub_add_cancel] at this
    rw [hper, hder]
    intro h0
    rw [h0, map_zero] at hpos
    exact lt_irrefl _ hpos
  · -- a parameter `s` of the window against any parameter `s'`: translate both to one period
    obtain ⟨k, hk⟩ := hwin s hs
    set a := s - k with ha
    set m := ⌊s' - s₀⌋
    set b := s' - m with hb
    have hb0 : s₀ ≤ b := by
      have := Int.floor_le (s' - s₀)
      rw [hb]
      linarith
    have hb1 : b < s₀ + 1 := by
      have := Int.lt_floor_add_one (s' - s₀)
      rw [hb]
      linarith
    have hHa : lineMove c c' t a =
        lineMove c c' t s + ((-k : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
      have := apply_add_intCast_of_advance (hadv t) s (-k)
      rw [← this, ha]
      congr 1
      push_cast
      ring
    have hHb : lineMove c c' t b =
        lineMove c c' t s' + ((-m : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) := by
      have := apply_add_intCast_of_advance (hadv t) s' (-m)
      rw [← this, hb]
      congr 1
      push_cast
      ring
    have hab : lineMove c c' t a - lineMove c c' t b ∈ lattice := by
      have e : lineMove c c' t a - lineMove c c' t b =
          (lineMove c c' t s - lineMove c c' t s') +
            (((-k : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ)) -
              ((-m : ℤ) : ℝ) • ((w.1 : ℝ), (w.2 : ℝ))) := by
        rw [hHa, hHb]
        abel
      rw [e]
      exact lattice.add_mem hL
        (lattice.sub_mem (intCast_smul_mem_lattice _ w) (intCast_smul_mem_lattice _ w))
    have haη : |a - s₀| ≤ η := hk.trans hδleη
    rcases le_or_gt b (s₀ + η) with hbη | hbη
    · -- `b` is near `s₀`
      have hab' : a = b := hN t ht a b haη (by rw [abs_le]; constructor <;> linarith) hab
      refine ⟨m - k, ?_⟩
      rw [ha, hb] at hab'
      push_cast
      linarith
    · rcases le_or_gt (s₀ + 1 - η) b with hbη' | hbη'
      · -- `b - 1` is near `s₀`
        have hb1' : lineMove c c' t (b - 1) = lineMove c c' t b - ((w.1 : ℝ), (w.2 : ℝ)) := by
          have := hadv t (b - 1)
          rw [sub_add_cancel] at this
          rw [this]
          abel
        have hab1 : lineMove c c' t a - lineMove c c' t (b - 1) ∈ lattice := by
          have e : lineMove c c' t a - lineMove c c' t (b - 1) =
              (lineMove c c' t a - lineMove c c' t b) + ((w.1 : ℝ), (w.2 : ℝ)) := by
            rw [hb1']
            abel
          rw [e]
          exact lattice.add_mem hab (mem_lattice_iff.mpr ⟨w.1, w.2, rfl⟩)
        have hab' : a = b - 1 :=
          hN t ht a (b - 1) haη (by rw [abs_le]; constructor <;> linarith) hab1
        refine ⟨m - k + 1, ?_⟩
        rw [ha, hb] at hab'
        push_cast
        linarith
      · -- `b` is far from `s₀`
        exact absurd hab (h3 a (hk.trans hδle0) (t, b) ⟨ht, hbη.le, hbη'.le⟩)

/-! ### Cores at separated heights -/

/-- **Cores at separated heights.**  Let `f i` be smooth plane curves off the lattice which
close up modulo the lattice, and let `z i` be smooth heights of period `1`, smaller than `1` in
absolute value, such that the velocity of `f i` does not vanish where the derivative of `z i`
does, and such that two points of `f i` at the same height differ by a lattice vector only at
parameters differing by an integer.  Then the curves over the `f i` at the heights
`10 i + z i` form a core system of the thickened punctured torus. -/
theorem isCoreSystem_liftCore_of_heights {n : ℕ} {f : Fin n → ℝ → ℝ × ℝ} {z : Fin n → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hadv : ∀ i s, f i (s + 1) - f i s ∈ lattice)
    (hoff : ∀ i s, f i s ∉ lattice) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (hzp : ∀ i s, z i (s + 1) = z i s) (hz1 : ∀ i s, |z i s| < 1)
    (hvel : ∀ i s, deriv (z i) s = 0 → deriv (f i) s ≠ 0)
    (hinj : ∀ i s s', z i s = z i s' → f i s - f i s' ∈ lattice → ∃ k : ℤ, s' = s + k) :
    Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun i => liftCore (f i) fun s => 10 * (i : ℝ) + z i s := by
  have hp : ∀ i, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s => proj (f i s) :=
    fun i => contMDiff_proj_comp (hf i).contMDiff (hoff i)
  have hh : ∀ i : Fin n, ContDiff ℝ ∞ fun s => 10 * (i : ℝ) + z i s :=
    fun i => contDiff_const.add (hz i)
  refine ⟨fun i => (hp i).prodMk (hh i).contMDiff, fun i s => ?_, fun i s => ?_,
    fun i j s s' h => ?_, fun i s => BoundarylessManifold.isInteriorPoint⟩
  · refine Prod.ext ((proj_eq_proj_iff (hoff i _) (hoff i _)).mpr (hadv i s)) ?_
    show 10 * (i : ℝ) + z i (s + 1) = 10 * (i : ℝ) + z i s
    rw [hzp]
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (f i s)) s :=
      (hp i).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => 10 * (i : ℝ) + z i s) s :=
      (hh i).contMDiff.mdifferentiableAt (by simp)
    have key : mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (liftCore (f i) fun s => 10 * (i : ℝ) + z i s) s = _ := mfderiv_prodMk h1 h2
    intro x y hxy
    have hxy' : mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (liftCore (f i) fun s => 10 * (i : ℝ) + z i s) s x =
        mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
          (liftCore (f i) fun s => 10 * (i : ℝ) + z i s) s y := hxy
    rw [key] at hxy'
    by_cases hd : deriv (z i) s = 0
    · exact (injective_mfderiv_proj_comp_iff (hf i) (hoff i) s).mpr (hvel i s hd)
        (congrArg Prod.fst hxy')
    · have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => 10 * (i : ℝ) + z i s) s x =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => 10 * (i : ℝ) + z i s) s y := congrArg Prod.snd hxy'
      rw [mfderiv_eq_fderiv] at e2
      have key2 : ∀ a b : ℝ, fderiv ℝ (fun s => 10 * (i : ℝ) + z i s) s a =
          fderiv ℝ (fun s => 10 * (i : ℝ) + z i s) s b → a = b := by
        intro a b hab
        rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, deriv_const_add] at hab
        exact mul_right_cancel₀ hd hab
      exact key2 x y e2
  · have h1 : proj (f i s) = proj (f j s') := congrArg Prod.fst h
    have h2 : 10 * (i : ℝ) + z i s = 10 * (j : ℝ) + z j s' := congrArg Prod.snd h
    have hij : i = j := by
      by_contra hne
      have hne' : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast fun e => hne (Fin.ext e))
      have hone : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne'
      have hzi := abs_lt.mp (hz1 i s)
      have hzj := abs_lt.mp (hz1 j s')
      rcases le_abs.mp hone with h | h <;> linarith
    subst hij
    exact ⟨rfl, hinj i s s' (add_left_cancel h2)
      ((proj_eq_proj_iff (hoff i _) (hoff i _)).mp h1)⟩

/-! ### The family of cores of a straight move -/

/-- **The family of cores of a straight move.**  If every curve `γ' i` is reached from the curve
`γ i` by a straight move, there are smooth heights `z i` of period `1` and a smooth family of
core systems of the thickened punctured torus which starts at the curves over the `γ i` and ends
at the curves over the `γ' i`, both at the heights `z i`. -/
theorem exists_isCoreFamily {n : ℕ} {γ γ' : Fin n → ℝ → ℝ × ℝ}
    (h : ∀ i, LMove (γ i) (γ' i)) :
    ∃ (z : Fin n → ℝ → ℝ) (C : ℝ → Fin n → ℝ → Surface.puncturedTorus × ℝ),
      (∀ i, ContDiff ℝ ∞ (z i)) ∧ (∀ i s, z i (s + 1) = z i s) ∧
      Fibred.IsCoreFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) C ∧
      (C 0 = fun i => liftCore (γ i) (z i)) ∧ C 1 = fun i => liftCore (γ' i) (z i) := by
  unfold LMove at h
  choose w s₀ ν hc hc' hoff hν hν' hanchor using h
  have hwin := fun i => exists_window (hc i) (hc' i) (hν i) (hν' i) (hanchor i)
  choose κ hκ0 hκ1 hV hJ using hwin
  have hsm : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => (hc i).1
  have hsm' : ∀ i, ContDiff ℝ ∞ (γ' i) := fun i => (hc' i).1
  set z : Fin n → ℝ → ℝ := fun i s => 10 * (i : ℝ) + moveHeight (κ i) (s₀ i) s with hz
  have hzs : ∀ i, ContDiff ℝ ∞ (z i) := fun i =>
    contDiff_const.add (contDiff_moveHeight (hκ0 i) (hκ1 i) (s₀ i))
  have hzp : ∀ i s, z i (s + 1) = z i s := fun i s => by
    simp only [hz, moveHeight_add_one]
  have hmem : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨z, fun u i => liftCore (lineMove (γ i) (γ' i) (Real.smoothTransition u)) (z i),
    hzs, hzp, ⟨fun i => ?_, fun u _ => ?_⟩, ?_, ?_⟩
  · have hmove : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        lineMove (γ i) (γ' i) (Real.smoothTransition q.1) q.2 :=
      contDiff_lineMove (hsm i) (hsm' i) (Real.smoothTransition.contDiff.comp contDiff_fst)
        contDiff_snd
    exact (contMDiff_proj_comp hmove.contMDiff fun q => hoff i _ (hmem q.1) q.2).prodMk
      ((hzs i).comp contDiff_snd).contMDiff
  · exact isCoreSystem_liftCore_of_heights
      (f := fun i => lineMove (γ i) (γ' i) (Real.smoothTransition u))
      (z := fun i => moveHeight (κ i) (s₀ i))
      (fun i => contDiff_lineMove (hsm i) (hsm' i) contDiff_const contDiff_id)
      (fun i s => by
        rw [lineMove_add_one (hc i).2.1 (hc' i).2.1, add_sub_cancel_left]
        exact mem_lattice_iff.mpr ⟨(w i).1, (w i).2, rfl⟩)
      (fun i s => hoff i _ (hmem u) s)
      (fun i => contDiff_moveHeight (hκ0 i) (hκ1 i) (s₀ i))
      (fun i s => moveHeight_add_one _ _ _)
      (fun i s => abs_moveHeight_lt_one (hκ0 i) (hκ1 i) _ _)
      (fun i s hd => hV i _ (hmem u) s
        (cos_eq_of_deriv_moveHeight_eq_zero (hκ0 i) (hκ1 i) hd).ge)
      (fun i s s' hzz hL => by
        rcases moveHeight_eq_imp (hκ0 i) (hκ1 i) hzz with hk | ⟨h1, -⟩ | ⟨-, h2⟩
        · exact hk
        · exact hJ i _ (hmem u) s s' h1.le hL
        · have hL' : lineMove (γ i) (γ' i) (Real.smoothTransition u) s' -
              lineMove (γ i) (γ' i) (Real.smoothTransition u) s ∈ lattice := by
            have := lattice.neg_mem hL
            rwa [neg_sub] at this
          obtain ⟨k, hk⟩ := hJ i _ (hmem u) s' s h2.le hL'
          exact ⟨-k, by push_cast; linarith⟩)
  · funext i
    simp only [Real.smoothTransition.zero, lineMove_zero]
  · funext i
    simp only [Real.smoothTransition.one, lineMove_one]

end StraightMove

/-! ### Straight moves -/

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- **Straight moves.**  If every curve of the system `γ'` is reached from the corresponding
curve of the system `γ` by a straight move, the class of `γ` is a multiple of the class of
`γ'`: the curves are moved one above the other, each with a short descent at its marked point. -/
theorem exists_smul_pClass_of_lMove {n : ℕ} {γ γ' : Fin n → ℝ → ℝ × ℝ} (hγ : IsPMulti γ)
    (hγ' : IsPMulti γ') (h : ∀ i, LMove (γ i) (γ' i)) :
    ∃ r : R, pClass o' R A γ = r • pClass o' R A γ' := by
  obtain ⟨z, C, hzs, hzp, hfam, e0, e1⟩ := StraightMove.exists_isCoreFamily h
  have h01 := Fibred.coreSpan_eq_of_isCoreFamily (thickenedOrientation o') R A hfam
  rw [e0, e1, coreSpan_liftCore o' R A hγ hzs hzp, coreSpan_liftCore o' R A hγ' hzs hzp] at h01
  have hmem : pClass o' R A γ ∈ Submodule.span R {pClass o' R A γ'} :=
    h01 ▸ Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨r, hr.symm⟩

end Skein.Punctured
