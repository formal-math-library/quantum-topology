/-
A circle on the Clifford torus that bounds a disc in a solid torus but is not an attaching circle.
-/
import Canon.Lemmas.Manifold3.AttachingCircles

/-!
# An inessential circle on the Clifford torus

On the Clifford torus `‖p.1‖ = ‖p.2‖` of the unit sphere of `ℂ × ℂ`, the level set
`re p.1 + re p.2 = 1 / √2` is a small simple closed curve around the point `(1, 1) / √2`. It
bounds a disc in the solid torus `‖p.1‖ ≤ ‖p.2‖` that meets the torus only along the curve, but it
cuts the torus into two pieces. So it satisfies every condition on an attaching circle except that
its complement in the torus is connected.

## Main results

* `Manifold3.range_inessentialCircle`, `Manifold3.isEmbedding_inessentialCircle`,
  `Manifold3.exists_disc_inessentialCircle`: the curve, its parametrisation and the disc.
* `Manifold3.not_isConnected_cliffordTorus_diff`: the complement of the curve in the torus is not
  connected.
-/

open Set Metric Topology

namespace Manifold3

/-- The point of the unit circle with real part `1 - t ^ 2` and imaginary part `t √(2 - t²)`. For
`t` from `-1` to `1` it runs once over the right half of the unit circle, from `-i` to `i`. -/
noncomputable def halfTurn (t : ℝ) : ℂ :=
  ⟨1 - t ^ 2, t * √(2 - t ^ 2)⟩

theorem continuous_halfTurn : Continuous halfTurn := by
  have h : halfTurn = fun t : ℝ =>
      ((1 - t ^ 2 : ℝ) : ℂ) + ((t * √(2 - t ^ 2) : ℝ) : ℂ) * Complex.I :=
    funext fun t => (Complex.mk_eq_add_mul_I _ _)
  rw [h]
  fun_prop

theorem norm_halfTurn {t : ℝ} (ht : t ^ 2 ≤ 2) : ‖halfTurn t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk, halfTurn]
  have h : √(2 - t ^ 2) * √(2 - t ^ 2) = 2 - t ^ 2 := Real.mul_self_sqrt (by linarith)
  nlinarith [h]

theorem halfTurn_injOn : InjOn halfTurn (Icc (-1) 1) := by
  intro s hs t ht h
  have hre : 1 - s ^ 2 = 1 - t ^ 2 := congrArg Complex.re h
  have him : s * √(2 - s ^ 2) = t * √(2 - t ^ 2) := congrArg Complex.im h
  have hst : s ^ 2 = t ^ 2 := by linarith
  rw [hst] at him
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hpos : 0 < √(2 - t ^ 2) := Real.sqrt_pos.2 (by linarith)
  exact mul_right_cancel₀ hpos.ne' him

/-- Every point of the unit circle with non-negative real part is `halfTurn t` for a `t` with
`t ^ 2 = 1 - re z`. -/
theorem exists_halfTurn_eq {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    ∃ t : ℝ, t ^ 2 = 1 - z.re ∧ halfTurn t = z := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    linarith
  have hre1 : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have h0 : 0 ≤ 1 - z.re := by linarith
  have hs : √(1 - z.re) ^ 2 = 1 - z.re := Real.sq_sqrt h0
  have him : √(1 - z.re) * √(2 - √(1 - z.re) ^ 2) = |z.im| := by
    rw [hs, ← Real.sqrt_mul h0, ← Real.sqrt_sq_eq_abs]
    congr 1
    nlinarith
  rcases le_total 0 z.im with hi | hi
  · refine ⟨√(1 - z.re), hs, Complex.ext ?_ ?_⟩
    · change 1 - √(1 - z.re) ^ 2 = z.re
      rw [hs]
      ring
    · change √(1 - z.re) * √(2 - √(1 - z.re) ^ 2) = z.im
      rw [him, abs_of_nonneg hi]
  · refine ⟨-√(1 - z.re), by rw [neg_sq, hs], Complex.ext ?_ ?_⟩
    · change 1 - (-√(1 - z.re)) ^ 2 = z.re
      rw [neg_sq, hs]
      ring
    · change -√(1 - z.re) * √(2 - (-√(1 - z.re)) ^ 2) = z.im
      rw [neg_sq, neg_mul, him, abs_of_nonpos hi, neg_neg]

section Circle

variable {γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The squares of the real and the imaginary part of a point of the unit circle add up to
one. -/
theorem circle_re_sq_add_im_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (u : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  linarith

/-- The curve `u ↦ (halfTurn (re u), halfTurn (im u)) / √2` runs exactly over the level set
`re p.1 + re p.2 = 1 / √2` of the Clifford torus. -/
theorem range_inessentialCircle
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = (halfTurn (u : ℂ).re / √2, halfTurn (u : ℂ).im / √2))
    (i : Fin 1) :
    range (γ i) = {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ ∧ (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re = 1 / √2} := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hcn : ∀ w : ℂ, ‖w / (√2 : ℝ)‖ = ‖w‖ / √2 := fun w => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hdre : ∀ w : ℂ, (w / (√2 : ℝ)).re = w.re / √2 := fun w => by
    rw [Complex.div_ofReal_re]
  have hsq1 : ∀ u : Circle, (u : ℂ).re ^ 2 ≤ 2 := fun u => by
    nlinarith [circle_re_sq_add_im_sq u, sq_nonneg (u : ℂ).im]
  have hsq2 : ∀ u : Circle, (u : ℂ).im ^ 2 ≤ 2 := fun u => by
    nlinarith [circle_re_sq_add_im_sq u, sq_nonneg (u : ℂ).re]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hγ, hcn, hcn, norm_halfTurn (hsq1 u), norm_halfTurn (hsq2 u)]
    · rw [hγ, hdre, hdre]
      change (1 - (u : ℂ).re ^ 2) / √2 + (1 - (u : ℂ).im ^ 2) / √2 = 1 / √2
      rw [← add_div]
      congr 1
      linarith [circle_re_sq_add_im_sq u]
  · rintro ⟨hn, hre⟩
    have hsum : ‖(p : ℂ × ℂ).1‖ ^ 2 + ‖(p : ℂ × ℂ).2‖ ^ 2 = 1 := p.2
    have hn1 : ‖(p : ℂ × ℂ).1‖ = 1 / √2 := by
      have h3 : ‖(p : ℂ × ℂ).1‖ ^ 2 = (1 / √2) ^ 2 := by
        rw [div_pow, hc2]
        rw [← hn] at hsum
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
    have hn2 : ‖(p : ℂ × ℂ).2‖ = 1 / √2 := hn ▸ hn1
    -- the two coordinates, rescaled to the unit circle
    have hz : ‖((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).1‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hn1, mul_one_div_cancel hc.ne']
    have hw : ‖((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).2‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hn2, mul_one_div_cancel hc.ne']
    have hzre : (((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).1).re = √2 * (p : ℂ × ℂ).1.re := by
      rw [Complex.re_ofReal_mul]
    have hwre : (((√2 : ℝ) : ℂ) * (p : ℂ × ℂ).2).re = √2 * (p : ℂ × ℂ).2.re := by
      rw [Complex.re_ofReal_mul]
    have hresum : √2 * (p : ℂ × ℂ).1.re + √2 * (p : ℂ × ℂ).2.re = 1 := by
      rw [← mul_add, hre, mul_one_div_cancel hc.ne']
    have hz1 : √2 * (p : ℂ × ℂ).1.re ≤ 1 := by
      rw [← hzre]
      exact (Complex.re_le_norm _).trans hz.le
    have hw1 : √2 * (p : ℂ × ℂ).2.re ≤ 1 := by
      rw [← hwre]
      exact (Complex.re_le_norm _).trans hw.le
    obtain ⟨s, hs, hsz⟩ := exists_halfTurn_eq hz (by rw [hzre]; linarith)
    obtain ⟨t, ht, htw⟩ := exists_halfTurn_eq hw (by rw [hwre]; linarith)
    have hst : s ^ 2 + t ^ 2 = 1 := by
      rw [hs, ht, hzre, hwre]
      linarith
    obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = ⟨s, t⟩ := by
      refine ⟨⟨⟨s, t⟩, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
      linarith
    refine ⟨u, Subtype.ext ?_⟩
    rw [hγ, hu]
    change (halfTurn s / (√2 : ℝ), halfTurn t / (√2 : ℝ)) = (p : ℂ × ℂ)
    rw [hsz, htw, mul_div_cancel_left₀ _ hcne, mul_div_cancel_left₀ _ hcne]

/-- There is a curve with the coordinates `u ↦ (halfTurn (re u), halfTurn (im u)) / √2` in the
unit sphere of `ℂ × ℂ`. -/
theorem exists_inessentialCircle :
    ∃ γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      ∀ i u, (γ i u : ℂ × ℂ) = (halfTurn (u : ℂ).re / √2, halfTurn (u : ℂ).im / √2) := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hmem : ∀ u : Circle,
      ((halfTurn (u : ℂ).re / (√2 : ℝ), halfTurn (u : ℂ).im / (√2 : ℝ)) : ℂ × ℂ) ∈
        {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun u => by
    change ‖halfTurn (u : ℂ).re / (√2 : ℝ)‖ ^ 2 + ‖halfTurn (u : ℂ).im / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le,
      norm_halfTurn (by nlinarith [circle_re_sq_add_im_sq u, sq_nonneg (u : ℂ).im]),
      norm_halfTurn (by nlinarith [circle_re_sq_add_im_sq u, sq_nonneg (u : ℂ).re]), div_pow, hc2]
    norm_num
  exact ⟨fun _ u => ⟨_, hmem u⟩, fun _ _ => rfl⟩

/-- The curve `u ↦ (halfTurn (re u), halfTurn (im u)) / √2` is a simple closed curve. -/
theorem isEmbedding_inessentialCircle
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = (halfTurn (u : ℂ).re / √2, halfTurn (u : ℂ).im / √2))
    (i : Fin 1) : IsEmbedding (γ i) := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hmem : ∀ u : Circle, (u : ℂ).re ∈ Icc (-1 : ℝ) 1 ∧ (u : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun u => by
    have h := circle_re_sq_add_im_sq u
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg (u : ℂ).re, sq_nonneg (u : ℂ).im]
  have hcont : Continuous (γ i) := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ γ i) = fun u : Circle =>
        (halfTurn (u : ℂ).re / (√2 : ℝ), halfTurn (u : ℂ).im / (√2 : ℝ)) := funext fun u => hγ i u
    rw [this]
    have h1 : Continuous fun u : Circle => halfTurn (u : ℂ).re :=
      continuous_halfTurn.comp (Complex.continuous_re.comp continuous_subtype_val)
    have h2 : Continuous fun u : Circle => halfTurn (u : ℂ).im :=
      continuous_halfTurn.comp (Complex.continuous_im.comp continuous_subtype_val)
    exact (h1.div_const _).prodMk (h2.div_const _)
  have hinj : Function.Injective (γ i) := by
    intro u v huv
    have h1 : (γ i u : ℂ × ℂ) = (γ i v : ℂ × ℂ) := by rw [huv]
    rw [hγ, hγ, Prod.mk_inj, div_left_inj' hcne, div_left_inj' hcne] at h1
    exact Circle.ext (Complex.ext (halfTurn_injOn (hmem u).1 (hmem v).1 h1.1)
      (halfTurn_injOn (hmem u).2 (hmem v).2 h1.2))
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- The curve `u ↦ (halfTurn (re u), halfTurn (im u)) / √2` bounds a disc embedded in the solid
torus `‖p.1‖ ≤ ‖p.2‖`, which meets the solid torus `‖p.2‖ ≤ ‖p.1‖` exactly along the curve: the
disc `z ↦ (√(1 + ‖z‖²) halfTurn (re z), √(3 - ‖z‖²) halfTurn (im z)) / 2`. -/
theorem exists_disc_inessentialCircle
    (hγ : ∀ i u, (γ i u : ℂ × ℂ) = (halfTurn (u : ℂ).re / √2, halfTurn (u : ℂ).im / √2))
    (i : Fin 1) :
    ∃ F : closedBall (0 : ℂ) 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      IsEmbedding F ∧
      range F ⊆ {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∧
      (∀ z : closedBall (0 : ℂ) 1,
        F z ∈ {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = γ i u := by
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hz1 : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  have hzsq : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ^ 2 ≤ 1 := fun z => by
    nlinarith [norm_nonneg (z : ℂ), hz1 z]
  have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z => by
    have h := hzsq z
    rw [hnsq] at h
    constructor <;> nlinarith [sq_nonneg (z : ℂ).im]
  have him : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun z => by
    have h := hzsq z
    rw [hnsq] at h
    constructor <;> nlinarith [sq_nonneg (z : ℂ).re]
  have hre2 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).re ^ 2 ≤ 2 := fun z => by
    nlinarith [(hre z).1, (hre z).2]
  have him2 : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ).im ^ 2 ≤ 2 := fun z => by
    nlinarith [(him z).1, (him z).2]
  -- the two radii
  have hn1 : ∀ z : closedBall (0 : ℂ) 1,
      ‖((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re‖ = √(1 + ‖(z : ℂ)‖ ^ 2) / 2 :=
    fun z => by
      rw [norm_mul, norm_halfTurn (hre2 z), mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hn2 : ∀ z : closedBall (0 : ℂ) 1,
      ‖((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im‖ = √(3 - ‖(z : ℂ)‖ ^ 2) / 2 :=
    fun z => by
      rw [norm_mul, norm_halfTurn (him2 z), mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
  have hmem : ∀ z : closedBall (0 : ℂ) 1,
      ((((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re,
        ((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im) : ℂ × ℂ) ∈
        {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun z => by
    change ‖((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re‖ ^ 2 +
      ‖((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im‖ ^ 2 = 1
    rw [hn1, hn2, div_pow, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by linarith [hzsq z])]
    ring
  refine ⟨fun z => ⟨_, hmem z⟩, ?_, ?_, fun z => ?_, fun z u hzu => ?_⟩
  · have hcont : Continuous fun z : closedBall (0 : ℂ) 1 =>
        (⟨_, hmem z⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => halfTurn (z : ℂ).re :=
        continuous_halfTurn.comp (Complex.continuous_re.comp continuous_subtype_val)
      have h2 : Continuous fun z : closedBall (0 : ℂ) 1 => halfTurn (z : ℂ).im :=
        continuous_halfTurn.comp (Complex.continuous_im.comp continuous_subtype_val)
      exact ((by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 =>
          ((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ)).mul h1).prodMk
        ((by fun_prop : Continuous fun z : closedBall (0 : ℂ) 1 =>
          ((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ)).mul h2)
    refine (hcont.isClosedEmbedding ?_).isEmbedding
    intro z w hzw
    have h1 : ((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re =
        ((√(1 + ‖(w : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (w : ℂ).re :=
      congrArg (fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => (p : ℂ × ℂ).1) hzw
    have h2 : ((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im =
        ((√(3 - ‖(w : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (w : ℂ).im :=
      congrArg (fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} => (p : ℂ × ℂ).2) hzw
    have hr1 : √(1 + ‖(z : ℂ)‖ ^ 2) / 2 = √(1 + ‖(w : ℂ)‖ ^ 2) / 2 := by
      rw [← hn1 z, ← hn1 w, h1]
    have hr2 : √(3 - ‖(z : ℂ)‖ ^ 2) / 2 = √(3 - ‖(w : ℂ)‖ ^ 2) / 2 := by
      rw [← hn2 z, ← hn2 w, h2]
    have hp1 : ((√(1 + ‖(w : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < √(1 + ‖(w : ℂ)‖ ^ 2) / 2 := by positivity
      exact_mod_cast this.ne'
    have hp2 : ((√(3 - ‖(w : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < √(3 - ‖(w : ℂ)‖ ^ 2) / 2 := by
        have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 - ‖(w : ℂ)‖ ^ 2 by linarith [hzsq w])
        positivity
      exact_mod_cast this.ne'
    rw [hr1] at h1
    rw [hr2] at h2
    exact Subtype.ext (Complex.ext (halfTurn_injOn (hre z) (hre w) (mul_left_cancel₀ hp1 h1))
      (halfTurn_injOn (him z) (him w) (mul_left_cancel₀ hp2 h2)))
  · rintro _ ⟨z, rfl⟩
    change ‖((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re‖ ≤
      ‖((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im‖
    rw [hn1, hn2]
    have := Real.sqrt_le_sqrt (show 1 + ‖(z : ℂ)‖ ^ 2 ≤ 3 - ‖(z : ℂ)‖ ^ 2 by linarith [hzsq z])
    linarith
  · change ‖((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im‖ ≤
      ‖((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re‖ ↔ ‖(z : ℂ)‖ = 1
    rw [hn1, hn2]
    constructor
    · intro h
      have h2 : 3 - ‖(z : ℂ)‖ ^ 2 ≤ 1 + ‖(z : ℂ)‖ ^ 2 :=
        (Real.sqrt_le_sqrt_iff (by positivity)).1 (by linarith)
      nlinarith [norm_nonneg (z : ℂ), hz1 z]
    · intro h
      rw [h]
      norm_num
  · refine Subtype.ext ?_
    rw [hγ]
    change (((√(1 + ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).re,
      ((√(3 - ‖(z : ℂ)‖ ^ 2) / 2 : ℝ) : ℂ) * halfTurn (z : ℂ).im) = _
    have h1 : ‖(z : ℂ)‖ = 1 := by rw [hzu, Circle.norm_coe]
    have h2 : √(1 + ‖(z : ℂ)‖ ^ 2) / 2 = 1 / √2 := by
      rw [h1, div_eq_div_iff two_ne_zero hc.ne', one_mul]
      norm_num
    have h3 : √(3 - ‖(z : ℂ)‖ ^ 2) / 2 = 1 / √2 := by
      rw [h1, div_eq_div_iff two_ne_zero hc.ne', one_mul]
      norm_num
    rw [h2, h3, hzu]
    push_cast
    rw [one_div_mul_eq_div, one_div_mul_eq_div]

/-- The level set `re p.1 + re p.2 = 1 / √2` cuts the Clifford torus into two pieces: when a
family of curves covers exactly this level set, its complement in the torus is not connected. The
real part `re p.1 + re p.2` is larger than `1 / √2` at `(1, 1) / √2` and smaller at
`(-1, -1) / √2`. -/
theorem not_isConnected_cliffordTorus_diff
    (hγ : ∀ i, range (γ i) = {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ ∧ (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re = 1 / √2}) :
    ¬ IsConnected
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        ⋃ i, range (γ i)) := by
  intro hconn
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  -- the two points
  have hP : ∀ c : ℝ, c ^ 2 = 1 → (((c : ℂ) / (√2 : ℝ), (c : ℂ) / (√2 : ℝ)) : ℂ × ℂ) ∈
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun c hcc => by
    change ‖(c : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(c : ℂ) / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, Complex.norm_real, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs, hcc,
      Real.norm_eq_abs, sq_abs, hc2]
    norm_num
  have hPre : ∀ c : ℝ, ((c : ℂ) / (√2 : ℝ)).re = c / √2 := fun c => by
    rw [Complex.div_ofReal_re, Complex.ofReal_re]
  have hmemS : ∀ (c : ℝ) (hcc : c ^ 2 = 1), c / √2 + c / √2 ≠ 1 / √2 →
      (⟨_, hP c hcc⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) ∈
        ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
          {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
          ⋃ i, range (γ i) := fun c hcc hne => by
    refine ⟨⟨le_refl ‖(c : ℂ) / (√2 : ℝ)‖, le_refl ‖(c : ℂ) / (√2 : ℝ)‖⟩, fun hmem => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    rw [hγ i] at hi
    have h2 : ((c : ℂ) / (√2 : ℝ)).re + ((c : ℂ) / (√2 : ℝ)).re = 1 / √2 := hi.2
    rw [hPre] at h2
    exact hne h2
  have h1 : (1 : ℝ) / √2 + 1 / √2 ≠ 1 / √2 := by
    have : (0 : ℝ) < 1 / √2 := by positivity
    linarith
  have h2 : (-1 : ℝ) / √2 + -1 / √2 ≠ 1 / √2 := by
    have : (0 : ℝ) < 1 / √2 := by positivity
    rw [neg_div]
    linarith
  have hf : Continuous fun p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} =>
      (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re := by
    fun_prop
  have hivt := hconn.isPreconnected.intermediate_value (hmemS (-1) (by norm_num) h2)
    (hmemS 1 (by norm_num) h1) hf.continuousOn
  have hmid : (1 : ℝ) / √2 ∈ Icc
      (((⟨_, hP (-1) (by norm_num)⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1.re +
        ((⟨_, hP (-1) (by norm_num)⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2.re)
      (((⟨_, hP 1 (by norm_num)⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1.re +
        ((⟨_, hP 1 (by norm_num)⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2.re) := by
    change (1 : ℝ) / √2 ∈ Icc ((((-1 : ℝ) : ℂ) / (√2 : ℝ)).re + (((-1 : ℝ) : ℂ) / (√2 : ℝ)).re)
      ((((1 : ℝ) : ℂ) / (√2 : ℝ)).re + (((1 : ℝ) : ℂ) / (√2 : ℝ)).re)
    rw [hPre, hPre]
    have : (0 : ℝ) < 1 / √2 := by positivity
    constructor
    · rw [neg_div]
      linarith
    · linarith
  obtain ⟨p, ⟨⟨hp1, hp2⟩, hp⟩, hpv⟩ := hivt hmid
  refine hp (mem_iUnion.2 ⟨0, ?_⟩)
  rw [hγ 0]
  exact ⟨le_antisymm hp1 hp2, hpv⟩

end Circle

end Manifold3
