/-
The local energy estimate for a scalar inequality of Bochner type on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CylinderSobolev
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The local estimate below a small energy

On the cylinder `ℝ × M` let `h ≥ 0` satisfy, where a cut-off `χ` does not vanish, an inequality of
Bochner type: a nonnegative `G`, which dominates the squared differential of `√h`, is at most half
the Laplacian of `h` less a divergence of size `√(h (W + G))`, up to `(1 + √u) h + W`.  When the
integral of `u` over the support of `χ` is small, the term `√u h` is absorbed by the Sobolev inequality in
dimension four: the integral of `χ² G` and the norm in `L²` of `χ² h` are bounded by the integrals
of the squares of `χ` and of its differential against `h` and of `χ² W`.

The statement applies to `h = u`, the squared norm of the velocity of a flow line, and to
`h = 1 + H` for a renormalisation `H` of `u`.

## Main results

* `FarTopology.InstantonClosed.IsCutoffSubsolution.half_integral_le_cubic`: the inequality before
  the absorption, with its constants.
* `FarTopology.InstantonClosed.exists_local_estimate`: the estimate.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The flux through a direction against the cut-off. -/
theorem neg_cutoff_flux_le {c d h h' p G W C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 0 ≤ h) (hW : 0 ≤ W)
    (hc : c ≠ 0 → 0 ≤ G ∧ h' ^ 2 ≤ C₀ * (h * G) ∧ p ^ 2 ≤ C₀ * (h * (W + G))) :
    -(2 * c * d * (h' / 2 - p)) ≤
      c ^ 2 * G / 8 + 20 * C₀ * (d ^ 2 * h) + c ^ 2 * W / 16 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [mul_zero, zero_mul, neg_zero, zero_div, zero_pow (two_ne_zero (α := ℕ)), zero_add,
      add_zero]
    positivity
  obtain ⟨hG, hh', hp⟩ := hc hc0
  have h1 : (c * d * h') ^ 2 ≤ (c ^ 2 * G / 16 + 4 * C₀ * (d ^ 2 * h)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg (c * d)),
      sq_nonneg (c ^ 2 * G / 16 - 4 * C₀ * (d ^ 2 * h))]
  have h2 : (2 * c * d * p) ^ 2 ≤ (c ^ 2 * (W + G) / 16 + 16 * C₀ * (d ^ 2 * h)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (2 * c * d)),
      sq_nonneg (c ^ 2 * (W + G) / 16 - 16 * C₀ * (d ^ 2 * h))]
  have h1' := abs_le_of_sq_le_sq' h1 (by positivity)
  have h2' := abs_le_of_sq_le_sq' h2 (by positivity)
  linarith [h1'.1, h2'.2]

/-- The squared derivative of `c √(h + δ)`. -/
theorem sq_deriv_cutoff_sqrt_le {c d h h' G C₀ δ : ℝ} (hC₀ : 0 ≤ C₀) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hc : c ≠ 0 → 0 ≤ G ∧ h' ^ 2 ≤ C₀ * (h * G)) :
    (d * √(h + δ) + c * (h' / (2 * √(h + δ)))) ^ 2 ≤
      2 * (d ^ 2 * (h + δ)) + C₀ * (c ^ 2 * G) / 2 := by
  have hs : √(h + δ) ^ 2 = h + δ := Real.sq_sqrt (by linarith)
  have h1 : (c * (h' / (2 * √(h + δ)))) ^ 2 ≤ C₀ * (c ^ 2 * G) / 4 := by
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    obtain ⟨hG, hh'⟩ := hc hc0
    rw [mul_pow, div_pow, mul_pow, hs, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg c),
      mul_nonneg (mul_nonneg hC₀ hδ.le) (mul_nonneg (sq_nonneg c) hG)]
  nlinarith [add_sq_le (a := d * √(h + δ)) (b := c * (h' / (2 * √(h + δ))))]

/-- The absorption of the term of fourth order. -/
theorem cutoff_absorb_le {C₀ S I X Y r K₁ A : ℝ} (hC₀ : 0 ≤ C₀) (hS : 0 ≤ S) (hI : 0 ≤ I)
    (hX : 0 ≤ X)
    (hr : r = 1 / (8 * S * C₀ ^ 2 + 1)) (hK₁ : 20 * C₀ + 1 ≤ K₁)
    (hA : A = 2 * (S * (2 + 4 * C₀ * K₁)))
    (hYle : ∀ ν > 0, Y / 2 ≤ K₁ * I + C₀ * (ν / 2 * r ^ 2 + X / (2 * ν)))
    (hXle : √X ≤ S * (2 * I + 2 * C₀ * Y)) :
    Y ≤ (A + 2 * K₁ + 2 * C₀ * A) * I ∧ √X ≤ (A + 2 * K₁ + 2 * C₀ * A) * I := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have hK₁0 : 0 ≤ K₁ := by linarith
  have hY2 : Y / 2 ≤ K₁ * I + C₀ * (r * √X) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ρ := η / ((C₀ + 1) * r) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hs := Real.sqrt_nonneg X
    have hν : 0 < (√X + ρ) / r := by positivity
    refine (hYle _ hν).trans ?_
    have h1 : X / (2 * ((√X + ρ) / r)) ≤ r * √X / 2 := by
      rw [div_le_iff₀ (by positivity),
        show r * √X / 2 * (2 * ((√X + ρ) / r)) = √X * √X + √X * ρ by field_simp,
        Real.mul_self_sqrt hX]
      exact le_add_of_nonneg_right (by positivity)
    have h2 : C₀ * (r * ρ / 2) ≤ η := by
      have e1 : (C₀ + 1) * (r * ρ) = η := by rw [hρ]; field_simp
      nlinarith [mul_pos hr0 hρ0]
    have h3 : (√X + ρ) / r / 2 * r ^ 2 = r * √X / 2 + r * ρ / 2 := by
      field_simp
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left h1 hC₀]
  have hr2 : 4 * S * C₀ ^ 2 * r ≤ 1 / 2 := by
    rw [hr, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity)]
    nlinarith [mul_nonneg hS (sq_nonneg C₀)]
  have h1 := mul_le_mul_of_nonneg_left hY2 (mul_nonneg hS hC₀)
  have h2 := mul_le_mul_of_nonneg_right hr2 (Real.sqrt_nonneg X)
  have hXI : √X ≤ A * I := by
    rw [hA]
    nlinarith [h1, h2]
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hr1 (mul_nonneg hC₀ (Real.sqrt_nonneg X)),
      mul_le_mul_of_nonneg_left hXI hC₀, mul_nonneg hA0 hI]
  · nlinarith [mul_nonneg (mul_nonneg hC₀ hA0) hI, mul_nonneg hK₁0 hI]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of a family vanishes with the family outside an interval. -/
theorem timeDeriv_eq_zero_of_notMem {F : ℝ → M → ℝ} {a b : ℝ}
    (h0 : ∀ t ∉ Icc a b, ∀ x, F t x = 0) {t : ℝ} (ht : t ∉ Icc a b) (x : M) :
    deriv (fun s => F s x) t = 0 := by
  have : (fun s => F s x) =ᶠ[𝓝 t] fun _ => 0 :=
    eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs => h0 s hs x
  rw [this.deriv_eq, deriv_const]

/-- The derivative along the frame of a square root. -/
theorem frameDeriv_sqrt {g : M → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) (h0 : ∀ y, 0 < g y)
    (i : Fin 3) (x : M) : frameDeriv e.toFun i (fun y => √(g y)) x =
      frameDeriv e.toFun i g x / (2 * √(g x)) := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => √(g y)) x :=
    ((Real.contDiffAt_sqrt (n := ∞) (h0 x).ne').comp_contMDiffAt (hg x)).mdifferentiableAt
      (by simp)
  have h := frameDeriv_fun_mul e.toFun i hd hd
  rw [show (fun y => √(g y) * √(g y)) = g from
    funext fun y => Real.mul_self_sqrt (h0 y).le] at h
  rw [eq_div_iff (mul_pos two_pos (Real.sqrt_pos.2 (h0 x))).ne', h]
  ring

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- The iterated integral of a derivative in time of a family of bounded support vanishes. -/
theorem integral_slices_timeDeriv_eq_zero {Φ : ℝ → M → ℝ} (hΦ : IsSmoothFamily Φ) {a b : ℝ}
    (h0 : ∀ t ∉ Icc a b, ∀ x, Φ t x = 0) :
    ∫ t, ∫ x, deriv (fun s => Φ s x) t ∂frameVolume e.toFun = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => hasDerivAt_integral_family e (fun t => (contMDiff_slice hΦ t).continuous)
      (contMDiff_timeDeriv hΦ).continuous
      (fun t x => ((contDiff_time hΦ x).differentiable (by simp) t).hasDerivAt) t)
    (integrable_slices (contMDiff_timeDeriv hΦ).continuous fun _ ht x =>
      timeDeriv_eq_zero_of_notMem h0 ht x)
    (integrable_slices hΦ.continuous h0)

/-- The functions of the local estimate on the cylinder: where the cut-off `χ`, of support in
`[a, b] × M`, does not vanish, the weight `θ` is at least one and `h` satisfies an inequality of
Bochner type with majorant `G`, flux `(p, q)` and error `W`. -/
structure IsCutoffSubsolution (e : OrientedFrame o) (C₀ a b : ℝ) (u h p G W θ χ : ℝ → M → ℝ)
    (q : Fin 3 → ℝ → M → ℝ) : Prop where
  /-- Smoothness and continuity. -/
  regular : IsSmoothFamily h ∧ IsSmoothFamily p ∧ (∀ i, IsSmoothFamily (q i)) ∧
    IsSmoothFamily χ ∧ (Continuous fun z : ℝ × M => u z.1 z.2) ∧
    (Continuous fun z : ℝ × M => G z.1 z.2) ∧ (Continuous fun z : ℝ × M => W z.1 z.2) ∧
    Continuous fun z : ℝ × M => θ z.1 z.2
  /-- The signs. -/
  nonneg : ∀ t x, 0 ≤ u t x ∧ 0 ≤ h t x ∧ 0 ≤ W t x ∧ 0 ≤ θ t x
  /-- The support in time. -/
  support : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 ∧ θ t x = 0
  /-- The weight. -/
  one_le : ∀ t x, χ t x ≠ 0 → 1 ≤ θ t x
  /-- The majorant is nonnegative. -/
  nonneg_majorant : ∀ t x, χ t x ≠ 0 → 0 ≤ G t x
  /-- The majorant bounds the derivative in time. -/
  sq_timeDeriv_le : ∀ t x, χ t x ≠ 0 → deriv (fun s => h s x) t ^ 2 ≤ C₀ * (h t x * G t x)
  /-- The majorant bounds the derivatives along the frame. -/
  sq_deriv_le : ∀ t x, χ t x ≠ 0 → ∀ i,
    frameDeriv e.toFun i (h t) x ^ 2 ≤ C₀ * (h t x * G t x)
  /-- The error and the majorant bound the flux in time. -/
  sq_p_le : ∀ t x, χ t x ≠ 0 → p t x ^ 2 ≤ C₀ * (h t x * (W t x + G t x))
  /-- The error and the majorant bound the flux along the frame. -/
  sq_q_le : ∀ t x, χ t x ≠ 0 → ∀ i, q i t x ^ 2 ≤ C₀ * (h t x * (W t x + G t x))
  /-- The inequality of Bochner type. -/
  bochner : ∀ t x, χ t x ≠ 0 → G t x ≤
    (deriv (fun s => deriv (fun r => h r x) s) t + frameLaplacian e (h t) x) / 2 -
      deriv (fun s => p s x) t - frameDiv e (fun i => q i t) x +
      C₀ * ((1 + √(u t x)) * h t x + W t x)

variable {u h p G W θ χ : ℝ → M → ℝ} {q : Fin 3 → ℝ → M → ℝ} {C₀ a b : ℝ}

/-- The inequality of Bochner type against the square of the cut-off, before the absorption of the
term `√u h`. -/
theorem IsCutoffSubsolution.half_integral_le_cubic
    (hd : IsCutoffSubsolution e C₀ a b u h p G W θ χ q) (hC₀ : 0 ≤ C₀) :
    (∫ t, ∫ x, χ t x ^ 2 * G t x ∂frameVolume e.toFun) / 2 ≤
      (20 * C₀ + 1) * (∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * h t x + χ t x ^ 2 * W t x ∂frameVolume e.toFun) +
        C₀ * ∫ t, ∫ x, χ t x ^ 2 * (√(u t x) * h t x) ∂frameVolume e.toFun := by
  obtain ⟨hh, hp, hq, hχ, huc, hGc, hWc, hθc⟩ := hd.regular
  have hpos := hd.nonneg
  have hsupp := hd.support
  set K₁ := 20 * C₀ + 1
  set μ := frameVolume e.toFun
  set ht := fun t x => deriv (fun s => h s x) t with htdef
  set χt := fun t x => deriv (fun s => χ s x) t with χtdef
  set hi := fun i t => frameDeriv e.toFun i (h t) with hidef
  set χi := fun i t => frameDeriv e.toFun i (χ t) with χidef
  have hhs : IsSmoothFamily ht := contMDiff_timeDeriv hh
  have hχs : IsSmoothFamily χt := contMDiff_timeDeriv hχ
  have hhi : ∀ i, IsSmoothFamily (hi i) := contMDiff_deriv_family e hh
  have hχi : ∀ i, IsSmoothFamily (χi i) := contMDiff_deriv_family e hχ
  have hhc : Continuous fun z : ℝ × M => h z.1 z.2 := hh.continuous
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχ.continuous
  have hχtc : Continuous fun z : ℝ × M => χt z.1 z.2 := hχs.continuous
  have hχic : ∀ i, Continuous fun z : ℝ × M => χi i z.1 z.2 := fun i => (hχi i).continuous
  have hχ0 : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 := fun t ht x => (hsupp t ht x).1
  have hχt0 : ∀ t ∉ Icc a b, ∀ x, χt t x = 0 := fun t ht x =>
    timeDeriv_eq_zero_of_notMem hχ0 ht x
  have hχi0 : ∀ t ∉ Icc a b, ∀ x i, χi i t x = 0 := fun t ht x i => by
    simp only [χi, show χ t = fun _ => (0 : ℝ) from funext (hχ0 t ht)]
    exact frameDeriv_fun_const e.toFun i (0 : ℝ) x
  set E := fun t x => χ t x ^ 2 + χt t x ^ 2 + ∑ i, χi i t x ^ 2 with Edef
  have hEc : Continuous fun z : ℝ × M => E z.1 z.2 := by fun_prop
  have hE0 : ∀ t ∉ Icc a b, ∀ x, E t x = 0 := fun t ht x => by
    simp [E, hχ0 t ht x, hχt0 t ht x, hχi0 t ht x]
  have hEn : ∀ t x, 0 ≤ E t x := fun t x => by positivity
  set R := fun t x => E t x * h t x + χ t x ^ 2 * W t x with Rdef
  have hRc : Continuous fun z : ℝ × M => R z.1 z.2 := by fun_prop
  have hR0 : ∀ t ∉ Icc a b, ∀ x, R t x = 0 := fun t ht x => by
    simp [R, hE0 t ht x, hχ0 t ht x]
  set I := ∫ t, ∫ x, R t x ∂μ
  have hI : 0 ≤ I := integral_nonneg fun t => integral_nonneg fun x => by
    obtain ⟨-, h1, h2, -⟩ := hd.nonneg t x
    have := hEn t x
    simp only [R]
    positivity
  set Y := ∫ t, ∫ x, χ t x ^ 2 * G t x ∂μ
  set Φ := fun t x => χ t x * χ t x * (ht t x * (1 / 2) + (-1) * p t x) with Φdef
  set Ψ := fun i t x => χ t x * χ t x * (hi i t x * (1 / 2) + (-1) * q i t x) with Ψdef
  have hΦ : IsSmoothFamily Φ :=
    (hχ.mul hχ).mul ((hhs.mul contMDiff_const).add (contMDiff_const.mul hp))
  have hΨ : ∀ i, IsSmoothFamily (Ψ i) := fun i =>
    (hχ.mul hχ).mul (((hhi i).mul contMDiff_const).add (contMDiff_const.mul (hq i)))
  have hΦ0 : ∀ t ∉ Icc a b, ∀ x, Φ t x = 0 := fun t ht x => by simp [Φ, hχ0 t ht x]
  have hΨ0 : ∀ t ∉ Icc a b, ∀ i, Ψ i t = fun _ => (0 : ℝ) := fun t ht i =>
    funext fun x => by simp [Ψ, hχ0 t ht x]
  set P := fun t x => deriv (fun s => Φ s x) t with Pdef
  set Q := fun t x => ∑ i, (frameDeriv e.toFun i (Ψ i t) x +
    frameDivergence e.isFrame i x * Ψ i t x) with Qdef
  set Z := fun t x => K₁ * R t x + C₀ * (χ t x ^ 2 * (√(u t x) * h t x)) with Zdef
  have hPc : Continuous fun z : ℝ × M => P z.1 z.2 := (contMDiff_timeDeriv hΦ).continuous
  have hΨc : ∀ i, Continuous fun z : ℝ × M => Ψ i z.1 z.2 := fun i => (hΨ i).continuous
  have hΨdc : ∀ i, Continuous fun z : ℝ × M => frameDeriv e.toFun i (Ψ i z.1) z.2 :=
    fun i => (contMDiff_deriv_family e (hΨ i) i).continuous
  have hdiv := fun i => continuous_frameDivergence e.isFrame i
  have hQc : Continuous fun z : ℝ × M => Q z.1 z.2 := by fun_prop
  have hZc : Continuous fun z : ℝ × M => Z z.1 z.2 := by fun_prop
  have hP0 : ∀ t ∉ Icc a b, ∀ x, P t x = 0 := fun t ht x =>
    timeDeriv_eq_zero_of_notMem hΦ0 ht x
  have hQ0 : ∀ t ∉ Icc a b, ∀ x, Q t x = 0 := fun t ht x => by
    simp [Q, hΨ0 t ht, frameDeriv_fun_const]
  have hZ0 : ∀ t ∉ Icc a b, ∀ x, Z t x = 0 := fun t ht x => by
    simp [Z, hR0 t ht x, hχ0 t ht x]
  have hpt : ∀ t x, χ t x ^ 2 * G t x / 2 ≤ P t x + Q t x + Z t x := by
    intro t x
    have hP : P t x = χ t x ^ 2 * (deriv (fun s => ht s x) t / 2 - deriv (fun s => p s x) t) +
        2 * χ t x * χt t x * (ht t x / 2 - p t x) := by
      have d1 : HasDerivAt (fun s => χ s x) (χt t x) t :=
        ((contDiff_time hχ x).differentiable (by simp) t).hasDerivAt
      have d2 : HasDerivAt (fun s => ht s x) (deriv (fun s => ht s x) t) t :=
        ((contDiff_time hhs x).differentiable (by simp) t).hasDerivAt
      have d3 : HasDerivAt (fun s => p s x) (deriv (fun s => p s x) t) t :=
        ((contDiff_time hp x).differentiable (by simp) t).hasDerivAt
      rw [show P t x = _ from
        ((d1.mul d1).mul ((d2.mul_const (1 / 2)).add (d3.const_mul (-1)))).deriv]
      simp only [Pi.mul_apply, Pi.add_apply]
      ring
    have hQ : ∀ i, frameDeriv e.toFun i (Ψ i t) x + frameDivergence e.isFrame i x * Ψ i t x =
        χ t x ^ 2 * ((frameDeriv e.toFun i (hi i t) x +
          frameDivergence e.isFrame i x * hi i t x) / 2 - (frameDeriv e.toFun i (q i t) x +
            frameDivergence e.isFrame i x * q i t x)) +
        2 * χ t x * χi i t x * (hi i t x / 2 - q i t x) := by
      intro i
      have m1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (χ t) x :=
        (contMDiff_slice hχ t x).mdifferentiableAt (by simp)
      have m2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (hi i t) x :=
        (contMDiff_slice (hhi i) t x).mdifferentiableAt (by simp)
      have m3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (q i t) x :=
        (contMDiff_slice (hq i) t x).mdifferentiableAt (by simp)
      have m4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => χ t y * χ t y) x := m1.mul m1
      have m5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
          (fun y => hi i t y * (1 / 2) + (-1) * q i t y) x :=
        (m2.mul mdifferentiableAt_const).add (mdifferentiableAt_const.mul m3)
      have m6 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => hi i t y * (1 / 2)) x :=
        m2.mul mdifferentiableAt_const
      have m7 : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => (-1) * q i t y) x :=
        mdifferentiableAt_const.mul m3
      simp only [Ψ]
      rw [frameDeriv_fun_mul e.toFun i m4 m5,
        frameDeriv_fun_mul e.toFun i m1 m1,
        frameDeriv_fun_add e.toFun i m6 m7,
        frameDeriv_fun_mul e.toFun i m2 mdifferentiableAt_const,
        frameDeriv_fun_mul e.toFun i mdifferentiableAt_const m3]
      simp only [frameDeriv_fun_const, χi]
      ring
    have hsum : P t x + Q t x =
        χ t x ^ 2 * ((deriv (fun s => ht s x) t + frameLaplacian e (h t) x) / 2 -
          deriv (fun s => p s x) t - frameDiv e (fun i => q i t) x) +
        (2 * χ t x * χt t x * (ht t x / 2 - p t x) +
          ∑ i, 2 * χ t x * χi i t x * (hi i t x / 2 - q i t x)) := by
      simp only [Q, hQ, hP, frameLaplacian, frameDiv, Fin.sum_univ_three, hi]
      ring
    obtain ⟨hu, hh0, hW, hθn⟩ := hpos t x
    have f0 : -(2 * χ t x * χt t x * (ht t x / 2 - p t x)) ≤ χ t x ^ 2 * G t x / 8 +
        20 * C₀ * (χt t x ^ 2 * h t x) + χ t x ^ 2 * W t x / 16 :=
      neg_cutoff_flux_le hC₀ hh0 hW fun hne => ⟨hd.nonneg_majorant t x hne,
        hd.sq_timeDeriv_le t x hne,
        hd.sq_p_le t x hne⟩
    have fi : ∀ i, -(2 * χ t x * χi i t x * (hi i t x / 2 - q i t x)) ≤
        χ t x ^ 2 * G t x / 8 + 20 * C₀ * (χi i t x ^ 2 * h t x) +
          χ t x ^ 2 * W t x / 16 := fun i =>
      neg_cutoff_flux_le hC₀ hh0 hW fun hne => ⟨hd.nonneg_majorant t x hne,
        hd.sq_deriv_le t x hne i,
        hd.sq_q_le t x hne i⟩
    have hB : χ t x ^ 2 * G t x ≤
        χ t x ^ 2 * ((deriv (fun s => ht s x) t + frameLaplacian e (h t) x) / 2 -
          deriv (fun s => p s x) t - frameDiv e (fun i => q i t) x) +
        C₀ * (χ t x ^ 2 * h t x + χ t x ^ 2 * W t x) +
        C₀ * (χ t x ^ 2 * (√(u t x) * h t x)) := by
      rcases eq_or_ne (χ t x) 0 with h0 | hne
      · simp [h0]
      nlinarith [mul_le_mul_of_nonneg_left (hd.bochner t x hne) (sq_nonneg (χ t x))]
    have n1 := mul_nonneg (sq_nonneg (χt t x)) hh0
    have n2 := fun i => mul_nonneg (sq_nonneg (χi i t x)) hh0
    have n3 := mul_nonneg hC₀ (mul_nonneg (sq_nonneg (χ t x)) hh0)
    have n4 := mul_nonneg (sq_nonneg (χ t x)) hh0
    have n5 := mul_nonneg (sq_nonneg (χ t x)) hW
    have n6 := mul_nonneg hC₀ n5
    simp only [Fin.sum_univ_three] at hsum
    simp only [Z, R, E, K₁, Fin.sum_univ_three]
    linarith [fi 0, fi 1, fi 2, n2 0, n2 1, n2 2]
  have hPQ : Continuous fun z : ℝ × M => P z.1 z.2 + Q z.1 z.2 := hPc.add hQc
  have hPQ0 : ∀ t ∉ Icc a b, ∀ x, P t x + Q t x = 0 := fun t ht x => by
    rw [hP0 t ht x, hQ0 t ht x, add_zero]
  have hQint : ∀ t, ∫ x, Q t x ∂μ = 0 := fun t => by
    simp only [Q]
    have hint : ∀ i, Integrable (fun x => frameDeriv e.toFun i (Ψ i t) x +
        frameDivergence e.isFrame i x * Ψ i t x) μ := fun i =>
      integrable_of_continuous e.isFrame (((hΨdc i).comp (Continuous.prodMk_right t)).add
        ((hdiv i).mul ((hΨc i).comp (Continuous.prodMk_right t))))
    rw [integral_finsetSum _ fun i _ => hint i]
    exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul e.isFrame i
      ((contMDiff_slice (hΨ i) t).of_le (by simp)) (HasCompactSupport.of_compactSpace _)
  calc Y / 2 = ∫ t, ∫ x, χ t x ^ 2 * G t x / 2 ∂μ := by simp only [integral_div, Y]
    _ ≤ ∫ t, ∫ x, P t x + Q t x + Z t x ∂μ :=
      integral_slices_mono (by fun_prop) (hPQ.add hZc) (a := a) (b := b)
        (fun t ht x => by simp [hχ0 t ht x])
        (fun t ht x => by rw [hPQ0 t ht x, hZ0 t ht x, add_zero]) hpt
    _ = ∫ t, ∫ x, Z t x ∂μ := by
      rw [integral_slices_add hPQ hZc hPQ0 hZ0, integral_slices_add hPc hQc hP0 hQ0,
        integral_slices_timeDeriv_eq_zero hΦ hΦ0]
      rw [integral_congr_ae (ae_of_all _ hQint)]
      simp [μ]
    _ = K₁ * I + C₀ * ∫ t, ∫ x, χ t x ^ 2 * (√(u t x) * h t x) ∂μ := by
      simp only [Z]
      rw [integral_slices_add (F := fun t x => K₁ * R t x)
          (G := fun t x => C₀ * (χ t x ^ 2 * (√(u t x) * h t x)))
          (by fun_prop) (by fun_prop) (a := a) (b := b) (fun t ht x => by simp [hR0 t ht x])
          (fun t ht x => by simp [hχ0 t ht x]),
        integral_slices_const_mul, integral_slices_const_mul]

/-- The inequality of Bochner type against the square of the cut-off, with the term `√u h`
split between the weighted energy and the square of `χ² h`. -/
theorem IsCutoffSubsolution.half_integral_le (hd : IsCutoffSubsolution e C₀ a b u h p G W θ χ q)
    (hC₀ : 0 ≤ C₀) {ν : ℝ} (hν : 0 < ν) :
    (∫ t, ∫ x, χ t x ^ 2 * G t x ∂frameVolume e.toFun) / 2 ≤
      (20 * C₀ + 1) * (∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * h t x + χ t x ^ 2 * W t x ∂frameVolume e.toFun) +
        C₀ * (ν / 2 * (∫ t, ∫ x, θ t x * u t x ∂frameVolume e.toFun) +
          (∫ t, ∫ x, χ t x ^ 4 * h t x ^ 2 ∂frameVolume e.toFun) / (2 * ν)) := by
  obtain ⟨hh, -, -, hχ, huc, -, -, hθc⟩ := hd.regular
  have hhc : Continuous fun z : ℝ × M => h z.1 z.2 := hh.continuous
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχ.continuous
  refine (hd.half_integral_le_cubic hC₀).trans ?_
  gcongr
  refine (integral_slices_mono (G := fun t x => ν / 2 * (θ t x * u t x) +
      χ t x ^ 4 * h t x ^ 2 / (2 * ν)) (by fun_prop) (by fun_prop) (a := a) (b := b)
    (fun t ht x => by simp [(hd.support t ht x).1])
    (fun t ht x => by simp [(hd.support t ht x).1, (hd.support t ht x).2])
    fun t x => ?_).trans_eq ?_
  · obtain ⟨hu, -, -, hθn⟩ := hd.nonneg t x
    rcases eq_or_ne (χ t x) 0 with h0 | hne
    · simp only [h0, zero_pow (two_ne_zero (α := ℕ)), zero_mul, add_zero,
        zero_pow (four_ne_zero (α := ℕ)), zero_div]
      positivity
    have h1 : χ t x ^ 2 * (√(u t x) * h t x) ≤
        ν / 2 * u t x + χ t x ^ 4 * h t x ^ 2 / (2 * ν) := by
      have h2 : 0 ≤ (ν * √(u t x) - χ t x ^ 2 * h t x) ^ 2 / (2 * ν) := by positivity
      rw [show (ν * √(u t x) - χ t x ^ 2 * h t x) ^ 2 / (2 * ν) =
          ν / 2 * √(u t x) ^ 2 + χ t x ^ 4 * h t x ^ 2 / (2 * ν) -
            χ t x ^ 2 * (√(u t x) * h t x) by field_simp; ring, Real.sq_sqrt hu] at h2
      linarith
    nlinarith [mul_le_mul_of_nonneg_left (hd.one_le t x hne) (mul_nonneg hν.le hu)]
  · rw [integral_slices_add (F := fun t x => ν / 2 * (θ t x * u t x))
        (G := fun t x => χ t x ^ 4 * h t x ^ 2 / (2 * ν))
        (by fun_prop) (by fun_prop) (a := a) (b := b)
        (fun t ht x => by simp [(hd.support t ht x).2])
        (fun t ht x => by simp [(hd.support t ht x).1]),
      integral_slices_const_mul]
    simp only [integral_div]

omit [T2Space M] in
/-- The Sobolev inequality for the square root against the cut-off. -/
theorem IsCutoffSubsolution.sqrt_integral_le (hd : IsCutoffSubsolution e C₀ a b u h p G W θ χ q)
    (hC₀ : 0 ≤ C₀) {CS : ℝ} (hCS0 : 0 ≤ CS) (hCS : ∀ (f : ℝ → M → ℝ) (a b : ℝ),
      IsSmoothFamily f → (∀ t ∉ Icc a b, ∀ x, f t x = 0) →
        ∫ t, ∫ x, f t x ^ 4 ∂frameVolume e.toFun ≤ CS * (∫ t, ∫ x, f t x ^ 2 +
          deriv (fun s => f s x) t ^ 2 + ∑ i, frameDeriv e.toFun i (f t) x ^ 2
            ∂frameVolume e.toFun) ^ 2) :
    √(∫ t, ∫ x, χ t x ^ 4 * h t x ^ 2 ∂frameVolume e.toFun) ≤
      √CS * (2 * (∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * h t x + χ t x ^ 2 * W t x ∂frameVolume e.toFun) +
        2 * C₀ * (∫ t, ∫ x, χ t x ^ 2 * G t x ∂frameVolume e.toFun)) := by
  obtain ⟨hh, -, -, hχ, -, hGc, hWc, -⟩ := hd.regular
  have hpos := hd.nonneg
  have hsupp := hd.support
  set S := √CS
  set μ := frameVolume e.toFun
  set ht := fun t x => deriv (fun s => h s x) t with htdef
  set χt := fun t x => deriv (fun s => χ s x) t with χtdef
  set hi := fun i t => frameDeriv e.toFun i (h t) with hidef
  set χi := fun i t => frameDeriv e.toFun i (χ t) with χidef
  have hχs : IsSmoothFamily χt := contMDiff_timeDeriv hχ
  have hχi : ∀ i, IsSmoothFamily (χi i) := contMDiff_deriv_family e hχ
  have hhc : Continuous fun z : ℝ × M => h z.1 z.2 := hh.continuous
  have hχc : Continuous fun z : ℝ × M => χ z.1 z.2 := hχ.continuous
  have hχtc : Continuous fun z : ℝ × M => χt z.1 z.2 := hχs.continuous
  have hχic : ∀ i, Continuous fun z : ℝ × M => χi i z.1 z.2 := fun i => (hχi i).continuous
  have hχ0 : ∀ t ∉ Icc a b, ∀ x, χ t x = 0 := fun t ht x => (hsupp t ht x).1
  have hχt0 : ∀ t ∉ Icc a b, ∀ x, χt t x = 0 := fun t ht x =>
    timeDeriv_eq_zero_of_notMem hχ0 ht x
  have hχi0 : ∀ t ∉ Icc a b, ∀ x i, χi i t x = 0 := fun t ht x i => by
    simp only [χi, show χ t = fun _ => (0 : ℝ) from funext (hχ0 t ht)]
    exact frameDeriv_fun_const e.toFun i (0 : ℝ) x
  set E := fun t x => χ t x ^ 2 + χt t x ^ 2 + ∑ i, χi i t x ^ 2 with Edef
  have hEc : Continuous fun z : ℝ × M => E z.1 z.2 := by fun_prop
  have hE0 : ∀ t ∉ Icc a b, ∀ x, E t x = 0 := fun t ht x => by
    simp [E, hχ0 t ht x, hχt0 t ht x, hχi0 t ht x]
  have hEn : ∀ t x, 0 ≤ E t x := fun t x => by positivity
  set R := fun t x => E t x * h t x + χ t x ^ 2 * W t x with Rdef
  have hRc : Continuous fun z : ℝ × M => R z.1 z.2 := by fun_prop
  have hR0 : ∀ t ∉ Icc a b, ∀ x, R t x = 0 := fun t ht x => by
    simp [R, hE0 t ht x, hχ0 t ht x]
  set I := ∫ t, ∫ x, R t x ∂μ
  have hI : 0 ≤ I := integral_nonneg fun t => integral_nonneg fun x => by
    obtain ⟨-, h1, h2, -⟩ := hd.nonneg t x
    have := hEn t x
    simp only [R]
    positivity
  set Y := ∫ t, ∫ x, χ t x ^ 2 * G t x ∂μ
  set X := ∫ t, ∫ x, χ t x ^ 4 * h t x ^ 2 ∂μ
  have hχG : ∀ t x, 0 ≤ χ t x ^ 2 * G t x := fun t x => by
    rcases eq_or_ne (χ t x) 0 with h | h
    · simp [h]
    · exact mul_nonneg (sq_nonneg _) (hd.nonneg_majorant t x h)
  have hY : 0 ≤ Y := integral_nonneg fun t => integral_nonneg fun x => hχG t x
  have hE1 : 0 ≤ ∫ t, ∫ x, E t x ∂μ := integral_nonneg fun t => integral_nonneg (hEn t)
  refine le_of_forall_pos_le_add fun η hη => ?_
  set J := ∫ t, ∫ x, E t x ∂μ
  set δ := η / (2 * (S + 1) * (J + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  set f := fun t x => χ t x * √(h t x + δ) with fdef
  have hpos' : ∀ t x, 0 < h t x + δ := fun t x => add_pos_of_nonneg_of_pos (hpos t x).2.1 hδ
  have hsq : IsSmoothFamily fun t x => √(h t x + δ) := fun z =>
    (Real.contDiffAt_sqrt (n := ∞) (hpos' z.1 z.2).ne').comp_contMDiffAt
      (f := fun z : ℝ × M => h z.1 z.2 + δ) ((hh.add contMDiff_const) z)
  have hf : IsSmoothFamily f := hχ.mul hsq
  have hf0 : ∀ t ∉ Icc a b, ∀ x, f t x = 0 := fun t ht x => by simp [f, hχ0 t ht x]
  have hft : Continuous fun z : ℝ × M => deriv (fun s => f s z.2) z.1 :=
    (contMDiff_timeDeriv hf).continuous
  have hfi : ∀ i, Continuous fun z : ℝ × M => frameDeriv e.toFun i (f z.1) z.2 :=
    fun i => (contMDiff_deriv_family e hf i).continuous
  have hfc : Continuous fun z : ℝ × M => f z.1 z.2 := hf.continuous
  have hdom : ∀ t x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ≤
        2 * (E t x * h t x) + 2 * δ * E t x + 2 * C₀ * (χ t x ^ 2 * G t x) := by
    intro t x
    have d1 : HasDerivAt (fun s => χ s x) (χt t x) t :=
      ((contDiff_time hχ x).differentiable (by simp) t).hasDerivAt
    have d2 : HasDerivAt (fun s => √(h s x + δ)) (ht t x / (2 * √(h t x + δ))) t :=
      (((contDiff_time hh x).differentiable (by simp) t).hasDerivAt.add_const δ).sqrt
        (hpos' t x).ne'
    have b0 : deriv (fun s => f s x) t ^ 2 ≤
        2 * (χt t x ^ 2 * (h t x + δ)) + C₀ * (χ t x ^ 2 * G t x) / 2 := by
      rw [show deriv (fun s => f s x) t = _ from (d1.mul d2).deriv]
      exact sq_deriv_cutoff_sqrt_le hC₀ (hpos t x).2.1 hδ fun hne =>
        ⟨hd.nonneg_majorant t x hne, hd.sq_timeDeriv_le t x hne⟩
    have bi : ∀ i, frameDeriv e.toFun i (f t) x ^ 2 ≤
        2 * (χi i t x ^ 2 * (h t x + δ)) + C₀ * (χ t x ^ 2 * G t x) / 2 := by
      intro i
      have hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => h t y + δ :=
        (contMDiff_slice hh t).add contMDiff_const
      have : frameDeriv e.toFun i (f t) x =
          χi i t x * √(h t x + δ) + χ t x * (hi i t x / (2 * √(h t x + δ))) := by
        simp only [f]
        rw [frameDeriv_fun_mul e.toFun i ((contMDiff_slice hχ t x).mdifferentiableAt (by simp))
            ((contMDiff_slice hsq t x).mdifferentiableAt (by simp)),
          frameDeriv_sqrt (e := e) hs (hpos' t) i x,
          frameDeriv_fun_add e.toFun i ((contMDiff_slice hh t x).mdifferentiableAt (by simp))
            mdifferentiableAt_const, frameDeriv_fun_const, add_zero, add_comm]
      rw [this]
      exact sq_deriv_cutoff_sqrt_le hC₀ (hpos t x).2.1 hδ fun hne =>
        ⟨hd.nonneg_majorant t x hne, hd.sq_deriv_le t x hne i⟩
    have h0 : f t x ^ 2 = χ t x ^ 2 * (h t x + δ) := by
      simp only [f, mul_pow, Real.sq_sqrt (hpos' t x).le]
    have := mul_nonneg (sq_nonneg (χ t x)) (hpos' t x).le
    simp only [E, Fin.sum_univ_three, h0]
    linarith [bi 0, bi 1, bi 2]
  have hD : ∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂μ ≤ 2 * I + 2 * δ * J + 2 * C₀ * Y := by
    have hft0 : ∀ t ∉ Icc a b, ∀ x, deriv (fun s => f s x) t = 0 := fun t ht x =>
      timeDeriv_eq_zero_of_notMem hf0 ht x
    refine (integral_slices_mono (G := fun t x => 2 * R t x + 2 * δ * E t x +
        2 * C₀ * (χ t x ^ 2 * G t x)) (by fun_prop) (by fun_prop) (a := a) (b := b)
      (fun t ht x => by
        simp [hf0 t ht x, hft0 t ht x, show f t = fun _ => (0 : ℝ) from funext (hf0 t ht),
          frameDeriv_fun_const])
      (fun t ht x => by simp [hR0 t ht x, hE0 t ht x, hχ0 t ht x])
      fun t x => (hdom t x).trans ?_).trans_eq ?_
    · have := hpos t x
      simp only [R]
      linarith [mul_nonneg (sq_nonneg (χ t x)) (hpos t x).2.2.1]
    · rw [integral_slices_add (F := fun t x => 2 * R t x + 2 * δ * E t x)
          (G := fun t x => 2 * C₀ * (χ t x ^ 2 * G t x)) (by fun_prop) (by fun_prop)
          (a := a) (b := b) (fun t ht x => by simp [hR0 t ht x, hE0 t ht x])
          (fun t ht x => by simp [hχ0 t ht x]),
        integral_slices_add (F := fun t x => 2 * R t x) (G := fun t x => 2 * δ * E t x)
          (by fun_prop) (by fun_prop) (a := a) (b := b) (fun t ht x => by simp [hR0 t ht x])
          (fun t ht x => by simp [hE0 t ht x]),
        integral_slices_const_mul, integral_slices_const_mul, integral_slices_const_mul]
  have hX4 : X ≤ ∫ t, ∫ x, f t x ^ 4 ∂μ :=
    integral_slices_mono (by fun_prop) (by fun_prop) (a := a) (b := b)
      (fun t ht x => by simp [hχ0 t ht x]) (fun t ht x => by simp [hf0 t ht x]) fun t x => by
      have h0 := (hpos t x).2.1
      simp only [f, mul_pow]
      rw [show (√(h t x + δ)) ^ 4 = (√(h t x + δ) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (hpos' t x).le]
      gcongr
      linarith
  have hD0 : 0 ≤ ∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
      ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂μ :=
    integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  calc √X ≤ √(CS * (∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
        ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂μ) ^ 2) :=
      Real.sqrt_le_sqrt (hX4.trans (hCS f a b hf hf0))
    _ = S * ∫ t, ∫ x, f t x ^ 2 + deriv (fun s => f s x) t ^ 2 +
        ∑ i, frameDeriv e.toFun i (f t) x ^ 2 ∂μ := by
      rw [Real.sqrt_mul hCS0, Real.sqrt_sq hD0]
    _ ≤ S * (2 * I + 2 * δ * J + 2 * C₀ * Y) :=
      mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
    _ = S * (2 * I + 2 * C₀ * Y) + η * (S / (S + 1) * (J / (J + 1))) := by
      rw [hδdef]
      field_simp
      ring
    _ ≤ _ := by
      gcongr
      refine mul_le_of_le_one_right hη.le (mul_le_one₀ ?_ (by positivity) ?_) <;>
        rw [div_le_one (by positivity)] <;> linarith

variable (e) in
/-- **The local estimate below a small energy.** -/
theorem exists_local_estimate {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u h p G W θ χ : ℝ → M → ℝ) (q : Fin 3 → ℝ → M → ℝ) (a b : ℝ),
      IsCutoffSubsolution e C₀ a b u h p G W θ χ q →
      ∫ t, ∫ x, θ t x * u t x ∂frameVolume e.toFun ≤ ε →
      ∫ t, ∫ x, χ t x ^ 2 * G t x ∂frameVolume e.toFun ≤
          C * ∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
            ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * h t x + χ t x ^ 2 * W t x
              ∂frameVolume e.toFun ∧
        √(∫ t, ∫ x, χ t x ^ 4 * h t x ^ 2 ∂frameVolume e.toFun) ≤
          C * ∫ t, ∫ x, (χ t x ^ 2 + deriv (fun s => χ s x) t ^ 2 +
            ∑ i, frameDeriv e.toFun i (χ t) x ^ 2) * h t x + χ t x ^ 2 * W t x
              ∂frameVolume e.toFun := by
  obtain ⟨CS, hCS0, hCS⟩ := exists_integral_pow_four_cylinder_le e
  set K₁ := 20 * C₀ + 1
  set A := 2 * (√CS * (2 + 4 * C₀ * K₁))
  set r := 1 / (8 * √CS * C₀ ^ 2 + 1) with hr
  refine ⟨r ^ 2, by positivity, A + 2 * K₁ + 2 * C₀ * A, by positivity,
    fun u h p G W θ χ q a b hd hsmall => ?_⟩
  refine cutoff_absorb_le hC₀ (Real.sqrt_nonneg _) ?_ ?_ hr le_rfl rfl
    (fun ν hν => (hd.half_integral_le hC₀ hν).trans ?_) (hd.sqrt_integral_le hC₀ hCS0 hCS)
  · refine integral_nonneg fun t => integral_nonneg fun x => ?_
    obtain ⟨-, h1, h2, -⟩ := hd.nonneg t x
    positivity
  · exact integral_nonneg fun _ => integral_nonneg fun _ => by positivity
  · gcongr

end FarTopology.InstantonClosed
