import Canon.Models.Trefoil.R3.Statement
import Mathlib.Analysis.Calculus.TangentCone.Prod

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.UniformC1

open TrefoilR3
open Set Filter Topology Real
open scoped ContDiff

variable {I : Set ℝ} {H : ℝ → Circle → ℝ³}

/-- The family as a map of the parameter and the angle: `(u, t) ↦ f_u (e^{it})`. -/
def sweep (H : ℝ → Circle → ℝ³) (p : ℝ × ℝ) : ℝ³ := H p.1 (Circle.exp p.2)

/-- The derivative of the sweep in the direction of the angle, taken within the strip `I × ℝ`. -/
def angleDeriv (I : Set ℝ) (H : ℝ → Circle → ℝ³) (p : ℝ × ℝ) : ℝ³ :=
  fderivWithin ℝ (sweep H) (I ×ˢ univ) p (0, 1)

/-- The sweep of an isotopy is smooth on the strip `I × ℝ`. -/
theorem contDiffOn_sweep (hH : IsRawFamily I H) : ContDiffOn ℝ ∞ (sweep H) (I ×ˢ univ) :=
  hH.2

/-- Smoothness of every order includes smoothness of order one. -/
theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast le_top

/-- Step (0): either the parameter interval is a single point (or empty), or derivatives within
the strip `I × ℝ` are unique (the interval is convex with non-empty interior). -/
theorem step0 (hH : IsRawFamily I H) :
    I.Subsingleton ∨ UniqueDiffOn ℝ (I ×ˢ (univ : Set ℝ)) := by
  rcases I.subsingleton_or_nontrivial with h | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl h
  right
  have hord := hH.1
  have key : ∀ x ∈ I, ∀ y ∈ I, x < y → (interior I).Nonempty :=
    fun x hx y hy hxy => (nonempty_Ioo.2 hxy).mono
      (isOpen_Ioo.subset_interior_iff.2 (Ioo_subset_Icc_self.trans (hord.out hx hy)))
  have hint : (interior I).Nonempty := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a ha b hb h
    · exact key b hb a ha h
  exact (uniqueDiffOn_convex hord.convex hint).prod uniqueDiffOn_univ

/-- Step (1): where derivatives within the strip are unique, the derivative in the angle is
continuous on the strip. -/
theorem step1 (hH : IsRawFamily I H) (hU : UniqueDiffOn ℝ (I ×ˢ (univ : Set ℝ))) :
    ContinuousOn (angleDeriv I H) (I ×ˢ univ) :=
  ((contDiffOn_sweep hH).continuousOn_fderivWithin hU one_le_infty).clm_apply continuousOn_const

/-- Step (2), the slice lemma: for a parameter `u` of the interval, the derivative of
`t ↦ f_u (e^{it})` is the derivative in the angle within the strip. -/
theorem step2 (hH : IsRawFamily I H) {u : ℝ} (hu : u ∈ I) (t : ℝ) :
    HasDerivAt (fun s => sweep H (u, s)) (angleDeriv I H (u, t)) t ∧
      deriv (fun s => sweep H (u, s)) t = angleDeriv I H (u, t) := by
  have hd : DifferentiableWithinAt ℝ (sweep H) (I ×ˢ univ) (u, t) :=
    (contDiffOn_sweep hH).differentiableOn (by simp) _ ⟨hu, trivial⟩
  have hc : HasDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  have h : HasDerivAt (fun s => sweep H (u, s)) (angleDeriv I H (u, t)) t :=
    hd.hasFDerivWithinAt.comp_hasDerivAt t hc (Eventually.of_forall fun _ => ⟨hu, trivial⟩)
  exact ⟨h, h.deriv⟩

/-- Step (3), a tube: on a compact set `K` of angles, the derivative in the angle at parameters
of the interval near `u₀` is uniformly within `ε` of its value at `u₀`. -/
theorem step3 (hH : IsRawFamily I H) (hU : UniqueDiffOn ℝ (I ×ˢ (univ : Set ℝ)))
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ u ∈ I, |u - u₀| < η → ∀ t ∈ K,
      ‖angleDeriv I H (u, t) - angleDeriv I H (u₀, t)‖ ≤ ε := by
  have hD := step1 hH hU
  have hP : ∀ y ∈ K, ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, y),
      z.1 ∈ I → ‖angleDeriv I H (z.1, z.2) - angleDeriv I H (u₀, z.2)‖ < ε := by
    intro y _
    have hmem : (u₀, y) ∈ I ×ˢ (univ : Set ℝ) := ⟨hu₀, trivial⟩
    have hg : ContinuousWithinAt (fun z : ℝ × ℝ => ((u₀, z.2) : ℝ × ℝ))
        (I ×ˢ univ) (u₀, y) :=
      (continuous_const.prodMk continuous_snd).continuousWithinAt
    have h1 : ContinuousWithinAt (fun z : ℝ × ℝ => angleDeriv I H z - angleDeriv I H (u₀, z.2))
        (I ×ˢ univ) (u₀, y) :=
      (hD _ hmem).sub (ContinuousWithinAt.comp (x := (u₀, y))
        (f := fun z : ℝ × ℝ => ((u₀, z.2) : ℝ × ℝ)) (hD _ hmem) hg fun _ _ => ⟨hu₀, trivial⟩)
    have h2 : Tendsto (fun z : ℝ × ℝ => angleDeriv I H z - angleDeriv I H (u₀, z.2))
        (𝓝[I ×ˢ univ] (u₀, y)) (𝓝 0) := by
      simpa using h1.tendsto
    have h3 := eventually_nhdsWithin_iff.1 (h2.eventually (Metric.ball_mem_nhds 0 hε))
    exact h3.mono fun z hz hz1 => mem_ball_zero_iff.1 (hz ⟨hz1, trivial⟩)
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1
    (hK.eventually_forall_of_forall_eventually (x₀ := u₀)
      (P := fun x y => x ∈ I → ‖angleDeriv I H (x, y) - angleDeriv I H (u₀, y)‖ < ε) hP)
  exact ⟨η, hη, fun u hu hdu t ht => (h (by rwa [Real.dist_eq]) t ht hu).le⟩

/-- Step (4), the mean value inequality in the angle: if on a convex set `K` of angles the
derivatives in the angle at `u` and `u₀` differ by at most `ε`, then the difference
`t ↦ f_u (e^{it}) − f_{u₀} (e^{it})` is `ε`-Lipschitz on `K`. -/
theorem step4 (hH : IsRawFamily I H) {u u₀ : ℝ} (hu : u ∈ I) (hu₀ : u₀ ∈ I)
    {K : Set ℝ} (hK : Convex ℝ K) {ε : ℝ}
    (hb : ∀ t ∈ K, ‖angleDeriv I H (u, t) - angleDeriv I H (u₀, t)‖ ≤ ε)
    {s t : ℝ} (hs : s ∈ K) (ht : t ∈ K) :
    ‖(sweep H (u, t) - sweep H (u₀, t)) - (sweep H (u, s) - sweep H (u₀, s))‖
      ≤ ε * |t - s| := by
  have hf : ∀ x ∈ K, HasDerivWithinAt (fun r => sweep H (u, r) - sweep H (u₀, r))
      (angleDeriv I H (u, x) - angleDeriv I H (u₀, x)) K x := fun x _ =>
    ((step2 hH hu x).1.sub (step2 hH hu₀ x).1).hasDerivWithinAt
  have h := hK.norm_image_sub_le_of_norm_hasDerivWithin_le hf hb hs ht
  rwa [Real.norm_eq_abs] at h

/-- Step (5), chord against arc: two points of the circle are `e^{is}`, `e^{it}` with
`|s| ≤ π`, `|t − s| ≤ π`, and the arc `|t − s|` is at most `π/2` times the chord. -/
theorem step5 (z w : Circle) : ∃ s t : ℝ, Circle.exp s = z ∧ Circle.exp t = w ∧
    |s| ≤ π ∧ |t - s| ≤ π ∧ |t - s| ≤ π / 2 * dist z w := by
  set x := Complex.arg ((w * z⁻¹ : Circle) : ℂ) with hxdef
  have hx : |x| ≤ π :=
    abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hex : Circle.exp x = w * z⁻¹ := Circle.exp_arg _
  refine ⟨Complex.arg (z : ℂ), Complex.arg (z : ℂ) + x, Circle.exp_arg z, ?_,
    abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, by simpa using hx, ?_⟩
  · rw [Circle.exp_add, Circle.exp_arg, hex, mul_left_comm, mul_inv_cancel, mul_one]
  have hw : (w : ℂ) = (z : ℂ) * Complex.exp (Complex.I * x) := by
    rw [mul_comm Complex.I, ← Circle.coe_exp, hex, Circle.coe_mul, Circle.coe_inv_eq_conj]
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have hdist : dist z w = 2 * |Real.sin (x / 2)| := by
    change dist (z : ℂ) (w : ℂ) = _
    rw [Complex.dist_eq, hw]
    rw [show (z : ℂ) - (z : ℂ) * Complex.exp (Complex.I * x)
      = -((z : ℂ) * (Complex.exp (Complex.I * x) - 1)) by ring]
    rw [norm_neg, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have key : 2 / π * (|x| / 2) ≤ |Real.sin (x / 2)| := by
    rcases abs_cases x with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h]
      exact (Real.mul_le_sin (by linarith) (by linarith)).trans (le_abs_self _)
    · rw [h]
      have hs := Real.mul_le_sin (x := -x / 2) (by linarith) (by linarith)
      rw [show -x / 2 = -(x / 2) by ring, Real.sin_neg] at hs
      have ha := neg_le_abs (Real.sin (x / 2))
      linarith
  have hπ := Real.pi_pos
  have e : |x| = π * (2 / π * (|x| / 2)) := by
    field_simp
  rw [show Complex.arg (z : ℂ) + x - Complex.arg (z : ℂ) = x by ring, hdist, e]
  nlinarith

/-- (A2) Along a smooth isotopy, the difference of a nearby knot and a fixed one has, uniformly,
a small Lipschitz constant on the circle. -/
theorem uniformC1 : TrefoilR3.owed_uniformC1 := by
  intro I H hH u₀ hu₀ δ hδ
  rcases step0 hH with hsub | hU
  · refine ⟨1, one_pos, fun u hu _ z w => ?_⟩
    obtain rfl := hsub hu hu₀
    simp only [sub_self, dist_self]
    positivity
  have hπ := Real.pi_pos
  have hε : 0 < 2 * δ / π := by positivity
  obtain ⟨η, hη, hb⟩ := step3 hH hU hu₀ (isCompact_Icc (a := -(2 * π)) (b := 2 * π)) hε
  refine ⟨η, hη, fun u hu hdu z w => ?_⟩
  obtain ⟨s, t, rfl, rfl, hs, hts, hch⟩ := step5 z w
  have hs' := abs_le.1 hs
  have hts' := abs_le.1 hts
  have hsK : s ∈ Icc (-(2 * π)) (2 * π) := ⟨by linarith, by linarith⟩
  have htK : t ∈ Icc (-(2 * π)) (2 * π) := ⟨by linarith, by linarith⟩
  have h4 := step4 hH hu hu₀ (convex_Icc _ _) (hb u hu hdu) hsK htK
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖(H u (Circle.exp t) - H u₀ (Circle.exp t))
          - (H u (Circle.exp s) - H u₀ (Circle.exp s))‖
        ≤ 2 * δ / π * |t - s| := h4
    _ ≤ 2 * δ / π * (π / 2 * dist (Circle.exp s) (Circle.exp t)) := by gcongr
    _ = δ * dist (Circle.exp s) (Circle.exp t) := by field_simp

end TrefoilR3.UniformC1
