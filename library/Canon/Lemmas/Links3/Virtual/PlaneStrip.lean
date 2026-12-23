/-
A strip between two disjoint curves in a disc.
-/
import Canon.Lemmas.Links3.Virtual.TwoCrossings
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A strip between two disjoint curves

Two disjoint compact sets in the unit disc are seen in the plane, by the standard map of the disc
onto the plane.  There they have a pair of closest points, since distances grow without bound near
the circle.  If the sets are curves near these points, the segment between the points meets them at
right angles, and the segments between nearby points of the curves fill a strip.

## Main definitions

* `Published3.Links.FingerMoves.segmentStrip`: the strip.

## Main results

* `Published3.Links.FingerMoves.exists_closest_points`: the pair of closest points.
* `Published3.Links.FingerMoves.exists_injOn_segmentStrip`: the strip is embedded near the segment.
* `Published3.Links.FingerMoves.eventually_eq_of_curve`: it meets a curve only in one of its sides.
* `Published3.Links.FingerMoves.exists_squeeze`: the line is squeezed into a neighbourhood of the
  unit interval.
-/

open Set Filter Metric Topology Module
open scoped ContDiff

namespace Published3.Links.FingerMoves

/-- The standard map of the plane into the unit disc shrinks distances far away from the centre. -/
theorem dist_univUnitBall_le (x y : ℂ) :
    ‖OpenPartialHomeomorph.univUnitBall x - OpenPartialHomeomorph.univUnitBall y‖ ≤
      2 * ‖x - y‖ * (√(1 + ‖x‖ ^ 2))⁻¹ := by
  have hpos (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := by positivity
  have hsq (z : ℂ) : √(1 + ‖z‖ ^ 2) ^ 2 = 1 + ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hle (z : ℂ) : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h1 : |√(1 + ‖y‖ ^ 2) - √(1 + ‖x‖ ^ 2)| ≤ ‖x - y‖ := by
    have h2 := abs_norm_sub_norm_le y x
    rw [norm_sub_rev] at h2
    refine le_of_mul_le_mul_right ?_ (add_pos (hpos y) (hpos x))
    have h3 : (√(1 + ‖y‖ ^ 2) - √(1 + ‖x‖ ^ 2)) * (√(1 + ‖y‖ ^ 2) + √(1 + ‖x‖ ^ 2)) =
        (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) := by linear_combination hsq y - hsq x
    rw [← abs_of_pos (add_pos (hpos y) (hpos x)), ← abs_mul, h3, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg y) (norm_nonneg x)),
      abs_of_pos (add_pos (hpos y) (hpos x))]
    exact mul_le_mul h2 (add_le_add (hle y) (hle x)) (by positivity) (norm_nonneg _)
  have h2 (z : ℂ) : OpenPartialHomeomorph.univUnitBall z = (√(1 + ‖z‖ ^ 2))⁻¹ • z := rfl
  have h3 : (√(1 + ‖x‖ ^ 2))⁻¹ • x - (√(1 + ‖y‖ ^ 2))⁻¹ • y = (√(1 + ‖x‖ ^ 2))⁻¹ • (x - y) +
      ((√(1 + ‖x‖ ^ 2))⁻¹ - (√(1 + ‖y‖ ^ 2))⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  have h4 : ‖((√(1 + ‖x‖ ^ 2))⁻¹ - (√(1 + ‖y‖ ^ 2))⁻¹) • y‖ ≤ ‖x - y‖ * (√(1 + ‖x‖ ^ 2))⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, inv_sub_inv (hpos x).ne' (hpos y).ne', abs_div,
      abs_of_pos (mul_pos (hpos x) (hpos y)), div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos (hpos x) (hpos y))]
    calc _ ≤ ‖x - y‖ * √(1 + ‖y‖ ^ 2) := mul_le_mul h1 (hle y) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by field_simp
  rw [h2, h2, h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos x)]
  linarith

/-- Two disjoint compact subsets of the closed unit disc: when the open disc is stretched to the
plane, their parts in it have a pair of closest points. -/
theorem exists_closest_points {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : Disjoint A B) {x₁ y₁ : ℂ} (hx₁ : OpenPartialHomeomorph.univUnitBall x₁ ∈ A)
    (hy₁ : OpenPartialHomeomorph.univUnitBall y₁ ∈ B) :
    ∃ x y, OpenPartialHomeomorph.univUnitBall x ∈ A ∧ OpenPartialHomeomorph.univUnitBall y ∈ B ∧
      ∀ x' y', OpenPartialHomeomorph.univUnitBall x' ∈ A →
        OpenPartialHomeomorph.univUnitBall y' ∈ B → ‖y - x‖ ≤ ‖y' - x'‖ := by
  have hj : Continuous (OpenPartialHomeomorph.univUnitBall : ℂ → ℂ) :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous
  -- the distance of the two sets in the disc
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := (hA.prod hB).exists_isMinOn ⟨(_, _), hx₁, hy₁⟩
    (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖) (by fun_prop)
  have hδ : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => disjoint_left.1 hAB ha (h ▸ hb))
  -- close pairs are not far away from the centre
  set m := ‖y₁ - x₁‖ + 1
  have hm : 0 < m := by positivity
  have bound {x y : ℂ} (hxy : ‖a - b‖ ≤ ‖OpenPartialHomeomorph.univUnitBall x -
      OpenPartialHomeomorph.univUnitBall y‖) (h : ‖x - y‖ ≤ m) : ‖x‖ ≤ 2 * m / ‖a - b‖ := by
    have h1 := hxy.trans (dist_univUnitBall_le x y)
    have h2 : ‖x‖ ≤ √(1 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have h3 : 0 < √(1 + ‖x‖ ^ 2) := by positivity
    rw [le_div_iff₀ hδ]
    rw [← div_eq_mul_inv, le_div_iff₀ h3] at h1
    nlinarith
  have mem {x y : ℂ} (hx : OpenPartialHomeomorph.univUnitBall x ∈ A)
      (hy : OpenPartialHomeomorph.univUnitBall y ∈ B) (h : ‖y - x‖ ≤ m) :
      x ∈ closedBall (0 : ℂ) (2 * m / ‖a - b‖) ∧ y ∈ closedBall (0 : ℂ) (2 * m / ‖a - b‖) := by
    have h1 : ‖a - b‖ ≤ ‖OpenPartialHomeomorph.univUnitBall x -
        OpenPartialHomeomorph.univUnitBall y‖ := hmin (show (_, _) ∈ A ×ˢ B from ⟨hx, hy⟩)
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    exact ⟨bound h1 (by rwa [norm_sub_rev]), bound (h1.trans_eq (norm_sub_rev _ _)) h⟩
  have hT := ((isCompact_closedBall (0 : ℂ) (2 * m / ‖a - b‖)).inter_right
    (hA.isClosed.preimage hj)).prod ((isCompact_closedBall (0 : ℂ) (2 * m / ‖a - b‖)).inter_right
      (hB.isClosed.preimage hj))
  obtain ⟨h1, h2⟩ := mem hx₁ hy₁ (le_add_of_nonneg_right zero_le_one)
  obtain ⟨⟨x, y⟩, ⟨⟨-, hx⟩, -, hy⟩, hxy⟩ := hT.exists_isMinOn ⟨(x₁, y₁), ⟨h1, hx₁⟩, h2, hy₁⟩
    (f := fun p : ℂ × ℂ => ‖p.2 - p.1‖) (by fun_prop)
  refine ⟨x, y, hx, hy, fun x' y' hx' hy' => ?_⟩
  rcases le_total ‖y' - x'‖ m with h | h
  · obtain ⟨h3, h4⟩ := mem hx' hy' h
    exact hxy (show (x', y') ∈ _ from ⟨⟨h3, hx'⟩, h4, hy'⟩)
  · refine (hxy (show (x₁, y₁) ∈ _ from ⟨⟨h1, hx₁⟩, h2, hy₁⟩)).trans (le_trans ?_ h)
    exact le_add_of_nonneg_right zero_le_one

/-- At a point of a curve that is closest to the point `y`, the velocity is perpendicular to the
segment from the point to `y`. -/
theorem exists_smul_eq_I_mul {α : ℝ → ℂ} {u : ℝ} {v y w : ℂ} (hα : HasDerivAt α v u) (hv : v ≠ 0)
    (hw : α u + w = y ∨ α u - w = y) (hmin : ∀ᶠ u' in 𝓝 u, ‖y - α u‖ ≤ ‖y - α u'‖) (hw0 : w ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ σ • v = Complex.I * w := by
  have h1 : IsLocalMin (fun u' => ‖y - α u'‖ ^ 2) u :=
    hmin.mono fun u' h => pow_le_pow_left₀ (norm_nonneg _) h 2
  have h2 := h1.hasDerivAt_eq_zero ((hα.const_sub y).norm_sq)
  have h3 : w.re * v.re + w.im * v.im = 0 := by
    rw [Complex.inner] at h2
    rcases hw with rfl | rfl <;> simp at h2 <;> linarith
  have hN : 0 < w.re * w.re + w.im * w.im := Complex.normSq_pos.2 hw0
  have h4 : (w.re * w.re + w.im * w.im) * v.re = -w.im * (w.re * v.im - w.im * v.re) := by
    linear_combination w.re * h3
  have h5 : (w.re * w.re + w.im * w.im) * v.im = w.re * (w.re * v.im - w.im * v.re) := by
    linear_combination w.im * h3
  have hk : w.re * v.im - w.im * v.re ≠ 0 := by
    intro hk
    rw [hk, mul_zero] at h4 h5
    exact hv (Complex.ext ((mul_eq_zero.1 h4).resolve_left hN.ne')
      ((mul_eq_zero.1 h5).resolve_left hN.ne'))
  refine ⟨_, div_ne_zero hN.ne' hk, Complex.ext ?_ ?_⟩
  · rw [Complex.smul_re, smul_eq_mul, div_mul_eq_mul_div, h4, mul_div_assoc, div_self hk]
    simp
  · rw [Complex.smul_im, smul_eq_mul, div_mul_eq_mul_div, h5, mul_div_assoc, div_self hk]
    simp

/-- The strip between two curves that consists of the segments between corresponding points. -/
noncomputable def segmentStrip (α β : ℝ → ℂ) (u v σ τ : ℝ) (z : ℝ × ℝ) : ℂ :=
  α (u + σ * z.2) + z.1 • (β (v + τ * z.2) - α (u + σ * z.2))

section Strip

variable {α β : ℝ → ℂ} {u v σ τ : ℝ} {w : ℂ}

/-- The strip is smooth where the two curves are. -/
theorem contDiffAt_segmentStrip {z : ℝ × ℝ} (hα : ContDiffAt ℝ ∞ α (u + σ * z.2))
    (hβ : ContDiffAt ℝ ∞ β (v + τ * z.2)) : ContDiffAt ℝ ∞ (segmentStrip α β u v σ τ) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => α (u + σ * z.2)) z := hα.comp z (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => β (v + τ * z.2)) z := hβ.comp z (by fun_prop)
  exact h1.add (contDiffAt_fst.smul (h2.sub h1))

/-- On the segment between the two middle points the derivative of the strip is a similarity. -/
theorem hasFDerivAt_segmentStrip {a b : ℂ} (hα : HasDerivAt α a u) (hβ : HasDerivAt β b v)
    (hw : α u + w = β v) (hσ : σ • a = Complex.I * w) (hτ : τ • b = Complex.I * w) (x : ℝ) :
    HasFDerivAt (segmentStrip α β u v σ τ)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * w)) (x, 0) := by
  have key {γ : ℝ → ℂ} {t ρ : ℝ} {c : ℂ} (hγ : HasDerivAt γ c t) :
      HasFDerivAt (fun z : ℝ × ℝ => γ (t + ρ * z.2))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ρ • c)) (x, 0) := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => t + ρ * z.2) (ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (x, 0) := (hasFDerivAt_snd.const_mul ρ).const_add t
    have h2 : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ c)
        (t + ρ * ((x, (0 : ℝ)) : ℝ × ℝ).2) := by
      simpa using hγ.hasFDerivAt
    refine (h2.comp (x, (0 : ℝ)) h1).congr_fderiv ?_
    ext <;> simp
  have hA := key (ρ := σ) hα
  have hB := key (ρ := τ) hβ
  refine (hA.add (hasFDerivAt_fst.smul (hB.sub hA))).congr_fderiv ?_
  have hw' : β v - α u = w := by rw [← hw, add_sub_cancel_left]
  rw [hσ, hτ]
  ext <;> simp [hw']

/-- **The strip is an embedding near the segment between the two middle points**, and preserves the
orientation of the plane there. -/
theorem exists_injOn_segmentStrip (hα : ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ α t)
    (hβ : ∀ᶠ t in 𝓝 v, ContDiffAt ℝ ∞ β t) (hw : α u + w = β v) (hw0 : w ≠ 0)
    (hσ : σ • deriv α u = Complex.I * w) (hτ : τ • deriv β v = Complex.I * w) :
    ∃ W ∈ 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}), InjOn (segmentStrip α β u v σ τ) W ∧
      ∀ z ∈ W, ContDiffAt ℝ ∞ (segmentStrip α β u v σ τ) z ∧
        0 < (fderiv ℝ (segmentStrip α β u v σ τ) z (1, 0)).re *
            (fderiv ℝ (segmentStrip α β u v σ τ) z (0, 1)).im -
          (fderiv ℝ (segmentStrip α β u v σ τ) z (1, 0)).im *
            (fderiv ℝ (segmentStrip α β u v σ τ) z (0, 1)).re := by
  have hd (x : ℝ) := hasFDerivAt_segmentStrip
    (hα.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    (hβ.self_of_nhds.differentiableAt (by simp)).hasDerivAt hw hσ hτ x
  have hsm (x : ℝ) : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), ContDiffAt ℝ ∞ (segmentStrip α β u v σ τ) z := by
    have h1 : Tendsto (fun z : ℝ × ℝ => u + σ * z.2) (𝓝 (x, 0)) (𝓝 u) := by
      have : Continuous fun z : ℝ × ℝ => u + σ * z.2 := by fun_prop
      simpa using this.tendsto (x, 0)
    have h2 : Tendsto (fun z : ℝ × ℝ => v + τ * z.2) (𝓝 (x, 0)) (𝓝 v) := by
      have : Continuous fun z : ℝ × ℝ => v + τ * z.2 := by fun_prop
      simpa using this.tendsto (x, 0)
    filter_upwards [h1.eventually hα, h2.eventually hβ] with z h3 h4
    exact contDiffAt_segmentStrip h3 h4
  have hli : LinearIndependent ℝ ![w, Complex.I * w] := by
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    have h1 : ((x : ℂ) + y * Complex.I) * w = 0 := by
      rw [← h, Complex.real_smul, Complex.real_smul]
      ring
    have h2 := (mul_eq_zero.1 h1).resolve_right hw0
    exact ⟨by simpa using congrArg Complex.re h2, by simpa using congrArg Complex.im h2⟩
  obtain ⟨E, hE⟩ := exists_equiv_of_linearIndependent hli
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) := isCompact_Icc.prod isCompact_singleton
  have hi : InjOn (segmentStrip α β u v σ τ) (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}) := by
    rintro ⟨x, _⟩ ⟨-, rfl⟩ ⟨y, _⟩ ⟨-, rfl⟩ h
    have hβα : β v - α u = w := by rw [← hw, add_sub_cancel_left]
    simp only [segmentStrip, mul_zero, add_zero, hβα] at h
    rw [smul_left_injective ℝ hw0 (add_left_cancel h)]
  obtain ⟨W, hW, hWi⟩ := hi.exists_mem_nhdsSet hK
    (fun z hz => by
      obtain ⟨x, y⟩ := z
      obtain rfl : y = 0 := hz.2
      exact (hd x).continuousAt)
    (fun z hz => by
      obtain ⟨x, y⟩ := z
      obtain rfl : y = 0 := hz.2
      have h1 : HasStrictFDerivAt (segmentStrip α β u v σ τ) (E : ℝ × ℝ →L[ℝ] ℂ) (x, 0) :=
        (hsm x).self_of_nhds.hasStrictFDerivAt' (hE ▸ hd x) (by simp)
      exact ⟨_, (h1.toOpenPartialHomeomorph _).open_source.mem_nhds
        h1.mem_toOpenPartialHomeomorph_source, (h1.toOpenPartialHomeomorph _).injOn⟩)
  have hdet : ∀ᶠ z in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}),
      ContDiffAt ℝ ∞ (segmentStrip α β u v σ τ) z ∧
        0 < (fderiv ℝ (segmentStrip α β u v σ τ) z (1, 0)).re *
            (fderiv ℝ (segmentStrip α β u v σ τ) z (0, 1)).im -
          (fderiv ℝ (segmentStrip α β u v σ τ) z (1, 0)).im *
            (fderiv ℝ (segmentStrip α β u v σ τ) z (0, 1)).re := by
    rw [eventually_nhdsSet_iff_forall]
    rintro ⟨x, y⟩ ⟨-, rfl : y = 0⟩
    have h1 : ContinuousAt (fderiv ℝ (segmentStrip α β u v σ τ)) (x, 0) :=
      ((hsm x).self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt
    have h2 (e : ℝ × ℝ) : ContinuousAt (fun z => fderiv ℝ (segmentStrip α β u v σ τ) z e) (x, 0) :=
      h1.clm_apply continuousAt_const
    have h3 := (((Complex.continuous_re.continuousAt.comp (h2 (1, 0))).mul
      (Complex.continuous_im.continuousAt.comp (h2 (0, 1)))).sub
      ((Complex.continuous_im.continuousAt.comp (h2 (1, 0))).mul
        (Complex.continuous_re.continuousAt.comp (h2 (0, 1)))))
    refine (hsm x).and (h3.eventually_const_lt ?_)
    have := Complex.normSq_pos.2 hw0
    rw [Complex.normSq_apply] at this
    simpa [(hd x).fderiv] using this
  exact ⟨_, inter_mem hW hdet, hWi.mono inter_subset_left, fun z hz => hz.2⟩

end Strip

/-- A strip that is embedded near a compact set `K`, one line of which runs along a curve that
meets the image of `K` in one point only: near `K` the curve is met in that line only. -/
theorem eventually_eq_of_curve {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ × ℝ → X}
    {K W : Set (ℝ × ℝ)} (hW : W ∈ 𝓝ˢ K) (hWi : InjOn f W) (hf : ∀ z ∈ K, ContinuousAt f z)
    {γ : ℝ → X} {a b u σ x₀ : ℝ} (hγ : ContinuousOn γ (Icc a b)) (hx₀ : (x₀, 0) ∈ K) (hσ : σ ≠ 0)
    (hfγ : ∀ᶠ y in 𝓝 0, f (x₀, y) = γ (u + σ * y)) (hK : ∀ t ∈ Icc a b, γ t ∈ f '' K → t = u) :
    ∀ᶠ z in 𝓝ˢ K, ∀ t ∈ Icc a b, γ t = f z → z.1 = x₀ ∧ t = u + σ * z.2 := by
  have h1 : ∀ᶠ y : ℝ in 𝓝 0, (x₀, y) ∈ W := by
    have : Continuous fun y : ℝ => (x₀, y) := by fun_prop
    exact (this.tendsto 0).eventually (eventually_nhdsSet_iff_forall.1 hW _ hx₀)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (h1.and hfγ)
  have hσδ : 0 < |σ| * δ := mul_pos (abs_pos.2 hσ) hδ
  have hC : IsCompact (γ '' (Icc a b \ ball u (|σ| * δ))) :=
    (isCompact_Icc.diff isOpen_ball).image_of_continuousOn (hγ.mono sdiff_subset)
  have h2 : ∀ᶠ z in 𝓝ˢ K, f z ∉ γ '' (Icc a b \ ball u (|σ| * δ)) := by
    rw [eventually_nhdsSet_iff_forall]
    refine fun z hz => (hf z hz).eventually (hC.isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨t, ht, e⟩
    have := hK t ht.1 ⟨z, hz, e.symm⟩
    exact ht.2 (this ▸ mem_ball_self hσδ)
  filter_upwards [h2, hW] with z hz hzW t ht e
  have h3 : t ∈ ball u (|σ| * δ) := by
    by_contra h3
    exact hz ⟨t, ⟨ht, h3⟩, e⟩
  have h4 : dist ((t - u) / σ) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, div_lt_iff₀ (abs_pos.2 hσ), mul_comm]
    exact h3
  obtain ⟨h5, h6⟩ := hδ' h4
  have h7 : u + σ * ((t - u) / σ) = t := by rw [mul_div_cancel₀ _ hσ, add_sub_cancel]
  rw [h7] at h6
  obtain rfl := hWi h5 hzW (h6.trans e)
  exact ⟨rfl, h7.symm⟩

/-- An increasing smooth function of the line that fixes zero and one and has all of its values near
the unit interval. -/
theorem exists_squeeze {r : ℝ} (hr : 0 < r) : ∃ g g' : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ x, HasDerivAt g (g' x) x ∧ 0 < g' x) ∧ g 0 = 0 ∧ g 1 = 1 ∧ ∀ x, g x ∈ Ioo (-r) (1 + r) := by
  have hpi := Real.pi_pos
  obtain ⟨A, hA, hA'⟩ := exists_between
    (show Real.pi / 2 / (1 + 2 * r) < Real.pi / 2 from div_lt_self (by positivity) (by linarith))
  have hA0 : 0 < A := lt_trans (by positivity) hA
  have htan : 0 < Real.tan A := Real.tan_pos_of_pos_of_lt_pi_div_two hA0 hA'
  have harc : Real.arctan (Real.tan A) = A := Real.arctan_tan (by linarith) hA'
  rw [div_lt_iff₀ (by linarith)] at hA
  refine ⟨fun x => (Real.arctan (Real.tan A * (2 * x - 1)) + A) / (2 * A),
    fun x => 1 / (1 + (Real.tan A * (2 * x - 1)) ^ 2) * (Real.tan A * 2) / (2 * A), ?_,
    fun x => ⟨?_, ?_⟩, ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · exact ((Real.contDiff_arctan.comp (by fun_prop)).add contDiff_const).div_const _
  · have h1 : HasDerivAt (fun x => Real.tan A * (2 * x - 1)) (Real.tan A * 2) x := by
      simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul (Real.tan A)
    exact ((h1.arctan).add_const A).div_const _
  · positivity
  · simp [harc]
  · simp only [mul_one]
    norm_num [harc]
    field_simp
    norm_num
  · have := Real.neg_pi_div_two_lt_arctan (Real.tan A * (2 * x - 1))
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · have := Real.arctan_lt_pi_div_two (Real.tan A * (2 * x - 1))
    rw [div_lt_iff₀ (by positivity)]
    nlinarith

end Published3.Links.FingerMoves
