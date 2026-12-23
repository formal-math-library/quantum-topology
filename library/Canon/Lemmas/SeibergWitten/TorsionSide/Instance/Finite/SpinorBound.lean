/-
The spinor of the monopoles of a controlled datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Regularisation.Representative

/-!
# The spinor is bounded on the whole piece

The square norm of the spinor of a monopole is kept by conjugations and tends to `4 r` along the
ends, so it is either at most `4 r` everywhere or attains a maximum.  At a maximum on the ends,
where the remainder of the Weitzenböck formula vanishes and the perturbation is `r` times the
direction of the field, it is at most `4 r`.  At a maximum on the compact part it is bounded by
the bounds of the datum, so one bound holds for all monopoles of all data with common bounds.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.IsControlled.norm_pow_four_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} {d : P.PreData b} {r B : ℝ}
  {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))}

/-- At a maximum of its square norm the spinor of a monopole of a datum of a piece with ends is
bounded. -/
theorem IsControlled.norm_pow_four_le_of_isMax (hd : d.IsControlled r 𝓛 B) (hE : P.numEnds ≠ 0)
    {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) {q : P.carrier}
    (hmax : ∀ y, ⟪(f y).1, (f y).1⟫ ≤ ⟪(f q).1, (f q).1⟫) :
    ‖(f q).1‖ ^ 4 ≤ 16 * r ^ 2 + (128 * (3 * B + 14 * B ^ 2) ^ 2 + 96 * B ^ 2) := by
  obtain rfl := hd.strength_eq
  have hr := d.strength_pos
  have hsq : ∀ {v : P.Field}, (∀ x, v x ≠ 0) → ∀ x, direction d.isFrame v x 0 ^ 2 +
      direction d.isFrame v x 1 ^ 2 + direction d.isFrame v x 2 ^ 2 = 1 := fun hv x => by
    rw [← Fin.sum_univ_three fun i => direction d.isFrame _ x i ^ 2]
    exact sum_sq_direction d.isFrame _ (hv x)
  have hdir := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hdir₀ := contMDiff_direction d.isFrame d.endField d.isEndField.contMDiff
    d.isEndField.ne_zero
  have hn := hsq hu.ne_zero
  have hn₀ := hsq d.isEndField.ne_zero
  have heq := hf.equation
  have hrem : ∀ k, spinorRemainder d.isFrame u k = spinorRemainder d.isFrame d.endField k :=
    spinorRemainder_eq_of_unit hdir hn hdir₀ hn₀
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (f y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf.contMDiff
  have hΔ : ∑ i, (frameDeriv d.frame i (frameDeriv d.frame i fun y => ⟪(f y).1, (f y).1⟫) q +
      frameDivergence d.isFrame i q * frameDeriv d.frame i (fun y => ⟪(f y).1, (f y).1⟫) q) ≤ 0 :=
    frameLaplacian_nonpos_of_isMax d.isFrame (contMDiff_bilin (innerSL ℝ) hψ hψ) hmax
  rcases lt_or_ge 0 (d.exhaustion q) with hq | hq
  · have hη := (d.isRotatedFlatRegion.isTurningRegion hdir₀).eq_mul_direction_of_constant hdir₀
      hn₀ (η := d.form d.endField) d.strength_pos d.contMDiff_reference d.reference_spinor
      d.reference_equation (x := q) hq
    have key := frameLaplacian_norm_sq_monopole hdir hn hf.contMDiff heq q
    have hR : ∀ W : Fin 3 → ℍ[ℝ],
        ∑ k, ⟪(f q).1, spinorRemainder d.isFrame u k q ((f q).1, W)⟫ = 0 := fun W => by
      simp only [hrem]
      exact (d.isRotatedFlatRegion.isTurningRegion hdir₀).sum_inner_spinorRemainder hdir₀ hn₀ hq
        _ W
    simp only [hR, add_zero] at key
    rw [key] at hΔ
    have hc := fun k => curvature_eq_of_seibergWittenAt (heq q) k
    have hβ := sum_cliffordCLM_sq (hn q) (f q).1
    have hab := abs_sum_mul_cliffordCLM_le (hn q) (hn₀ q) (f q).1
    simp only [hc, d.form_eq hE u, hη] at hΔ
    have hV : 0 ≤ ∑ i, ‖spinorDeriv d.isFrame u q (f q).2 (f q).1
        (fun j => (frameDeriv d.frame j f q).1) i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [Fin.sum_univ_three] at hΔ hβ hab hV
    have h1 : d.strength * -‖(f q).1‖ ^ 2 ≤ d.strength * (direction d.isFrame d.endField q 0 *
        cliffordCLM 0 (f q).1 ((f q).1 * imQ (direction d.isFrame u q)) +
        direction d.isFrame d.endField q 1 *
        cliffordCLM 1 (f q).1 ((f q).1 * imQ (direction d.isFrame u q)) +
        direction d.isFrame d.endField q 2 *
        cliffordCLM 2 (f q).1 ((f q).1 * imQ (direction d.isFrame u q))) :=
      mul_le_mul_of_nonneg_left (abs_le.1 hab).1 hr.le
    have h2 : ‖(f q).1‖ ^ 4 ≤ 4 * d.strength * ‖(f q).1‖ ^ 2 := by linarith
    linarith [sq_nonneg (‖(f q).1‖ ^ 2 - 4 * d.strength), sq_nonneg (3 * B + 14 * B ^ 2),
      sq_nonneg B]
  · have key := le_frameLaplacian_norm_sq_monopole hdir hn hd.nonneg hf.contMDiff heq q
      fun k => by rw [hrem k]; exact hd.norm_spinorRemainder_le q hq k
    have hη : ∑ k : Fin 3, d.form u q ![d.frame (k + 1) q, d.frame (k + 2) q] ^ 2 ≤
        3 * B ^ 2 := by
      rw [d.form_eq hE u]
      refine (Finset.sum_le_sum (g := fun _ => B ^ 2) fun k _ => ?_).trans (le_of_eq (by simp))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd.abs_form_le q hq k) 2
    have hV : 0 ≤ ∑ i, ‖spinorDeriv d.isFrame u q (f q).2 (f q).1
        (fun j => (frameDeriv d.frame j f q).1) i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith [sq_nonneg d.strength]

/-- **The spinor of every monopole of a controlled datum is bounded by the bounds alone.** -/
theorem IsControlled.norm_pow_four_le (hd : d.IsControlled r 𝓛 B) (hE : P.numEnds ≠ 0)
    {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) (x : P.carrier) :
    ‖(f x).1‖ ^ 4 ≤ 16 * r ^ 2 + (128 * (3 * B + 14 * B ^ 2) ^ 2 + 96 * B ^ 2) := by
  obtain rfl := hd.strength_eq
  obtain ⟨v, f', ⟨g, -, hg1, -, hfg⟩, hv, hf', hlim⟩ := d.exists_tendsto_representative hu hf
  have hx : ‖(f' x).1‖ = ‖(f x).1‖ := by
    rw [show (f' x).1 = (f x).1 * g x from congrArg Prod.fst (hfg x), norm_mul]
    rw [show ‖g x‖ = 1 from by
      nlinarith [normSq_eq_norm_mul_self (g x), hg1 x, norm_nonneg (g x)], mul_one]
  rw [← hx]
  by_contra! hlt
  set h : P.carrier → ℝ := fun y => ⟪(f' y).1, (f' y).1⟫
  have hh : ∀ y, h y = ‖(f' y).1‖ ^ 2 := fun y => real_inner_self_eq_norm_sq _
  have hhc : Continuous h := (continuous_fst.comp hf'.contMDiff.continuous).inner
    (continuous_fst.comp hf'.contMDiff.continuous)
  have h4r : 4 * d.strength < h x := by
    rw [hh]
    nlinarith [sq_nonneg B, sq_nonneg (3 * B + 14 * B ^ 2), d.strength_pos,
      sq_nonneg ‖(f' x).1‖]
  have hl : Tendsto h (comap d.exhaustion atTop) (𝓝 (4 * d.strength)) := by
    have h1 := ((continuous_fst.inner (𝕜 := ℝ) continuous_fst).tendsto
      (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), (0 : Fin 3 → ℝ))).comp hlim
    have h2 : ⟪((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]),
        ((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ])⟫ = 4 * d.strength := by
      rw [real_inner_self_eq_norm_sq, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt d.strength_pos.le]
      norm_num
    rw [← h2]
    exact h1
  obtain ⟨T, hT⟩ := Filter.mem_atTop_sets.1 (eventually_comap.1 (hl.eventually_lt_const h4r))
  set L := max T (d.exhaustion x)
  obtain ⟨q, -, hq⟩ := (d.isCompact_le L).exists_isMaxOn ⟨x, le_max_right T _⟩ hhc.continuousOn
  have hmax : ∀ y, h y ≤ h q := fun y => by
    rcases le_or_gt (d.exhaustion y) L with hy | hy
    · exact hq hy
    · exact ((hT _ ((le_max_left _ _).trans hy.le) y rfl).le).trans (hq (le_max_right T _))
  have hle := hd.norm_pow_four_le_of_isMax hE hv hf' hmax
  have h2 : ‖(f' x).1‖ ^ 2 ≤ ‖(f' q).1‖ ^ 2 := by rw [← hh, ← hh]; exact hmax x
  nlinarith [pow_le_pow_left₀ (sq_nonneg ‖(f' x).1‖) h2 2]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
