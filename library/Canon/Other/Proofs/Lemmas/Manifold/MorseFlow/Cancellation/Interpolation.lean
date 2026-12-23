import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Axis
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Coordinates interpolating along a branch

Near a source the field is the radial one, near a saddle of index one it is linear with one rate
`-1`. Where both charts are valid the change between them is determined, along each ray, by its
values on a slice across the branch. A change of coordinates is built from the slice: it is linear
near the source, it is the saddle chart moved to the point `4` further along, and in between it is
interpolated so that the branch is a segment and the radial field points away from it.

## Main definitions

* `interpolationMap g k B`: the coordinates, for the axial part `g` and the part `k` off the axis
  of the slice and a linear approximation `B` of `k`.

## Main results

* `IsSliceData.bijective_fderiv_interpolationMap`: they are coordinates along the segment;
* `IsSliceData.inner_pos_radial`: the radial field points away from the segment.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology RealInnerProductSpace

namespace Canon.MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The interpolated coordinates. -/
def interpolationMap (g : Space → ℝ) (k : Space → Space) (B : Space →L[ℝ] Space) (y : Space) :
    Space :=
  EuclideanSpace.single 0
      (y 0 + ramp (1 / 2) (2 / 3) (y 0) * (4 - g ((y 0)⁻¹ • perp y) / y 0 - y 0)) +
    perp (B (perp y) + ramp (1 / 2) (2 / 3) (y 0) •
      (y 0 • k ((y 0)⁻¹ • perp y) - B (perp y)))

/-- The axial and the transversal part of a slice across the branch, with the transversal
derivative at the branch. -/
structure IsSliceData (g : Space → ℝ) (k : Space → Space) (B : Space →L[ℝ] Space) (W : Set Space) :
    Prop where
  isOpen : IsOpen W
  zero_mem : (0 : Space) ∈ W
  contDiffOn_axial : ContDiffOn ℝ ∞ g W
  contDiffOn_transversal : ContDiffOn ℝ ∞ k W
  axial_zero : g 0 = 1
  transversal_zero : k 0 = 0
  hasFDerivAt_transversal : HasFDerivAt k B 0
  injective_of_perp : ∀ v, perp v = v → perp (B v) = 0 → v = 0

variable {g : Space → ℝ} {k : Space → Space} {B : Space →L[ℝ] Space} {W : Set Space}

/-- The transition is monotone, so its derivative is not negative. -/
theorem deriv_ramp_nonneg {x₀ x₁ : ℝ} (h : x₀ < x₁) (x : ℝ) : 0 ≤ deriv (ramp x₀ x₁) x :=
  Monotone.deriv_nonneg fun _ _ hab => smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The transition lies between zero and one. -/
theorem ramp_mem_Icc (x₀ x₁ x : ℝ) : ramp x₀ x₁ x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Near the source the coordinates are linear. -/
theorem interpolationMap_eq_of_le {y : Space} (hy : y 0 ≤ 1 / 2) :
    interpolationMap g k B y = EuclideanSpace.single 0 (y 0) + perp (B (perp y)) := by
  rw [interpolationMap, ramp_eq_zero (by norm_num : (1 : ℝ) / 2 < 2 / 3) hy]
  simp

/-- Past the interpolation they are the saddle chart moved along. -/
theorem interpolationMap_eq_of_ge {y : Space} (hy : 2 / 3 ≤ y 0) :
    interpolationMap g k B y = EuclideanSpace.single 0 (4 - g ((y 0)⁻¹ • perp y) / y 0) +
      y 0 • perp (k ((y 0)⁻¹ • perp y)) := by
  rw [interpolationMap, ramp_eq_one (by norm_num : (1 : ℝ) / 2 < 2 / 3) hy]
  simp [perp_smul]

/-- The part off the axis. -/
theorem perp_interpolationMap (y : Space) : perp (interpolationMap g k B y) =
    perp (B (perp y)) + ramp (1 / 2) (2 / 3) (y 0) •
      (y 0 • perp (k ((y 0)⁻¹ • perp y)) - perp (B (perp y))) := by
  rw [interpolationMap, perp_add, perp_single, zero_add, perp_perp, perp_add, perp_smul]
  simp only [← perpMap_apply, map_sub, map_smul]

/-- The axial coordinate of a point of the axis. -/
theorem IsSliceData.interpolationMap_single_zero (h : IsSliceData g k B W) (z : ℝ) :
    interpolationMap g k B (EuclideanSpace.single 0 z) =
      EuclideanSpace.single 0 (z + ramp (1 / 2) (2 / 3) z * (4 - 1 / z - z)) := by
  simp [interpolationMap, h.axial_zero, h.transversal_zero]

/-- The axial coordinate along the axis increases strictly. -/
theorem strictMonoOn_axis : StrictMonoOn
    (fun z : ℝ => z + ramp (1 / 2) (2 / 3) z * (4 - 1 / z - z)) (Icc (-1) 2) := by
  intro a ha b hb hab
  dsimp only
  have hlt : (1 : ℝ) / 2 < 2 / 3 := by norm_num
  obtain ⟨hla, hla'⟩ := ramp_mem_Icc (1 / 2) (2 / 3) a
  obtain ⟨hlb, hlb'⟩ := ramp_mem_Icc (1 / 2) (2 / 3) b
  have hmono : ramp (1 / 2) (2 / 3) a ≤ ramp (1 / 2) (2 / 3) b :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  rcases le_or_gt b (1 / 2) with h | h
  · rw [ramp_eq_zero hlt h, ramp_eq_zero hlt (hab.le.trans h)]
    linarith
  have hb0 : 0 < b := by linarith
  have hgap : ∀ z, 1 / 2 ≤ z → z ≤ 2 → 1 / 2 ≤ 4 - 1 / z - z + (1 : ℝ) := fun z hz hz' => by
    have : 1 / z ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  rcases le_or_gt a (1 / 2) with h' | h'
  · rw [ramp_eq_zero hlt h']
    have h2 : 1 / b ≤ 2 := by rw [div_le_iff₀ hb0]; linarith
    have : 0 ≤ ramp (1 / 2) (2 / 3) b * (4 - 1 / b - b) := mul_nonneg hlb (by linarith [hb.2])
    linarith
  · have ha0 : 0 < a := by linarith
    have h1 : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha0 hab
    have h2 : 1 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
    have h3 : ramp (1 / 2) (2 / 3) a * (4 - 1 / a - a) ≤
        ramp (1 / 2) (2 / 3) b * (4 - 1 / a - a) :=
      mul_le_mul_of_nonneg_right hmono (by linarith [ha.2])
    rcases hlb.eq_or_lt with e | e
    · rw [← e] at h3 ⊢
      linarith
    · nlinarith [mul_pos e (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hlb') (sub_nonneg.2 hab.le)]

namespace IsSliceData

variable (h : IsSliceData g k B W)
include h

/-- The coordinates are smooth at the points near the source and at those over the slice. -/
theorem contDiffAt_interpolationMap {y : Space}
    (hy : y 0 < 1 / 2 ∨ (y 0)⁻¹ • perp y ∈ W) : ContDiffAt ℝ ∞ (interpolationMap g k B) y := by
  have hp0 : ContDiff ℝ ∞ fun z : Space => z 0 := contDiff_euclidean.1 contDiff_id 0
  have hperp : ContDiff ℝ ∞ (perp : Space → Space) := perpMap.contDiff
  have hs : ContDiff ℝ ∞ fun t : ℝ => (EuclideanSpace.single (0 : Fin 3) t : Space) := by
    simp only [← funext smul_single_one]
    exact contDiff_id.smul contDiff_const
  by_cases hlt : y 0 < 1 / 2
  · refine ((((hs.comp hp0).add
      (hperp.comp (B.contDiff.comp hperp))).contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [hp0.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)] with z hz
    exact interpolationMap_eq_of_le (mem_Iio.1 hz).le
  · have hW := hy.resolve_left hlt
    have h0 : y 0 ≠ 0 := by intro h'; rw [h'] at hlt; norm_num at hlt
    have hu : ContDiffAt ℝ ∞ (fun z : Space => (z 0)⁻¹ • perp z) y :=
      (hp0.contDiffAt.inv h0).smul hperp.contDiffAt
    have hg := (h.contDiffOn_axial.contDiffAt (h.isOpen.mem_nhds hW)).comp y hu
    have hk := (h.contDiffOn_transversal.contDiffAt (h.isOpen.mem_nhds hW)).comp y hu
    have hl : ContDiffAt ℝ ∞ (fun z : Space => ramp (1 / 2) (2 / 3) (z 0)) y :=
      (contDiff_ramp.comp hp0).contDiffAt
    exact (hs.contDiffAt.comp y (hp0.contDiffAt.add (hl.mul
      ((contDiffAt_const.sub (hg.div hp0.contDiffAt h0)).sub hp0.contDiffAt)))).add
      (hperp.contDiffAt.comp y ((B.contDiff.comp hperp).contDiffAt.add (hl.smul
        ((hp0.contDiffAt.smul hk).sub (B.contDiff.comp hperp).contDiffAt))))

/-- A point of the axis where the coordinates are smooth. -/
theorem contDiffAt_single (z : ℝ) :
    ContDiffAt ℝ ∞ (interpolationMap g k B) (EuclideanSpace.single 0 z) :=
  h.contDiffAt_interpolationMap <| Or.inr (by simp [h.zero_mem])

/-- On the segment the derivative of the coordinates is bijective. -/
theorem bijective_fderiv_interpolationMap {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 2) :
    Function.Bijective (fderiv ℝ (interpolationMap g k B) (EuclideanSpace.single 0 z)) := by
  set y : Space := EuclideanSpace.single 0 z
  set D := fderiv ℝ (interpolationMap g k B) y
  have hD : HasFDerivAt (interpolationMap g k B) D y :=
    ((h.contDiffAt_single z).differentiableAt (by simp)).hasFDerivAt
  have hlt : (1 : ℝ) / 2 < 2 / 3 := by norm_num
  -- across the axis
  have hacross : ∀ v, perp v = v → perp (D v) = perp (B v) := fun v hv => by
    have hv0 : v 0 = 0 := by rw [← hv]; exact perp_apply_zero v
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y)
    have h1 := hasDerivAt_perp (hD.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    have hf : (fun s : ℝ => perp ((interpolationMap g k B ∘ fun s : ℝ => y + s • v) s)) =
        fun s => s • perp (B v) + ramp (1 / 2) (2 / 3) z •
          (z • perp (k (z⁻¹ • (s • v))) - s • perp (B v)) := by
      funext s
      have hp : perp (y + s • v) = s • v := by rw [perp_add, perp_smul, hv]; simp [y]
      have h00 : (y + s • v) 0 = z := by simp [y, hv0]
      rw [Function.comp_apply, perp_interpolationMap, hp, h00, map_smul, perp_smul]
    rw [hf] at h1
    have hk : HasDerivAt (fun s : ℝ => z • perp (k (z⁻¹ • (s • v))))
        (z • perp (B (z⁻¹ • v))) 0 := by
      refine (hasDerivAt_perp (h.hasFDerivAt_transversal.comp_hasDerivAt_of_eq (0 : ℝ) ?_
        (by simp))).const_smul z
      simpa [Function.comp_def, Pi.smul_def] using
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_smul z⁻¹)
    have hs : HasDerivAt (fun s : ℝ => s • perp (B v)) (perp (B v)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (perp (B v))
    rw [h1.unique (hs.add ((hk.sub hs).const_smul (ramp (1 / 2) (2 / 3) z)))]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [ramp_eq_zero hlt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      simp
    · rw [map_smul, perp_smul, smul_smul, mul_inv_cancel₀ hz0, one_smul, sub_self, smul_zero,
        add_zero]
  -- along the axis
  have halong : D (EuclideanSpace.single 0 1) 0 ≠ 0 ∧ perp (D (EuclideanSpace.single 0 1)) = 0 := by
    have hline : HasDerivAt (fun s : ℝ => (EuclideanSpace.single 0 s : Space))
        (EuclideanSpace.single 0 1) z := by
      simp only [← funext smul_single_one]
      simpa using (hasDerivAt_id z).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h1 := hD.comp_hasDerivAt z hline
    set τ := fun z : ℝ => z + ramp (1 / 2) (2 / 3) z * (4 - 1 / z - z)
    have hτ : ∃ c, 0 < c ∧ HasDerivAt τ c z := by
      rcases lt_or_ge z (1 / 2) with hlo | hhi
      · refine ⟨1, one_pos, (hasDerivAt_id z).congr_of_eventuallyEq ?_⟩
        filter_upwards [Iio_mem_nhds hlo] with t ht
        simp only [τ]
        rw [ramp_eq_zero hlt (mem_Iio.1 ht).le]
        simp
      · have hz0 : 0 < z := by linarith
        refine ⟨_, ?_, (hasDerivAt_id z).add
          (((contDiff_ramp (x₀ := (1 : ℝ) / 2) (x₁ := 2 / 3)).differentiable
              (by simp) z).hasDerivAt.mul
            ((((hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_id z) hz0.ne').const_sub 4).sub
              (hasDerivAt_id z)))⟩
        obtain ⟨hl0, hl1⟩ := ramp_mem_Icc (1 / 2) (2 / 3) z
        have hgap : 0 ≤ 4 - 1 / z - z := by
          have : 1 / z ≤ 2 := by rw [div_le_iff₀ hz0]; linarith
          linarith [hz.2]
        have hd := mul_nonneg (deriv_ramp_nonneg hlt z) hgap
        have hinv : 0 < (z ^ 2)⁻¹ := by positivity
        simp only [id, zero_mul, mul_one, zero_sub, neg_div, neg_neg, one_div]
        rcases hl0.eq_or_lt with e | e <;> simp only [one_div] at hd e ⊢
        · rw [← e]; linarith
        · nlinarith
    obtain ⟨c, hc, hτ⟩ := hτ
    have h2 : HasDerivAt (fun s : ℝ => interpolationMap g k B (EuclideanSpace.single 0 s))
        (EuclideanSpace.single 0 c) z := by
      refine ((hτ.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).congr_deriv
        (smul_single_one c)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [h.interpolationMap_single_zero, smul_single_one]
    rw [h1.unique h2]
    simpa using hc.ne'
  have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have hsplit : v = v 0 • EuclideanSpace.single 0 1 + perp v := (smul_single_add_perp v).symm
    have e := congrArg perp hv
    rw [hsplit, map_add, map_smul, perp_add, perp_smul, halong.2, smul_zero, zero_add,
      hacross _ (perp_perp v)] at e
    have hp := h.injective_of_perp _ (perp_perp v) (by simpa [perp] using e)
    rw [hsplit, hp, add_zero, map_smul] at hv
    have h00 := congrArg (fun w : Space => w 0) hv
    simp [halong.1] at h00
    rw [hsplit, hp, h00, zero_smul, add_zero]
  exact ⟨hinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hinj⟩

/-- The radial field points away from the segment: where the slice is close to its linear
approximation, the part off the axis grows along the rays. -/
theorem inner_pos_radial : ∃ ρ, 0 < ρ ∧ ∀ y : Space, y 0 ∈ Ioo (-1 : ℝ) 2 → ‖perp y‖ ≤ ρ →
    perp y ≠ 0 → 0 < ⟪perp (interpolationMap g k B y),
      perp (fderiv ℝ (interpolationMap g k B) y y)⟫ := by
  have hlt : (1 : ℝ) / 2 < 2 / 3 := by norm_num
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (f := fun z => z * deriv (ramp (1 / 2) (2 / 3)) z)
    (continuous_id.mul ((contDiff_ramp (x₀ := (1 : ℝ) / 2) (x₁ := 2 / 3)).continuous_deriv
      (by simp))).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  -- the restriction of the linear part off the axis is bounded below
  set B' : Space →L[ℝ] Space := (perpMap.comp (B.comp perpMap)) +
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1)
  have hB' : ∀ v, perp v = v → B' v = perp (B v) := fun v hv => by
    have : v 0 = 0 := by rw [← hv]; exact perp_apply_zero v
    simp [B', hv, this]
  have hinjB : Function.Injective B' := (injective_iff_map_eq_zero B').2 fun v hv => by
    have h0 := congrArg (fun w : Space => w 0) hv
    simp [B', perp_apply_zero] at h0
    have hpv : perp v = v := by simp [perp, h0]
    exact h.injective_of_perp v hpv (by rwa [← hB' v hpv])
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith B'.toLinearMap
    (LinearMap.ker_eq_bot.2 hinjB)
  set ε := (2 * (C + 2))⁻¹
  have hε : 0 < ε := by positivity
  have hsmall : ∀ᶠ u in 𝓝 (0 : Space), u ∈ W ∧
      ‖perp (k u) - perp (B u)‖ ≤ ε / K * ‖u‖ := by
    refine Filter.Eventually.and (h.isOpen.mem_nhds h.zero_mem) ?_
    have hlo := (perpMap.hasFDerivAt.comp (0 : Space) h.hasFDerivAt_transversal).isLittleO.def
      (div_pos hε (NNReal.coe_pos.2 hK))
    refine hlo.mono fun u hu => ?_
    simpa [h.transversal_zero] using hu
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨ρ / 4, by positivity, fun y hy hyρ hne => ?_⟩
  have hnear : 1 / 3 ≤ y 0 → (y 0)⁻¹ • perp y ∈ W ∧
      ‖perp (k ((y 0)⁻¹ • perp y)) - perp (B ((y 0)⁻¹ • perp y))‖ ≤
        ε / K * ‖(y 0)⁻¹ • perp y‖ := fun hz => hball (by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith)]
    have : (y 0)⁻¹ ≤ 3 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rcases eq_or_lt_of_le (norm_nonneg (perp y)) with e | e
    · rw [← e, mul_zero]; exact hρ
    · nlinarith)
  have hdiff : DifferentiableAt ℝ (interpolationMap g k B) y := by
    refine (h.contDiffAt_interpolationMap ?_).differentiableAt (by simp)
    rcases lt_or_ge (y 0) (1 / 2) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (hnear (by linarith)).1
  have hray : HasDerivAt (fun s : ℝ => s • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have h1 :=
    hasDerivAt_perp (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hray (one_smul ℝ y).symm)
  have hB'0 : perp (B (perp y)) ≠ 0 := fun e => hne (h.injective_of_perp _ (perp_perp y) e)
  rcases lt_or_ge (y 0) (1 / 2) with hlo | hhi
  · have hev : (fun s : ℝ => perp ((interpolationMap g k B ∘ fun s : ℝ => s • y) s)) =ᶠ[𝓝 1]
        fun s => s • perp (B (perp y)) := by
      have hc : ContinuousAt (fun s : ℝ => s * y 0) 1 := by fun_prop
      filter_upwards [hc.preimage_mem_nhds (Iio_mem_nhds (by rwa [one_mul]))] with s hs
      have hs' : s * y 0 < 1 / 2 := hs
      rw [Function.comp_apply, interpolationMap_eq_of_le (by simpa [one_div] using hs'.le)]
      simp [perp_add, perp_smul]
    have h2 : HasDerivAt (fun s : ℝ => s • perp (B (perp y))) (perp (B (perp y))) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (perp (B (perp y)))
    rw [h1.unique (h2.congr_of_eventuallyEq hev),
      interpolationMap_eq_of_le hlo.le, perp_add, perp_single, zero_add, perp_perp,
      real_inner_self_eq_norm_sq]
    positivity
  · have hz : 0 < y 0 := by linarith
    set u := (y 0)⁻¹ • perp y
    set b := perp (B (perp y))
    set d := y 0 • perp (k u) - b
    set l := ramp (1 / 2) (2 / 3)
    have hev : (fun s : ℝ => perp ((interpolationMap g k B ∘ fun s : ℝ => s • y) s)) =ᶠ[𝓝 1]
        fun s => s • b + l (s * y 0) • (s • d) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
      have hs0 : s ≠ 0 := (mem_Ioi.1 hs).ne'
      rw [Function.comp_apply, perp_interpolationMap]
      simp only [PiLp.smul_apply, smul_eq_mul, perp_smul, map_smul]
      rw [show (s * y 0)⁻¹ • s • perp y = u by
        rw [smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one]]
      simp only [d, b, smul_sub, smul_smul, l, u]
    have hl : HasDerivAt (fun s : ℝ => l (s * y 0)) (deriv l (y 0) * y 0) 1 := by
      have := ((contDiff_ramp (x₀ := (1 : ℝ) / 2) (x₁ := 2 / 3)).differentiable (by simp)
        (y 0)).hasDerivAt.comp_of_eq (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).mul_const (y 0)) (by simp)
      simpa [Function.comp_def, l] using this
    have h2 : HasDerivAt (fun s : ℝ => s • b + l (s * y 0) • (s • d))
        (b + (l (y 0) • d + (deriv l (y 0) * y 0) • d)) 1 := by
      exact (((hasDerivAt_id (1 : ℝ)).smul_const b).add
        (hl.smul ((hasDerivAt_id (1 : ℝ)).smul_const d))).congr_deriv (by simp)
    rw [h1.unique (h2.congr_of_eventuallyEq hev), perp_interpolationMap, ← add_assoc,
      inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right]
    set w := b + l (y 0) • d
    have hd : ‖d‖ ≤ ε * ‖b‖ := by
      have hu : ‖u‖ ≤ K * ‖perp (B u)‖ := by
        have := hanti.le_mul_norm (map_zero B') u
        rwa [ContinuousLinearMap.coe_coe, hB' u (by simp [u, perp_smul])] at this
      have hb : b = y 0 • perp (B u) := by
        simp only [b, u, map_smul, perp_smul, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
      have e : d = y 0 • (perp (k u) - perp (B u)) := by rw [smul_sub, ← hb]
      rw [e, hb, norm_smul, norm_smul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((hnear (by linarith)).2.trans ?_) (norm_nonneg _)
      calc ε / K * ‖u‖ ≤ ε / K * (K * ‖perp (B u)‖) :=
            mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ε * ‖perp (B u)‖ := by field_simp
    have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hB'0
    obtain ⟨hl0, hl1⟩ := ramp_mem_Icc (1 / 2) (2 / 3) (y 0)
    have hw : (1 - ε) * ‖b‖ ≤ ‖w‖ := by
      have : ‖l (y 0) • d‖ ≤ ε * ‖b‖ := by
        rw [norm_smul, Real.norm_of_nonneg hl0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hl1).trans hd
      linarith [norm_le_add_norm_add b (l (y 0) • d)]
    have hcd : |deriv l (y 0) * y 0 * ⟪w, d⟫| ≤ ‖w‖ * (C * (ε * ‖b‖)) := by
      rw [abs_mul, mul_comm (deriv l (y 0))]
      have h1 : |y 0 * deriv l (y 0)| ≤ C := hC _ ⟨hy.1.le, hy.2.le⟩
      calc |y 0 * deriv l (y 0)| * |⟪w, d⟫| ≤ C * (‖w‖ * ‖d‖) :=
            mul_le_mul h1 (abs_real_inner_le_norm w d) (abs_nonneg _) hC0
        _ ≤ C * (‖w‖ * (ε * ‖b‖)) := by gcongr
        _ = _ := by ring
    have hεC : ε * (2 * (C + 2)) = 1 := inv_mul_cancel₀ (by positivity)
    have hlt1 : C * (ε * ‖b‖) < (1 - ε) * ‖b‖ := by nlinarith
    have hwb := hlt1.trans_le hw
    have hw0 : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hwb
    nlinarith [abs_le.1 hcd, mul_pos hw0 (sub_pos.2 hwb)]

end IsSliceData

end Canon.MorseDynamics
