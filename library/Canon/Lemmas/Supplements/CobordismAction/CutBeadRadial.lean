import Canon.Lemmas.Supplements.CobordismAction.CollapseRadial
import Canon.Lemmas.Supplements.CobordismAction.CutGraphs

/-!
# The radial vectors of the cut region near a bead

At every point of the cut region near a bead there is a vector along which the radial coordinate of
the bead grows and the distance of the image in the region from the bead does not decrease.

## Main results

* `Supplements.exists_radial_mem_cutGraphs`: the vectors.
-/

open scoped ContDiff Topology
open Bundle CobordismSingularities HigherBord

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ} {c q z : Fin 3 → ℝ}

/-- The point of `ℝ³` with another radial coordinate. -/
theorem beadMap_add_single (v : Fin 5 → ℝ) (t : ℝ) : beadMap (v + Pi.single 0 t) =
    beadMap v + (Real.exp (v 0 + t) - Real.exp (v 0)) •
      ![Real.exp (v 1) * upperRise (v 1) * v 2, Real.exp (v 1) * upperRise (v 1) * v 3, v 4] := by
  funext i
  fin_cases i <;> simp [beadMap, beadScale] <;> ring

/-- Vectors with small coordinates. -/
theorem abs_apply_lt_two (h₁ : z 0 ^ 2 + z 1 ^ 2 < 4) (h₂ : z 2 ^ 2 < 4) (i : Fin 3) :
    |z i| < 2 := by
  refine abs_lt_of_sq_lt_sq ?_ zero_le_two
  match i with
  | 0 => linarith [sq_nonneg (z 1)]
  | 1 => linarith [sq_nonneg (z 0)]
  | 2 => linarith

/-- The collapse near the centre of a gap. -/
theorem regionCollapse_add (hc : gapVector c = 0) (hz : ∀ i, |z i| < 2) :
    regionCollapse 1 (c + z) = c + ![(1 - coreWeight (z 0 ^ 2 + z 1 ^ 2)) * z 0,
      (1 - coreWeight (z 0 ^ 2 + z 1 ^ 2)) * z 1,
      (1 - coreWeight (z 0 ^ 2 + z 1 ^ 2) * coreWeight (z 2 ^ 2)) * z 2] := by
  have h : ∀ i, gapOffset ((c + z) i) = z i := congrFun (gapVector_add hc hz)
  rw [regionCollapse, coreDisplacement, h, h, h]
  funext i
  fin_cases i <;> simp <;> ring

/-- The points which the collapse takes near the centre of a gap. -/
theorem exists_add_eq_of_regionCollapse (hc : gapVector c = 0)
    (hq : ∀ i, |regionCollapse 1 q i - c i| < 1 / 2) :
    ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 < 1 / 2 ∧ z 2 ^ 2 < 1 / 2 ∧ c + z = q := by
  have h₁ := gapVector_add hc fun i => (hq i).trans (by norm_num)
  have h₂ : c + (fun i => regionCollapse 1 q i - c i) = regionCollapse 1 q :=
    funext fun i => add_sub_cancel _ _
  rw [h₂, gapVector_regionCollapse zero_le_one le_rfl] at h₁
  have hs (i : Fin 3) : (regionCollapse 1 q i - c i) ^ 2 < 1 / 4 := by
    have := sq_lt_sq' (neg_lt_of_abs_lt (hq i)) (lt_of_abs_lt (hq i))
    linarith
  have e₀ := congrFun h₁ 0
  have e₁ := congrFun h₁ 1
  have e₂ := congrFun h₁ 2
  simp only [one_mul, Matrix.cons_val] at e₀ e₁ e₂
  refine ⟨fun i => gapOffset (q i), ?_, ?_, funext fun i => ?_⟩
  · by_contra! h
    rw [coreWeight_of_le h, sub_zero, one_mul] at e₀ e₁
    have h₃ := hs 0
    have h₄ := hs 1
    rw [← e₀] at h₃
    rw [← e₁] at h₄
    linarith
  · by_contra! h
    rw [coreWeight_of_le h, mul_zero, sub_zero, one_mul] at e₂
    have h₃ := hs 2
    rw [← e₂] at h₃
    linarith
  · have h (i : Fin 3) : regionCollapse 1 q i = q i - coreDisplacement q i := by
      simp [regionCollapse]
    simp only [h, coreDisplacement, Pi.smul_apply, smul_eq_mul, Matrix.cons_val] at e₀ e₁ e₂
    rw [Pi.add_apply]
    match i with
    | 0 => linear_combination e₀
    | 1 => linear_combination e₁
    | 2 => linear_combination e₂

/-- The radial coordinate near the centre of a gap. -/
theorem cutPosition_add_zero (hc : gapVector c = 0) (h₁ : z 0 ^ 2 + z 1 ^ 2 < 5 / 8)
    (h₂ : z 2 ^ 2 < 17 / 32) : cutPosition (c + z) 0 = beadChart ((100 : ℝ) • z) 0 := by
  have hz := abs_apply_lt_two (z := z) (by linarith) (by linarith)
  have e : ![100 * z 0, 100 * z 1, coreHeight (z 2)] = (100 : ℝ) • z := by
    rw [coreHeight, heightWeight_eq_one h₂.le, one_mul, sub_self, zero_mul, add_zero]
    funext i
    fin_cases i <;> rfl
  rw [cutPosition, gapVector_add hc hz, offsetPosition_of_le h₁.le, coreChart, e]
  rfl

/-- The direction in which the radial coordinate grows. -/
theorem exists_fderiv_cutPosition_eq_one (hc : gapVector c = 0) (h₁ : z 0 ^ 2 + z 1 ^ 2 < 1 / 2)
    (h₂ : z 2 ^ 2 < 1 / 2) (h : -1 < cutPosition (c + z) 0) : ∃ κ : ℝ, 0 ≤ κ ∧
      fderiv ℝ cutPosition (c + z) ![κ * z 0, κ * z 1, z 2] 0 = 1 := by
  rw [cutPosition_add_zero hc (by linarith) (by linarith)] at h
  set v := beadChart ((100 : ℝ) • z)
  have hv : v ∈ beadSpace := beadChart_mem _
  have hm : beadMap v = (100 : ℝ) • z := beadMap_beadChart _
  set D : Fin 3 → ℝ := ![Real.exp (v 1) * upperRise (v 1) * v 2,
    Real.exp (v 1) * upperRise (v 1) * v 3, v 4]
  set γ : ℝ → Fin 3 → ℝ := fun t => c + (1 / 100 : ℝ) • beadMap (v + Pi.single 0 t) with hγ
  have hγ₀ : γ 0 = c + z := by
    simp only [hγ, Pi.single_zero, add_zero, hm, smul_smul]
    norm_num
  have hγ' : HasDerivAt γ ((1 / 100 : ℝ) • Real.exp (v 0) • D) 0 := by
    have h₃ : HasDerivAt (fun t => Real.exp (v 0 + t) - Real.exp (v 0)) (Real.exp (v 0)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (v 0)).exp).sub_const (Real.exp (v 0))
    simp only [hγ, beadMap_add_single]
    exact ((((h₃.smul_const D).const_add (beadMap v)).const_smul (1 / 100 : ℝ)).const_add c)
  have hev : ∀ᶠ t in 𝓝 0, cutPosition (γ t) 0 = v 0 + t := by
    have hm' : Continuous fun t => beadMap (v + Pi.single 0 t) :=
      contDiff_beadMap.continuous.comp
        (continuous_const.add (continuous_single (A := fun _ => ℝ) (0 : Fin 5)))
    have hζ : Continuous fun t => (1 / 100 : ℝ) • beadMap (v + Pi.single 0 t) :=
      (continuous_const_smul _).comp hm'
    have hS₁ : IsOpen {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 5 / 8} :=
      isOpen_lt (by fun_prop) continuous_const
    have hS₂ : IsOpen {y : Fin 3 → ℝ | y 2 ^ 2 < 17 / 32} :=
      isOpen_lt (by fun_prop) continuous_const
    have hζ₀ := hζ.tendsto' 0 z (add_left_cancel hγ₀)
    filter_upwards [lt_mem_nhds (show -1 - v 0 < 0 by linarith),
      hζ₀.eventually (hS₁.mem_nhds (show z 0 ^ 2 + z 1 ^ 2 < 5 / 8 by linarith)),
      hζ₀.eventually (hS₂.mem_nhds (show z 2 ^ 2 < 17 / 32 by linarith))] with t ht h₃ h₄
    have hvt : v + Pi.single 0 t ∈ beadSpace := by
      refine ⟨by simpa using hv.1, ?_⟩
      have := hv.2
      rw [lowerRise_eq_zero h.le] at this
      simpa [lowerRise_eq_zero (show -1 ≤ v 0 + t by linarith)] using this
    rw [cutPosition_add_zero hc h₃ h₄, smul_smul, show (100 : ℝ) * (1 / 100) = 1 by norm_num,
      one_smul, beadChart_beadMap hvt]
    simp
  have hd : HasDerivAt (fun t => cutPosition (γ t) 0)
      (fderiv ℝ cutPosition (c + z) ((1 / 100 : ℝ) • Real.exp (v 0) • D) 0) 0 := by
    have h₃ := (contDiff_cutPosition.differentiable (by simp)
      (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ'
    rw [hγ₀] at h₃
    exact hasDerivAt_pi.1 h₃ 0
  have h₄ := hd.unique (((hasDerivAt_id (0 : ℝ)).const_add (v 0)).congr_of_eventuallyEq hev)
  refine ⟨Real.exp (v 0) * Real.exp (v 1) * upperRise (v 1) / beadScale v, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
      (upperRise_nonneg _)) (beadScale_pos v).le
  · refine Eq.trans (congrArg (fderiv ℝ cutPosition (c + z) · 0) (funext fun i => ?_)) h₄
    have hs := (beadScale_pos v).ne'
    have e₀ : beadScale v * v 2 = 100 * z 0 := congrFun hm 0
    have e₁ : beadScale v * v 3 = 100 * z 1 := congrFun hm 1
    have e₂ : Real.exp (v 0) * v 4 = 100 * z 2 := congrFun hm 2
    match i with
    | 0 =>
      change _ / beadScale v * z 0 = 1 / 100 * (Real.exp (v 0) * (_ * v 2))
      field_simp
      linear_combination -upperRise (v 1) * e₀
    | 1 =>
      change _ / beadScale v * z 1 = 1 / 100 * (Real.exp (v 0) * (_ * v 3))
      field_simp
      linear_combination -upperRise (v 1) * e₁
    | 2 =>
      change z 2 = 1 / 100 * (Real.exp (v 0) * v 4)
      linear_combination -(1 / 100) * e₂

/-- The square of the distance of a collapsed point from the centre does not decrease when the
offsets grow. -/
theorem sum_regionCollapse_sq_le (hc : gapVector c = 0) {y : Fin 3 → ℝ} (hz : ∀ i, |z i| < 2)
    (hy : ∀ i, |y i| < 2) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h₀ : y 0 = a * z 0)
    (h₁ : y 1 = a * z 1) (h₂ : y 2 = b * z 2) :
    ∑ i, (regionCollapse 1 (c + z) i - c i) ^ 2 ≤ ∑ i, (regionCollapse 1 (c + y) i - c i) ^ 2 := by
  have hsq {a : ℝ} (ha : 1 ≤ a) (x : ℝ) : x ^ 2 ≤ (a * x) ^ 2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg x) (one_le_pow₀ ha)
  have hw := antitone_coreWeight (add_le_add (hsq ha (z 0)) (hsq ha (z 1)))
  have hv := antitone_coreWeight (hsq hb (z 2))
  have hmul {s s' a x : ℝ} (hs : s ≤ 1) (hs' : s' ≤ s) (ha : 1 ≤ a) :
      ((1 - s) * x) ^ 2 ≤ ((1 - s') * (a * x)) ^ 2 := by
    rw [← mul_assoc, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by nlinarith) 2) (sq_nonneg x)
  rw [regionCollapse_add hc hz, regionCollapse_add hc hy, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.add_apply, add_sub_cancel_left, h₀, h₁, h₂]
  obtain ⟨-, w₁⟩ := coreWeight_mem (z 0 ^ 2 + z 1 ^ 2)
  obtain ⟨w₀, -⟩ := coreWeight_mem (z 0 ^ 2 + z 1 ^ 2)
  obtain ⟨v₀, -⟩ := coreWeight_mem ((b * z 2) ^ 2)
  obtain ⟨u₀, u₁⟩ := coreWeight_mem (z 2 ^ 2)
  exact add_le_add (add_le_add (hmul w₁ hw ha) (hmul w₁ hw ha))
    (hmul (mul_le_one₀ w₁ u₀ u₁) (mul_le_mul hw hv v₀ w₀) hb)

/-- Along the radial direction the distance of the image from the centre does not decrease. -/
theorem sum_mul_fderiv_regionCollapse_nonneg (hc : gapVector c = 0)
    (h₁ : z 0 ^ 2 + z 1 ^ 2 < 1 / 2) (h₂ : z 2 ^ 2 < 1 / 2) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ ∑ i, (regionCollapse 1 (c + z) i - c i) *
      fderiv ℝ (regionCollapse 1) (c + z) ![κ * z 0, κ * z 1, z 2] i := by
  set ξ : Fin 3 → ℝ := ![κ * z 0, κ * z 1, z 2] with hξ
  have hz := abs_apply_lt_two (z := z) (by linarith) (by linarith)
  have hline : HasDerivAt (fun t : ℝ => c + (z + t • ξ)) ξ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add z).const_add c
  have hp : HasDerivAt (fun t : ℝ => regionCollapse 1 (c + (z + t • ξ)))
      (fderiv ℝ (regionCollapse 1) (c + z) ξ) 0 := by
    have hd : Differentiable ℝ (regionCollapse 1) := (contDiff_regionCollapse.comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h₃ := (hd (c + (z + (0 : ℝ) • ξ))).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [zero_smul, add_zero] at h₃
  have hF : HasDerivAt (fun t : ℝ => ∑ i, (regionCollapse 1 (c + (z + t • ξ)) i - c i) ^ 2)
      (∑ i, 2 * (regionCollapse 1 (c + z) i - c i) *
        fderiv ℝ (regionCollapse 1) (c + z) ξ i) 0 := by
    refine (HasDerivAt.fun_sum fun i _ =>
      ((hasDerivAt_pi.1 hp i).sub_const (c i)).fun_pow 2).congr_deriv ?_
    simp
  have hy : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, |(z + t • ξ) i| < 2 := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.eventually_all.2 fun i => ?_)
    have h₃ : Continuous fun t : ℝ => |(z + t • ξ) i| := by
      simp only [Pi.add_apply, Pi.smul_apply]
      fun_prop
    exact h₃.continuousAt.eventually_lt continuousAt_const (by simpa using hz i)
  have h₃ := ge_of_tendsto hF.tendsto_slope_zero_right (b := 0) (by
    filter_upwards [hy, self_mem_nhdsWithin] with t ht h₀
    have h₀ : 0 < t := h₀
    refine mul_nonneg (inv_pos.2 h₀).le (sub_nonneg.2 ?_)
    rw [zero_add, zero_smul, add_zero]
    refine sum_regionCollapse_sq_le hc hz ht (a := 1 + t * κ) (b := 1 + t) (by nlinarith)
      (by linarith) ?_ ?_ ?_
    · simp [hξ]
      ring
    · simp [hξ]
      ring
    · simp [hξ]
      ring)
  simp only [mul_assoc, ← Finset.mul_sum] at h₃
  linarith

/-- Near the centre of a gap some direction increases the radial coordinate, and along it the
distance of the image from the centre does not decrease.  On the lines of the core it is the
direction of the line. -/
theorem exists_radialVector (hc : gapVector c = 0) (hq : ∀ i, |regionCollapse 1 q i - c i| < 1 / 2)
    (h : 0 ≤ cutPosition q 0) : ∃ ξ : Fin 3 → ℝ,
      (gapOffset (q 0) = 0 → gapOffset (q 1) = 0 → ξ = ξ 2 • Pi.single 2 1) ∧
      fderiv ℝ cutPosition q ξ 0 = 1 ∧
      0 ≤ ∑ i, (regionCollapse 1 q i - c i) * fderiv ℝ (regionCollapse 1) q ξ i := by
  obtain ⟨z, h₁, h₂, rfl⟩ := exists_add_eq_of_regionCollapse hc hq
  obtain ⟨κ, hκ, h₃⟩ := exists_fderiv_cutPosition_eq_one hc h₁ h₂ (by linarith)
  refine ⟨_, fun e₀ e₁ => ?_, h₃, sum_mul_fderiv_regionCollapse_nonneg hc h₁ h₂ hκ⟩
  have hz := gapVector_add hc (abs_apply_lt_two (z := z) (by linarith) (by linarith))
  rw [← show gapOffset ((c + z) 0) = z 0 from congrFun hz 0, e₀,
    ← show gapOffset ((c + z) 1) = z 1 from congrFun hz 1, e₁]
  funext i
  fin_cases i <;> simp

variable {e : GapBead len} {j : Fin 3} {y : (gapDatum len).toShape.Graph j.castSucc l}

/-- **The radial vectors near a bead**: some vector increases the radial coordinate and does not
decrease the distance from the bead. -/
theorem exists_radial_mem_cutGraphs (hy : y ∈ cutGraphs len l j.castSucc)
    (hq : ∀ i, |y.1.1.2.1 i - beadPoint e i| < 1 / 2) : ∃ w : Fin 3 → ℝ,
      0 ≤ ∑ i, (y.1.1.2.1 i - beadPoint e i) * w i ∧ ∀ r : ℝ,
        ∃ y' : (gapDatum len).toShape.Graph j.castSucc l, y' ∈ cutGraphs len l j.castSucc ∧
          y'.1.1 = y.1.1 ∧ y'.1.2.1 0 = r ∧ y'.1.2.2 = r • w := by
  match j with
  | 0 =>
    obtain ⟨q, -, h₀, h₁, e₁, -, -⟩ := mem_cutGraphs_zero_iff.1 hy
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e₁
    rw [← e₂] at hq ⊢
    obtain ⟨ξ, -, hξ, hξ'⟩ := exists_radialVector (gapVector_beadPoint e) hq h₀
    refine ⟨_, hξ', fun r => ⟨((y.1.1, (extendZero 7 (fderiv ℝ cutPosition q (r • ξ)),
      fderiv ℝ (regionCollapse 1) q (r • ξ))), _), mem_cutGraphs_zero_iff.2
        ⟨q, r • ξ, h₀, h₁, Prod.ext e₁ e₂, rfl, rfl⟩, rfl, ?_, map_smul _ _ _⟩⟩
    change fderiv ℝ cutPosition q (r • ξ) 0 = r
    rw [map_smul, Pi.smul_apply, hξ, smul_eq_mul, mul_one]
  | 1 => exact hy.elim
  | 2 =>
    obtain ⟨v, t, -, ht, h₀, e₁, -, -⟩ := mem_cutGraphs_two_iff.1 hy
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e₁
    rw [← e₂] at hq ⊢
    obtain ⟨ξ, hξ₀, hξ, hξ'⟩ :=
      exists_radialVector (q := strandPoint v t) (gapVector_beadPoint e) hq h₀
    obtain ⟨o₀, o₁⟩ := gapOffset_strandPoint v t
    have hξ₀ := hξ₀ o₀ o₁
    have hd (r : ℝ) : (r * ξ 2) • deriv (strandCurve v) t =
        strandPart (r • fderiv ℝ cutPosition (strandPoint v t) ξ,
          r • fderiv ℝ (regionCollapse 1) (strandPoint v t) ξ) := by
      conv_rhs => rw [hξ₀, map_smul, map_smul, smul_smul, smul_smul]
      rw [(hasDerivAt_strandCurve v t).deriv, ← map_smul]
      rfl
    refine ⟨fderiv ℝ (regionCollapse 1) (strandPoint v t) ξ, hξ', fun r =>
      ⟨((y.1.1, (extendZero 7 ((r * ξ 2) • deriv (strandCurve v) t).1,
        ((r * ξ 2) • deriv (strandCurve v) t).2)), _), mem_cutGraphs_two_iff.2
          ⟨v, t, r * ξ 2, ht, h₀, Prod.ext e₁ e₂, rfl, rfl⟩, rfl, ?_, congrArg Prod.snd (hd r)⟩⟩
    change ((r * ξ 2) • deriv (strandCurve v) t).1 0 = r
    rw [hd]
    change r * fderiv ℝ cutPosition (strandPoint v t) ξ 0 = r
    rw [hξ, mul_one]

end Supplements
