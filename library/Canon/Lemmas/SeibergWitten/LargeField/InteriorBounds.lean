/-
Bounds of a solution over an open set of the cylinder.
-/
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBeta
import Canon.Lemmas.SeibergWitten.LargeField.InteriorCurvature
import Canon.Lemmas.SeibergWitten.LargeField.PathOn
import Canon.Lemmas.SeibergWitten.LargeField.VortexChart

/-!
# Bounds inside an open set

A solution with the perturbation `r v - b` over an open set, for large `r`, has the expected size on
compact subsets if its mass is bounded.  Nothing is asked of the path over the rest of the manifold,
and the constant is the same for a compact family of structures.

## Main results

* `SeibergWitten.LargeField.exists_isBoundedPathAt_inside`: the bounds inside a compact set.
* `SeibergWitten.LargeField.exists_isBoundedPathAt_of_isPathOn`: the bounds for the solutions over
  an open set.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)

include hE hdir hn hM hv hv1 hb in
/-- **Bounds inside a compact set**: a solution near the points of a compact set with bounded mass
has the expected size inside, with one constant for a compact family of structures. -/
theorem exists_isBoundedPathAt_inside {A B : Set (ℝ × Y)} (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) (E : ℝ) : ∃ κ, 1 ≤ κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ z,
    (∀ p ∈ B, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) → (∀ p ∈ B, ‖(z p.1).2 p.2‖ ≤ 2) →
    ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume (e w))) ≤
      E * r ^ 2 →
    ∫ p in B, r * |1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2|
      ∂(volume.prod (frameVolume (e w))) ≤ E →
    ∀ p ∈ A, IsBoundedPathAt (he w) (u w) (v w) (b w) κ r z p.1 p.2 := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨B₁, hB₁, hAB₁, hBB₁⟩ := exists_compact_between hA isOpen_interior hAB
  obtain ⟨B₂, hB₂, hBB₂, hBi₂⟩ := exists_compact_between hB₁ isOpen_interior hBB₁
  obtain ⟨B₃, hB₃, hBB₃, hBi₃⟩ := exists_compact_between hB₂ isOpen_interior hBi₂
  obtain ⟨l, hl, h₁⟩ := exists_norm_sq_spinor_le_inside (he := he) hE hdir hn hM hv hv1 hb
    isOpen_interior hB₃ hBi₃
  obtain ⟨q, hq, h₂⟩ := exists_mul_norm_sq_betaPath_le_inside (he := he) hE hdir hn hM hv hv1 hb
    isOpen_interior hB₃ hBi₃
  obtain ⟨D, hD, h₃⟩ := exists_curvatureExcess_le_mul_inside (he := he) hE hdir hn hM hv hv1 hb
    hB₃ hB₂ hBB₃ E
  obtain ⟨c, hc, hbc⟩ := exists_norm_le_of_isCompact hM (f := fun _ : Unit => b) fun _ => hb
  obtain ⟨G, hG, h₄⟩ := exists_gradientNorm_sq_le_inside (he := he) hE hdir hn hM hv hv1 hb
    isOpen_interior hB₁ hBB₂ (by positivity : 0 ≤ D + 5 + c)
  obtain ⟨G', hG', h₅⟩ := exists_gradientNorm_sq_betaPath_le_inside (he := he) hE hdir hn hM hv hv1
    hb isOpen_interior hA hAB₁ (by positivity : 0 ≤ D + 5 + c) (by positivity : 0 ≤ 2 * q) hG.le
  obtain ⟨X, hX, h₆⟩ := exists_curvatureExcess_le_sqrt_inside (he := he) hE hdir hn hM hv hv1 hb
    hB₂ hA (hAB₁.trans (interior_subset.trans hBB₂)) (by positivity : 0 ≤ l + 2 * q) hD.le E
  obtain ⟨P, hP, h₇⟩ := exists_gradientNorm_parts_le (he := he) hE hdir hn hM hv hv1
  refine ⟨l + 2 * q + D + (G + 2 * P + 1) + (G' + 1) + (X + 1), by linarith,
    fun w hw r hr z hz hφ hE' hI p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have := isLocallyFiniteMeasure_frameVolume (he w)
  have hB1 : B₁ ⊆ interior B₂ := hBB₂
  have hB2 : B₂ ⊆ interior B₃ := hBB₃
  have i3 : B₃ ⊆ B := hBi₃.trans interior_subset
  have i2 : B₂ ⊆ B₃ := hB2.trans interior_subset
  have i1 : B₁ ⊆ B₂ := hB1.trans interior_subset
  have hpB₁ : p ∈ B₁ := interior_subset (hAB₁ hp)
  have hzs := (hz p (i3 (i2 (i1 hpB₁)))).smooth
  have hlr : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hqr : q / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have k1 := h₁ w hw r hr1 z (fun x hx => hz x (interior_subset hx))
    fun x hx => hφ x (interior_subset hx)
  have k1' (x : ℝ × Y) (hx : x ∈ B₃) : ‖(z x.1).2 x.2‖ ^ 2 ≤ 2 := by linarith [k1 x hx]
  have k2 (x : ℝ × Y) (hx : x ∈ B₃) :
      r * ‖betaPath (he w) (u w) (v w) z x.1 x.2‖ ^ 2 ≤ 2 * q := by
    refine (h₂ w hw r (by linarith) z (fun x hx => hz x (interior_subset hx))
      (fun x hx => hφ x (interior_subset hx)) x hx).trans ?_
    have h3 : q * (1 - ‖alphaPath (he w) (u w) (v w) z x.1 x.2‖ ^ 2 + q / r) ≤ q * 2 := by
      gcongr
      linarith [sq_nonneg ‖alphaPath (he w) (u w) (v w) z x.1 x.2‖]
    linarith
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hzs.1
  have hd : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
    continuous_finsetSum _ fun k _ => (ha.clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous.pow 2
  have hm : Continuous fun p : ℝ × Y => r * |1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2| :=
    continuous_const.mul (continuous_const.sub (isSmoothFunctionFamily_norm_sq
      (isSmoothFunctionFamily_alphaPath (he := he w) (u := u w) (hdir w) (hv.contMDiff w)
        hzs)).continuous).abs
  have k3 := h₃ w hw r (by linarith) z (fun x hx => hz x (i3 hx)) k1'
    ((setIntegral_mono_set (hd.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => Finset.sum_nonneg fun k _ => sq_nonneg _) i3.eventuallyLE).trans hE')
  have k4 (x : ℝ × Y) (hx : x ∈ B₂) (k : Fin 3) :
      |MonopoleFloer.starCurvature (he w) (u w) (z x.1).1 x.2 k| ≤ (D + 5 + c) * r := by
    have h3 := abs_starCurvature_le_of_curvatureExcess (hn w) (hv1 w) hr1 (hz x (i3 (i2 hx))) k
    have h4 := mul_le_mul_of_nonneg_left (k1' x (i2 hx)) hr0.le
    have h5 : c ≤ c * r := le_mul_of_one_le_right hc hr1
    linarith [k3 x hx, hbc () w hw x.2]
  have k5 := h₄ w hw r hr1 z (fun x hx => hz x (i3 (i2 (interior_subset hx))))
    (fun x hx => k1' x (i2 (interior_subset hx))) fun x hx => k4 x (interior_subset hx)
  have k6 := h₅ w hw r hr1 z (fun x hx => hz x (i3 (i2 (i1 (interior_subset hx)))))
    (fun x hx => k1' x (i2 (i1 (interior_subset hx))))
    (fun x hx => k2 x (i2 (i1 (interior_subset hx)))) (fun x hx => k5 x (interior_subset hx))
    (fun x hx => k4 x (i1 (interior_subset hx))) p hp
  have k7 := h₆ w hw r (by linarith) z (fun x hx => hz x (i3 (i2 hx)))
    (fun x hx => (k1 x (i2 hx)).trans (by gcongr; linarith))
    (fun x hx => (k2 x (i2 hx)).trans (by linarith)) k3
    ((setIntegral_mono_set (hm.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => by positivity) (i2.trans i3).eventuallyLE).trans hI) p hp
  have hp₃ := i2 (i1 hpB₁)
  have hq1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  refine ⟨hz p (i3 hp₃), ?_, ?_, ?_, ?_, ?_⟩
  · refine (k1 p hp₃).trans ?_
    gcongr
    linarith
  · linarith [k2 p hp₃]
  · refine (h₇ w hw z hzs p.1 p.2).1.trans ?_
    have h3 : gradientNorm (he w) (u w) (fun t => (z t).1) (fun t => (z t).2) p.1 p.2 ≤
        (G + 1) * √r := by
      refine abs_le_of_sq_le_sq' ((k5 p hpB₁).trans ?_) (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hr0.le]
      gcongr
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left (hφ p (i3 hp₃)) hP
    have h5 : P * 2 ≤ P * 2 * √r := le_mul_of_one_le_right (by positivity) hq1
    have h6 : 0 ≤ (l + 2 * q + D + (G' + 1) + (X + 1)) * √r := by positivity
    linarith
  · refine (abs_le_of_sq_le_sq' (k6.trans ?_) (by positivity : 0 ≤ G' + 1)).2.trans (by linarith)
    nlinarith
  · have h3 : ‖imQ (antiSelfDual (he w) (u w) (fun t => (z t).1) p.1 p.2)‖ ≤ smoothNorm
        (fun t y => imQ (antiSelfDual (he w) (u w) (fun t => (z t).1) t y)) p.1 p.2 :=
      Real.le_sqrt_of_sq_le (by linarith)
    rw [curvatureExcess] at k7
    have h4 : 0 ≤ 2 * r * ‖betaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 := by positivity
    have h5 : 0 ≤ √r * ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 := by positivity
    have h6 : 0 ≤ (l + 2 * q + D + (G + 2 * P + 1) + (G' + 1)) * √r := by positivity
    linarith

/-- The integral over a subset of a product is at most the iterated integral. -/
theorem setIntegral_le_integral_integral {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g : ℝ → Y → ℝ}
    (hg : Continuous fun p : ℝ × Y => g p.1 p.2) (hg0 : ∀ t y, 0 ≤ g t y) {S : ℝ} (hS : 0 ≤ S)
    {U : Set Y} {B : Set (ℝ × Y)} (hB : B ⊆ Ioc (-S) S ×ˢ U) :
    ∫ p in B, g p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
      ∫ t in (-S)..S, ∫ y in U, g t y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : IntegrableOn (fun p : ℝ × Y => g p.1 p.2) (Ioc (-S) S ×ˢ U)
      (volume.prod (frameVolume e)) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self (subset_univ U))
  refine (setIntegral_mono_set h1 (.of_forall fun p => hg0 p.1 p.2) hB.eventuallyLE).trans ?_
  rw [setIntegral_prod _ h1, intervalIntegral.integral_of_le (by linarith)]

include hE hdir hn hM hv hv1 hb in
/-- **Bounds inside an open set**: a solution over an open set with bounded mass has the expected
size on compact subsets, with one constant for a compact family of structures. -/
theorem exists_isBoundedPathAt_of_isPathOn {U K : Set Y} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (D : ℝ) {S S' : ℝ} (hS : S' < S) : ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ r, C ≤ r → ∀ z,
      IsPathOn (he w) (u w) (v w) (b w) r D S U z → mass (he w) (u w) (v w) r z S U ≤ D →
        ∀ t, |t| ≤ S' → ∀ y ∈ K, IsBoundedPathAt (he w) (u w) (v w) (b w) C r z t y := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨B, hB, hAB, hBO⟩ := exists_compact_between (isCompact_Icc.prod hK)
    (isOpen_Ioo.prod hU) (prod_mono (Icc_subset_Ioo (neg_lt_neg hS) hS) hKU)
  obtain ⟨κ, hκ, h⟩ := exists_isBoundedPathAt_inside (he := he) hE hdir hn hM hv hv1 hb hB
    (isCompact_Icc.prod hK) hAB |D|
  refine ⟨κ, by linarith, fun w hw r hr z hz hm t ht y hy => ?_⟩
  have hr1 : 1 ≤ r := hκ.trans hr
  have hS0 : 0 ≤ S := ((abs_nonneg t).trans ht).trans hS.le
  have hBO' : B ⊆ Ioc (-S) S ×ˢ U := hBO.trans (prod_mono Ioo_subset_Ioc_self subset_rfl)
  have hp : (t, y) ∈ Icc (-S') S' ×ˢ K := ⟨abs_le.1 ht, hy⟩
  have hz' (p : ℝ × Y) (hp : p ∈ B) := hz.isPathAt p.1 (abs_lt.2 (hBO hp).1) p.2 (hBO hp).2
  have hzs := (hz' _ (interior_subset (hAB hp))).smooth
  refine h w hw r hr z hz' (fun p hp => hz.norm_le p.1 (abs_lt.2 (hBO hp).1) p.2 (hBO hp).2)
    ?_ ?_ (t, y) hp
  · have ha : IsSmoothFunctionFamily fun t => (z t).1 := hzs.1
    have hφ : IsSmoothFunctionFamily fun t => (z t).2 := hzs.2
    have h1 (k : Fin 3) : Continuous fun p : ℝ × Y => deriv (fun s => (z s).1 p.2 k) p.1 :=
      (ha.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous
    have h2 : Continuous fun p : ℝ × Y => ‖imQ fun k => deriv (fun s => (z s).1 p.2 k) p.1‖ ^ 2 +
        r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2 :=
      ((imQCLM.continuous.comp (continuous_pi h1)).norm.pow 2).add
        (continuous_const.mul (hφ.deriv.continuous.norm.pow 2))
    have := isLocallyFiniteMeasure_frameVolume (he w)
    have h3 : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
      continuous_finsetSum _ fun k _ => (h1 k).pow 2
    refine (setIntegral_mono_on (h3.continuousOn.integrableOn_compact hB)
      (h2.continuousOn.integrableOn_compact hB) hB.measurableSet fun p _ => ?_).trans
        ((setIntegral_le_integral_integral (he w) h2 (fun t y => by positivity) hS0 hBO').trans
          (hz.integral_le.trans ?_))
    · rw [← real_inner_self_eq_norm_sq, inner_imQ]
      simp only [← sq]
      exact le_add_of_nonneg_right (by positivity)
    · have h4 : |D| * r ≤ |D| * r ^ 2 := by
        gcongr
        exact le_self_pow₀ hr1 two_ne_zero
      exact (mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith)).trans h4
  · have h1 : Continuous fun p : ℝ × Y =>
        r * |1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2| :=
      continuous_const.mul (continuous_const.sub (isSmoothFunctionFamily_norm_sq
        (isSmoothFunctionFamily_alphaPath (he := he w) (u := u w) (hdir w) (hv.contMDiff w)
          hzs)).continuous).abs
    exact (setIntegral_le_integral_integral (he w) h1 (fun t y => by positivity) hS0 hBO').trans
      (hm.trans (le_abs_self D))

end SeibergWitten.LargeField
