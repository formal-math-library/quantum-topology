/-
Variations near the ends of the wide strip of a holomorphic curve.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EndSolutions
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.WideEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.WideStart

/-!
# Variations near the ends of a wide strip

Near the ends of the wide strip of a holomorphic curve variations are bounded by the linearised
equations and by their size behind the barriers. There the walls are high and do not depend on the
time. So the linearised equation of the curve has approximate solutions, up to functions near the
ends and functions before the barriers. With the modes of these solutions the size behind the
barriers is bounded by the linearised equations and by the products with functions before the
barriers.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.exists_hasEndBound`: the bound.
-/

open Complex FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

/-- Functions near the curve that are constant on normal discs depend on the values at the curve. -/
private theorem spread_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hd : IsRetraction e σ d foot R) {η η' : ℝ → Y → ℍ[ℝ]}
    (h : ∀ t y, σ t y = 0 → η t y = η' t y) : spread σ d foot η = spread σ d foot η' := by
  funext t y
  rcases lt_or_ge ‖σ t y‖ d with h1 | h1
  · rw [spread, spread, h _ _ (hd.eq_zero (t, y) h1)]
  · have h2 : 2 - 3 * ‖σ t y‖ / d ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hd.pos]
      linarith [hd.pos]
    rw [spread, spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos h2, zero_smul, zero_smul]

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g n : ℕ} {K K' K₂ κ A η Λ r ℓ α β h κ₀ : ℝ} {f : ℂ → ℝ}
  {p p' p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {b ψ : ℝ → Y → ℝ} {Z₀ : Set (ℝ × Y)}
  {G : Fin n → ℝ → ℝ → Y → SpinorPair}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- The linearised equation of the curve for functions behind the barriers. -/
private theorem HasEnds.operator_eq (hE : X.HasEnds he u K η Λ r p' q' b ψ Start)
    (hX : X.IsWide he u K' κ A r ℓ α β h p q q')
    (hp : ∀ j, p' j false ≤ p j false ∧ p j true ≤ p' j true) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, ContDiff ℝ ∞ fun z => a z j) (hs : ∀ j, tsupport (fun z => a z j) ⊆
      re ⁻¹' (Ioo (q' j false) (p' j false) ∪ Ioo (p' j true) (q' j true))) (z : ℂ) :
    X.operator a z = .toLp 2 fun j => fderiv ℝ (fun z => a z j) z I -
      I * fderiv ℝ (fun z => a z j) z 1 + I * (X.m j (z.re, 0) * conj (a z j)) := by
  have h1 : ContDiff ℝ ∞ a := contDiff_piLp' 2 ha
  have h2 (x : ℂ) (j : Fin g) : fderiv ℝ a z x j = fderiv ℝ (fun z => a z j) z x := by
    let L : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ :=
      (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ).restrictScalars ℝ
    have k1 : HasFDerivAt (fun z => a z j) (L ∘L fderiv ℝ a z) z :=
      L.hasFDerivAt.comp z (h1.differentiable (by simp) z).hasFDerivAt
    rw [k1.fderiv]
    rfl
  have h3 (j : Fin g) (hz : z ∉ tsupport fun z => a z j) :
      a z j = 0 ∧ fderiv ℝ (fun z => a z j) z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (f := fun z => a z j) hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hop : X.operator a z = -(I • fderiv ℝ a z 1) + X.A z (fderiv ℝ a z I) + X.C z (a z) := rfl
  rw [hop]
  ext j
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, h2, smul_eq_mul]
  by_cases h4 : z.re ∈ Icc (0 : ℝ) 1
  · have h5 (j) : z ∉ tsupport fun z => a z j := fun h5 => by
      rcases hs j h5 with h6 | h6
      · linarith [h4.1, h6.2, (hp j).1, (hX.hasBarriers.left j).2.2.2]
      · linarith [h4.2, h6.1, (hp j).2, (hX.hasBarriers.right j).1]
    have h6 : fderiv ℝ a z I = 0 := PiLp.ext fun j => (h2 I j).trans (by simp [(h3 j (h5 j)).2])
    have h7 : a z = 0 := PiLp.ext fun j => (h3 j (h5 j)).1
    simp [h6, h7, h3 j (h5 j)]
  · obtain ⟨k1, -, k3⟩ := hX.isWideLift.norm_layer_le h4 j (fderiv ℝ a z I)
    obtain ⟨-, k5, k6⟩ := hX.isWideLift.norm_layer_le h4 j (a z)
    rw [PiLp.sub_apply, h2] at k1 k3
    simp only [PiLp.sub_apply, wallField_apply, wallMap_apply] at k5 k6
    by_cases h5 : z ∈ tsupport fun z => a z j
    · have h6 : z.re ∉ Icc (p j false) (p j true) ∧ X.m j (z.re, z.im) = X.m j (z.re, 0) ∧
          X.c j (z.re, z.im) = 0 := by
        rcases hs j h5 with h6 | h6
        · have h7 := hE.left (Ioo_subset_Icc_self h6) z.im
          exact ⟨fun h8 => by linarith [h8.1, h6.2, (hp j).1], h7.1, h7.2.2⟩
        · have h7 := hE.right (Ioo_subset_Icc_self h6) z.im
          exact ⟨fun h8 => by linarith [h8.2, h6.1, (hp j).2], h7.1, h7.2.2⟩
      rw [sub_eq_zero.1 (k3 h6.1).1, sub_eq_zero.1 (k6 h6.1).2, h6.2.1, h6.2.2]
      simp
      ring
    · simp only [(h3 j h5).1, (h3 j h5).2, zero_apply, norm_zero, zero_div, mul_zero,
        norm_le_zero_iff, sub_eq_zero] at k1 k5
      rw [k1, k5]
      simp [h3 j h5]

variable [T2Space Y] [CompactSpace Y]

/-- The modes of the second type of functions on the strip that nearly add up. -/
private theorem IsWide.exists_abs_integral_comode_sub_le
    (hX : X.IsWide he u K' κ A r ℓ α β h p q q') (hr : 0 ≤ r) (hf : IsProfile κ₀ f)
    (hκ₀ : 0 < κ₀) : ∃ C, 0 ≤ C ∧ ∀ (ρ : ℝ) (V : ℝ → Y → SpinorPair) (x : ℝ → Y → ℍ[ℝ])
      (a c k k' : ℂ → EuclideanSpace ℂ (Fin g)), 1 ≤ ρ → IsTestField univ V → IsTestField univ x →
      IsTestField X.region (spread X.σ X.d X.foot x) →
      (∀ t y, X.σ t y = 0 → X.L' (t, y) (c (X.π (t, y))) = x t y) → Continuous c →
      HasCompactSupport c → (∀ j, tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => k z j) →
      (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => k' z j) →
        |(∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ (X.operator a) p.1 p.2⟫
              ∂(volume.prod (frameVolume e))) -
            ((∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ₀ f X.σ X.d X.foot x ρ p.1 p.2⟫
                ∂(volume.prod (frameVolume e))) +
              (∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ k p.1 p.2⟫
                ∂(volume.prod (frameVolume e))) +
              ∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ k' p.1 p.2⟫
                ∂(volume.prod (frameVolume e)))| ≤
          C * pathMean e V * √(∫ z, ‖X.operator a z - (c z + k z + k' z)‖ ^ 2) := by
  have hS := hX.isCurveSetting_region
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨C, hC, h1⟩ := hS.exists_pathMean_unitMode_le hf hκ₀
  obtain ⟨K'', hL⟩ := hX.isWideLift.exists_isStripLift
  refine ⟨C * √|K'|, by positivity,
    fun ρ V x a c k k' hρ hV hx hxΩ hcx hc hcs hcW ha hk hk' => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  obtain ⟨η, w, -, hw, -, hwa, -⟩ := hL.exists_field a ha
  obtain ⟨w₀, hw₀, hwΩ₀, -, hwk, e₀⟩ := hX.exists_comode_eq hk
  obtain ⟨w₁, hw₁, hwΩ₁, -, hwk', e₁⟩ := hX.exists_comode_eq hk'
  have hwΩ : IsTestField X.region (spread X.σ X.d X.foot w) :=
    hX.isTestField_spread hw ha fun t y h0 h2 => by_contra fun h3 => h2 (by
      rw [(hwa t y h0).2.1]
      simp [planeOperator, fderiv_of_notMem_tsupport ℝ h3, image_eq_zero_of_notMem_tsupport h3])
  have e₂ : X.comode he u κ₀ f ρ (X.operator a) = unitComode he u κ₀ f X.σ X.d X.foot w ρ :=
    funext₂ fun t y => by
      rw [comode, unitComode, unitComode,
        spread_congr hX.isCurveSetting.isRetraction fun t y h0 => (hwa t y h0).2.1]
      rfl
  obtain ⟨v, hv⟩ : ∃ v : ℝ → Y → ℍ[ℝ], v = fun t y => w t y - x t y - w₀ t y - w₁ t y := ⟨_, rfl⟩
  have e₃ (t : ℝ) (y : Y) : spread X.σ X.d X.foot v t y = spread X.σ X.d X.foot w t y -
      spread X.σ X.d X.foot x t y - spread X.σ X.d X.foot w₀ t y -
        spread X.σ X.d X.foot w₁ t y := by
    simp only [hv, spread, smul_sub]
  have hvt : IsTestField univ v := hv ▸ ((hw.sub hx).sub hw₀).sub hw₁
  have hvΩ : IsTestField X.region (spread X.σ X.d X.foot v) := by
    simpa only [← e₃] using ((hwΩ.sub hxΩ).sub hwΩ₀).sub hwΩ₁
  have hM {w : ℝ → Y → ℍ[ℝ]} (hwΩ : IsTestField X.region (spread X.σ X.d X.foot w)) :
      IsCompactPath (unitComode he u κ₀ f X.σ X.d X.foot w ρ) := by
    have h2 := isTestField_comode (κ := κ₀) (ρ := ρ) (he := he) hf hρ0 hn hn1 hS.contMDiff
      hS.dotProduct_self hX.isTransverseSection.contMDiff hX.isTransverseSection.imQ_mul hwΩ
    exact (IsTestField.smul ⟨h2.1, h2.2.1, subset_univ _⟩ _).isCompactPath
  have e₄ (t : ℝ) (y : Y) : unitComode he u κ₀ f X.σ X.d X.foot w ρ t y =
      unitComode he u κ₀ f X.σ X.d X.foot v ρ t y + (unitComode he u κ₀ f X.σ X.d X.foot x ρ t y +
        unitComode he u κ₀ f X.σ X.d X.foot w₀ ρ t y +
          unitComode he u κ₀ f X.σ X.d X.foot w₁ ρ t y) := by
    obtain ⟨_, T, hT⟩ := exists_linearMap_modes he u X.v κ₀ f X.σ X.d X.foot ρ t y
    rw [(hT w).2, (hT v).2, (hT x).2, (hT w₀).2, (hT w₁).2, e₃]
    simp only [map_sub]
    abel
  have hx' := hM hxΩ
  have hw₀' := hM hwΩ₀
  have hw₁' := hM hwΩ₁
  have hv' := hM hvΩ
  have h2 : (∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ₀ f X.σ X.d X.foot w ρ p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) -
      ((∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ₀ f X.σ X.d X.foot x ρ p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) +
        (∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ₀ f X.σ X.d X.foot w₀ ρ p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) +
        ∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ₀ f X.σ X.d X.foot w₁ ρ p.1 p.2⟫
          ∂(volume.prod (frameVolume e))) =
      ∫ p : ℝ × Y, ⟪V p.1 p.2, unitComode he u κ₀ f X.σ X.d X.foot v ρ p.1 p.2⟫
          ∂(volume.prod (frameVolume e)) := by
    have hadd {k l : ℝ → Y → SpinorPair} (hk : IsCompactPath k) (hl : IsCompactPath l) :
        ∫ p : ℝ × Y, ⟪V p.1 p.2, k p.1 p.2 + l p.1 p.2⟫ ∂(volume.prod (frameVolume e)) =
          (∫ p : ℝ × Y, ⟪V p.1 p.2, k p.1 p.2⟫ ∂(volume.prod (frameVolume e))) +
            ∫ p : ℝ × Y, ⟪V p.1 p.2, l p.1 p.2⟫ ∂(volume.prod (frameVolume e)) := by
      simp only [inner_add_right]
      exact integral_add (hV.isCompactPath.integrable_inner he hk)
        (hV.isCompactPath.integrable_inner he hl)
    simp only [e₄]
    rw [hadd hv' ((hx'.add hw₀').add hw₁'), hadd (hx'.add hw₀') hw₁', hadd hx' hw₀']
    ring
  rw [e₂, e₀, e₁, h2]
  refine (hV.isCompactPath.abs_integral_inner_le he hv').trans ?_
  obtain ⟨k1, k2, k3⟩ := hX.continuous_operator hr ha
  have k4 := hX.isWideLift.curveIntegral_value_le
    (a := fun z => X.operator a z - (c z + k z + k' z))
    (k1.sub ((hc.add (contDiff_of_isPlaneTest hk).continuous).add
      (contDiff_of_isPlaneTest hk').continuous)) (k2.sub ((hcs.add
        (hasCompactSupport_of_isPlaneTest hk)).add (hasCompactSupport_of_isPlaneTest hk')))
    fun j => (tsupport_sub (fun z => X.operator a z j) fun z => c z j + k z j + k' z j).trans
      (union_subset (k3 j) ((tsupport_add (fun z => c z j + k z j) fun z => k' z j).trans
        (union_subset ((tsupport_add (fun z => c z j) fun z => k z j).trans
          (union_subset (hcW j) (hk j).tsupport_subset)) (hk' j).tsupport_subset)))
  rw [← hS.curveIntegral_congr (f := fun t y => ‖v t y‖ ^ 2) fun t y h0 => by
    rw [hv]
    simp only [(hwa t y h0).2.1, ← hcx t y h0, hwk t y h0, hwk' t y h0, map_sub, map_add, sub_sub,
      add_assoc]
    rfl] at k4
  have k5 := (h1 ρ 0 v 0 hρ le_rfl hvt hvΩ (by simp) _ (.inr rfl)).1
  have k6 := k4.trans (mul_le_mul_of_nonneg_right (le_abs_self K')
    (integral_nonneg fun _ => sq_nonneg _))
  have k7 := Real.sqrt_le_sqrt k6
  rw [Real.sqrt_mul (abs_nonneg _)] at k7
  calc _ ≤ pathMean e V * (C * (√|K'| * √(∫ z, ‖X.operator a z - (c z + k z + k' z)‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (k5.trans (mul_le_mul_of_nonneg_left k7 hC)) (pathMean_nonneg _)
    _ = _ := by ring

/-- The products of variations with the modes of functions near the ends of the strip. -/
private theorem HasEnds.exists_abs_integral_comode_le (hE : X.HasEnds he u K η Λ r p' q' b ψ Start)
    (hX : X.IsWide he u K' κ A r ℓ α β h p q q') (hf : IsProfile κ₀ f) (hκ₀ : 0 < κ₀) : ∃ ρ₀ : ℝ,
    ∀ (ρ : ℝ) (V : ℝ → Y → SpinorPair) (k : ℂ → EuclideanSpace ℂ (Fin g)), ρ₀ ≤ ρ →
      IsTestField univ V → (∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => k z j) →
      (∀ j z, k z j ≠ 0 → z.re ∉ Icc (q' j false + r) (q' j true - r)) →
        |∫ p : ℝ × Y, ⟪V p.1 p.2, X.comode he u κ₀ f ρ k p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
          pathMean e (fun t y => b t y • V t y) * √(2 * (K / Λ * ∫ z, ‖k z‖ ^ 2)) := by
  have hS := hX.isCurveSetting_region
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  obtain ⟨C, hC, h1⟩ := hS.exists_abs_pathMean_unitMode_sub_le hf hκ₀
  refine ⟨max 1 C, fun ρ V k hρ hV hk h0 => ?_⟩
  obtain ⟨hρ1, hρC⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hd := hS.isRetraction.pos
  obtain ⟨w, hw, hwΩ, hwc, hwk, e₀⟩ := hX.exists_comode_eq hk
  have hM : IsCompactPath (X.comode he u κ₀ f ρ k) := by
    have h2 := isTestField_comode (κ := κ₀) (ρ := ρ) (he := he) hf hρ0 hn hn1 hS.contMDiff
      hS.dotProduct_self hX.isTransverseSection.contMDiff hX.isTransverseSection.imQ_mul hwΩ
    rw [e₀]
    exact (IsTestField.smul ⟨h2.1, h2.2.1, subset_univ _⟩ _).isCompactPath
  have hbV : IsCompactPath fun t y => b t y • V t y :=
    hV.isCompactPath.of_eq_zero (hE.hasBoundedDerivs.contMDiff.continuous.smul hV.isCompactPath.1)
      fun t y h => by rw [h, smul_zero]
  have h2 (t : ℝ) (y : Y) : ⟪V t y, X.comode he u κ₀ f ρ k t y⟫ =
      ⟪b t y • V t y, X.comode he u κ₀ f ρ k t y⟫ := by
    by_cases h3 : b t y = 1
    · rw [h3, one_smul]
    · have h4 : spread X.σ X.d X.foot (fun t y => X.L' (t, y) (k (X.π (t, y)))) t y = 0 := by
        rw [spread]
        rcases lt_or_ge ‖X.σ t y‖ X.d with h4 | h4
        · exact (congrArg _ (hE.apply_eq_zero h4 h3 fun j h5 => by_contra fun h6 =>
            h0 j _ h6 h5)).trans (smul_zero _)
        · rw [tubeCutoff_eq_zero hd (by linarith), zero_smul]
      obtain ⟨_, T, hT⟩ := exists_linearMap_modes he u X.v κ₀ f X.σ X.d X.foot ρ t y
      rw [comode, (hT _).2, h4, map_zero, inner_zero_right, inner_zero_right]
  simp only [h2]
  refine (hbV.abs_integral_inner_le he hM).trans (mul_le_mul_of_nonneg_left
    (Real.le_sqrt_of_sq_le ?_) (pathMean_nonneg _))
  have h3 := le_of_abs_le ((h1 ρ w hρ1 hw hwΩ).2 hwc)
  have h4 := curveIntegral_norm_sq_nonneg hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hw hwΩ
  have h5 := mul_le_mul_of_nonneg_right ((div_le_one hρ0).2 hρC) h4
  have h6 := hE.curveIntegral_le (contDiff_of_isPlaneTest hk).continuous
    (hasCompactSupport_of_isPlaneTest hk) fun j => subset_sdiff.2 ⟨(hk j).tsupport_subset, ?_⟩
  · rw [hS.curveIntegral_congr (f := fun t y => ‖w t y‖ ^ 2) fun t y h0 => by rw [hwk t y h0]]
      at h3 h4 h5
    rw [e₀]
    linarith
  · exact disjoint_left.2 fun z hz => closure_minimal (fun z hz h7 => h0 j z hz
      (Ioo_subset_Icc_self h7)) (isOpen_Ioo.preimage continuous_re).isClosed_compl hz

omit [T2Space Y] [CompactSpace Y] in
/-- Functions behind the barriers are functions on the strip. -/
private theorem IsWide.tsupport_subset (hX : X.IsWide he u K' κ A r ℓ α β h p q q') (hr : 0 < r)
    (hZ : ∀ z ∈ X.Z, z.re ∈ Ioo (0 : ℝ) 1)
    (hp : ∀ j, p' j false ≤ p j false ∧ p j true ≤ p' j true) {j : Fin g} {c : ℂ → ℂ}
    (hc : ∀ z, c z ≠ 0 → z.re ∈ Icc (q' j false) (p' j false) ∪ Icc (p' j true) (q' j true)) :
    tsupport c ⊆ stripPart r X.Z q' j := by
  intro z hz
  have h1 := hX.hasBarriers.left j
  have h2 := hX.hasBarriers.right j
  rcases closure_minimal (fun z hz => hc z hz)
    ((isClosed_Icc.union isClosed_Icc).preimage continuous_re) hz with h3 | h3
  · exact ⟨fun h4 => by linarith [(hZ z h4).1, h3.2, (hp j).1], by linarith [h3.1],
      by linarith [h3.2, (hp j).1]⟩
  · exact ⟨fun h4 => by linarith [(hZ z h4).2, h3.1, (hp j).2], by linarith [h3.1, (hp j).2],
      by linarith [h3.2]⟩

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiples of functions have multiples of their modes. -/
private theorem comode_smul (s : ℝ) (k : ℂ → EuclideanSpace ℂ (Fin g)) (ρ t : ℝ) (y : Y) :
    X.comode he u κ₀ f ρ (fun z => s • k z) t y = s • X.comode he u κ₀ f ρ k t y := by
  obtain ⟨_, T, hT⟩ := exists_linearMap_modes he u X.v κ₀ f X.σ X.d X.foot ρ t y
  rw [comode, comode, (hT _).2, (hT _).2, ← map_smul]
  simp only [spread, map_smul, smul_comm s]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
/-- The size of functions that are nearly a sum. -/
private theorem integral_norm_sq_le {f c k k' : ℂ → EuclideanSpace ℂ (Fin g)}
    (hf : Continuous f ∧ HasCompactSupport f) (hc : Continuous c ∧ HasCompactSupport c)
    (hk : Continuous k ∧ HasCompactSupport k) (hk' : Continuous k' ∧ HasCompactSupport k') :
    ∫ z, ‖f z‖ ^ 2 ≤ 4 * ((∫ z, ‖f z - (c z + k z + k' z)‖ ^ 2) +
      ((∫ z, ‖c z‖ ^ 2) + ((∫ z, ‖k z‖ ^ 2) + ∫ z, ‖k' z‖ ^ 2))) := by
  have key {f : ℂ → EuclideanSpace ℂ (Fin g)} (hf : Continuous f ∧ HasCompactSupport f) :
      Integrable fun z => ‖f z‖ ^ 2 := (hf.1.norm.pow 2).integrable_of_hasCompactSupport
    (hf.2.mono fun z hz h => hz (by simp [h]))
  have h1 := key (f := fun z => f z - (c z + k z + k' z))
    ⟨hf.1.sub ((hc.1.add hk.1).add hk'.1), hf.2.sub ((hc.2.add hk.2).add hk'.2)⟩
  have h2 : Integrable fun z => ‖k z‖ ^ 2 + ‖k' z‖ ^ 2 := (key hk).add (key hk')
  have h3 : Integrable fun z => ‖c z‖ ^ 2 + (‖k z‖ ^ 2 + ‖k' z‖ ^ 2) := (key hc).add h2
  rw [← integral_add (key hk) (key hk'), ← integral_add (key hc) h2, ← integral_add h1 h3,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h1.add h3).const_mul 4)
    (.of_forall fun z => ?_)
  have h4 : ‖f z‖ ≤ ‖f z - (c z + k z + k' z)‖ + (‖c z‖ + ‖k z‖ + ‖k' z‖) :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_right (norm_add₃_le) _)
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  beta_reduce
  generalize ‖f z - (c z + k z + k' z)‖ = x at *
  nlinarith [sq_nonneg (x - ‖c z‖), sq_nonneg (x - ‖k z‖), sq_nonneg (x - ‖k' z‖),
    sq_nonneg (‖c z‖ - ‖k z‖), sq_nonneg (‖c z‖ - ‖k' z‖), sq_nonneg (‖k z‖ - ‖k' z‖)]

/-- The last step of the estimate. -/
private theorem le_of_errors {a b c ε₀ j j₀ j₁ j₂ l L S S₀ T ε : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hr : 0 < r) (hl : l ≤ L) (h1 : b ≤ K * (r * l + η * c) + ε₀ * T) (h2 : c ≤ j + ε₀ * T)
    (h3 : |j₀ - (j + j₁ + j₂)| ≤ ε₀ * T) (h4 : |a - j₀| ≤ ε₀ * T) (h5 : |a| ≤ L * (r * S))
    (h6 : |j₁| ≤ b * S₀) (hS₀ : K * η * S₀ ≤ 1 / 2) (hb : 0 ≤ b)
    (hT : 8 * (1 + K * η) * (ε₀ * T) ≤ ε * L) (hT0 : 0 ≤ ε₀ * T) :
    b ≤ 2 * K * (1 + η * S) * (r * L) - 2 * K * η * j₂ + ε * L := by
  have k1 : c ≤ L * (r * S) + b * S₀ - j₂ + 3 * (ε₀ * T) := by
    linarith [abs_le.1 h3, abs_le.1 h4, abs_le.1 h5, abs_le.1 h6]
  have k2 := mul_le_mul_of_nonneg_left k1 (mul_pos hK hη).le
  have k3 := mul_le_mul_of_nonneg_right hS₀ hb
  have k4 := mul_le_mul_of_nonneg_left hl (mul_pos hK hr).le
  have k5 := mul_nonneg (mul_pos hK hη).le hT0
  linarith

end

universe v

/-- **Variations near the ends of the wide strip** are bounded by the linearised equations, and by
their products with functions on the strip before the barriers. -/
theorem exists_hasEndBound (g : ℕ) {K : ℝ} (hK : 0 < K) : ∃ η > 0, ∀ K' Λ : ℝ, 0 < Λ →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
      [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {κ A r ℓ α β h κ₀ K₂ : ℝ} {f : ℂ → ℝ}
      {p p' p₁ q q' : Fin g → Bool → ℝ} {X : WideCurve Y g} {b ψ : ℝ → Y → ℝ} {n : ℕ}
      {Z₀ : Set (ℝ × Y)} {G : Fin n → ℝ → ℝ → Y → SpinorPair}
      {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}, 0 < r → IsProfile κ₀ f → 0 < κ₀ →
      0 ≤ ℓ → X.IsWide he u K' κ A r ℓ α β h p q q' → (∀ z ∈ X.Z, z.re ∈ Ioo (0 : ℝ) 1) →
      (∀ j, p₁ j false + r ≤ p' j false ∧ p' j false ≤ p j false ∧ p j true ≤ p' j true ∧
        p' j true + r ≤ p₁ j true) → X.HasEnds he u K η Λ r p' q' b ψ Start →
      X.IsStartClass he u κ₀ f K₂ r q q' Z₀ G Start → (∀ i ρ t y, b t y ≠ 0 → G i ρ t y = 0) →
        X.HasEndBound he u κ₀ f C₀ r p₁ q' b G Start := by
  obtain ⟨C, hC, hsol⟩ := exists_end_solution
  obtain ⟨η, hη⟩ : ∃ η, η = 1 / (2 * K * √(2 * (K * C)) + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  refine ⟨η, hη0, fun K' Λ hΛ => ⟨2 * K * (1 + η * √((|K'| + 1) * (C * Λ))), by positivity, ?_⟩⟩
  intro Y _ _ _ _ _ _ _ e he u κ A r ℓ α β h κ₀ K₂ f p p' p₁ q q' X b ψ n Z₀ G Start hr hf hκ₀ hℓ
    hX hZ hp hE hS hbG
  obtain ⟨S, hS'⟩ : ∃ S, S = √((|K'| + 1) * (C * Λ)) := ⟨_, rfl⟩
  obtain ⟨C₁, δ₁, ρ₁, hC₁, hδ₁, s1⟩ := hX.exists_pathMean_pathHessian_le hS
  obtain ⟨C₃, hC₃, s3⟩ := hX.exists_abs_integral_comode_sub_le hr.le hf hκ₀
  obtain ⟨C₅, hC₅, s5⟩ := hX.exists_pathMean_mode_edge_le hf hκ₀
  obtain ⟨C₉, -, s9⟩ := hX.exists_abs_integral_mode_sub_le hf hκ₀
  obtain ⟨ρ₆, s6⟩ := hE.exists_abs_integral_comode_le hX hf hκ₀
  obtain ⟨m₀, hm₀, hm⟩ := hX.exists_le_strength
  obtain ⟨C₂, ρ₂, hC₂, s2⟩ := hX.isCurveSetting.exists_pathMean_smul_le_integral
    hX.isTransverseSection hf hκ₀ hX.strength hm₀ hm hX.exists_strength_sub_le hX.weight
    hX.mem_of_weight_pos hE.isInner.hasBoundedDerivs hE.isInner.mem_Icc
      fun _ _ => hE.isInner.le_weight
  refine ⟨hE.hasBoundedDerivs, hE.mem_Icc, fun h hb c hc => hE.apply_eq_zero h hb fun j hj =>
    hc j ⟨by linarith [hj.1], by linarith [hj.2]⟩, fun {ε} hε => ?_⟩
  -- the sizes of the errors
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = ε / (8 * (1 + K * η) * (2 * C₁ + 1)) := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  obtain ⟨S₂, hS₂⟩ : ∃ S₂, S₂ = √(C * r ^ 2 * Λ) + √(4 * (1 + (Λ + (C * Λ + C * Λ)))) := ⟨_, rfl⟩
  have hS₂0 : 0 < S₂ := by rw [hS₂]; positivity
  obtain ⟨δ₇, ρ₇, hδ₇, s7⟩ := hE.exists_pathMean_le hε₀0
  obtain ⟨δ₄, ρ₄, hδ₄, s4⟩ := hX.exists_abs_integral_hessian_sub_le hr.le hf hκ₀ (ε₀ / S₂)
    (by positivity)
  refine ⟨min (min 1 δ₁) (min δ₇ δ₄),
    max (max (max 1 ρ₁) (max ρ₂ ρ₄)) (max (max ρ₆ ρ₇) (max C₅ (C₂ / ε₀))), by positivity,
    fun ρ B φ hρ hB V v hV => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨⟨r0, r1⟩, r2, r4⟩, ⟨r6, r7⟩, r5, r8⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le r0
  have hB1 := hS.isNear (hS.mono hB ((min_le_left _ _).trans (min_le_left _ _)))
  have hB4 := hS.isNear (hS.mono hB ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨-, hℓ', t1, t1'⟩ :=
    s1 ρ B φ V v r1 (hS.mono hB ((min_le_left _ _).trans (min_le_right _ _))) hV
  replace hℓ' := hℓ'.isCompactPath
  have t7 := s7 ρ B φ V r7 (hS.mono hB ((min_le_right _ _).trans (min_le_left _ _))) hV
  obtain ⟨x, hx, hxΩ, hxc, hx0, hx1, t2⟩ :=
    s2 ρ B φ V r2 hB1.contMDiff_form hB1.contMDiff_spinor hB1.norm_sub_le hV
  obtain ⟨c, hc, hcs, hcx, hcp, hcK⟩ := hE.isInner.exists_function hx hxc hx0
  have hcΛ := hcK.trans (mul_le_of_le_one_right hΛ.le hx1)
  have hb (j) := hX.hasBarriers.left j
  have hb' (j) := hX.hasBarriers.right j
  obtain ⟨ε₃, hε₃, hε₃0⟩ : ∃ ε₃, ε₃ = min 1 ((ε₀ / (C₃ + 1)) ^ 2) ∧ 0 < ε₃ :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨a, k, k', hakk, j1, j2, j3, j4⟩ := hsol (m := fun j s => X.m j (s, 0)) hr
    (fun j => ⟨(hp j).2.1.trans (hb j).2.2.2, (hb' j).1.trans (hp j).2.2.1⟩) (fun j => by fun_prop)
    (fun j s hs => (hE.left hs 0).2.1) (fun j s hs => (hE.right hs 0).2.1) hc hcs hcp ε₃ hε₃0
  have hp' (j) : p' j false ≤ p j false ∧ p j true ≤ p' j true := ⟨(hp j).2.1, (hp j).2.2.1⟩
  have ha (j) : IsPlaneTest (stripPart r X.Z q' j) fun z => a z j :=
    ⟨(hakk j).1.1, (hakk j).1.2.1, hX.tsupport_subset hr hZ hp' fun z hz =>
      ((hakk j).1.2.2 (subset_tsupport (fun z => a z j) hz)).imp
        (fun h => Ioo_subset_Icc_self h) fun h => Ioo_subset_Icc_self h⟩
  have hk (j) : IsPlaneTest (stripPart r X.Z q' j) fun z => k z j :=
    ⟨(hakk j).2.1.1, (hakk j).2.1.2.1, hX.tsupport_subset hr hZ hp' fun z hz =>
      ((hakk j).2.1.2.2 z hz).imp
        (fun h => Ioo_subset_Icc_self h.1) fun h => Ioo_subset_Icc_self h.1⟩
  have hk' (j) : IsPlaneTest (stripPart r X.Z q' j) fun z => k' z j :=
    ⟨(hakk j).2.2.1, (hakk j).2.2.2.1, hX.tsupport_subset hr hZ hp' fun z hz =>
      ((hakk j).2.2.2.2 z hz).imp
        (fun h => Ioo_subset_Icc_self h.1) fun h => Ioo_subset_Icc_self h.1⟩
  have hcW (j) : tsupport (fun z => c z j) ⊆ stripPart r X.Z q' j :=
    hX.tsupport_subset hr hZ hp' fun z hz => (hcp j z hz).imp
      (fun h => ⟨by linarith [h.1], by linarith [h.2]⟩) fun h =>
        ⟨by linarith [h.1], by linarith [h.2]⟩
  have hop : ∫ z, ‖X.operator a z - (c z + k z + k' z)‖ ^ 2 ≤ ε₃ := by
    simpa only [hE.operator_eq hX hp' (fun j => (hakk j).1.1) fun j => (hakk j).1.2.2] using j4
  have t3 := s3 ρ V x a c k k' r0 hV hx hxΩ hcx hc hcs hcW ha hk hk'
  have t4 := s4 ρ B φ V a r4 hB4 hV ha
  have t5 := s5 ρ a r0 ha fun z hz => PiLp.ext fun j => by_contra fun h => by
    rcases (hakk j).1.2.2 (subset_tsupport (fun z => a z j) h) with h | h
    · linarith [hz.1, h.2, (hp' j).1, (hb j).2.2.2]
    · linarith [hz.2, h.1, (hp' j).2, (hb' j).1]
  have t6 := s6 ρ V k r6 hV hk fun j z hz h => by
    rcases (hakk j).2.1.2.2 z hz with h' | h'
    · exact h'.2.not_ge h.1
    · exact h'.2.not_ge h.2
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, C₀ = 2 * K * (1 + η * S) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS' ▸ Real.sqrt_nonneg _
  have hC₀0 : 0 < C₀ := by rw [hC₀]; positivity
  rw [← hS', ← hC₀]
  refine ⟨fun z => -(2 * K * η / C₀) • k' z, (contDiff_of_isPlaneTest hk').const_smul _,
    (hasCompactSupport_of_isPlaneTest hk').mono fun z hz h => hz (by simp [h]), fun j z hz => ?_,
    ?_, ?_⟩
  · rcases (hakk j).2.2.2.2 z fun h1 => hz (by simp [h1]) with h1 | h1
    · have h2 : z.re < 0 := by linarith [h1.1.2, (hp' j).1, (hb j).2.2.2]
      exact ⟨⟨by linarith [h1.2.out, (hp j).1], by linarith [(hp j).2.2.2, (hp' j).2, (hb' j).1]⟩,
        fun h3 => by linarith [h3.1]⟩
    · have h2 : 1 < z.re := by linarith [h1.1.1, (hp' j).2, (hb' j).1]
      exact ⟨⟨by linarith [(hp j).1, (hp' j).1, (hb j).2.2.2],
        by linarith [h1.2.out, (hp j).2.2.2]⟩, fun h3 => by linarith [h3.2]⟩
  · have h1 : ∫ z, ‖k' z‖ ^ 2 ≤ S ^ 2 := by
      refine (j3.trans (mul_le_mul_of_nonneg_left hcΛ hC.le)).trans ?_
      rw [hS', Real.sq_sqrt (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg K'])
    simp only [norm_smul, mul_pow, integral_const_mul, norm_neg, Real.norm_eq_abs, sq_abs, div_pow]
    rw [div_mul_eq_mul_div, div_le_one (by positivity), hC₀]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  · have e1 (t : ℝ) (y : Y) (h : b t y ≠ 0) : borderedHessian he u B φ (fun i => G i ρ) V v t y =
        pathHessian he u (-1) B φ V t y := by
      simp [borderedHessian, hbG _ ρ t y h]
    have u1 := hℓ'.pathMean_le_mul he zero_le_one (f := fun t y =>
        b t y • pathHessian he u (-1) B φ V t y) fun t y => by
      by_cases h : b t y = 0
      · simp [h]
      · rw [e1 t y h, one_mul, norm_smul, Real.norm_of_nonneg (hE.mem_Icc t y).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hE.mem_Icc t y).2
    rw [one_mul] at u1
    have hT0 : 0 ≤ pathMean e (pathHessian he u (-1) B φ V) := pathMean_nonneg _
    have hV0 : 0 ≤ pathMean e V := pathMean_nonneg _
    have k1 : C₂ / ρ ≤ ε₀ := by
      rw [div_le_iff₀ hε₀0] at r8
      rwa [div_le_iff₀ hρ0, mul_comm]
    have k3 : C₃ * pathMean e V * √(∫ z, ‖X.operator a z - (c z + k z + k' z)‖ ^ 2) ≤
        ε₀ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) := by
      have h1 : √(∫ z, ‖X.operator a z - (c z + k z + k' z)‖ ^ 2) ≤ ε₀ / (C₃ + 1) :=
        Real.sqrt_le_iff.2 ⟨by positivity, hop.trans (hε₃.trans_le (min_le_right _ _))⟩
      have h2 : C₃ * (ε₀ / (C₃ + 1)) ≤ ε₀ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      calc _ ≤ C₃ * pathMean e V * (ε₀ / (C₃ + 1)) := by gcongr
        _ = C₃ * (ε₀ / (C₃ + 1)) * pathMean e V := by ring
        _ ≤ ε₀ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) :=
          mul_le_mul h2 (le_add_of_nonneg_right hT0) hV0 hε₀0.le
    have k4 : ε₀ / S₂ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) *
        (√(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖X.operator a z‖ ^ 2)) ≤
          ε₀ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) := by
      have h1 : √(∫ z, ‖a z‖ ^ 2) + √(∫ z, ‖X.operator a z‖ ^ 2) ≤ S₂ := by
        rw [hS₂]
        refine add_le_add (Real.sqrt_le_sqrt (j1.trans (by gcongr))) (Real.sqrt_le_sqrt ?_)
        obtain ⟨i1, i2, -⟩ := hX.continuous_operator hr.le ha
        refine (integral_norm_sq_le ⟨i1, i2⟩ ⟨hc, hcs⟩ ⟨(contDiff_of_isPlaneTest hk).continuous,
          hasCompactSupport_of_isPlaneTest hk⟩ ⟨(contDiff_of_isPlaneTest hk').continuous,
          hasCompactSupport_of_isPlaneTest hk'⟩).trans ?_
        gcongr
        · exact hop.trans (hε₃.trans_le (min_le_left _ _))
        · exact j2.trans (by gcongr)
        · exact j3.trans (by gcongr)
      calc _ ≤ ε₀ / S₂ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V)) * S₂ := by gcongr
        _ = _ := by field_simp
    have k5 : |∫ p : ℝ × Y, ⟪pathHessian he u (-1) B φ V p.1 p.2, X.mode he u κ₀ f ρ a p.1 p.2⟫
        ∂(volume.prod (frameVolume e))| ≤
          pathMean e (borderedHessian he u B φ (fun i => G i ρ) V v) * (r * S) := by
      have h1 (t : ℝ) (y : Y) : ⟪pathHessian he u (-1) B φ V t y, X.mode he u κ₀ f ρ a t y⟫ =
          ⟪borderedHessian he u B φ (fun i => G i ρ) V v t y, X.mode he u κ₀ f ρ a t y⟫ := by
        simp only [borderedHessian, inner_add_left, sum_inner, real_inner_smul_left,
          hS.inner_column_mode hX.isCurveSetting.isRetraction.pos _ ρ
            (fun j => (ha j).tsupport_subset) t y, mul_zero, Finset.sum_const_zero, add_zero]
      simp only [h1]
      refine (hℓ'.abs_integral_inner_le he (s9 ρ a a r0 ha ha).1.isCompactPath).trans
        (mul_le_mul_of_nonneg_left (le_of_sq_le_sq (t5.trans ?_) (by positivity))
          (pathMean_nonneg _))
      rw [mul_pow, hS', Real.sq_sqrt (by positivity)]
      calc _ ≤ (|K'| + 1) * (C * r ^ 2 * Λ) := by
            refine mul_le_mul (add_le_add (le_abs_self _) ((div_le_one hρ0).2 r5))
              (j1.trans (by gcongr)) (integral_nonneg fun _ => sq_nonneg _) (by positivity)
        _ = _ := by ring
    have k6 : 2 * (K / Λ * ∫ z, ‖k z‖ ^ 2) ≤ 2 * (K * C) := by
      calc _ ≤ 2 * (K / Λ * (C * Λ)) := by
            gcongr
            exact j2.trans (by gcongr)
        _ = _ := by field_simp
    have k7 : K * η * √(2 * (K * C)) ≤ 1 / 2 := by
      rw [hη, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have k8 : 8 * (1 + K * η) * (ε₀ * (pathMean e V + pathMean e (pathHessian he u (-1) B φ V))) ≤
        ε * pathMean e (borderedHessian he u B φ (fun i => G i ρ) V v) := by
      have h1 : 0 ≤ pathMean e (borderedHessian he u B φ (fun i => G i ρ) V v) := pathMean_nonneg _
      calc _ ≤ 8 * (1 + K * η) * (ε₀ * ((2 * C₁ + 1) *
              pathMean e (borderedHessian he u B φ (fun i => G i ρ) V v))) := by
            gcongr
            linarith [norm_nonneg v]
        _ = _ := by
            rw [hε₀]
            field_simp
    refine (le_of_errors hK hη0 hr u1 t7 (t2.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right k1 (add_nonneg hV0 hT0)) _)) (t3.trans k3) (t4.trans k4) k5
      (t6.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt k6) (pathMean_nonneg _))) k7
      (pathMean_nonneg _) k8 (by positivity)).trans ?_
    simp only [comode_smul, real_inner_smul_right, integral_const_mul]
    rw [mul_add C₀, ← mul_assoc C₀ (-_), mul_neg, mul_div_cancel₀ _ hC₀0.ne', hC₀]
    linarith [mul_nonneg hε.le hV0]

end SeibergWitten.VortexSurface.WideCurve
