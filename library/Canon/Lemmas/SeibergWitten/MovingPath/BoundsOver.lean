/-
Solutions at all times have the expected size if a function and a one-form guide their zeros.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorBounds
import Canon.Lemmas.SeibergWitten.MovingPath.LineFlux
import Canon.Lemmas.SeibergWitten.MovingPath.LineMass

/-!
# Bounds at all times

The zeros of a solution on the product of a line with a closed three-manifold are near those of a
section. If a function or a one-form increases along the field at these zeros, the mass of the
solution is bounded at all times. Then the solution has the expected size.

## Main results

* `SeibergWitten.MovingPath.exists_isBoundedAt_of_mass`: bounds from the mass.
* `SeibergWitten.MovingPath.exists_isBoundedAt_over`: **bounds at all times**.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open SeibergWitten.VortexSurface (HasBoundedDerivs)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

/-- An integral over a part of the space, from one with a weight. -/
private theorem setIntegral_le_of_weight {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {g : Y → ℝ}
    (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) {m : ℝ × Y → ℝ} (hm : Continuous m)
    (hm0 : ∀ p, 0 ≤ m p) {K : Set Y} (hK : IsCompact K) {a b c κ C : ℝ} (hab : a ≤ b) (hc : 0 < c)
    (hκ : 0 ≤ κ) (h : ∀ p ∈ Icc a b ×ˢ K, c ≤ g p.2 ∨ m p ≤ κ)
    (hC : ∫ p in Icc a b ×ˢ univ, g p.2 * m p ∂(volume.prod ν) ≤ C) :
    ∫ p in Icc a b ×ˢ K, m p ∂(volume.prod ν) ≤ C / c + (b - a) * ν.real univ * κ := by
  have hI : IsCompact (Icc a b ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hKI := (isCompact_Icc (a := a) (b := b)).prod hK
  have hKu : Icc a b ×ˢ K ⊆ Icc a b ×ˢ univ := prod_mono_right (subset_univ K)
  have h1 : IntegrableOn (fun p : ℝ × Y => g p.2 * m p / c) (Icc a b ×ˢ univ) (volume.prod ν) :=
    (((hg.comp continuous_snd).mul hm).div_const c).continuousOn.integrableOn_compact hI
  have h2 : IntegrableOn (fun _ : ℝ × Y => κ) (Icc a b ×ˢ univ) (volume.prod ν) :=
    continuousOn_const.integrableOn_compact hI
  calc ∫ p in Icc a b ×ˢ K, m p ∂(volume.prod ν)
      ≤ ∫ p in Icc a b ×ˢ K, (g p.2 * m p / c + κ) ∂(volume.prod ν) := by
        refine setIntegral_mono_on (hm.continuousOn.integrableOn_compact hKI)
          ((h1.add h2).mono_set hKu) hKI.measurableSet fun p hp => ?_
        rcases h p hp with h3 | h3
        · have := (le_div_iff₀ hc).2 ((mul_comm _ _).trans_le
            (mul_le_mul_of_nonneg_right h3 (hm0 p)))
          linarith
        · have := div_nonneg (mul_nonneg (hg0 p.2) (hm0 p)) hc.le
          linarith
    _ ≤ ∫ p in Icc a b ×ˢ univ, (g p.2 * m p / c + κ) ∂(volume.prod ν) :=
        setIntegral_mono_set (h1.add h2) (ae_of_all _ fun p =>
          add_nonneg (div_nonneg (mul_nonneg (hg0 p.2) (hm0 p)) hc.le) hκ) (.of_forall hKu)
    _ ≤ _ := by
        rw [integral_add h1 h2, integral_div, setIntegral_const, measureReal_prod_prod,
          Real.volume_real_Icc_of_le hab, smul_eq_mul]
        gcongr

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {O A B K L : Set Y} {σ : ℝ → Y → ℍ[ℝ]} {f : Y → ℝ}
  {η : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **Bounds from the mass**: a solution whose mass is bounded round some time has the expected size
at this time. -/
theorem exists_isBoundedAt_of_mass (D E : ℝ) (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O)
    (hK : IsCompact K) (hKA : K ⊆ interior A) : ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r →
      IsLineOver he u O D E l v r z → ∀ s,
      ∫ p in Icc (s - 1) (s + 1) ×ˢ A, r * |defect l z p.1 p.2| ∂(volume.prod (frameVolume e)) ≤
        E →
      ∀ y ∈ K, IsBoundedAt he u l v κ r z s y := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  obtain ⟨B, hB, hAB, hBO⟩ := exists_compact_between hA hO hAO
  obtain ⟨κ₁, hκ₁, h1⟩ := exists_sizes_inside (he := he) (u := u) hdir hn D
    ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod hB)
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hA) (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) hAB)
  obtain ⟨κ₂, hκ₂, h2⟩ := exists_isBoundedAt_inside (he := he) (u := u) hdir hn (|D| + 1) |E|
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hA)
    ((isCompact_singleton (x := (0 : ℝ))).prod hK) (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono (by simp) hKA)
  refine ⟨max κ₁ κ₂, hκ₁.trans (le_max_left _ _), fun l v r z hr hz s hm y hy => ?_⟩
  have hr1 : κ₁ ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hz' := hz.comp_add_const s
  have h3 := h2 (fun t => l (t + s)) (fun t => v (t + s)) r (fun t => z (t + s))
    ((le_max_right _ _).trans hr) (fun p hp => ?_) ?_ ?_ (0, y) ⟨rfl, hy⟩
  · have h4 := h3.of_comp_add_const
      ((zero_add s).symm ▸ hz.isPathAt s y (hAO (interior_subset (hKA hy))))
    rw [zero_add] at h4
    exact h4.mono (le_max_right _ _) hr0
  · have hf := hz'.isFieldAt p.1 p.2 (hAO hp.2)
    have h4 := (h1 _ _ r _ hr1 (fun p hp => ⟨hz'.isFieldAt p.1 p.2 (hBO hp.2),
      hz'.isPathAt p.1 p.2 (hBO hp.2)⟩) p hp).1
    have h5 : κ₁ / r ≤ 1 := (div_le_one hr0).2 hr1
    obtain ⟨h6, h7, h8⟩ := hf.length_bounds
    refine ⟨hf.mono (by linarith [le_abs_self D]), hz'.isPathAt p.1 p.2 (hAO hp.2), ?_⟩
    rw [defect] at h4
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [le_abs_self D]
  · refine (hz'.setIntegral_le hr0.le (isCompact_Icc.prod hA)).1.trans ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self E) hr0.le).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (hκ₁.trans hr1) two_ne_zero) (abs_nonneg E))
  · have h4 := setIntegral_comp_add_const (ν := frameVolume e)
      (fun p : ℝ × Y => r * |defect l z p.1 p.2|) A s (-1) 1
    rw [neg_add_eq_sub, add_comm 1 s] at h4
    exact (h4.trans_le hm).trans (le_abs_self E)

include hdir hn in
/-- **Bounds at all times**: at the zeros of `σ` the function `f` or the one-form `η` increases
along the field. Where `η` is not closed, this holds for `f`, and the field does not move. -/
theorem exists_isBoundedAt_over (D E : ℝ) {T δ c : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hc : 0 < c)
    (hσ : HasBoundedDerivs e σ) (hO : IsOpen O) (hB : IsCompact B) (hBO : B ⊆ O)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hfB : ∀ y ∉ B, ∀ k, frameDeriv e k f y = 0)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) (hηB : ∀ y ∉ B, η y = 0)
    (hL : IsCompact L) (hLO : L ⊆ O)
    (hηL : ∀ y ∉ L, ∀ k, frameCurl he (fun i y => η y i) k y = 0)
    (hL1 : ∀ y ∈ L, ∀ t, c ≤ ‖fun k => frameDeriv e k f y‖ ∨ δ ≤ ‖σ t y‖)
    (hL2 : ∀ y ∈ L, ∀ t, T ≤ |t| → δ ≤ ‖σ t y‖) (hA : IsOpen A) (hAO : A ⊆ O)
    (hA1 : ∀ y ∈ A, ∀ t, c ≤ ‖fun k => frameDeriv e k f y‖ ∨ c ≤ ‖η y‖ ∨ δ ≤ ‖σ t y‖)
    (hK : IsCompact K) (hKA : K ⊆ A) :
    ∃ κ, 1 ≤ κ ∧ ∀ l v r z, κ ≤ r → IsLineOver he u O D E l v r z →
      (∀ t, ∀ y ∈ O, δ ≤ 2 * ‖σ t y‖ → 4 * defect l z t y ≤ l t y) →
      (∀ t, ∀ y ∈ B, δ ≤ ‖σ t y‖ ∨ ‖η y‖ ^ 2 ≤ D * (η y ⬝ᵥ v t y) ∧
        ‖fun k => frameDeriv e k f y‖ ^ 2 ≤ D * ((fun k => frameDeriv e k f y) ⬝ᵥ v t y)) →
      (∀ t, ∀ y ∈ L, v t y = v 0 y) →
      (∃ t ≤ -T, |∫ y, η y ⬝ᵥ MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e| ≤ E) →
      ∀ s, ∫ p in Icc (s - 1) (s + 1) ×ˢ K, r * |defect l z p.1 p.2|
          ∂(volume.prod (frameVolume e)) ≤ κ ∧
        ∀ y ∈ K, IsBoundedAt he u l v κ r z s y := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, le_rfl, fun l v r z _ _ _ _ _ _ s => by simp⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := isFiniteMeasure_frameVolume he
  obtain ⟨K', hK', hKK', hK'A⟩ := exists_compact_between hK hA hKA
  have hX : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y k => frameDeriv e k f y :=
    contMDiff_pi_space.2 fun k => contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he k) hf
  let b₁ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨κ₀, hκ₀, h0⟩ := exists_vacuum_over (he := he) (u := u) hdir hn D E hδ hσ hO
    (hL.union hK') (union_subset hLO (hK'A.trans hAO))
  obtain ⟨C₁, hC₁, h1⟩ := exists_mass_over (he := he) (u := u) hdir hn D E hδ hσ hO hB hBO hX
    (fun y hy => funext (hfB y hy)) b₂
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C₁ / c ^ 2 + 4 * V * κ₀ := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃, h3⟩ := exists_flux_over (he := he) (u := u) hdir hn D (|E| + C₂) hT hδ hσ hO hL
    hLO hη hηL b₁
  obtain ⟨C₄, hC₄, h4⟩ := exists_mass_over (he := he) (u := u) hdir hn D (|E| + C₃) hδ hσ hO hB hBO
    hη hηB b₁
  obtain ⟨C₅, hC₅⟩ : ∃ C₅, C₅ = (C₁ + C₄) / c ^ 2 + 2 * V * κ₀ := ⟨_, rfl⟩
  obtain ⟨C₆, hC₆, h6⟩ := exists_isBoundedAt_of_mass (he := he) (u := u) hdir hn D (|E| + C₅) hO hK'
    (hK'A.trans hAO) hK hKK'
  have hC₂' : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC₅' : 0 ≤ C₅ := by rw [hC₅]; positivity
  refine ⟨κ₀ + C₁ + C₃ + C₄ + C₅ + C₆, by linarith, fun l v r z hr hz hσz hv hvL ⟨t₀, ht₀, hF⟩ s =>
    ?_⟩
  have hr0 : 0 < r := by linarith
  have hE := le_abs_self E
  have hE0 : 0 ≤ E := by
    refine nonneg_of_mul_nonneg_left ?_ hr0
    simpa using hz.integral_le 0 0
  have hd : Continuous fun p : ℝ × Y => r * |defect l z p.1 p.2| := continuous_const.mul
    (isSmoothFunctionFamily_defect (hz.isFieldAt 0 x (hAO (hKA hx))).smooth_length
      hz.smooth).continuous.abs
  have hd0 (p : ℝ × Y) : 0 ≤ r * |defect l z p.1 p.2| := by positivity
  have h7 (t : ℝ) (y : Y) (hy : y ∈ L ∪ K') (hyσ : δ ≤ ‖σ t y‖) : r * |defect l z t y| ≤ κ₀ :=
    (h0 l v r z (by linarith) hz hσz t y hy hyσ).2.1
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz.smooth.1
  have hflux (t : ℝ) : ∫ y, (fun k => frameDeriv e k f y) ⬝ᵥ
      MonopoleFloer.starCurvature he u (z t).1 y ∂frameVolume e = 0 :=
    integral_frameDeriv_dotProduct_starCurvature hdir hn hf (ha.contMDiff t)
  have h8 (s : ℝ) := h1 l v r z (by linarith) hz hσz
    (fun t y hy => (hv t y hy).symm.imp_left And.right) s (by simpa [hflux] using hE0)
  have h9 (s : ℝ) : ∫ p in Icc (s - 2) (s + 2) ×ˢ L, r * |defect l z p.1 p.2|
      ∂(volume.prod (frameVolume e)) ≤ C₂ := by
    refine (setIntegral_le_of_weight (hX.continuous.norm.pow 2) (fun y => sq_nonneg _) hd hd0 hL
      (c := c ^ 2) (κ := κ₀) (by linarith) (by positivity) (by linarith) (fun p hp => ?_)
        (h8 s)).trans_eq ?_
    · exact (hL1 p.2 hp.2 p.1).imp (fun h => pow_le_pow_left₀ hc.le h 2) (h7 _ _ (.inl hp.2))
    · rw [hC₂]
      ring
  have h10 := h3 l v r z (by linarith) (hz.mono (by linarith) hr0.le) hσz
    (fun t y hy => ⟨hvL t y hy, hL2 y hy t⟩) (fun s => (h9 s).trans (by linarith [abs_nonneg E]))
    ⟨t₀, ht₀, hF.trans (by linarith)⟩
  have h11 := h4 l v r z (by linarith) (hz.mono (by linarith) hr0.le) hσz
    (fun t y hy => (hv t y hy).symm.imp_left And.left) s
    ((h10 s).trans (by linarith [abs_nonneg E]))
  have h12 : ∫ p in Icc (s - 1) (s + 1) ×ˢ K', r * |defect l z p.1 p.2|
      ∂(volume.prod (frameVolume e)) ≤ C₅ := by
    refine (setIntegral_le_of_weight (g := fun y => ‖fun k => frameDeriv e k f y‖ ^ 2 + ‖η y‖ ^ 2)
      ((hX.continuous.norm.pow 2).add (hη.continuous.norm.pow 2)) (fun y => by positivity) hd hd0
      hK' (c := c ^ 2) (κ := κ₀) (C := C₁ + C₄) (by linarith) (by positivity) (by linarith)
      (fun p hp => ?_) ?_).trans_eq ?_
    · rcases hA1 p.2 (hK'A hp.2) p.1 with h | h | h
      · exact .inl ((pow_le_pow_left₀ hc.le h 2).trans (le_add_of_nonneg_right (sq_nonneg _)))
      · exact .inl ((pow_le_pow_left₀ hc.le h 2).trans (le_add_of_nonneg_left (sq_nonneg _)))
      · exact .inr (h7 _ _ (.inr hp.2) h)
    · simp only [add_mul]
      have hi {X : Y → Fin 3 → ℝ} (hX : Continuous X) (R : ℝ) :
          IntegrableOn (fun p : ℝ × Y => ‖X p.2‖ ^ 2 * (r * |defect l z p.1 p.2|))
            (Icc (s - R) (s + R) ×ˢ univ) (volume.prod (frameVolume e)) :=
        (((hX.comp continuous_snd).norm.pow 2).mul hd).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_univ)
      rw [integral_add (hi hX.continuous 1) (hi hη.continuous 1)]
      refine add_le_add ((setIntegral_mono_set (hi hX.continuous 2)
        (.of_forall fun p => by positivity) (.of_forall (prod_mono_left ?_))).trans (h8 s)) h11
      exact Icc_subset_Icc (by linarith) (by linarith)
    · rw [hC₅]
      ring
  refine ⟨?_, fun y hy => ?_⟩
  · refine (setIntegral_mono_set (hd.continuousOn.integrableOn_compact (isCompact_Icc.prod hK'))
      (.of_forall hd0) (.of_forall (prod_mono_right (hKK'.trans interior_subset)))).trans ?_
    linarith
  · exact (h6 l v r z (by linarith) (hz.mono (by linarith) hr0.le) s (h12.trans (by
      linarith [abs_nonneg E])) y hy).mono (by linarith) hr0

end SeibergWitten.MovingPath
