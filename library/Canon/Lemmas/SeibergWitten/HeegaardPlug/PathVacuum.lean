/-
Solutions near a generator are vacua off its lines, for a path of exact fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelEnergy
import Canon.Lemmas.SeibergWitten.LargeField.ThinSlabs
import Canon.Lemmas.SeibergWitten.LargeField.VacuumGradient

/-!
# Vacua off the lines of a generator, for a path of fields

For large perturbations along the fields of a path the spinor of a stationary solution near a
generator is as large as that of the vacuum off the lines of the generator, with one bound for all
fields of the path.

## Main results

* `SeibergWitten.HeegaardPlug.IsMildPath.eventually_le_norm_sq_of_vanishesAt`: where a limit current
  vanishes.
* `SeibergWitten.HeegaardPlug.PlugField.exists_le_norm_sq_add_of_isMildPath`: off the lines.
* `SeibergWitten.HeegaardPlug.PlugField.exists_gradientNorm_sq_le_of_isMildPath`: the derivative.
-/

open Filter HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : M → Fin 3 → ℝ} {G : ℝ → ExactField o}

/-- **Where the limit current vanishes** the spinors are as large as those of the vacuum, for the
fields of a path. -/
theorem IsMildPath.eventually_le_norm_sq_of_vanishesAt (hG : IsMildPath G)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ}
    {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
    {U : Filter ℕ} {s r : ℕ → ℝ} {s₀ : ℝ} (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1)
    (hs₀ : Tendsto s U (𝓝 s₀)) (hr : Tendsto r U atTop) {x : ℕ → MonopoleFloer.Field M}
    (hx : ∀ i, IsPath (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y) (G (s i)).field 0 (r i)
      fun _ => x i) {Λ : (M → Fin 3 → ℝ) → ℝ}
    (hΛ : ∀ η : ℝ → M → Fin 3 → ℝ, IsSmoothFunctionFamily η → Tendsto (fun i =>
      VortexLine.energy (G (s i)).isFrame (fun y => (G (s i)).vector (n y) y) (η (s i)) (W (s i))
        (x i)) U (𝓝 (Λ (η s₀)))) {y : M} (hy : (G s₀).field y ≠ 0)
    (hΛy : (G s₀).VanishesAt Λ y) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ q : ℕ × M in U ×ˢ 𝓝 y,
      √((G (s q.1)).field q.2 ⬝ᵥ (G (s q.1)).field q.2) ≤ ‖(x q.1).2 q.2‖ ^ 2 + δ := by
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  have hd : IsSmoothFunctionFamily fun s =>
      direction (G s).isFrame fun y => (G s).vector (n y) y := by
    simpa only [hdir] using isSmoothFunctionFamily_const hn
  have hd1 (s : ℝ) (y : M) : direction (G s).isFrame (fun y => (G s).vector (n y) y) y ⬝ᵥ
      direction (G s).isFrame (fun y => (G s).vector (n y) y) y = 1 := by rw [hdir, hn1]
  have hv := hG.isSmoothFunctionFamily_field
  -- the curvature of the vacua is bounded near the point
  obtain ⟨a, φ, ha, -, hvac⟩ := exists_isVacuumAt (he := fun s => (G s).isFrame)
    (u := fun s y => (G s).vector (n y) y) hG.isFrameFamily hd hd1 hv
    (fun s => (G s).codifferential_eq_zero) hy
  set f : ℝ × M → ℝ := fun q => (G q.1).field q.2 ⬝ᵥ
    MonopoleFloer.starCurvature (G q.1).isFrame (fun y => (G q.1).vector (n y) y) (a q.1) q.2
  have hf : Continuous f := hv.continuous.dotProduct
    (hG.isFrameFamily.starCurvature hd ha).continuous
  have h1 : ∀ᶠ q in 𝓝 s₀ ×ˢ 𝓝 y, (G q.1).field q.2 ≠ 0 ∧
      |(G q.1).field q.2 ⬝ᵥ W q.1 q.2| < |f (s₀, y)| + 1 := by
    rw [← nhds_prod_eq]
    filter_upwards [hvac, hv.continuous.continuousAt.eventually_ne hy,
      hf.abs.continuousAt.eventually_lt_const (lt_add_one _)] with q h2 h3 h4
    rw [← (hW q.1).starCurvature_eq h3 h2]
    exact ⟨h3, h4⟩
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
  obtain ⟨V, hV, hΛ0⟩ := hΛy
  obtain ⟨g, c, R, hc, hg, hg0, hgV, hR⟩ := exists_cutOff_le_norm_sq_family (Ω := Icc (0 : ℝ) 1)
    (he := fun s => (G s).isFrame) (u := fun s y => (G s).vector (n y) y) hG.isFrameFamily
    (fun s => hd.contMDiff s) hd1 isCompact_Icc hv (fun s => (G s).codifferential_eq_zero) hy
    (inter_mem hV hQ) (|f (s₀, y)| + 1) hδ
  -- the energies with the weight `g`
  have hη : IsSmoothFunctionFamily fun s y => g y • (G s).field y :=
    (hg.comp contMDiff_snd).smul hv
  have hηg : tsupport (fun y => g y • (G s₀).field y) ⊆ tsupport g :=
    closure_mono fun z hz h => hz (by simp [h])
  have h2 : Λ (fun y => g y • (G s₀).field y) = 0 :=
    hΛ0 _ ⟨hη.contMDiff s₀, fun z hz => notMem_tsupport_iff_eventuallyEq.1 fun h =>
      (hPQ hP.self_of_nhds (hgV (hηg h)).2).1 hz⟩ (hηg.trans fun z hz => (hgV hz).1)
  have h3 := (hΛ _ hη).eventually_lt_const (u := (4 * π)⁻¹ * c) (by rw [h2]; positivity)
  obtain ⟨B, hB⟩ := hG.exists_integral_norm_le hn hn1 hW
  have h4 : Tendsto (fun q : ℕ × M => (s q.1, q.2)) (U ×ˢ 𝓝 y) (𝓝 (s₀, y)) :=
    (hs₀.comp tendsto_fst).prodMk_nhds tendsto_snd
  filter_upwards [h4.eventually hR, (h3.and ((hs₀.eventually hP).and
    (hr.eventually_ge_atTop R))).prod_inl _] with q h5 ⟨h6, h7, h8⟩
  refine h5 (hs q.1) _ h8 _ (hx q.1) ?_
  have h9 := ExactField.four_pi_mul_energy hn hn1 (hB _ (hs q.1)).1
    (hη.contMDiff (s q.1)).continuous (hx q.1)
  have h10 : -∫ z, (g z • (G (s q.1)).field z) ⬝ᵥ W (s q.1) z ∂frameVolume (G (s q.1)).frame ≤
      (|f (s₀, y)| + 1) * ∫ z, g z ∂frameVolume (G (s q.1)).frame := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrable_dotProduct (hη.contMDiff (s q.1)).continuous
      (hB _ (hs q.1)).1).neg ((MonopoleFloer.integrable_frameVolume (G (s q.1)).isFrame
        hg.continuous).const_mul _) fun z => ?_
    by_cases hz : z ∈ tsupport g
    · have h11 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
        (hPQ h7 (hgV hz).2).2.le) (hg0 z)
      simp only [smul_dotProduct, smul_eq_mul]
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [lt_inv_mul_iff₀ (by positivity), h9] at h6
  have h11 (a b : ℝ) (v w : Fin 3 → ℝ) : a * (b * (v ⬝ᵥ w)) = b * ((a • v) ⬝ᵥ w) := by
    rw [smul_dotProduct, smul_eq_mul]
    ring
  simp only [hdir, h11]
  linarith

/-- The spinor of a vacuum for the multiple `r v` of the vector `v`. -/
theorem sqrt_dotProduct_smul_le {v : Fin 3 → ℝ} {φ : ℍ[ℝ]} {r δ : ℝ} (hr : 0 < r)
    (h : √(v ⬝ᵥ v) ≤ ‖(√r)⁻¹ • φ‖ ^ 2 + δ) : √((r • v) ⬝ᵥ (r • v)) ≤ ‖φ‖ ^ 2 + δ * r := by
  rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hr.le] at h
  have h1 := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_add, mul_inv_cancel_left₀ hr.ne'] at h1
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hr.le]
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L E μ ε δ C : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M}
  (hD : IsPlugDiagram a b c T)
  (hG : IsMildPath G) (h : ∀ s ∈ Icc (0 : ℝ) 1, F.IsVariant A (G s) E μ)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {W : ℝ → M → Fin 3 → ℝ}
  {τ : ℝ → M → Fin 3 → Fin 3 → ℝ}
  (hW : ∀ s, IsVacuumData (G s).isFrame (fun x => (G s).vector (n x) x) (G s).field (W s) (τ s))
  (hε : F.IsFine ε) {y : SymmetricProductSpace S g}
  (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ} {σ : M → ℍ[ℝ]}
  (hσ : Continuous σ) (hσ0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ γ, (G s).IsTrajectory γ →
    (∃ p ∈ points y, F.page (p, 3 / 2) ∈ range γ) ∨ k ≠ 0 ∧ F.winding (γ 0) = 0 → σ (γ 0) = 0)
  (hδ : 0 < δ)

include hD hG h hn hn1 hW hε hy hσ hσ0 hδ

/-- **Stationary solutions near a generator** are vacua off its lines, with one bound for all fields
of a path. -/
theorem PlugField.exists_le_norm_sq_add_of_isMildPath : ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ C → F.HasLabel n ε y k x →
          ∀ z, δ ≤ ‖σ z‖ → √((G s).field z ⬝ᵥ (G s).field z) ≤ ‖x.2 z‖ ^ 2 + δ := by
  by_contra! h0
  choose s hs r hr x hx hE hxy z hz hzx using fun i : ℕ => h0 (i + 1)
  obtain ⟨s₀, hs₀, P, φ, hφ, hss₀, rfl, N, B, K, Λ, hm, hΛ⟩ :=
    hG.exists_hasMultiplicities h hn hn1 hW hs hr hx hE
  have h1 := h s₀ hs₀
  have hb (z : M) (hz : z ∈ F.outside) : (G s₀).HasMultiplicity Λ 0 z :=
    hm.hasMultiplicity_outside hD h1 hε (fun i => ⟨y, hy, k, hxy (φ i)⟩) hz
  -- the generator of the limit
  obtain ⟨y', hy', k', h2, h3, -, h4⟩ := hm.exists_hasLabel_of_outside hD h1 hb
  obtain ⟨i, hi⟩ := (h4 ε hε).exists
  obtain ⟨rfl, rfl⟩ := h1.eq_of_hasLabel hD hn hn1 hε (hx (φ i)).smooth hy hy' (hxy (φ i)) hi
  -- a limit of the points
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun i => z (φ i)) (by simp)
  change Tendsto (fun i => z (φ i)) (hyperfilter ℕ) (𝓝 z₀) at hz₀
  replace hss₀ := hss₀.mono_left Nat.hyperfilter_le_atTop
  have h5 : (G s₀).field z₀ ≠ 0 := fun h5 => by
    have h6 := hG.isSmoothFunctionFamily_field.continuous
    have h7 := ge_of_tendsto (((h6.dotProduct h6).sqrt.tendsto (s₀, z₀)).comp
      (hss₀.prodMk_nhds hz₀)) (.of_forall fun i =>
        ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt (hzx (φ i))).le)
    simp [h5] at h7
    exact h7.not_gt hδ
  have h6 : σ z₀ ≠ 0 := fun h6 => by
    have h7 := ge_of_tendsto ((hσ.tendsto z₀).norm.comp hz₀) (.of_forall fun i => hz (φ i))
    rw [h6, norm_zero] at h7
    exact h7.not_gt hδ
  obtain ⟨γ, hγ, rfl⟩ := (G s₀).exists_isTrajectory z₀
  have h7 := h1.vanishesAt_of_notMem hD hm.isCurrent hb
    (fun q hq ht hqy => by simpa [hqy] using h2 q hq ht)
    (fun hk t => by simpa [hk] using h3 (t, 0) (by simpa using (half_pos F.short.radius_pos).le))
    hγ h5 (fun p hp hpγ => h6 (hσ0 s₀ hs₀ γ hγ (.inl ⟨p, hp, hpγ⟩)))
    fun hk hw => h6 (hσ0 s₀ hs₀ γ hγ (.inr ⟨hk, hw⟩))
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun i : ℕ => (lt_add_one (i : ℝ)).le.trans (hr i)) tendsto_natCast_atTop_atTop
  obtain ⟨i, hi⟩ := ((tendsto_id.prodMk hz₀).eventually (hG.eventually_le_norm_sq_of_vanishesAt hn
    hn1 hW (fun i => hs (φ i)) hss₀ ((hrt.comp hφ.tendsto_atTop).mono_left Nat.hyperfilter_le_atTop)
      (fun i => hx (φ i)) hΛ h5 h7 hδ)).exists
  exact (hzx (φ i)).not_ge hi

/-- **The derivative of the spinor** of a stationary solution near a generator is small off the
lines, with one bound for all fields of a path. -/
theorem PlugField.exists_gradientNorm_sq_le_of_isMildPath {K : Set M} (hK : IsCompact K)
    (hK0 : ∀ z ∈ K, σ z ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (G s).field z ≠ 0) :
    ∃ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ≥ R, ∀ x,
      IsPath (G s).isFrame (fun y => (G s).vector (n y) y) (G s).field 0 r (fun _ => x) →
      VortexLine.energy (G s).isFrame (fun y => (G s).vector (n y) y)
        (fun y k => (G s).form y fun _ => (G s).frame k y) (W s) x ≤ C → F.HasLabel n ε y k x →
          ∀ z ∈ K, gradientNorm (G s).isFrame (fun y => (G s).vector (n y) y) (fun _ => x.1)
            (fun _ => x.2) 0 z ^ 2 ≤ δ * r := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have hdir (s : ℝ) := ExactField.direction_eq (G := G s) hn1
  have hU : IsOpen {z | σ z ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, (G s).field z ≠ 0} := by
    refine (isOpen_ne_fun hσ continuous_const).inter (isOpen_iff_eventually.2 fun z hz => ?_)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h1 := hG.isSmoothFunctionFamily_field.continuous.comp continuous_swap
    exact h1.continuousAt.eventually_ne (hz s hs)
  obtain ⟨B, hB, hKB, hB0⟩ := exists_compact_between hK hU hK0
  obtain ⟨κ, hκ⟩ := exists_gradientNorm_sq_le_of_vacuum_family (Ω := Icc (0 : ℝ) 1)
    (he := fun s => (G s).isFrame) (u := fun s y => (G s).vector (n y) y) (b := 0)
    hG.isFrameFamily (fun s => by rwa [hdir]) (fun s y => by rw [hdir, hn1]) isCompact_Icc
    hG.isSmoothFunctionFamily_field (isSmoothFunctionFamily_const contMDiff_const) hK hB hKB
    fun s hs z hz => (hB0 hz).2 s hs
  obtain ⟨ρ, hρ, hρσ⟩ := hB.exists_forall_le' (a := 0) hσ.norm.continuousOn
    fun z hz => norm_pos_iff.2 (hB0 hz).1
  obtain ⟨R, hR⟩ := exists_le_norm_sq_add_of_isMildPath (C := C) hD hG h hn hn1 hW hε hy hσ hσ0
    (lt_min hρ (show 0 < δ / (2 * (|κ| + 1)) by positivity))
  refine ⟨max R (max 1 (2 * |κ| / δ)), fun s hs r hr x hx hE hl z hz => ?_⟩
  rw [ge_iff_le, max_le_iff, max_le_iff] at hr
  have h1 := hκ s hs r hr.2.1 x hx _ (fun z hz => hR s hs r hr.1 x hx hE hl z
    ((min_le_left _ _).trans (hρσ z hz))) z hz
  have hr0 : 0 < r := by linarith [hr.2.1]
  have h2 : |κ| * |min ρ (δ / (2 * (|κ| + 1)))| ≤ δ / 2 := by
    rw [abs_of_pos (lt_min hρ (by positivity))]
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg κ)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg κ]
  have h3 := (div_le_iff₀' hδ).1 hr.2.2
  refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right h2 hr0.le]

end SeibergWitten.HeegaardPlug
