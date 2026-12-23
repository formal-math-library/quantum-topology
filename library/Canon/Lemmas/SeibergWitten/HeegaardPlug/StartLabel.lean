/-
The labels and the energies of monopoles near static approximate solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EnergyOff
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StationaryEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine

/-!
# Labels and energies of monopoles near a start

Let the spinor of an approximate solution of the monopole equations have the phase of the section of
a generator. Then the monopoles near this solution are near the generator, and their energies tend
to its action.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.IsVariant.exists_hasLabel_of_isNearbyEnd`
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SymmetricProductSpace SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L E μ ε : ℝ}
  {F : PlugField o ι a b c thin T L} {A Q : Set M} {G : ExactField o} {n W : M → Fin 3 → ℝ}
  {τ : M → Fin 3 → Fin 3 → ℝ} {y : SymmetricProductSpace S g} {k : ℕ} {σ : M → ℍ[ℝ]} {f : M → ℝ}

/-- **Monopoles near a start** whose spinor has the phase of the section of a generator are near it,
and their energies tend to its action. -/
theorem PlugField.IsVariant.exists_hasLabel_of_isNearbyEnd (hD : IsPlugDiagram a b c T)
    (h : F.IsVariant A G E μ) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) (hε : F.IsFine ε)
    (hy : y ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hσ : F.IsLabelSection G n y k σ) (hG : G.HasMildZeros) (hQ : IsClosed Q)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, G.field x = 0 → G.gradient f x = 0)
    (hfQ : ∀ x ∈ Q, G.field x ≠ 0 → 0 < G.gradient f x ⬝ᵥ G.field x) :
    ∃ δ > 0, ∀ (p : ℝ) (B φ : ℝ → M → ℍ[ℝ]) (V : ℝ → M → SpinorPair)
      (x : ℝ → MonopoleFloer.Field M), p ≤ 1 / 8 →
      (∀ᶠ r in atTop, FurtherProofs.MonopoleKnot.IsMonopole G.isFrame
          (fun y => G.vector (n y) y) (fun _ => (r • G.field, 0)) (x r) ∧
        IsNearbyEnd G.frame p √r (B r) (φ r) (V r) (x r) ∧
        windowMean G.frame (pathError G.isFrame (fun y => G.vector (n y) y)
          (fun _ => r • G.field) (fun _ => B r) fun _ => φ r) 0 ≤ 1 ∧
        ∃ q ∈ gaugeGroup M, ∀ z ∈ F.screen, δ ≤ ‖σ z‖ →
          ‖spinorSMul (n z) (q z) (φ r z) - (√r / ‖σ z‖) • σ z‖ ≤ √r / 64) →
      (∀ η > 0, ∀ᶠ r in atTop, ∀ z ∈ F.middle, η ≤ ‖σ z‖ →
        r * √(G.field z ⬝ᵥ G.field z) ≤ ‖φ r z‖ ^ 2 + η * r) →
      (∀ D, IsCompact D → Disjoint D Q → ∃ C, ∀ᶠ r in atTop,
        ∫ z in D, ‖spinorVector (n z) (φ r z) - r • G.field z‖ ∂frameVolume G.frame ≤ C) →
      (∀ᶠ r in atTop, F.HasLabel n ε y k ((x r).1, (√r)⁻¹ • (x r).2)) ∧
        ∀ η > 0, ∀ᶠ r in atTop, |VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
          (fun y k => G.form y fun _ => G.frame k y) W (x r) - (F.action y + k)| ≤ g * μ + η := by
  have hdir : direction G.isFrame (fun y => G.vector (n y) y) = n := funext fun y =>
    direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hn1 y
  obtain ⟨δ, hδ, h2⟩ := h.exists_hasLabel hD hε hy hσ
  refine ⟨δ, hδ, fun p B φ V x hp h3 h4 h5 => ?_⟩
  have hρ : Tendsto (fun r : ℝ => √r) atTop atTop := Real.tendsto_sqrt_atTop
  obtain ⟨r₀, h6⟩ := eventually_atTop.1 (h3.and (eventually_ge_atTop 1))
  have hv (r : ℝ) (hr : r₀ ≤ r) := (h6 r hr).1.2.1
  -- the variation is small
  have hV (η : ℝ) (hη : 0 < η) : ∀ᶠ r in atTop, ∀ z, ‖(V r z).snd‖ ≤ η * √r := by
    have h8 : ∀ᶠ ρ : ℝ in atTop, η⁻¹ ≤ ρ ^ (3 / 8 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
    filter_upwards [hρ.eventually h8, eventually_ge_atTop r₀, eventually_ge_atTop 1]
      with r h9 h10 h11 z
    have hr1 : 1 ≤ √r := by rwa [Real.one_le_sqrt]
    have hr0 : 0 < √r := by linarith
    refine ((WithLp.norm_snd_le _ _).trans ((hv r h10).norm_le z)).trans ?_
    rw [← div_le_iff₀' hη, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans ?_
    rw [← Real.rpow_add hr0]
    exact (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : _ ≤ (1 : ℝ))).trans_eq
      (Real.rpow_one _)
  have hp' (r : ℝ) : perturbation G.field 0 r = fun _ => (r • G.field, 0) := by
    funext _
    exact Prod.ext (funext fun z => funext fun j => by simp [perturbation]) rfl
  have hx (r : ℝ) (hr : r₀ ≤ r) : FurtherProofs.MonopoleKnot.IsMonopole G.isFrame
      (fun y => G.vector (n y) y) (perturbation G.field 0 r) (x r) := by
    rw [hp']
    exact (h6 r hr).1.1
  have hxs (r : ℝ) (hr : r₀ ≤ r) : IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 r
      fun _ => ((x r).1, (√r)⁻¹ • (x r).2) := by
    have hr0 : 0 < r := one_pos.trans_le (h6 r hr).2
    rw [isPath_const_iff_gradient hr0, smul_inv_smul₀ (Real.sqrt_pos.2 hr0).ne']
    exact ⟨⟨(hx r hr).smooth.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (hx r hr).smooth.2⟩, (hx r hr).gradient_eq_zero⟩
  have hBs (r : ℝ) (hr : r₀ ≤ r) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B r) := by
    have h8 := contMDiff_star_quaternion
      ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp (hv r hr).contMDiff)
    refine ((imQCLM.contMDiff.comp (hx r hr).smooth.1).add (h8.add h8)).congr fun z => ?_
    exact (sub_eq_iff_eq_add.1 ((hv r hr).form_eq z)).trans (congrArg _ (two_mul _))
  have hφs (r : ℝ) (hr : r₀ ≤ r) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ r) :=
    ((hx r hr).smooth.2.sub ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp (hv r hr).contMDiff)).congr
      fun z => eq_sub_of_add_eq ((hv r hr).spinor_eq z)
  -- the generator
  have h8 : ∀ᶠ r in atTop, F.HasLabel n ε y k ((x r).1, (√r)⁻¹ • (x r).2) := by
    filter_upwards [hV (1 / 64) (by norm_num), eventually_ge_atTop r₀] with r h8 h9
    obtain ⟨⟨-, -, -, q, hq, h10⟩, h11⟩ := h6 r h9
    have hr0 : 0 < √r := Real.sqrt_pos.2 (one_pos.trans_le h11)
    refine h2 _ q hq (isPath_const_iff.1 (hxs r h9)).1 fun z hz hz' => ?_
    have hn2 : n z 0 ^ 2 + n z 1 ^ 2 + n z 2 ^ 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hn1 z
    have h12 : spinorSMul (n z) (q z) ((√r)⁻¹ • (x r).2 z) - ‖σ z‖⁻¹ • σ z = (√r)⁻¹ •
        (spinorSMul (n z) (q z) (φ r z) - (√r / ‖σ z‖) • σ z +
          spinorSMul (n z) (q z) (V r z).snd) := by
      rw [← (hv r h9).spinor_eq z, spinorSMul_smul, spinorSMul_add, smul_add, smul_add, smul_sub,
        smul_smul, show (√r)⁻¹ * (√r / ‖σ z‖) = ‖σ z‖⁻¹ by field_simp]
      abel
    have h13 := norm_add_le (spinorSMul (n z) (q z) (φ r z) - (√r / ‖σ z‖) • σ z)
      (spinorSMul (n z) (q z) (V r z).snd)
    rw [norm_spinorSMul hn2 (hq.2 z)] at h13
    change ‖spinorSMul (n z) (q z) ((√r)⁻¹ • (x r).2 z) - _‖ ≤ _
    rw [h12, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0]
    linarith [h10 z hz hz', h8 z]
  -- the length of the spinor
  have h9 (η : ℝ) (hη : 0 < η) : ∀ᶠ r in atTop, ∀ z ∈ F.middle, η ≤ ‖σ z‖ →
      √(G.field z ⬝ᵥ G.field z) ≤ ‖(√r)⁻¹ • (x r).2 z‖ ^ 2 + η := by
    have h9 : Continuous fun z => √(G.field z ⬝ᵥ G.field z) :=
      (G.contMDiff.continuous.dotProduct G.contMDiff.continuous).sqrt
    obtain ⟨R, hR⟩ := (isCompact_range h9).bddAbove
    replace hR (z : M) : √(G.field z ⬝ᵥ G.field z) ≤ max R 1 ^ 2 :=
      ((hR (mem_range_self z)).trans (le_max_left _ _)).trans
        (le_self_pow₀ (le_max_right _ _) two_ne_zero)
    have hR1 : 1 ≤ max R 1 := le_max_right _ _
    generalize max R 1 = R at hR hR1
    filter_upwards [h4 (η / 4) (by positivity), hV (min 1 (η / (4 * R))) (by positivity),
      eventually_ge_atTop r₀] with r h10 h11 h12 z hz hz'
    have hr0 : 0 < r := one_pos.trans_le (h6 r h12).2
    have hs0 : 0 < √r := Real.sqrt_pos.2 hr0
    have hs2 : √r * √r = r := Real.mul_self_sqrt hr0.le
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, mul_pow, inv_pow, Real.sq_sqrt hr0.le]
    have h13 := h10 z hz (by linarith)
    have h14 := h11 z
    have h15 : ‖φ r z‖ ≤ ‖(x r).2 z‖ + ‖(V r z).snd‖ := by
      rw [← (hv r h12).spinor_eq z]
      simpa using norm_sub_le (φ r z + (V r z).snd) (V r z).snd
    rw [min_mul_of_nonneg _ _ hs0.le, le_min_iff, one_mul] at h14
    have h16 : ‖(V r z).snd‖ * (4 * R) ≤ η * √r := by
      rw [← le_div_iff₀ (by positivity)]
      exact h14.2.trans_eq (by ring)
    have h17 := norm_nonneg (V r z).snd
    have h18 := norm_nonneg ((x r).2 z)
    rcases le_total (R * √r) ‖(x r).2 z‖ with h19 | h19
    · have h20 := pow_le_pow_left₀ (by positivity) h19 2
      rw [mul_pow, Real.sq_sqrt hr0.le] at h20
      have h21 : R ^ 2 ≤ r⁻¹ * ‖(x r).2 z‖ ^ 2 := by rwa [le_inv_mul_iff₀ hr0, mul_comm]
      linarith [hR z]
    · have h20 : r * √(G.field z ⬝ᵥ G.field z) ≤ ‖(x r).2 z‖ ^ 2 + η * r := by
        have h21 : ‖(V r z).snd‖ * (R * √r) ≤ η / 4 * (√r * √r) := by
          linarith [mul_le_mul_of_nonneg_right h16 hs0.le]
        rw [hs2] at h21
        have h22 := mul_le_mul_of_nonneg_left h19 h17
        have h23 := mul_le_mul_of_nonneg_left
          (h14.1.trans (le_mul_of_one_le_left hs0.le hR1)) h17
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h15 2]
      have h21 : √(G.field z ⬝ᵥ G.field z) ≤ r⁻¹ * (‖(x r).2 z‖ ^ 2 + η * r) := by
        rwa [le_inv_mul_iff₀ hr0]
      rw [mul_add, mul_comm η r, inv_mul_cancel_left₀ hr0.ne'] at h21
      exact h21
  -- the energy is bounded
  obtain ⟨C, h10⟩ : ∃ C, ∀ᶠ r in atTop, VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
      (fun y k => G.form y fun _ => G.frame k y) W (x r) ≤ C := by
    by_contra! h10
    have h11 (i : ℕ) : ∃ r : ℝ, max r₀ i ≤ r ∧ (i : ℝ) <
        VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
          (fun y k => G.form y fun _ => G.frame k y) W (x r) := by
      obtain ⟨r, h11, h12⟩ := ((h10 i).and_eventually (eventually_ge_atTop (max r₀ i))).exists
      exact ⟨r, h12, h11⟩
    choose r hr hE using h11
    have h12 (η : M → Fin 3 → ℝ) (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
        (hηQ : tsupport η ⊆ Qᶜ) : ∃ C, ∀ i,
        |VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W (x (r i))| ≤ C := by
      obtain ⟨K', hK', h13⟩ := exists_abs_integral_starCurvature_le_of_support (he := G.isFrame)
        (u := fun y => G.vector (n y) y) (hdir.symm ▸ hn) hη
        fun _ => image_eq_zero_of_notMem_tsupport
      obtain ⟨C, hC⟩ := h5 (tsupport η) (isClosed_tsupport η).isCompact
        (disjoint_left.2 fun z hz => hηQ hz)
      have hri : Tendsto r atTop atTop :=
        tendsto_atTop_mono (fun i => (le_max_right _ _).trans (hr i)) tendsto_natCast_atTop_atTop
      have h14 : IsBoundedUnder (· ≤ ·) atTop fun i =>
          |VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W (x (r i))| := by
        refine ⟨(4 * Real.pi)⁻¹ * (|∫ y, η y ⬝ᵥ W y ∂frameVolume G.frame| + K' * (1 + C + 1 + 1)),
          eventually_map.2 ?_⟩
        filter_upwards [hri.eventually hC] with i h14
        have h15 := (le_max_left _ _).trans (hr i)
        have h16 := hv _ h15
        obtain ⟨⟨-, -, h17, -⟩, h18⟩ := h6 _ h15
        have hr1 : 1 ≤ √(r i) := by rwa [Real.one_le_sqrt]
        have h19 := h13 (r i • G.field) (x (r i)).1 (B (r i)) (φ (r i)) (V (r i))
          (G.contMDiff.continuous.const_smul (r i)) (hBs _ h15)
          (hφs _ h15) h16.contMDiff h16.form_eq
        rw [hdir] at h19
        have h20 (q : ℝ) (hq : q ≤ 0) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ √(r i) ^ q) : s ^ 2 ≤ 1 :=
          pow_le_one₀ hs0 (hs.trans (Real.rpow_le_one_of_one_le_of_nonpos hr1 hq))
        have h21 := pow_le_one₀ (Real.sqrt_nonneg _) h17 (n := 2)
        have h22 := h20 _ (by linarith) (Real.sqrt_nonneg _) h16.windowMean_le
        have h23 : Continuous (starCurvature G.isFrame (fun y => G.vector (n y) y) (x (r i)).1) :=
          continuous_pi fun k => ((isSmoothFunctionFamily_starCurvature (hdir.symm ▸ hn)
            (LargeField.isSmoothFunctionFamily_const (hx _ h15).smooth.1) k).contMDiff 0).continuous
        have := isFiniteMeasure_frameVolume G.isFrame
        rw [VortexLine.energy, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simp only [dotProduct_sub]
        rw [integral_sub (integrable_dotProduct hη.continuous hWi)
          ((hη.continuous.dotProduct h23).integrable_of_hasCompactSupport (.of_compactSpace _))]
        refine (abs_sub _ _).trans (add_le_add_right (h19.trans ?_) _)
        refine mul_le_mul_of_nonneg_left ?_ hK'
        exact add_le_add (add_le_add (add_le_add_right h14 1) h21) h22
      obtain ⟨C, hC⟩ := h14.bddAbove_range
      exact ⟨C, fun i => hC (mem_range_self i)⟩
    obtain ⟨C, hC⟩ := hG.exists_energy_le_of_forall hn hn1 hW hWi hQ hf hf0 hfQ
      (tendsto_atTop_mono (fun i => (le_max_right _ _).trans (hr i)) tendsto_natCast_atTop_atTop)
      (fun i => hxs (r i) ((le_max_left _ _).trans (hr i))) h12
    obtain ⟨i, hi⟩ := exists_nat_gt C
    exact (hi.trans (hE i)).not_ge (hC i)
  refine ⟨h8, fun η hη => ?_⟩
  obtain ⟨R, δ', hδ', h11⟩ := h.exists_abs_energy_sub_le hD hn hn1 hW hWi hε hy hσ hη C
  filter_upwards [h8, h9 δ' hδ', h10, eventually_ge_atTop r₀, eventually_ge_atTop R]
    with r h12 h13 h14 h15 h16
  exact h11 r h16 ((x r).1, (√r)⁻¹ • (x r).2) (hxs r h15) h14 h12 h13

end SeibergWitten.HeegaardPlug
