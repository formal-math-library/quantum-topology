/-
The energy of stationary solutions from their curvature off a closed set.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurrent
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.LargeField.VacuumZeros
import Canon.Lemmas.Analysis.NormedShortcuts
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The energy of solutions from their curvature off a closed set

A function `f` grows along an exact field over the closed set `Q`. Then the one-form of the field is
at most a multiple of the differential of `f` on the field, but for a small form and for one with
support off `Q`. The energies of stationary solutions for the differential of `f` are constant. So
the energies for the one-form are bounded if those for all forms with support off `Q` are.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.HasMildZeros.exists_energy_le_of_forall`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- If `ζ` is positive along `v` over `Q`, off the zeros, then a multiple of it exceeds `η`, but for
a small form and for one with support off `Q`. -/
private theorem exists_smul_eq_add {v η ζ : M → Fin 3 → ℝ} (hv : Continuous v)
    (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) (hζ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ζ)
    (hη0 : ∀ y, v y = 0 → η y = 0) (hζ0 : ∀ y, v y = 0 → ζ y = 0) {Q : Set M} (hQ : IsClosed Q)
    (h : ∀ y ∈ Q, v y ≠ 0 → 0 < ζ y ⬝ᵥ v y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (α β γ : M → Fin 3 → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ α ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ β ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ γ ∧
      C • ζ = η + α + β + γ ∧ tsupport α ⊆ Qᶜ ∧ (∀ y, ‖β y‖ ≤ δ) ∧ (∀ y, 0 ≤ γ y ⬝ᵥ v y) ∧
      ∀ y, v y = 0 → γ y = 0 := by
  have hcut {s t : Set M} (hs : IsClosed s) (ht : IsOpen t) (hst : s ⊆ t) :
      ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ᶠ x in 𝓝ˢ s, f x = 1) ∧ (∀ x ∉ t, f x = 0) ∧
        ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨f, h1, h2, h3⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (𝓡 3) hs
      (ht.interior_eq.symm ▸ hst)
    exact ⟨f, f.contMDiff, h1, h2, h3⟩
  have hoff {s : Set M} {f : M → ℝ} (hf : ∀ᶠ x in 𝓝ˢ s, f x = 1) {y : M}
      (hy : y ∈ closure {y | f y ≠ 1}) : y ∉ s := fun h => mem_closure_iff_frequently.1 hy
        ((eventually_nhdsSet_iff_forall.1 hf y h).mono fun _ => not_not.2)
  have hZ : IsClosed {y | v y = 0} := isClosed_eq hv continuous_const
  have hcη := hη.continuous.dotProduct hv
  have hcζ := hζ.continuous.dotProduct hv
  -- the form is small near the zeros
  obtain ⟨κ, hκ, hκ1, hκ0, hκI⟩ := hcut hZ (isOpen_lt hη.continuous.norm continuous_const)
    (t := {y | ‖η y‖ < δ / 2}) fun y hy => by simp [hη0 y hy, hδ]
  set K := closure {y | κ y ≠ 1}
  -- the multiple
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Q ∩ K, η y ⬝ᵥ v y < C * (ζ y ⬝ᵥ v y) := by
    have h1 : ∀ y ∈ Q ∩ K, 0 < ζ y ⬝ᵥ v y := fun y hy => h y hy.1 (hoff hκ1 hy.2)
    obtain ⟨B, hB⟩ := (hQ.inter isClosed_closure).isCompact.exists_bound_of_continuousOn
      (hcη.continuousOn.div hcζ.continuousOn fun y hy => (h1 y hy).ne')
    refine ⟨|B| + 1, by positivity, fun y hy => ?_⟩
    rw [← div_lt_iff₀ (h1 y hy)]
    exact ((le_abs_self _).trans ((hB y hy).trans (le_abs_self B))).trans_lt (lt_add_one _)
  obtain ⟨κ', hκ', hκ'1, hκ'0, hκ'I⟩ := hcut hZ
    ((isOpen_lt hζ.continuous.norm continuous_const).inter isClosed_closure.isOpen_compl)
    (t := {y | ‖ζ y‖ < δ / (2 * (C + 1))} ∩ Kᶜ) fun y hy => ⟨by
      simp only [mem_ofPred_eq, hζ0 y hy, norm_zero]
      positivity, fun h => hoff hκ1 h hy⟩
  set K' := closure {y | κ' y ≠ 1}
  obtain ⟨χ, hχ, hχ1, hχ0, hχI⟩ := hcut hQ
    (t := ({y | η y ⬝ᵥ v y < C * (ζ y ⬝ᵥ v y)} ∪ Kᶜ) ∩ ({y | 0 < ζ y ⬝ᵥ v y} ∪ K'ᶜ))
    (((isOpen_lt hcη (continuous_const.mul hcζ)).union isClosed_closure.isOpen_compl).inter
      ((isOpen_lt continuous_const hcζ).union isClosed_closure.isOpen_compl)) fun y hy =>
        ⟨or_iff_not_imp_right.2 fun h' => hC y ⟨hy, not_not.1 h'⟩,
          or_iff_not_imp_right.2 fun h' => h y hy (hoff hκ'1 (not_not.1 h'))⟩
  have hs {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => 1 - f y := contMDiff_const.sub hf
  have hCs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : M => C := contMDiff_const
  refine ⟨C, fun y => (1 - χ y) • (C • ζ y - η y), fun y => χ y • ((C * κ' y) • ζ y - κ y • η y),
    fun y => χ y • ((C * (1 - κ' y)) • ζ y - (1 - κ y) • η y),
    (hs hχ).smul ((hCs.smul hζ).sub hη),
    hχ.smul (((hCs.mul hκ').smul hζ).sub (hκ.smul hη)),
    hχ.smul (((hCs.mul (hs hκ')).smul hζ).sub ((hs hκ).smul hη)), funext fun y => ?_,
    fun y hy hyQ => ?_, fun y => ?_, fun y => ?_, fun y hy => by simp [hη0 y hy, hζ0 y hy]⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    module
  · refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 y hyQ] with z hz
    simp [hz]
  · have h1 : κ' y * ‖ζ y‖ ≤ δ / (2 * (C + 1)) := by
      by_cases hy : ‖ζ y‖ < δ / (2 * (C + 1))
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hκ'I y).2).trans hy.le
      · rw [hκ'0 y fun h => hy h.1, zero_mul]
        positivity
    have h2 : κ y * ‖η y‖ ≤ δ / 2 := by
      by_cases hy : ‖η y‖ < δ / 2
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hκI y).2).trans hy.le
      · rw [hκ0 y hy, zero_mul]
        positivity
    have h3 : C * (δ / (2 * (C + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    rw [norm_smul, Real.norm_of_nonneg (hχI y).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχI y).2).trans ((norm_sub_le _ _).trans ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hκI y).1,
      Real.norm_of_nonneg (mul_nonneg hC0 (hκ'I y).1), mul_assoc]
    linarith [mul_le_mul_of_nonneg_left h1 hC0]
  · rw [smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    by_cases hy : χ y = 0
    · rw [hy, zero_mul]
    obtain ⟨h1, h2⟩ := not_not.1 fun h => hy (hχ0 y h)
    refine mul_nonneg (hχI y).1 ?_
    by_cases hyK : y ∈ K
    · rw [hκ'0 y fun h => h.2 hyK]
      have h3 := h1.resolve_right fun h => h hyK
      have h4 : y ∈ K' := subset_closure fun h => by
        rw [hκ'0 y fun h => h.2 hyK] at h
        exact zero_ne_one h
      have h5 := h2.resolve_right fun h => h h4
      simp only [mem_ofPred_eq] at h3 h5
      nlinarith [(hκI y).1, (hκI y).2, mul_nonneg hC0 h5.le]
    · have h3 : κ y = 1 := not_not.1 fun h => hyK (subset_closure h)
      rw [h3, sub_self, zero_mul, sub_zero]
      by_cases h4 : y ∈ K'
      · have h5 := h2.resolve_right fun h => h h4
        exact mul_nonneg (mul_nonneg hC0 (sub_nonneg.2 (hκ'I y).2)) h5.le
      · have h5 : κ' y = 1 := not_not.1 fun h => h4 (subset_closure h)
        simp [h5]

variable [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}
  {n : M → Fin 3 → ℝ} {W : M → Fin 3 → ℝ} {τ : M → Fin 3 → Fin 3 → ℝ}

/-- **The energies of stationary solutions are bounded** if they are so off a closed set on which a
function grows along the field. -/
theorem HasMildZeros.exists_energy_le_of_forall (hG : G.HasMildZeros)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    (hW : IsVacuumData G.isFrame (fun x => G.vector (n x) x) G.field W τ)
    (hWi : Integrable W (frameVolume G.frame)) {Q : Set M} (hQ : IsClosed Q) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ x, G.field x = 0 → G.gradient f x = 0)
    (hfQ : ∀ x ∈ Q, G.field x ≠ 0 → 0 < G.gradient f x ⬝ᵥ G.field x) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {x : ℕ → MonopoleFloer.Field M}
    (hx : ∀ i, IsPath G.isFrame (fun y => G.vector (n y) y) G.field 0 (r i) fun _ => x i)
    (h : ∀ η, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η → tsupport η ⊆ Qᶜ → ∃ C, ∀ i,
      |VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W (x i)| ≤ C) :
    ∃ C, ∀ i, VortexLine.energy G.isFrame (fun y => G.vector (n y) y)
      (fun y k => G.form y fun _ => G.frame k y) W (x i) ≤ C := by
  have hd : SeibergWitten.direction G.isFrame (fun x => G.vector (n x) x) = n :=
    funext fun x => direction_sum_smul _ <| by simpa only [dotProduct, ← sq] using hn1 x
  set e : ℕ → (M → Fin 3 → ℝ) → ℝ := fun i η =>
    VortexLine.energy G.isFrame (fun y => G.vector (n y) y) η W (x i)
  set l : M → Fin 3 → ℝ := fun y k => G.form y fun _ => G.frame k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l := G.contMDiff_form
  have hcs (i : ℕ) (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y =>
      starCurvature G.isFrame (fun y => G.vector (n y) y) (x i).1 y k :=
    (isSmoothFunctionFamily_starCurvature (hd.symm ▸ hn)
      (isSmoothFunctionFamily_const (isPath_const_iff.1 (hx i)).1.1) k).contMDiff 0
  have hci (i : ℕ) : Integrable (starCurvature G.isFrame (fun y => G.vector (n y) y) (x i).1)
      (frameVolume G.frame) :=
    .of_eval fun k => MonopoleFloer.integrable_frameVolume G.isFrame (hcs i k).continuous
  have hadd (i : ℕ) {η ζ : M → Fin 3 → ℝ} (hη : Continuous η) (hζ : Continuous ζ) :
      e i (η + ζ) = e i η + e i ζ := by
    simp only [e, VortexLine.energy, ← mul_add, Pi.add_apply, add_dotProduct]
    exact congrArg _ (integral_add (integrable_dotProduct hη (hWi.sub (hci i)))
      (integrable_dotProduct hζ (hWi.sub (hci i))))
  have hg := G.contMDiff_gradient hf
  have hsmul (i : ℕ) (c : ℝ) (η : M → Fin 3 → ℝ) : e i (c • η) = c * e i η := by
    simp only [e, VortexLine.energy, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
      integral_const_mul, mul_left_comm c]
  -- the differential of the function
  have hgrad (i : ℕ) : e i (G.gradient f) =
      (4 * π)⁻¹ * ∫ y, G.gradient f y ⬝ᵥ W y ∂frameVolume G.frame := by
    have h1 : ∫ y, G.gradient f y ⬝ᵥ starCurvature G.isFrame (fun y => G.vector (n y) y)
        (x i).1 y ∂frameVolume G.frame = 0 :=
      (integral_sum_frameDeriv_mul_eq_zero G.isFrame hf (hcs i)
        (sum_frameDeriv_starCurvature (hd.symm ▸ hn) (fun y => by rw [hd, hn1])
          (isPath_const_iff.1 (hx i)).1.1)).2
    simp only [e, VortexLine.energy, dotProduct_sub]
    rw [integral_sub (integrable_dotProduct hg.continuous hWi)
      (integrable_dotProduct hg.continuous (hci i)), h1, sub_zero]
  generalize (4 * π)⁻¹ * ∫ y, G.gradient f y ⬝ᵥ W y ∂frameVolume G.frame = B at hgrad
  -- the mass
  obtain ⟨a, b, ha, hm⟩ := hG.exists_integral_le_mul_energy_add hn hn1 hWi
  set m : ℕ → ℝ := fun i =>
    ∫ y, r i * ‖spinorVector (n y) ((x i).2 y) - G.field y‖ ∂frameVolume G.frame
  set w := ∫ y, ‖W y‖ ∂frameVolume G.frame
  have hw : 0 ≤ w := integral_nonneg fun y => norm_nonneg _
  set K := w + |b| + a + 1
  have hK : 0 < K := by positivity
  obtain ⟨C, α, β, γ, hα, hβ, hγ, hsum, hαQ, hβδ, hγv, hγ0⟩ := exists_smul_eq_add
    G.contMDiff.continuous hl hg (fun y hy => funext fun k => by simp [l, hG.form_eq_zero y hy]) hf0
    hQ hfQ (δ := (4 * K)⁻¹) (by positivity)
  obtain ⟨A, hA⟩ := h α hα hαQ
  obtain ⟨V, hV⟩ := hG.exists_volume_le_sq
  obtain ⟨R, -, hR⟩ := exists_le_integral_sub_starCurvature_of_eq_zero (M := {(0 : ℝ)})
    (he := fun _ => G.isFrame) (u := fun _ y => G.vector (n y) y) (isFrameFamily_const G.isFrame)
    (isSmoothFunctionFamily_const (hd.symm ▸ hn)) (fun _ y => by rw [hd, hn1])
    (isSmoothFunctionFamily_const G.contMDiff) (fun _ => G.codifferential_eq_zero)
    isCompact_singleton ⟨V, fun _ _ => hV⟩ (fun _ => hW) (fun _ _ => hWi) (fun _ _ => le_rfl)
    (isClosed_eq G.contMDiff.continuous continuous_const) (fun _ _ _ h => h)
    (isSmoothFunctionFamily_const hγ) (fun _ _ => hγv) (fun _ _ => hγ0)
    (ε := (4 * K)⁻¹) (by positivity)
  have h1 : ∀ᶠ i in atTop, e i l ≤ 2 * (|C * B| + |A|) + 1 := by
    filter_upwards [hr.eventually_ge_atTop (max R 1)] with i hi
    have h2 := hm (r i) ((le_max_right _ _).trans hi) (x i) (hx i)
    have h3 := hR 0 rfl (r i) ((le_max_left _ _).trans hi) (x i) (hx i)
    have h4 := abs_energy_le hn hn1 hWi hβ.continuous hβδ
      (zero_le_one.trans ((le_max_right _ _).trans hi)) (hx i)
    simp only [hd] at h3
    have h5 := congrArg (e i) hsum
    rw [hsmul, hgrad, hadd i ((hl.add hα).add hβ).continuous hγ.continuous,
      hadd i (hl.add hα).continuous hβ.continuous, hadd i hl.continuous hα.continuous] at h5
    have h6 : 0 ≤ m i := integral_nonneg fun y =>
      mul_nonneg (zero_le_one.trans ((le_max_right _ _).trans hi)) (norm_nonneg _)
    have h7 : -((4 * K)⁻¹ * (m i + 1)) ≤ e i γ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (4 * π)⁻¹))
      rw [mul_neg, neg_le_neg_iff]
      exact mul_le_of_le_one_left (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))
    obtain h8 | h8 := le_total (e i l) 0
    · exact h8.trans (by positivity)
    have h9 {s : ℝ} (hs : s ≤ K * (1 + e i l)) : (4 * K)⁻¹ * s ≤ (1 + e i l) / 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have h10 : a * e i l + b + w + 1 ≤ K * (1 + e i l) := by
      have h10 : 0 ≤ (w + |b| + 1) * e i l := by positivity
      have h11 : K * (1 + e i l) = K + a * e i l + (w + |b| + 1) * e i l := by ring
      linarith [le_abs_self b]
    have h11 := h9 (s := w + m i) (by linarith)
    have h12 := h9 (s := m i + 1) (by linarith)
    have h13 := abs_le.1 h4
    have h14 := abs_le.1 (hA i)
    linarith [le_abs_self (C * B), le_abs_self A]
  obtain ⟨C', hC'⟩ := (isBoundedUnder_of_eventually_le h1).bddAbove_range
  exact ⟨C', fun i => hC' (mem_range_self i)⟩

end SeibergWitten.HeegaardPlug.ExactField
