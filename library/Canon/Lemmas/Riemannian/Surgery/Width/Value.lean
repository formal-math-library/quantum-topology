/-
The perturbed width of a class of sweep-outs.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.TimeSlope

/-!
# The perturbed width

The perturbed width of a class of sweep-outs is the infimum over the class of the supremum of the
perturbed energy of the slices.  It increases with the parameter, tends to the width as the
parameter tends to one, and two fields of forms that are comparable up to a factor close to one
have close widths.

## Main definitions

* `Riemannian.Width.perturbedWidth`.

## Main results

* `Riemannian.Width.perturbedWidth_le`, `Riemannian.Width.exists_le_perturbedWidth_add`: its two
  defining properties.
* `Riemannian.Width.perturbedWidth_mono`, `Riemannian.Width.tendsto_perturbedWidth`.
* `Riemannian.Width.perturbedWidth_le_of_le_mul`: comparison of two fields of forms.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G G₀ G₁ : E → E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} {𝒮 : Set (ℝ → ℂ → E)} {a a' : ℝ}

variable (G) in
/-- The perturbed width of a class of sweep-outs. -/
def perturbedWidth (a : ℝ) (𝒮 : Set (ℝ → ℂ → E)) : ℝ :=
  sInf {M | ∃ u ∈ 𝒮, ∀ s, perturbedEnergy G a (u s) ≤ M}

/-- The perturbed energy is non-negative. -/
theorem perturbedEnergy_nonneg (hp : ∀ x v, 0 ≤ G x v v) (ha : 1 ≤ a) (u : ℂ → E) :
    0 ≤ perturbedEnergy G a u :=
  integral_nonneg fun z => mul_nonneg (roundDensity_pos z).le
    ((roundEnergyDensity_nonneg hp u z).trans (le_perturb ha (roundEnergyDensity_nonneg hp u z)))

/-- The width is at most any bound of the slices of a member of the class. -/
theorem perturbedWidth_le (hp : ∀ x v, 0 ≤ G x v v) (ha : 1 ≤ a) {u : ℝ → ℂ → E} (hu : u ∈ 𝒮)
    {M : ℝ} (hM : ∀ s, perturbedEnergy G a (u s) ≤ M) : perturbedWidth G a 𝒮 ≤ M :=
  csInf_le ⟨0, fun _ ⟨v, _, hv⟩ => (perturbedEnergy_nonneg hp ha (v 0)).trans (hv 0)⟩ ⟨u, hu, hM⟩

/-- The slices of a sweep-out have bounded density against the round area. -/
theorem IsSweepOut.exists_bound (hs : ∀ x v w, G x v w = G x w v) (hG : Continuous G)
    {u : ℝ → ℂ → E} (hu : IsSweepOut K u) : ∃ B, ∀ s z, roundEnergyDensity G (u s) z ≤ B := by
  obtain ⟨hU, ⟨v, hv, huv⟩, -, h0, h1⟩ := hu
  have hc : ∀ f : ℝ → ℂ → E, ContDiff ℝ ∞ (Function.uncurry f) →
      Continuous fun q : ℝ × ℂ => roundEnergyDensity G (f q.1) q.2 := by
    intro f hf
    have hd : ∀ q : ℝ × ℂ, ∀ w : ℂ,
        fderiv ℝ (f q.1) q.2 w = fderiv ℝ (Function.uncurry f) q (0, w) := fun q w => by
      have h := (hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)
      have hc := (hf.differentiable (by simp) (q.1, q.2)).hasFDerivAt.comp q.2 h
      exact congrArg (fun L : ℂ →L[ℝ] E => L w) hc.fderiv
    have hf' := hf.continuous_fderiv (by simp)
    have hw : ∀ w : ℂ, Continuous fun q : ℝ × ℂ =>
        G (f q.1 q.2) (fderiv ℝ (f q.1) q.2 w) (fderiv ℝ (f q.1) q.2 w) := fun w => by
      simp only [hd]
      exact ((hG.comp hf.continuous).clm_apply (hf'.clm_apply continuous_const)).clm_apply
        (hf'.clm_apply continuous_const)
    exact (((hw 1).add (hw Complex.I)).div_const 2).div
      (continuous_roundDensity.comp continuous_snd) fun q => (roundDensity_pos q.2).ne'
  obtain ⟨B₁, hB₁⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn (hc u hU).continuousOn
  obtain ⟨B₂, hB₂⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn (hc v hv).continuousOn
  have hB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, roundEnergyDensity G (u s) z ≤ max B₁ B₂ := by
    intro s hsI z
    rcases le_or_gt ‖z‖ 1 with hz | hz
    · exact ((Real.le_norm_self _).trans
        (hB₁ (s, z) ⟨hsI, mem_closedBall_zero_iff.2 hz⟩)).trans (le_max_left _ _)
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
    have he : u s =ᶠ[𝓝 z] fun w => v s w⁻¹ :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz0) fun w hw => huv s w hw
    have hmem : (s, z⁻¹) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1 :=
      ⟨hsI, by rw [mem_closedBall_zero_iff, norm_inv]; exact inv_le_one_of_one_le₀ hz.le⟩
    have hvd : Differentiable ℝ (v s) :=
      (hv.comp (contDiff_prodMk_right s)).differentiable (by simp)
    have heq : roundEnergyDensity G (u s) z = roundEnergyDensity G (v s) z⁻¹ := by
      rw [← roundEnergyDensity_inv hs hz0 (hvd _)]
      simp only [roundEnergyDensity, meanDensity, he.fderiv_eq, huv s z hz0]
    exact heq ▸ ((Real.le_norm_self _).trans (hB₂ _ hmem)).trans (le_max_right _ _)
  refine ⟨max B₁ B₂, fun s z => ?_⟩
  rcases le_total s 0 with h | h
  · rw [show u s = u 0 from funext fun w => (h0 s h w).trans (h0 0 le_rfl w).symm]
    exact hB 0 (left_mem_Icc.2 zero_le_one) z
  rcases le_total s 1 with h' | h'
  · exact hB s ⟨h, h'⟩ z
  · rw [show u s = u 1 from funext fun w => (h1 s h' w).trans (h1 1 le_rfl w).symm]
    exact hB 1 (right_mem_Icc.2 zero_le_one) z

/-- The energies of the slices of a sweep-out are bounded, and their perturbations are uniformly
close to them for parameters near one. -/
theorem IsSweepOut.eventually_perturbedEnergy_le (hs : ∀ x v w, G x v w = G x w v)
    (hp : ∀ x v, 0 ≤ G x v v) (hG : Continuous G) {u : ℝ → ℂ → E} (hu : IsSweepOut K u) {ε : ℝ}
    (hε : 0 < ε) :
    (∀ b, 1 ≤ b → ∃ M, ∀ s, perturbedEnergy G b (u s) ≤ M) ∧
      ∀ᶠ b in 𝓝[>] (1 : ℝ), ∀ s,
        perturbedEnergy G b (u s) ≤ perturbedEnergy G 1 (u s) + ε := by
  obtain ⟨B, hB⟩ := hu.exists_bound hs hG
  have hB0 : 0 ≤ B := (roundEnergyDensity_nonneg hp _ 0).trans (hB 0 0)
  have hm : ∀ s, AEStronglyMeasurable (roundEnergyDensity G (u s)) volume := fun s =>
    (((hu.isSphereMap s).continuous_meanDensity hG).div continuous_roundDensity
      fun z => (roundDensity_pos z).ne').aestronglyMeasurable
  have key : ∀ b, 1 ≤ b → ∀ s, perturbedEnergy G b (u s) ≤ perturbedEnergy G 1 (u s) +
      ((1 + 2 * B) ^ (b - 1) - 1) * B * ∫ z, roundDensity z := by
    intro b hb s
    have h0 := roundEnergyDensity_nonneg hp (u s)
    have hi := integrable_perturb hb (hm s) h0 (hB s)
    have hi1 := integrable_perturb le_rfl (hm s) h0 (hB s)
    rw [perturbedEnergy, perturbedEnergy, ← integral_const_mul,
      ← integral_add hi1 (integrable_roundDensity.const_mul _)]
    refine integral_mono hi (hi1.add (integrable_roundDensity.const_mul _)) fun z => ?_
    have hle : perturb b (roundEnergyDensity G (u s) z) ≤
        roundEnergyDensity G (u s) z + ((1 + 2 * B) ^ (b - 1) - 1) * B := by
      have h1 : (1 + 2 * roundEnergyDensity G (u s) z) ^ (b - 1) ≤ (1 + 2 * B) ^ (b - 1) :=
        Real.rpow_le_rpow (by linarith [h0 z]) (by linarith [hB s z]) (by linarith)
      have h2 : 1 ≤ (1 + 2 * roundEnergyDensity G (u s) z) ^ (b - 1) :=
        Real.one_le_rpow (by linarith [h0 z]) (by linarith)
      nlinarith [perturb_le_rpow_mul hb (h0 z), h0 z, hB s z]
    show roundDensity z * perturb b _ ≤ roundDensity z * perturb 1 _ + _
    rw [perturb_one]
    calc roundDensity z * perturb b (roundEnergyDensity G (u s) z)
        ≤ roundDensity z *
          (roundEnergyDensity G (u s) z + ((1 + 2 * B) ^ (b - 1) - 1) * B) :=
          mul_le_mul_of_nonneg_left hle (roundDensity_pos z).le
      _ = _ := by ring
  have hA : 0 ≤ ∫ z, roundDensity z := integral_nonneg fun z => (roundDensity_pos z).le
  refine ⟨fun b hb => ⟨B * (∫ z, roundDensity z) +
    ((1 + 2 * B) ^ (b - 1) - 1) * B * ∫ z, roundDensity z, fun s => (key b hb s).trans ?_⟩, ?_⟩
  · have h1 : perturbedEnergy G 1 (u s) ≤ B * ∫ z, roundDensity z := by
      rw [perturbedEnergy, ← integral_const_mul]
      refine integral_mono (integrable_perturb le_rfl (hm s) (roundEnergyDensity_nonneg hp _) (hB s))
        (integrable_roundDensity.const_mul _) fun z => ?_
      show roundDensity z * perturb 1 _ ≤ B * roundDensity z
      rw [perturb_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (hB s z) (roundDensity_pos z).le
    linarith
  · have hc : ContinuousAt (fun b : ℝ => ((1 + 2 * B) ^ (b - 1) - 1) * B * ∫ z, roundDensity z) 1 :=
      (((continuousAt_const.rpow (continuousAt_id.sub continuousAt_const)
        (Or.inl (by linarith))).sub continuousAt_const).mul continuousAt_const).mul
          continuousAt_const
    filter_upwards [eventually_mem_nhdsWithin, (hc.eventually (eventually_le_nhds
      (show ((1 + 2 * B) ^ ((1 : ℝ) - 1) - 1) * B * ∫ z, roundDensity z < ε by
        simpa using hε))).filter_mono nhdsWithin_le_nhds] with b (hb : 1 < b) hbε s
    linarith [key b hb.le s]

variable (h𝒮 : ∀ u ∈ 𝒮, IsSweepOut K u) (hne : 𝒮.Nonempty) (hs : ∀ x v w, G x v w = G x w v)
  (hp : ∀ x v, 0 ≤ G x v v) (hG : Continuous G)
include h𝒮 hne hs hp hG

/-- Members of the class come arbitrarily close to the width. -/
theorem exists_le_perturbedWidth_add (ha : 1 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ 𝒮, ∀ s, perturbedEnergy G a (u s) ≤ perturbedWidth G a 𝒮 + ε := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨M, hM⟩ := ((h𝒮 u hu).eventually_perturbedEnergy_le hs hp hG hε).1 a ha
  obtain ⟨M', ⟨v, hv, hvM⟩, hlt⟩ := exists_lt_of_csInf_lt
      (s := {M | ∃ u ∈ 𝒮, ∀ s, perturbedEnergy G a (u s) ≤ M}) ⟨M, u, hu, hM⟩
    (lt_add_of_pos_right (perturbedWidth G a 𝒮) hε)
  exact ⟨v, hv, fun s => (hvM s).trans hlt.le⟩

/-- The width increases with the parameter. -/
theorem perturbedWidth_mono (ha : 1 ≤ a) (h : a ≤ a') :
    perturbedWidth G a 𝒮 ≤ perturbedWidth G a' 𝒮 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, hu, hb⟩ := exists_le_perturbedWidth_add h𝒮 hne hs hp hG (ha.trans h) hε
  refine perturbedWidth_le hp ha hu fun s => le_trans ?_ (hb s)
  exact integral_mono (((h𝒮 u hu).isSphereMap s).integrable_perturb hs hp hG ha).1
    (((h𝒮 u hu).isSphereMap s).integrable_perturb hs hp hG (ha.trans h)).1 fun z =>
      mul_le_mul_of_nonneg_left (perturb_mono (by linarith) h (roundEnergyDensity_nonneg hp _ z))
        (roundDensity_pos z).le

/-- **The perturbed widths tend to the width.** -/
theorem tendsto_perturbedWidth :
    Tendsto (fun b => perturbedWidth G b 𝒮) (𝓝[>] 1) (𝓝 (perturbedWidth G 1 𝒮)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨u, hu, hb⟩ :=
    exists_le_perturbedWidth_add h𝒮 hne hs hp hG le_rfl (show (0 : ℝ) < ε / 3 by linarith)
  filter_upwards [eventually_mem_nhdsWithin, ((h𝒮 u hu).eventually_perturbedEnergy_le hs hp hG
    (show (0 : ℝ) < ε / 3 by linarith)).2] with b (hb1 : 1 < b) hbε
  have h1 := perturbedWidth_mono h𝒮 hne hs hp hG le_rfl hb1.le
  have h2 : perturbedWidth G b 𝒮 ≤ perturbedWidth G 1 𝒮 + ε / 3 + ε / 3 :=
    perturbedWidth_le hp hb1.le hu fun s => (hbε s).trans (by linarith [hb s])
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

omit hs hp hG in
/-- Fields of forms comparable up to the factor `1 + c` have comparable widths. -/
theorem perturbedWidth_le_of_le_mul (hs₀ : ∀ x v w, G₀ x v w = G₀ x w v)
    (hp₀ : ∀ x v, 0 ≤ G₀ x v v) (hG₀ : Continuous G₀) (hs₁ : ∀ x v w, G₁ x v w = G₁ x w v)
    (hp₁ : ∀ x v, 0 ≤ G₁ x v v) (hG₁ : Continuous G₁) (ha : 1 ≤ a) (ha2 : a ≤ 2) {c : ℝ}
    (hc : 0 ≤ c) (hc4 : c ≤ 1 / 4) (hle : ∀ x ∈ K, ∀ v, G₁ x v v ≤ (1 + c) * G₀ x v v) :
    perturbedWidth G₁ a 𝒮 ≤
      (1 + 4 * c) * perturbedWidth G₀ a 𝒮 + 2 * c * ∫ z, roundDensity z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, hu, hb⟩ := exists_le_perturbedWidth_add h𝒮 hne hs₀ hp₀ hG₀ ha
    (show (0 : ℝ) < ε / (1 + 4 * c) by positivity)
  refine perturbedWidth_le hp₁ ha hu fun s => ?_
  have hi := (((h𝒮 u hu).isSphereMap s).integrable_perturb hs₀ hp₀ hG₀ ha).1
  have hi₁ := (((h𝒮 u hu).isSphereMap s).integrable_perturb hs₁ hp₁ hG₁ ha).1
  have hK := (h𝒮 u hu).2.2.1
  have h : perturbedEnergy G₁ a (u s) ≤
      (1 + 4 * c) * perturbedEnergy G₀ a (u s) + 2 * c * ∫ z, roundDensity z := by
    rw [perturbedEnergy, perturbedEnergy, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi.const_mul _) (integrable_roundDensity.const_mul _)]
    refine integral_mono hi₁ ((hi.const_mul _).add (integrable_roundDensity.const_mul _))
      fun z => ?_
    set e₁ := roundEnergyDensity G₁ (u s) z
    set e₀ := roundEnergyDensity G₀ (u s) z
    have h1 : 0 ≤ e₁ := roundEnergyDensity_nonneg hp₁ _ z
    have h0 : 0 ≤ e₀ := roundEnergyDensity_nonneg hp₀ _ z
    have he : e₁ ≤ (1 + c) * e₀ := by
      simp only [e₁, e₀, roundEnergyDensity, ← mul_div_assoc, meanDensity]
      refine div_le_div_of_nonneg_right ?_ (roundDensity_pos z).le
      linarith [hle _ (hK s z) (fderiv ℝ (u s) z 1), hle _ (hK s z) (fderiv ℝ (u s) z Complex.I)]
    have hw : 0 ≤ (1 + 2 * e₁) ^ (a - 1) := Real.rpow_nonneg (by linarith) _
    have hT := add_mul_le_perturb ha h1 (e' := e₀) h0
    have hF := rpow_mul_sub_perturb_le ha h1
    have hP : e₁ ≤ perturb a e₁ := le_perturb ha h1
    have hq : perturb a e₁ ≤ perturb a e₀ + c * (a * perturb a e₁ + (a - 1) / 2) := by
      have h2 : (1 + 2 * e₁) ^ (a - 1) * e₁ ≤ (1 + c) * ((1 + 2 * e₁) ^ (a - 1) * e₀) := by
        calc (1 + 2 * e₁) ^ (a - 1) * e₁ ≤ (1 + 2 * e₁) ^ (a - 1) * ((1 + c) * e₀) :=
              mul_le_mul_of_nonneg_left he hw
          _ = _ := by ring
      have h3 : (1 + 2 * e₁) ^ (a - 1) * (e₁ - e₀) * (1 + c) ≤
          c * ((1 + 2 * e₁) ^ (a - 1) * e₁) := by nlinarith
      have h4 : c * ((1 + 2 * e₁) ^ (a - 1) * e₁) ≤ c * (a * perturb a e₁ + (a - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      have h5 : 0 ≤ c * (a * perturb a e₁ + (a - 1) / 2) :=
        mul_nonneg hc (by nlinarith)
      by_cases h6 : (1 + 2 * e₁) ^ (a - 1) * (e₁ - e₀) ≤ 0
      · linarith
      · nlinarith
    have hq' : perturb a e₁ ≤ (1 + 4 * c) * perturb a e₀ + 2 * c := by
      have h0' : 0 ≤ perturb a e₀ := h0.trans (le_perturb ha h0)
      have h1' : 0 ≤ perturb a e₁ := h1.trans hP
      have h7 : perturb a e₁ * (1 - 2 * c) ≤ perturb a e₀ + c := by
        nlinarith [mul_nonneg (mul_nonneg hc h1') (show 0 ≤ 2 - a by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right h7 (show 0 ≤ 1 + 4 * c by linarith),
        mul_nonneg (mul_nonneg hc h1') (show (0 : ℝ) ≤ 1 - 4 * c by linarith)]
    calc roundDensity z * perturb a e₁
        ≤ roundDensity z * ((1 + 4 * c) * perturb a e₀ + 2 * c) :=
          mul_le_mul_of_nonneg_left hq' (roundDensity_pos z).le
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_left (hb s) (show (0 : ℝ) ≤ 1 + 4 * c by linarith)
  rw [mul_add, mul_div_cancel₀ _ (show (1 + 4 * c) ≠ 0 by positivity)] at hm
  linarith

end Riemannian.Width
