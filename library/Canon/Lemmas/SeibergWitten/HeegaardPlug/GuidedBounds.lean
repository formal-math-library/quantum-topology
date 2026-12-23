/-
Solutions whose zeros are near a surface along a moving field have the expected size.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedShort
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.MovingPath.BoundsOver
import Canon.Lemmas.SeibergWitten.MovingPath.LimitLine
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeCurvature

/-!
# Solutions near surfaces along a moving field

Large multiples of a moving field that follows a holomorphic disc are perturbations of the
Seiberg-Witten equations. If the zeros of solutions tend to the surface of the disc and to the short
orbit, the solutions have the expected size at all times, off the zeros of the field. We need only
that there are functions that increase along the field near the surface, so there may be a page
outside the plug, too. For the short orbit the result is known if the curvature near it is bounded
at early times.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_norm_winding_lt`: the late points of the
  surface of a disc.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.haveBoundsOver`: the size of solutions.
-/

open Filter Manifold MeasureTheory Metric Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The directions of two vectors. -/
private theorem mul_norm_sub_le {v d : Fin 3 → ℝ} {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hv : v ⬝ᵥ v = 1) (hd : d ⬝ᵥ d = 1) : l * ‖v - d‖ ≤ 4 * ‖l • v - m • d‖ := by
  have h1 := abs_norm_sub_norm_le (imQCLM (l • v)) (imQCLM (m • d))
  rw [← map_sub, map_smul, map_smul, norm_smul, norm_smul, imQCLM_apply, imQCLM_apply,
    imQCLM_apply, norm_imQ hv, norm_imQ hd, mul_one, mul_one, Real.norm_of_nonneg hl,
    Real.norm_of_nonneg hm] at h1
  have h2 : l • imQCLM (v - d) = imQCLM (l • v - m • d) - (l - m) • imQCLM d := by
    simp only [map_sub, map_smul]
    module
  have h3 := congrArg norm h2 ▸ norm_sub_le (imQCLM (l • v - m • d)) ((l - m) • imQCLM d)
  rw [norm_smul, norm_smul, imQCLM_apply, imQCLM_apply, imQCLM_apply, norm_imQ hd, mul_one,
    Real.norm_of_nonneg hl, Real.norm_eq_abs] at h3
  have h4 : ‖v - d‖ ≤ ‖imQ (v - d)‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => abs_apply_le_norm_imQ (v - d) k
  linarith [mul_le_mul_of_nonneg_left h4 hl, VortexLine.norm_imQ_le (a := l • v - m • d)]

private theorem norm_sq_le_dotProduct (v : Fin 3 → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  refine (Real.le_sqrt (norm_nonneg v) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).1
    ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => Real.abs_le_sqrt ?_)
  rw [sq]
  exact Finset.single_le_sum (f := fun k => v k * v k) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ k)

section

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)} {σ : ℝ → Y → ℍ[ℝ]} {Z : Set (ℝ × Y)}

/-- A section that is small near the set `Z` only is bounded below off `Z`. -/
private theorem exists_le_norm (hκ : Continuous κ) (hκ' : Function.Injective κ)
    (hσ : ∀ η > 0, ∃ δ > 0, IsNearOver κ univ η {p | ‖σ p.1 p.2‖ < δ} Z) {L U : Set Y}
    (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U) {T : ℝ} (h : ∀ p ∈ Z, T ≤ |p.1| → p.2 ∉ U) :
    ∃ δ > 0, ∀ t, ∀ y ∈ L, T + 1 ≤ |t| → δ ≤ ‖σ t y‖ := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.exists_pos_forall_lt_edist (hL.image hκ)
    (hU.isClosed_compl.isCompact.image hκ).isClosed (disjoint_image_of_injective hκ'
      (disjoint_compl_right_iff_subset.2 hLU))
  obtain ⟨δ, hδ, h2⟩ := hσ (min ρ 1) (by positivity)
  refine ⟨δ, hδ, fun t y hy ht => not_lt.1 fun h3 => ?_⟩
  obtain ⟨q, hq, h4⟩ := h2 (t, y) h3 trivial
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h4
  have h5 := h q hq (by
    have h5 := (abs_sub_abs_le_abs_sub t q.1).trans (h4.1.trans (min_le_right _ _))
    linarith)
  have h6 := h1 _ ⟨y, hy, rfl⟩ _ ⟨q.2, h5, rfl⟩
  rw [edist_dist, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at h6
  exact (h4.2.trans (min_le_left _ _)).not_gt h6

end

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- At late times the surface of a disc is very near the short orbit, or it is not near it. -/
theorem AlignedField.IsGuided.exists_norm_winding_lt (h : N.IsGuided K κ ℓ η q G ξ X)
    (hT : 6 < T) (hTi : Irrational T) (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 0 < B) (hε : 0 < ε)
    (hq : ∃ R : ℝ, ∀ ζ : ℂ, ζ.re ∈ Icc ε (1 - ε) → ∀ p ∈ points (narrowDisc ε μ q ζ),
      p ∈ c.symm '' closedBall 0 1 → |ζ.im| ≤ R) {r : ℝ} (hr : 0 < r) :
    ∃ R, ∀ x ∈ N.surface q ξ, R ≤ |x.1| → x.2 ∈ F.short.image F.short.radius →
      ‖F.winding x.2‖ < 1 → ‖F.winding x.2‖ < r := by
  obtain ⟨R, hR⟩ := hq
  have hT0 : 0 < 2 * π / T := by positivity
  refine ⟨R + |Real.log r / (2 * π / T)| + 1, fun x hx ht hs hw => ?_⟩
  obtain ⟨ζ, hζ, p, hp, hp0, rfl⟩ := (h.mem_surface_iff_of_mem_short hT hTi hμ hd hB hs).1 hx
  have h1 := F.winding_page (p, 2 - ζ.re) (PlugField.mem_page_source_of_mem_Ioo hp0
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩)
  change ‖F.winding (F.page (p, 2 - ζ.re))‖ < _ at hw ⊢
  rw [h1, norm_exp_time] at hw ⊢
  rw [Real.exp_lt_one_iff] at hw
  have h2 : F.height p < 0 := neg_of_mul_neg_right hw hT0.le
  have h3 := hR ζ hζ p hp (by_contra fun h3 => h2.ne (F.height_eq_zero p h3))
  change _ ≤ |ζ.im - F.height p| at ht
  rw [← Real.lt_log_iff_exp_lt hr, mul_comm, ← lt_div_iff₀ hT0]
  have h4 := abs_sub ζ.im (F.height p)
  rw [abs_of_neg h2] at h4
  linarith [neg_abs_le (Real.log r / (2 * π / T))]

/-- A one-form along the short orbit, which is closed near the orbit. -/
private theorem exists_shortForm {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hr₂ : ∀ x, ‖F.winding x‖ < r₂ → x ∈ F.short.image F.short.radius) :
    ∃ α : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ α ∧
      (∀ y, ∃ c ∈ Icc (0 : ℝ) 1, α y = c • ![1, 0, 0]) ∧
      (∀ y, ‖F.winding y‖ ≤ r₁ → α y = ![1, 0, 0]) ∧ (∀ y, r₂ ≤ ‖F.winding y‖ → α y = 0) ∧
      ∀ y, ‖F.winding y‖ ∉ Icc r₁ r₂ → ∀ k, frameCurl he (fun i y => α y i) k y = 0 := by
  set χ : ℂ → ℝ := fun w => Real.smoothTransition ((r₂ ^ 2 - ‖w‖ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
  have hr' : 0 < r₂ ^ 2 - r₁ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hr hr₁.le two_ne_zero)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have h1 (y : M) (hy : ‖F.winding y‖ ≤ r₁) :
      χ (F.winding y) • (![1, 0, 0] : Fin 3 → ℝ) = ![1, 0, 0] := by
    have h1 : χ (F.winding y) = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hr').2 (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) _))
    rw [h1, one_smul]
  have h2 (y : M) (hy : r₂ ≤ ‖F.winding y‖) : χ (F.winding y) • (![1, 0, 0] : Fin 3 → ℝ) = 0 := by
    have h2 : χ (F.winding y) = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (pow_le_pow_left₀ (hr₁.trans hr).le hy 2)) hr'.le)
    rw [h2, zero_smul]
  have hw := F.contMDiff_winding.continuous.norm
  refine ⟨fun y => χ (F.winding y) • ![1, 0, 0],
    (hχ.contMDiff.comp F.contMDiff_winding).smul contMDiff_const, fun y => ⟨χ (F.winding y),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩, h1, h2,
    fun y hy k => ?_⟩
  rw [mem_Icc, not_and_or, not_le, not_le] at hy
  obtain hy | hy := hy
  · obtain ⟨p, hp, rfl⟩ := hr₂ y (hy.trans hr)
    obtain ⟨m, hm⟩ := F.short_rotation
    refine (frameCurl_congr _ (fun i => ?_) k).trans ((VortexPosition.frameCurl_tube
      (he := he) (T := F.short.congr hFN) (fun t => ⟨hm t, F.short_shear t⟩)
      (contMDiff_const (c := ![1, 0, 0])) (c := 1) (fun _ _ => rfl) hp).2 k)
    filter_upwards [(isOpen_lt hw continuous_const).mem_nhds hy] with x hx
      using congrFun (h1 x (le_of_lt hx)) i
  · refine (frameCurl_congr _ (μ' := fun _ _ => 0) (fun i => ?_) k).trans
      (by simp [frameCurl, FrameHodge.frameDeriv_constant])
    filter_upwards [(isOpen_lt continuous_const hw).mem_nhds hy] with x hx
      using congrFun (h2 x (le_of_lt hx)) i

variable [T2Space M] [CompactSpace M]

/-- An inequality for a moving field holds for the stopped field, too. -/
private theorem le_stoppedField_dotProduct {A' : Set M} {G₁ G₂ : ExactField o}
    (hG : IsMovingField G A' G₁ G₂) {x : M} {w : Fin 3 → ℝ} {m : ℝ}
    (h : ∀ t, m ≤ w ⬝ᵥ (G t).field x) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    m ≤ w ⬝ᵥ stoppedField G G₁ G₂ R t x :=
  hG.stoppedField_mem (K := {v | m ≤ w ⬝ᵥ v})
    (convex_halfSpace_ge ⟨dotProduct_add w, fun c => dotProduct_smul c w⟩ m)
    (isClosed_le continuous_const (continuous_const.dotProduct continuous_id)) h hR t

/-- The length of the stopped field. -/
private theorem exists_le_sqrt {A' : Set M} {G₁ G₂ : ExactField o} (hG : IsMovingField G A' G₁ G₂)
    {L : Set M} (h : ∃ c > 0, ∀ y ∈ L, ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 ∧ ∀ s, c ≤ v ⬝ᵥ (G s).field y) :
    ∃ c > 0, ∀ y ∈ L, ∀ R t, 0 ≤ R →
      c ≤ √(stoppedField G G₁ G₂ R t y ⬝ᵥ stoppedField G G₁ G₂ R t y) := by
  obtain ⟨c, hc, h1⟩ := h
  refine ⟨c, hc, fun y hy R t hR => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨v, hv, h2⟩ := h1 y hy
  set w := stoppedField G G₁ G₂ R t y
  have h3 : (v ⬝ᵥ w) ^ 2 ≤ v ⬝ᵥ v * (w ⬝ᵥ w) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
  have h4 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact (pow_le_pow_left₀ hc.le (le_stoppedField_dotProduct hG h2 hR t) 2).trans
    (h3.trans (mul_le_of_le_one_left h4 hv))

omit [T2Space M] [CompactSpace M] in
/-- A moving field that follows a disc has no zeros where the aligned field has none. -/
theorem AlignedField.IsGuided.exists_le_dotProduct (h : N.IsGuided K κ ℓ η q G ξ X) {L : Set M}
    (hL : IsCompact L) (hLN : ∀ y ∈ L, N.field y ≠ 0) :
    ∃ c > 0, ∀ y ∈ L, ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 ∧ ∀ s, c ≤ v ⬝ᵥ (G s).field y := by
  have hN := N.contMDiff.continuous
  have h0 (y : M) (hy : y ∈ L) : 0 < N.field y ⬝ᵥ N.field y :=
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h0 =>
      hLN y hy (dotProduct_self_eq_zero.1 h0.symm)
  obtain ⟨c, hc, h1⟩ := hL.exists_forall_le' (a := 0)
    (f := fun y => (√(N.field y ⬝ᵥ N.field y))⁻¹ * min (15 / 16) (N.field y ⬝ᵥ N.field y))
    (((hN.dotProduct hN).sqrt.continuousOn.inv₀ fun y hy => (Real.sqrt_pos.2 (h0 y hy)).ne').mul
      (continuous_const.min (hN.dotProduct hN)).continuousOn) fun y hy => by
        have := h0 y hy
        positivity
  refine ⟨c, hc, fun y hy => ⟨(√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y, ?_, fun s =>
    (h1 y hy).trans ?_⟩⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (h0 y hy).le, inv_mul_cancel₀ (h0 y hy).ne']
  · rw [smul_dotProduct, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain h2 | h2 := h.field_eq_or s y
    · exact h2 ▸ min_le_right _ _
    · exact (min_le_left _ _).trans (h2.2.trans_eq (dotProduct_comm _ _))

variable [MeasurableSpace M] [BorelSpace M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A flux near the short orbit. -/
private theorem abs_integral_dotProduct_le {m : Measure M} [IsFiniteMeasure m]
    {α f : M → Fin 3 → ℝ} (hf : Continuous f) {L V : Set M} (hL : IsClosed L) (hLV : L ⊆ V)
    (h : ∀ y, ∃ c ∈ Icc (0 : ℝ) 1, α y = c • ![1, 0, 0]) (h0 : ∀ y ∉ L, α y = 0) :
    |∫ y, α y ⬝ᵥ f y ∂m| ≤ ∫ y in V, ‖f y‖ ∂m := by
  have h1 : Integrable (fun y => ‖f y‖) m :=
    hf.norm.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 := setIntegral_mono_set (μ := m) h1.integrableOn (.of_forall fun _ => norm_nonneg _)
    hLV.eventuallyLE
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (h1.indicator hL.measurableSet)
      (.of_forall fun y => ?_)).trans ((integral_indicator hL.measurableSet).trans_le h2))
  by_cases hy : y ∈ L
  · obtain ⟨c, hc, h3⟩ := h y
    have h4 : (c • ![1, 0, 0]) ⬝ᵥ f y = c * f y 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    simp only [h3, indicator_of_mem hy]
    rw [h4, abs_mul, abs_of_nonneg hc.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans (norm_le_pi_norm (f y) 0)
  · simp [h0 y hy, indicator_of_notMem hy]

/-- **Solutions near a surface** have the expected size at all times, if there are functions that
increase along the moving field near the surface. The field has no zeros but those of `N`. At late
times the surface is very near the short orbit, or it is not near it. -/
theorem AlignedField.haveBoundsOver (N : AlignedField F A H P ν ε δ μ B)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {A' : Set M}
    {G₁ G₂ : ExactField o} (hG : IsMovingField G A' G₁ G₂) (hframe : G₁.frame = e)
    (hGN : ∀ L, IsCompact L → (∀ y ∈ L, N.field y ≠ 0) →
      ∃ c > 0, ∀ y ∈ L, ∃ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 ∧ ∀ s, c ≤ v ⬝ᵥ (G s).field y) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, e k y = F.frame k y)
    (hGF : ∀ t, ∀ y ∈ F.short.image F.short.radius, ‖F.winding y‖ < 1 / 2 →
      (G t).field y = ![1, 0, 0]) {Z : Set (ℝ × M)}
    (hZ : N.HasTimes G {y | ∃ t, (t, y) ∈ Z}) (hZ' : ∀ r > 0, ∃ R, ∀ x ∈ Z, R ≤ |x.1| →
      x.2 ∈ F.short.image F.short.radius → ‖F.winding x.2‖ < 1 → ‖F.winding x.2‖ < r)
    {u : (y : M) → TangentSpace (𝓡 3) y}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {m : ℕ} {τ : M → EuclideanSpace ℝ (Fin m)} (hτ : Continuous τ) (hτ' : Function.Injective τ)
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs e σ)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ}
      (Z ∪ {p | F.winding p.2 = 0}))
    {E : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {J : Type*} [Finite J]
    {z : J → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, HasZeroLimit he u E r
      (fun n t y => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t y) σ (z j))
    {V : Set M} (hV : ∀ t, V ∈ 𝓝 (F.short (t, 0))) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ j, ∃ᶠ t in atBot,
      ∫ y in V, ‖MonopoleFloer.starCurvature he u (z j n t).1 y‖ ∂frameVolume e ≤ C)
    {O : Set M} (hO : ∀ y ∈ O, N.field y ≠ 0) {D : ℝ → M → Fin 3 → ℝ}
    (hD : ∀ t, ∀ y ∈ O, D t y = fieldDirection (fun t => (G t).field) t y) :
    HaveBoundsOver he u r
      (fun n t y => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t y) D O z := by
  intro A₀ hA₀ hA₀O
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have := isFiniteMeasure_frameVolume he
  have hB0 : 0 < B := H.core_pos.trans hB
  have hw := F.contMDiff_winding.continuous.norm
  have hON : IsOpen {y | N.field y ≠ 0} := isOpen_ne_fun N.contMDiff.continuous continuous_const
  have hz0 (j : Fin g ⊕ Fin g) : N.field (N.handle j 0) = 0 := by
    rw [(N.isScaled j).field_apply 0 (mem_ball_self hB0), H.field_zero, smul_zero]
  -- the tube about the short orbit
  obtain ⟨r₀, hr₀, h1⟩ := F.exists_forall_mem_short F.short.radius_pos le_rfl
  obtain ⟨r₃, hr₃, h2⟩ : ∃ r > 0, ∀ x, ‖F.winding x‖ < r → x ∈ V := by
    obtain ⟨r, hr, h2⟩ := (isOpen_interior (s := V)).isClosed_compl.isCompact.exists_forall_le'
      hw.continuousOn (a := 0) fun x hx => norm_pos_iff.2 fun h => by
        obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h
        exact hx (mem_interior_iff_mem_nhds.2 (hV t))
    exact ⟨r, hr, fun x hx => by_contra fun h => absurd hx
      (not_lt.2 (h2 x fun h' => h (interior_subset h')))⟩
  set r₂ := min (1 / 2) (min r₀ r₃) / 2
  have hr₂ : 0 < r₂ := by positivity
  have h3 (x : M) (hx : ‖F.winding x‖ ≤ r₂) :
      ‖F.winding x‖ < 1 / 2 ∧ x ∈ F.short.image F.short.radius ∧ x ∈ V := by
    have h3 := hx.trans_lt (half_lt_self (by positivity : 0 < min (1 / 2) (min r₀ r₃)))
    rw [lt_min_iff, lt_min_iff] at h3
    exact ⟨h3.1, h1 x h3.2.1, h2 x h3.2.2⟩
  have hL₂ : IsClosed {x | ‖F.winding x‖ ≤ r₂} := isClosed_le hw continuous_const
  have hL₁ : IsClosed {x | ‖F.winding x‖ ∈ Icc (r₂ / 2) r₂} := isClosed_Icc.preimage hw
  obtain ⟨α, hα, hα1, hα2, hα3, hα4⟩ := exists_shortForm he hFN (half_pos hr₂)
    (half_lt_self hr₂) fun x hx => (h3 x hx.le).2.1
  -- the function along the surface
  obtain ⟨A₁, hA₁, hA₁', hA₁N⟩ := exists_compact_between (hA₀.union hL₂.isCompact) hON
    (union_subset (hA₀O.trans hO) fun x hx h0 => by
      obtain ⟨j, rfl⟩ := AlignedField.exists_handle_eq hB h0
      exact (hH j _ ((N.handle j).map_source
        ((N.isScaled j).source_eq ▸ mem_ball_self hB0))).not_gt (h3 _ hx).1)
  obtain ⟨f, C₀, hf, hf0, hC₀, hC2, hC1, hf1⟩ := hZ A₁ᶜ (fun j =>
    hA₁.isClosed.isOpen_compl.mem_nhds fun h0 => hA₁N h0 (hz0 j)) _ (half_pos hr₂)
  obtain ⟨W, c₀, hW, hCW, hc₀, hf1⟩ := exists_isOpen_growsAt hC₀ hf1
  set p : M → Fin 3 → ℝ := fun y k => frameDeriv e k f y
  have hp (s : ℝ) : (G s).gradient f = p := by
    funext y k
    rw [ExactField.gradient, hG.frame_eq s, hframe]
  simp only [hp] at hf1
  set B₁ := tsupport p ∪ {x | ‖F.winding x‖ ≤ r₂}
  have hB₁ : IsCompact B₁ := ((isClosed_tsupport p).union hL₂).isCompact
  have hB₁N (y : M) (hy : y ∈ B₁) : N.field y ≠ 0 := fun h0 => by
    obtain hy | hy := hy
    · obtain ⟨j, rfl⟩ := AlignedField.exists_handle_eq hB h0
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
      filter_upwards [(hf0 j).eventually_nhds] with y (hy : f =ᶠ[𝓝 y] fun _ => f (N.handle j 0))
      funext k
      simp only [p, frameDeriv, hy.mfderiv_eq, mfderiv_const]
      rfl
    · exact hA₁N (interior_subset (hA₁' (.inr hy))) h0
  obtain ⟨B₂, hB₂, hB₂', hB₂N⟩ :=
    exists_compact_between (hB₁.union hA₁) hON (union_subset hB₁N hA₁N)
  obtain ⟨c, hc, hc1⟩ := exists_le_sqrt hG (hGN _ hB₂ hB₂N)
  obtain ⟨M₀, hM₀⟩ := hG.exists_derivSize_stoppedField_le 3
  -- late the section is not small off the short orbit
  obtain ⟨R₀, hR₀⟩ := hZ' (r₂ / 4) (by positivity)
  obtain ⟨δ₁, hδ₁, h4⟩ := exists_le_norm hτ hτ' hσ' hW.isClosed_compl.isCompact
    hC₀.isClosed.isOpen_compl (compl_subset_compl.2 hCW) (T := -1) fun x hx _ => by
      rw [notMem_compl_iff]
      exact hx.elim (fun h => hC2 ⟨x.1, h⟩) (hC1 x.2)
  obtain ⟨δ₂, hδ₂, h5⟩ := exists_le_norm hτ hτ' hσ' hL₁.isCompact
    (U := F.short.image F.short.radius ∩ {x | ‖F.winding x‖ ∈ Ioo (r₂ / 4) 1})
    ((F.short.isOpen_image F.isFrame le_rfl).inter (isOpen_Ioo.preimage hw))
    (fun x hx => ⟨(h3 x hx.2).2.1, by linarith [hx.1], by linarith [(h3 x hx.2).1]⟩) (T := R₀)
    fun x hx ht hU => by
      obtain hx | hx := hx
      · exact (hR₀ x hx ht hU.1 hU.2.2).not_gt hU.2.1
      · have h6 := hU.2.1
        rw [show F.winding x.2 = 0 from hx, norm_zero] at h6
        linarith
  have hδ := lt_min hδ₁ hδ₂
  obtain ⟨D₁, hD₁⟩ := exists_isLineOver he hc M₀ E (half_pos hδ)
  set c' := min (c₀ / (3 * (|M₀| + 1))) 1
  have hc' : 0 < c' := by positivity
  have h6 (y : M) (hy : y ∈ A₁) (hyw : r₂ / 2 ≤ ‖F.winding y‖) (hyW : y ∈ W) : c' ≤ ‖p y‖ := by
    have h6 := (le_stoppedField_dotProduct hG (fun s => (hf1 s y hyW).2 fun h =>
      h.elim (· hy) hyw.not_gt) le_rfl 0).trans
        ((le_abs_self _).trans (LargeField.abs_dotProduct_le _ _))
    have h7 := (norm_le_derivSize (e := G₁.frame) 3 _ 0 y).trans ((hM₀ 0).2 0 y)
    refine (min_le_left _ _).trans ((div_le_iff₀ (by positivity)).2 (h6.trans ?_))
    nlinarith [mul_le_mul_of_nonneg_left h7 (norm_nonneg (p y)), le_abs_self M₀,
      mul_le_mul_of_nonneg_left (le_abs_self M₀) (norm_nonneg (p y)), norm_nonneg (p y)]
  have h7 (t : ℝ) (y : M) (hy : y ∉ W) : min δ₁ δ₂ ≤ ‖σ t y‖ :=
    (min_le_left _ _).trans (h4 t y hy (by simp))
  have h8 (y : M) (hy : y ∈ A₁) (t : ℝ) :
      c' ≤ ‖p y‖ ∨ c' ≤ ‖α y‖ ∨ min δ₁ δ₂ ≤ ‖σ t y‖ := by
    by_cases hyW : y ∈ W
    · obtain hyw | hyw := le_total (r₂ / 2) ‖F.winding y‖
      · exact .inl (h6 y hy hyw hyW)
      · refine .inr (.inl ((min_le_right _ _).trans ?_))
        rw [hα2 y hyw]
        exact (norm_le_pi_norm (![1, 0, 0] : Fin 3 → ℝ) 0).trans' (by simp)
    · exact .inr (.inr (h7 t y hyW))
  obtain ⟨κ₁, hκ₁, h9⟩ := exists_isBoundedAt_over (he := he) (u := u) (K := A₀) hdir hn
    (max D₁ (max 1 (D₁ / c₀))) (max (4 * E) C) (T := max (R₀ + 1) 0) (le_max_right _ _) hδ hc' hσ
    isOpen_interior hB₁ (fun y hy => hB₂' (.inl hy)) hf
    (fun y hy k => congrFun (image_eq_zero_of_notMem_tsupport fun h => hy (.inl h)) k) hα
    (fun y hy => hα3 y (le_of_lt (not_le.1 fun h => hy (.inr h)))) hL₁.isCompact
    (fun y hy => hB₂' (.inl (.inr hy.2))) hα4
    (fun y hy t => (em (y ∈ W)).imp (h6 y (interior_subset (hA₁' (.inr hy.2))) hy.1) (h7 t y))
    (fun y hy t ht => (min_le_right _ _).trans (h5 t y hy ((le_max_left _ _).trans ht)))
    isOpen_interior (fun y hy => hB₂' (.inr (interior_subset hy)))
    (fun y hy => h8 y (interior_subset hy)) hA₀ (subset_union_left.trans hA₁')
  have hA₀B (y : M) (hy : y ∈ A₀) : y ∈ interior B₂ :=
    hB₂' (.inr (interior_subset (hA₁' (.inl hy))))
  refine ⟨max κ₁ (max D₁ (4 / c)), ?_⟩
  filter_upwards [hD₁ univ_mem hr (fun n => (hM₀ _).1) (fun n t y hy => ⟨hframe ▸ (hM₀ _).2 t y,
    hc1 y (interior_subset hy) _ t (sq_nonneg _)⟩) (fun j => (hz j).over univ),
    hr.eventually_ge_atTop κ₁, hr.eventually hG.eventually_mul_norm_sub_le, hC]
    with n ⟨l, v, h10, h11, h12⟩ hrn h13 hC
  have hrn0 : 0 < r n := by linarith
  refine ⟨l, v, fun t y hy => ⟨?_, (h11 t y (hA₀B y hy)).2.mono ?_, ?_⟩, fun j => ?_⟩
  · rw [mul_smul, h10]
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · obtain ⟨h14, h15⟩ := h11 t y (hA₀B y hy)
    have h16 : 0 < (G t).field y ⬝ᵥ (G t).field y :=
      (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h0 => by
        obtain ⟨c, hc, h17⟩ := hGN {y} isCompact_singleton (by simpa using hO y (hA₀O hy))
        obtain ⟨v, -, h17⟩ := h17 y rfl
        exact (hc.trans_le (h17 t)).ne' (by rw [dotProduct_self_eq_zero.1 h0.symm, dotProduct_zero])
    have h17 : √((G t).field y ⬝ᵥ (G t).field y) ≠ 0 := (Real.sqrt_pos.2 h16).ne'
    have h18 := mul_norm_sub_le (m := √((G t).field y ⬝ᵥ (G t).field y)) (d := D t y)
      h15.length_bounds.2.1.le (Real.sqrt_nonneg _) h15.eventually_dotProduct_self.self_of_nhds (by
        rw [hD t y (hA₀O hy), fieldDirection, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h16.le, inv_mul_cancel₀ h16.ne'])
    rw [hD t y (hA₀O hy), fieldDirection, smul_inv_smul₀ h17, h10] at h18
    rw [hD t y (hA₀O hy), fieldDirection]
    have h19 := hc1 y (interior_subset (hA₀B y hy)) (Real.log (r n) ^ 2) t (sq_nonneg _)
    rw [← h14] at h19
    refine le_trans ((le_div_iff₀ hc).2 ?_) ((le_max_right _ _).trans (le_max_right _ _))
    nlinarith [h13 t y, mul_le_mul_of_nonneg_left h18 hrn0.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h19 (norm_nonneg
        (v t y - (√((G t).field y ⬝ᵥ (G t).field y))⁻¹ • (G t).field y))) hrn0.le]
  · obtain ⟨h14, h15⟩ := h12 j
    have hv (t : ℝ) (y : M) (hy : ‖F.winding y‖ ≤ r₂) : v t y = ![1, 0, 0] := by
      have h16 := hG.stoppedField_mem (K := {![1, 0, 0]}) (convex_singleton _) isClosed_singleton
        (fun s => hGF s y (h3 y hy).2.1 (h3 y hy).1)
        (sq_nonneg (Real.log (r n))) t
      have h17 := (h11 t y (hB₂' (.inl (.inr hy)))).1
      rw [mem_singleton_iff] at h16
      rw [h16] at h17
      have h18 := h10 t y
      rw [h16, h17] at h18
      simpa using h18
    have h16 := h9 l v (r n) _ hrn ⟨h14.smooth, fun t y hy =>
      (h14.isFieldAt t y hy).mono (le_max_left _ _), h14.isPathAt,
        (h14.mono (le_max_left (4 * E) C) hrn0.le).integral_le⟩
      (fun t y hy hσ => h15 t y hy (by linarith)) (fun t y hy => ?_)
      (fun t y hy => (hv t y hy.2).trans (hv 0 y hy.2).symm) ?_
    · refine ⟨fun t y hy => ((h16 t).2 y hy).mono (le_max_left _ _) hrn0, fun s => ?_⟩
      obtain rfl | ⟨y₀, hy₀⟩ := A₀.eq_empty_or_nonempty
      · simpa using .inl (by linarith)
      refine (setIntegral_mono_set ?_ (.of_forall fun _ => by positivity)
        (prod_mono_left (Icc_subset_Icc_left (by linarith))).eventuallyLE).trans
          ((h16 s).1.trans (le_max_left _ _))
      have h17 := (isSmoothFunctionFamily_defect (h11 0 y₀ (hA₀B y₀ hy₀)).2.smooth_length
        h14.smooth).continuous.abs
      exact (continuous_const.mul h17).continuousOn.integrableOn_compact (isCompact_Icc.prod hA₀)
    · by_cases hyW : y ∈ W
      swap
      · exact .inl (h7 t y hyW)
      refine .inr ⟨?_, ?_⟩
      · obtain hw | hw := le_total r₂ ‖F.winding y‖
        · simp [hα3 y hw]
        obtain ⟨c₁, hc₁, h17⟩ := hα1 y
        rw [hv t y hw, h17]
        have h18 : ‖(![1, 0, 0] : Fin 3 → ℝ)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by fin_cases k <;> simp
        have h19 : ‖c₁ • (![1, 0, 0] : Fin 3 → ℝ)‖ ≤ c₁ := by
          rw [norm_smul, Real.norm_of_nonneg hc₁.1]
          exact mul_le_of_le_one_right hc₁.1 h18
        have h20 : (c₁ • ![1, 0, 0]) ⬝ᵥ (![1, 0, 0] : Fin 3 → ℝ) = c₁ := by
          simp [dotProduct, Fin.sum_univ_three]
        rw [h20]
        have h21 := (le_max_left 1 (D₁ / c₀)).trans (le_max_right D₁ _)
        nlinarith [norm_nonneg (c₁ • (![1, 0, 0] : Fin 3 → ℝ)), hc₁.1, hc₁.2]
      · obtain ⟨h17, h18⟩ := h11 t y (hB₂' (.inl hy))
        have h19 := le_stoppedField_dotProduct hG (fun s => (hf1 s y hyW).1)
          (sq_nonneg (Real.log (r n))) t
        rw [← h10 t y, dotProduct_smul, smul_eq_mul] at h19
        have h20 := norm_sq_le_dotProduct (p y)
        have h21 : 0 ≤ p y ⬝ᵥ v t y := nonneg_of_mul_nonneg_right
          ((mul_nonneg hc₀.le ((sq_nonneg _).trans h20)).trans h19) h18.length_bounds.2.1
        have h22 : ‖p y‖ ^ 2 ≤ D₁ / c₀ * (p y ⬝ᵥ v t y) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
          nlinarith [mul_le_mul_of_nonneg_right h18.length_bounds.2.2 h21]
        exact h22.trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) h21)
    · obtain ⟨t, ht, ht'⟩ :=
        ((hC j).and_eventually (eventually_le_atBot (-max (R₀ + 1) 0))).exists
      refine ⟨t, ht', (abs_integral_dotProduct_le (continuous_pi fun k => ?_) hL₂
        (fun x hx => (h3 x hx).2.2) hα1 fun y hy => hα3 y (not_le.1 hy).le).trans
          (ht.trans (le_max_right _ _))⟩
      exact ((isSmoothFunctionFamily_starCurvature (a := fun t => (z j n t).1) hdir h14.smooth.1
        k).contMDiff t).continuous

/-- **Solutions near the surface of a disc** have the expected size at all times. -/
theorem AlignedField.IsGuided.haveBoundsOver (h : N.IsGuided K κ ℓ η q G ξ X) {A' : Set M}
    {G₁ G₂ : ExactField o} (hG : IsMovingField G A' G₁ G₂) (hμ : 0 < μ) (hB : H.core < B)
    (hH : ∀ j, ∀ x ∈ (N.handle j).target, 1 / 2 < ‖F.winding x‖)
    (hFN : ∀ y ∈ F.short.image F.short.radius, ∀ k, N.frame k y = F.frame k y) {Z : Set (ℝ × M)}
    (hZ : N.HasTimes G {y | ∃ t, (t, y) ∈ Z}) (hZ' : ∀ r > 0, ∃ R, ∀ x ∈ Z, R ≤ |x.1| →
      x.2 ∈ F.short.image F.short.radius → ‖F.winding x.2‖ < 1 → ‖F.winding x.2‖ < r)
    {u : (y : M) → TangentSpace (𝓡 3) y}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    {m : ℕ} {τ : M → EuclideanSpace ℝ (Fin m)} (hτ : Continuous τ) (hτ' : Function.Injective τ)
    {σ : ℝ → M → ℍ[ℝ]} (hσ : HasBoundedDerivs N.frame σ)
    (hσ' : ∀ η > 0, ∃ δ > 0, IsNearOver τ univ η {p | ‖σ p.1 p.2‖ < δ}
      (Z ∪ {p | F.winding p.2 = 0}))
    {E : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {J : Type*} [Finite J]
    {z : J → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ j, HasZeroLimit N.isFrame u E r
      (fun n t y => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t y) σ (z j))
    {V : Set M} (hV : ∀ t, V ∈ 𝓝 (F.short (t, 0))) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∀ j, ∃ᶠ t in atBot,
      ∫ y in V, ‖MonopoleFloer.starCurvature N.isFrame u (z j n t).1 y‖ ∂frameVolume N.frame ≤ C)
    {O : Set M} (hO : ∀ y ∈ O, N.field y ≠ 0) {D : ℝ → M → Fin 3 → ℝ}
    (hD : ∀ t, ∀ y ∈ O, D t y = fieldDirection (fun t => (G t).field) t y) :
    HaveBoundsOver N.isFrame u r
      (fun n t y => r n • stoppedField G G₁ G₂ (Real.log (r n) ^ 2) t y) D O z :=
  N.haveBoundsOver N.isFrame hG ((hG.frame_eq 0).symm.trans (h.frame_eq 0))
    (fun _ => h.exists_le_dotProduct) hB hH hFN
    (fun t _ hy hw => h.field_short hμ hB hH hFN t hy hw) hZ hZ' hdir hn hτ hτ' hσ hσ' hr hz hV hC
    hO hD

end SeibergWitten.HeegaardPlug
