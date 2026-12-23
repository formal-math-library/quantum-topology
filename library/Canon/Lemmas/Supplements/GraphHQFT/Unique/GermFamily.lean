/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.LensDepth
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.PlaneIsotopy.Bijective
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Isotopies with a given germ at a fixed point

Let `κ` be a smooth map near its fixed point `c`, and let its derivative `L` there satisfy
`B (L v) v > 0` for some positive definite form `B` and all `v ≠ 0`.  Then `x + χ x (κ x - x)` is a
diffeomorphism for a cut-off `χ` that falls slowly with the distance from `c`, and it is the end of
an isotopy supported near `c`.

## Main results

* `Supplements.GraphHQFT.isSupportedFamily_of_injective`: families of injective maps.
* `Supplements.GraphHQFT.exists_slowCutoff`: the cut-offs.
* `Supplements.GraphHQFT.exists_supportedFamily_of_germ`: the isotopy.
-/

open Set Function Filter Topology Manifold
open scoped ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map of a vector space is surjective if it is a local diffeomorphism and fixes the points
outside a compact set. -/
theorem surjective_of_injective_fderiv {f : E → E} (hf : ContDiff ℝ 1 f)
    (hd : ∀ x, Injective (fderiv ℝ f x)) {C : Set E} (hC : IsCompact C) (hid : ∀ x ∉ C, f x = x) :
    Surjective f := by
  have := FiniteDimensional.complete ℝ E
  have ho : IsOpen (range f) := by
    refine IsOpenMap.isOpen_range fun s hs => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have h := (hf.contDiffAt (x := x)).hasStrictFDerivAt one_ne_zero
    have h' := h.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
      (LinearMap.injective_iff_surjective.1 (hd x)))
    rw [← h']
    exact image_mem_map (hs.mem_nhds hx)
  have hc : IsClosed (range f) := by
    have h : range f = f '' C ∪ closure Cᶜ := by
      have h₁ : ∀ x ∈ closure Cᶜ, f x = x :=
        closure_minimal hid (isClosed_eq hf.continuous continuous_id)
      refine Subset.antisymm ?_ (union_subset (image_subset_range f C) fun x hx => ⟨x, h₁ x hx⟩)
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ C
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (by rw [hid x hx]; exact subset_closure hx)
    rw [h]
    exact (hC.image hf.continuous).isClosed.union isClosed_closure
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hc, ho⟩ (range_nonempty f))

/-- **A smooth family of injective maps with injective derivatives** that starts at the identity and
moves only points of a compact set consists of diffeomorphisms. -/
theorem isSupportedFamily_of_injective {O : Set E} {Θ : ℝ → E → E} (h : ContDiff ℝ ∞ (uncurry Θ))
    (h₀ : ∀ x, Θ 0 x = x) (hi : ∀ t, Injective (Θ t)) (hd : ∀ t x, Injective (fderiv ℝ (Θ t) x))
    {C : Set E} (hC : IsCompact C) (hCO : C ⊆ O) (hid : ∀ t, ∀ x ∉ C, Θ t x = x) :
    IsSupportedFamily O Θ := by
  have := FiniteDimensional.complete ℝ E
  have hΘ : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t => h.comp (contDiff_const.prodMk contDiff_id)
  have hb : ∀ t, Bijective (Θ t) := fun t =>
    ⟨hi t, surjective_of_injective_fderiv ((hΘ t).of_le (by simp)) (hd t) hC (hid t)⟩
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective h hb fun t x =>
    ⟨(LinearEquiv.ofInjectiveEndo _ (hd t x)).toContinuousLinearEquiv,
      (((hΘ t).differentiable (by simp)) x).hasFDerivAt⟩
  have hG' : ContDiff ℝ ∞ fun p : ℝ × E => (G.symm p).2 := by
    have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × E => (G.symm p).2 :=
      contMDiff_snd.comp G.symm.contMDiff
    generalize (fun p : ℝ × E => (G.symm p).2) = k at h₁ ⊢
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h₁
    exact h₁.contDiff
  have hl : ∀ t x, (G.symm (t, Θ t x)).2 = x := fun t x => by rw [← hG, G.symm_apply_apply]
  refine ⟨h, h₀, ⟨fun t x => (G.symm (t, x)).2, hG', fun t x => ⟨hl t x, ?_⟩⟩, C, hC, hCO, hid⟩
  obtain ⟨y, rfl⟩ := (hb t).2 x
  exact congrArg (Θ t) (hl t y)

/-- **Slow cut-offs**: functions of the line that fall from `1` near `0` to `0` at `r` so slowly
that `u f'(u)` is small. -/
theorem exists_slowCutoff {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ u, f u ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ u in 𝓝 0, f u = 1) ∧
      (∀ u, r ≤ u → f u = 0) ∧ ∀ u, |u * deriv f u| ≤ ε := by
  obtain ⟨L, hL⟩ := FurtherTheory.FRSGluing.exists_lipschitzWith_smoothTransition
  set δ : ℝ := ε / (L + 1) with hδ
  have hδ₀ : 0 < δ := by positivity
  set ρ : ℝ := r * Real.exp (-(1 / δ)) with hρ
  have hρ₀ : 0 < ρ := by positivity
  set f : ℝ → ℝ := fun u => 1 - Real.smoothTransition (δ * Real.log (u / ρ)) with hf
  have h₀ : ∀ᶠ u in 𝓝 (0 : ℝ), f u = 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ₀] with u hu
    have h : Real.log (u / ρ) ≤ 0 := by
      rw [← Real.log_abs]
      refine Real.log_nonpos (abs_nonneg _) ?_
      rw [abs_div, abs_of_pos hρ₀, div_le_one hρ₀]
      simpa using (Metric.mem_ball.1 hu).le
    simp only [hf]
    rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hδ₀.le h), sub_zero]
  refine ⟨f, contDiff_iff_contDiffAt.2 fun u => ?_, fun u => ⟨sub_nonneg.2
    (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩, h₀,
    fun u hu => ?_, fun u => ?_⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · exact contDiffAt_const.congr_of_eventuallyEq h₀
    · exact contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp u (contDiffAt_const.mul
        ((contDiffAt_id.div_const ρ).log (div_ne_zero hu hρ₀.ne'))))
  · have h : 1 ≤ δ * Real.log (u / ρ) := by
      have h₁ : 1 / δ ≤ Real.log (u / ρ) := by
        rw [Real.le_log_iff_exp_le (div_pos (hr.trans_le hu) hρ₀), le_div_iff₀ hρ₀, hρ,
          mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        exact hu
      calc 1 = δ * (1 / δ) := by field_simp
        _ ≤ _ := by gcongr
    simp only [hf]
    rw [Real.smoothTransition.one_of_one_le h, sub_self]
  · rcases eq_or_ne u 0 with rfl | hu
    · simpa using hε.le
    have h₁ : HasDerivAt f (-(deriv Real.smoothTransition (δ * Real.log (u / ρ)) *
        (δ * (1 / ρ / (u / ρ))))) u :=
      ((Real.smoothTransition.contDiff.differentiable one_ne_zero _).hasDerivAt.comp u
        ((((hasDerivAt_id u).div_const ρ).log (div_ne_zero hu hρ₀.ne')).const_mul δ)).const_sub 1
    have h₂ := norm_deriv_le_of_lipschitz hL (x₀ := δ * Real.log (u / ρ))
    have h₃ : u * deriv f u = -(δ * deriv Real.smoothTransition (δ * Real.log (u / ρ))) := by
      rw [h₁.deriv]
      field_simp
    rw [h₃, abs_neg, abs_mul, abs_of_pos hδ₀]
    calc δ * |deriv Real.smoothTransition (δ * Real.log (u / ρ))| ≤ δ * (L + 1) := by
          gcongr
          exact h₂.trans (by simp)
      _ = ε := by rw [hδ]; field_simp

/-- A positive form is bounded below by a multiple of the square of the norm. -/
theorem exists_le_apply_self (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ b > 0, ∀ v, b * ‖v‖ ^ 2 ≤ B v v := by
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      refine eq_empty_iff_forall_notMem.1 h (‖v‖⁻¹ • v) ?_
      simp [norm_smul, hv]
    simp [hv]
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn h
      (f := fun v => B v v) (by fun_prop)
    have hu₀ : u ≠ 0 := fun e => by simp [e] at hu
    refine ⟨B u u, hB u hu₀, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h₁ : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hv])
    rw [map_smul, map_smul, _root_.smul_apply, smul_smul, smul_eq_mul] at h₁
    calc B u u * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * ‖v‖⁻¹ * B v v * ‖v‖ ^ 2 := by gcongr
      _ = B v v := by field_simp

omit [FiniteDimensional ℝ E] in
/-- A map whose derivatives turn no vector by a right angle or more is injective. -/
theorem injective_of_pos (B : E →L[ℝ] E →L[ℝ] ℝ) {f : E → E} (hf : Differentiable ℝ f)
    (h : ∀ x v, v ≠ 0 → 0 < B (fderiv ℝ f x v) v) : Injective f := by
  intro x y hxy
  by_contra hne
  have hv : x - y ≠ 0 := sub_ne_zero.2 hne
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => B (f (y + s • (x - y))) (x - y))
      (B (fderiv ℝ f (y + s • (x - y)) (x - y)) (x - y)) s := fun s => by
    have h₁ : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    have h₂ := (hf (y + s • (x - y))).hasFDerivAt.comp_hasDerivAt s h₁
    exact ((B.flip (x - y)).hasFDerivAt.comp_hasDerivAt s h₂)
  have hm := strictMono_of_hasDerivAt_pos hd fun s => h _ _ hv
  have := hm zero_lt_one
  simp [hxy] at this

/-- **Isotopies with a given germ at a fixed point.** -/
theorem exists_supportedFamily_of_germ (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, v ≠ 0 → 0 < B v v)
    {κ : E → E} {c : E} {O : Set E} (hO : IsOpen O) (hc : c ∈ O) (hκ : ContDiffOn ℝ ∞ κ O)
    (hκc : κ c = c) (hL : ∀ v, v ≠ 0 → 0 < B (fderiv ℝ κ c v) v) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝 c, χ x = 1) ∧
      (∀ x v, B v (x - c) = 0 → B (x - c) v = 0 → fderiv ℝ χ x v = 0) ∧
      IsSupportedFamily O fun t x => x + (Real.smoothTransition t * χ x) • (κ x - x) := by
  have hκd : ∀ x ∈ O, HasFDerivAt κ (fderiv ℝ κ x) x := fun x hx =>
    ((hκ.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨b₁, hb₁, hB₁⟩ := exists_le_apply_self B hB
  obtain ⟨b₂, hb₂, hB₂⟩ := exists_le_apply_self (B.comp (fderiv ℝ κ c)) hL
  set b : ℝ := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  replace hB₁ : ∀ v, b * ‖v‖ ^ 2 ≤ B v v := fun v =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hB₁ v)
  replace hB₂ : ∀ v, b * ‖v‖ ^ 2 ≤ B (fderiv ℝ κ c v) v := fun v =>
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (hB₂ v)
  set η : ℝ := b / (4 * (‖B‖ + 1)) with hη
  have hη₀ : 0 < η := by positivity
  have hκc' := hκ.contDiffAt (hO.mem_nhds hc)
  -- the size of the support
  obtain ⟨K, U, hU, hK⟩ := ((hκc'.hasStrictFDerivAt (by simp)).sub
    (hasStrictFDerivAt_id c)).exists_lipschitzOnWith
  obtain ⟨R, hR, hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem
    (hO.mem_nhds hc) hU) ((hκc'.continuousAt_fderiv (by simp)) (Metric.closedBall_mem_nhds _ hη₀)))
  have hκK : ∀ x ∈ Metric.closedBall c R, ‖κ x - x‖ ≤ K * ‖x - c‖ := fun x hx => by
    have h := hK.norm_sub_le (hRU hx).1.2 (mem_of_mem_nhds hU)
    simpa [hκc] using h
  -- the cut-off
  obtain ⟨f, hf, hfI, hf₁, hf₀, hfd⟩ := exists_slowCutoff
    (ε := η * b / (2 * (K * ‖B‖) + 1)) (r := b * R ^ 2) (by positivity) (by positivity)
  set Q : E → ℝ := fun x => B (x - c) (x - c) with hQ
  have hQd : ∀ x, HasFDerivAt Q (B (x - c) + B.flip (x - c)) x := fun x => by
    have h := (B.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).clm_apply
      ((hasFDerivAt_id x).sub_const c)
    refine h.congr_fderiv ?_
    ext v
    simp
  set χ : E → ℝ := fun x => f (Q x) with hχ
  have hχd : ∀ x, HasFDerivAt χ (deriv f (Q x) • (B (x - c) + B.flip (x - c))) x := fun x =>
    ((hf.differentiable (by simp)) (Q x)).hasDerivAt.comp_hasFDerivAt x (hQd x)
  have hχs : ContDiff ℝ ∞ χ := hf.comp
    ((B.contDiff.comp (contDiff_id.sub contDiff_const)).clm_apply (contDiff_id.sub contDiff_const))
  have hχ₀ : ∀ x ∉ Metric.closedBall c R, χ x = 0 := fun x hx => by
    refine hf₀ _ (le_trans ?_ (hB₁ (x - c)))
    rw [mem_closedBall_iff_norm, not_le] at hx
    gcongr
  have hχη : ∀ x ∈ Metric.closedBall c R, ∀ v,
      |fderiv ℝ χ x v| * ‖κ x - x‖ ≤ η * ‖v‖ := fun x hx v => by
    have h₁ : |(B (x - c) + B.flip (x - c)) v| ≤ 2 * ‖B‖ * ‖x - c‖ * ‖v‖ := by
      have h₂ := B.le_opNorm₂ (x - c) v
      have h₃ := B.le_opNorm₂ v (x - c)
      calc |B (x - c) v + B v (x - c)| ≤ |B (x - c) v| + |B v (x - c)| := abs_add_le _ _
        _ ≤ _ := by
          rw [Real.norm_eq_abs] at h₂ h₃
          linarith
    have h₄ := hfd (Q x)
    have h₅ : b * ‖x - c‖ ^ 2 ≤ Q x := hB₁ _
    have h₆ : 0 ≤ Q x := le_trans (by positivity) h₅
    rw [(hχd x).fderiv, _root_.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_mul, abs_of_nonneg h₆] at h₄
    have h₇ : b * (|deriv f (Q x)| * ‖x - c‖ ^ 2) ≤ η * b / (2 * (K * ‖B‖) + 1) := by
      refine le_trans ?_ h₄
      rw [mul_left_comm, mul_comm (Q x)]
      gcongr
    calc |deriv f (Q x)| * |(B (x - c) + B.flip (x - c)) v| * ‖κ x - x‖
        ≤ |deriv f (Q x)| * (2 * ‖B‖ * ‖x - c‖ * ‖v‖) * (K * ‖x - c‖) := by
          gcongr
          exact hκK x hx
      _ = 2 * (K * ‖B‖) / b * (b * (|deriv f (Q x)| * ‖x - c‖ ^ 2)) * ‖v‖ := by
          field_simp
      _ ≤ 2 * (K * ‖B‖) / b * (η * b / (2 * (K * ‖B‖) + 1)) * ‖v‖ := by gcongr
      _ = 2 * (K * ‖B‖) / (2 * (K * ‖B‖) + 1) * (η * ‖v‖) := by field_simp
      _ ≤ η * ‖v‖ := mul_le_of_le_one_left (by positivity)
          ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨χ, hχs, fun x => hfI _, ?_, fun x v h₁ h₂ => ?_, ?_⟩
  · have h : Tendsto Q (𝓝 c) (𝓝 0) := by
      have h := (hQd c).continuousAt
      rw [ContinuousAt, show Q c = 0 by simp [hQ]] at h
      exact h
    exact h.eventually hf₁
  · rw [(hχd x).fderiv, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.flip_apply, h₁,
      h₂, add_zero, smul_zero]
  -- the isotopy
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set Θ : ℝ → E → E := fun t x => x + (Real.smoothTransition t * χ x) • (κ x - x) with hΘ
  have hout : ∀ t, ∀ x ∉ Metric.closedBall c R, Θ t x = x := fun t x hx => by simp [hΘ, hχ₀ x hx]
  have hclosed : IsClosed (Metric.closedBall c R) := Metric.isClosed_closedBall
  have hs : ContDiff ℝ ∞ (uncurry Θ) := contDiff_iff_contDiffAt.2 fun ⟨t, x⟩ => by
    by_cases hx : x ∈ O
    · have h : ContDiffAt ℝ ∞ (fun p : ℝ × E => κ p.2) (t, x) :=
        (hκ.contDiffAt (hO.mem_nhds hx)).comp (t, x) contDiffAt_snd
      exact contDiffAt_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hχs.comp contDiff_snd)).contDiffAt.smul (h.sub contDiffAt_snd))
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds fun h => hx (hRU h).1.1)] with p hp using hout p.1 p.2 hp
  have hΘt : ∀ t, Differentiable ℝ (Θ t) := fun t =>
    (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hpos : ∀ t x v, v ≠ 0 → 0 < B (fderiv ℝ (Θ t) x v) v := fun t x v hv => by
    by_cases hx : x ∈ Metric.closedBall c R
    · have h : HasFDerivAt (Θ t) _ x := (hasFDerivAt_id x).add (((hχs.differentiable (by simp)
        x).hasFDerivAt.const_mul (Real.smoothTransition t)).smul
          ((hκd x (hRU hx).1.1).sub (hasFDerivAt_id x)))
      set a : ℝ := Real.smoothTransition t * χ x with ha
      have ha₀ : 0 ≤ a := mul_nonneg (hσ t).1 (hfI _).1
      have ha₁ : a ≤ 1 := mul_le_one₀ (hσ t).2 (hfI _).1 (hfI _).2
      have e : B (fderiv ℝ (Θ t) x v) v = (1 - a) * B v v + a * B (fderiv ℝ κ x v) v +
          Real.smoothTransition t * (fderiv ℝ χ x v * B (κ x - x) v) := by
        rw [h.fderiv]
        simp
        ring
      have hn : 0 < ‖v‖ ^ 2 := by positivity
      have h₁ : ‖B‖ * (η * ‖v‖ ^ 2) ≤ b / 4 * ‖v‖ ^ 2 := by
        rw [← mul_assoc]
        gcongr
        rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [norm_nonneg B]
      have h₂ : 3 * b / 4 * ‖v‖ ^ 2 ≤ B (fderiv ℝ κ x v) v := by
        have h₃ : ‖B (fderiv ℝ κ x v - fderiv ℝ κ c v) v‖ ≤ ‖B‖ * (η * ‖v‖ ^ 2) := by
          refine (B.le_opNorm₂ _ v).trans ?_
          rw [← _root_.sub_apply, mul_assoc, sq, ← mul_assoc η]
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
            (mem_closedBall_iff_norm.1 (hRU hx).2) (norm_nonneg v))
        rw [map_sub, _root_.sub_apply, Real.norm_eq_abs] at h₃
        linarith [(abs_le.1 h₃).1, hB₂ v]
      have h₄ : -(b / 4 * ‖v‖ ^ 2) ≤
          Real.smoothTransition t * (fderiv ℝ χ x v * B (κ x - x) v) := by
        have h₅ : |fderiv ℝ χ x v * B (κ x - x) v| ≤ ‖B‖ * (η * ‖v‖ ^ 2) := by
          rw [abs_mul]
          calc |fderiv ℝ χ x v| * |B (κ x - x) v|
              ≤ |fderiv ℝ χ x v| * (‖B‖ * ‖κ x - x‖ * ‖v‖) := by
                gcongr
                exact B.le_opNorm₂ _ v
            _ = ‖B‖ * (|fderiv ℝ χ x v| * ‖κ x - x‖) * ‖v‖ := by ring
            _ ≤ ‖B‖ * (η * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hχη x hx v) (norm_nonneg B)) (norm_nonneg v)
            _ = _ := by ring
        refine (abs_le.1 ?_).1
        rw [abs_mul, abs_of_nonneg (hσ t).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hσ t).2).trans (h₅.trans h₁)
      rw [e]
      have h₆ := mul_le_mul_of_nonneg_left (hB₁ v) (sub_nonneg.2 ha₁)
      have h₇ := mul_le_mul_of_nonneg_left h₂ ha₀
      nlinarith [mul_pos hb hn, mul_nonneg ha₀ (mul_pos hb hn).le]
    · have h : Θ t =ᶠ[𝓝 x] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hx] with y hy using hout t y hy
      rw [h.fderiv_eq, fderiv_id]
      exact hB v hv
  refine isSupportedFamily_of_injective hs (fun x => by simp [hΘ]) (fun t =>
    injective_of_pos B (hΘt t) (hpos t)) (fun t x => (injective_iff_map_eq_zero _).2 fun v hv => ?_)
    (isCompact_closedBall c R) (fun x hx => (hRU hx).1.1) hout
  by_contra hv₀
  simpa [hv] using hpos t x v hv₀

end Supplements.GraphHQFT

end
