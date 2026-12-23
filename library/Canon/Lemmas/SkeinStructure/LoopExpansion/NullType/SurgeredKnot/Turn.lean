/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.CoreLog
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.SurgeredKnot.Height

/-!
# Two graphs in a box round a core

Two knots that agree outside a window and are graphs off the core in a box round it have the
same value: the ends of the logarithms of their disc coordinates differ by a multiple of `2πi`,
and a turn changes this multiple by one.

## Main results

* `SkeinStructure.NullType.IsTurnInvariant.exists_step`: one turn.
* `SkeinStructure.NullType.IsTurnInvariant.eq_of_coreChart`: the two knots have the same value.
-/

open Set Metric Real
open Skein.DiscArc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

variable {ι E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : ι → ℝ × ℂ → E} {F : Knot.Link 𝓘(ℝ, E) E 1 → α} {i : ι} {c : ℂ}
  {σ lo hi R a b : ℝ}

/-- **One turn.** A graph off the core can be changed, keeping the value, so that the logarithm of
its disc coordinate is unchanged near the first end and moves by `2πiε` near the second. -/
theorem IsTurnInvariant.exists_step (hF : IsTurnInvariant μ F) (hμ : IsOpenTubes μ)
    (hC : IsCoreBox μ i c σ lo hi R) {K : Knot.Link 𝓘(ℝ, E) E 1} {X : ℝ → ℝ} {V L : ℝ → ℂ}
    (hK : IsGraph (coreChart μ i c σ) lo hi R a b X V (K 0)) (hab : a < b) (hb : b < a + 2 * π)
    (hoff : ∀ t, K 0 t ∉ Clasper.GraphClasper.tubeCores μ) (hL : ContDiff ℝ ∞ L)
    (hexp : ∀ t ∈ Icc a b, Complex.exp (L t) = V t) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (K₁ : Knot.Link 𝓘(ℝ, E) E 1) (X₁ : ℝ → ℝ) (V₁ L₁ : ℝ → ℂ) (δ : ℝ), 0 < δ ∧
      IsGraph (coreChart μ i c σ) lo hi R a b X₁ V₁ (K₁ 0) ∧
      (∀ t, K₁ 0 t ∉ Clasper.GraphClasper.tubeCores μ) ∧
      (∀ t ∈ Ioo b (a + 2 * π), K₁ 0 t = K 0 t) ∧ ContDiff ℝ ∞ L₁ ∧
      (∀ t ∈ Icc a b, Complex.exp (L₁ t) = V₁ t) ∧
      (∀ t ∈ Icc a b, t ≤ a + δ → X₁ t = X t ∧ L₁ t = L t) ∧
      (∀ t ∈ Icc a b, b - δ ≤ t → X₁ t = X t ∧
        L₁ t = L t + ((ε * (2 * π) : ℝ) : ℂ) * Complex.I) ∧ F K = F K₁ := by
  -- the middle interval `[p, q]`
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = (b - a) / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by linarith
  obtain ⟨p, q, hp, hpq, hq⟩ : ∃ p q, a + δ < p ∧ p < q ∧ q < b - δ :=
    ⟨a + 3 * δ / 2, b - 3 * δ / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨X₂, v, hv, hX₂, hX₂pos, hX₂end, hX₂lin⟩ :=
    exists_height_linear hK.contDiff_height hK.deriv_pos (by linarith) hp hpq hq (by linarith)
  set ρ := plateau (a + δ) p q (b - δ) with hρdef
  have hρend : ∀ t, t ≤ a + δ ∨ b - δ ≤ t → ρ t = 0 := fun t ht =>
    ht.elim (plateau_of_le hp) (plateau_of_ge hq)
  -- the full turn
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → ℂ, γ = fun t => Complex.exp
      ((((ε * (2 * π)) * smoothTransition ((t - p) / (q - p)) : ℝ) : ℂ) * Complex.I) := ⟨_, rfl⟩
  have hγc : ContDiff ℝ ∞ γ := by
    rw [hγdef]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))).mul
      contDiff_const)
  have hexp1 : Complex.exp (((ε * (2 * π) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_eq_one_iff]
    rcases hε with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  have hγ1 : ∀ t, t ≤ p ∨ q ≤ t → γ t = 1 := by
    intro t ht
    rw [hγdef]
    rcases ht with h | h
    · simp [smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (by linarith : (0 : ℝ) ≤ q - p))]
    · simp only [smoothTransition.one_of_one_le (x := (t - p) / (q - p))
        ((one_le_div (by linarith : (0 : ℝ) < q - p)).2 (by linarith)), mul_one, hexp1]
  set d : ℝ → ℝ := fun t => inner ℝ c (γ t - 1) with hd
  have hdc : ContDiff ℝ ∞ d := (innerSL ℝ c).contDiff.comp (hγc.sub contDiff_const)
  obtain ⟨hdd, hd'⟩ := contDiff_infty_iff_deriv.1 hdc
  obtain ⟨hX₂d, hX₂'⟩ := contDiff_infty_iff_deriv.1 hX₂
  -- the radius
  obtain ⟨m, hm, hmle⟩ :=
    isCompact_Icc.exists_forall_le' hK.contDiff_coord.continuous.norm.continuousOn
    (a := 0) (s := Icc a b) fun t ht => norm_pos_iff.2 (hK.coord_ne_zero hoff ht)
  obtain ⟨g, hg, hgle⟩ := isCompact_Icc.exists_forall_le' hX₂'.continuous.continuousOn
    (a := 0) (s := Icc a b) hX₂pos
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    hd'.continuous.continuousOn
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := hμ.exists_pos_forall_notMem_image
    (isCompact_Icc.image (K.contDiff 0).continuous (s := Icc b (a + 2 * π)))
    (by rintro _ ⟨t, -, rfl⟩; exact hoff t)
  obtain ⟨r, hr, hrm, hrR, hrρ, hrg⟩ :
      ∃ r, 0 < r ∧ r < m ∧ r < R ∧ r ≤ ρ₀ ∧ r * (|M| + 1) < g := by
    have h1 : 0 < g / (2 * (|M| + 1)) := by positivity
    refine ⟨min (min (m / 2) (R / 2)) (min ρ₀ (g / (2 * (|M| + 1)))), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith [hC.pos])) (lt_min hρ₀ h1)
    · linarith [(min_le_left (min (m / 2) (R / 2)) (min ρ₀ (g / (2 * (|M| + 1))))).trans
        (min_le_left _ _)]
    · linarith [(min_le_left (min (m / 2) (R / 2)) (min ρ₀ (g / (2 * (|M| + 1))))).trans
        (min_le_right _ _), hC.pos]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have h2 : min (min (m / 2) (R / 2)) (min ρ₀ (g / (2 * (|M| + 1)))) * (|M| + 1) ≤
          g / (2 * (|M| + 1)) * (|M| + 1) :=
        mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)
      have h3 : g / (2 * (|M| + 1)) * (|M| + 1) = g / 2 := by field_simp
      linarith
  have hr1 : r < 1 := hrR.trans_le hC.le_one
  -- the logarithm pulled to radius `r` in the middle
  set L₂ : ℝ → ℂ := fun t => (1 - ρ t) • L t + ρ t • ((log r : ℝ) : ℂ) with hL₂def
  have hL₂ : ContDiff ℝ ∞ L₂ :=
    ((contDiff_const.sub (contDiff_plateau _ _ _ _)).smul hL).add
      ((contDiff_plateau _ _ _ _).smul contDiff_const)
  have hL₂end : ∀ t, t ≤ a + δ ∨ b - δ ≤ t → L₂ t = L t := fun t ht => by
    simp [hL₂def, hρend t ht]
  have hL₂mid : ∀ t ∈ Icc p q, Complex.exp (L₂ t) = r := fun t ht => by
    simp [hL₂def, hρdef, plateau_of_mem hp hq ht.1 ht.2, ← Complex.ofReal_exp, Real.exp_log hr]
  have hLre : ∀ t ∈ Icc a b, log r < (L t).re ∧ (L t).re < log R := by
    intro t ht
    constructor
    · rw [← Real.exp_lt_exp, Real.exp_log hr, ← Complex.norm_exp, hexp t ht]
      exact hrm.trans_le (hmle t ht)
    · rw [← Real.exp_lt_exp, Real.exp_log hC.pos, ← Complex.norm_exp, hexp t ht]
      exact mem_ball_zero_iff.1 (hK.mem t ht).2
  have hre : ∀ t, (L₂ t).re = (L t).re - ρ t * ((L t).re - log r) := fun t => by
    simp [hL₂def]; ring
  have hnorm₂ : ∀ t ∈ Icc a b, ‖Complex.exp (L₂ t)‖ < R := fun t ht => by
    rw [Complex.norm_exp, hre, ← Real.exp_log hC.pos, Real.exp_lt_exp]
    nlinarith [hLre t ht, (plateau_mem_Icc : ρ t ∈ Icc (0 : ℝ) 1).1]
  have hfar : ∀ t ∈ Icc a b, t < p ∨ q < t → r < ‖Complex.exp (L₂ t)‖ := fun t ht h => by
    rw [Complex.norm_exp, hre]
    conv_lhs => rw [← Real.exp_log hr]
    rw [Real.exp_lt_exp]
    nlinarith [hLre t ht, (plateau_lt_one_of_notMem hp hq h : ρ t < 1)]
  obtain ⟨G₂, -, hG₂⟩ := hK.exists_family hC.box hab hb hδ (U := fun _ => X₂)
    (W := fun _ t => Complex.exp (L₂ t)) (hX₂.comp contDiff_snd)
    (Complex.contDiff_exp.comp (hL₂.comp contDiff_snd))
    (fun _ t ht h => ⟨hX₂end t ht h, by rw [hL₂end t h, hexp t ht]⟩) (fun _ => hX₂pos)
    fun _ => hnorm₂
  obtain ⟨hK₂, hout₂⟩ := hG₂ 0
  have hFK₂ : F K = F (G₂ 0) := hF.eq_of_log hμ hC hK hK₂ hab hb hδ hL hexp hL₂
    (fun t _ => rfl) (fun t ht h => ⟨hX₂end t ht h, hL₂end t h⟩)
    fun t ht => ⟨hout₂ t ht, hoff t⟩
  -- the turned graph
  set X₃ : ℝ → ℝ := fun t => X₂ t + r * d t with hX₃def
  have hd0 : ∀ t, t ≤ p ∨ q ≤ t → d t = 0 := fun t ht => by simp [hd, hγ1 t ht]
  have hX₃pos : ∀ t ∈ Icc a b, 0 < deriv X₃ t := fun t ht => by
    rw [((hX₂d t).hasDerivAt.fun_add ((hdd t).hasDerivAt.const_mul r)).deriv]
    have h1 := hM t ht
    rw [Real.norm_eq_abs] at h1
    nlinarith [abs_le.1 (h1.trans (le_abs_self M)), hgle t ht, abs_nonneg M]
  obtain ⟨G₃, -, hG₃⟩ := hK₂.exists_family hC.box hab hb hδ (U := fun _ => X₃)
    (W := fun _ t => Complex.exp (L₂ t) * γ t)
    ((hX₂.add (contDiff_const.mul hdc)).comp contDiff_snd)
    (((Complex.contDiff_exp.comp hL₂).mul hγc).comp contDiff_snd)
    (fun _ t ht h => by
      have h' : t ≤ p ∨ q ≤ t := h.imp (fun h => by linarith) fun h => by linarith
      simp [hX₃def, hd0 t h', hγ1 t h'])
    (fun _ => hX₃pos)
    fun _ t ht => by
      rw [norm_mul, hγdef, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hnorm₂ t ht
  obtain ⟨hK₃, hout₃⟩ := hG₃ 0
  have hoffG : ∀ {G : Knot.Link 𝓘(ℝ, E) E 1} {Y : ℝ → ℝ} {W : ℝ → ℂ},
      IsGraph (coreChart μ i c σ) lo hi R a b Y W (G 0) → (∀ t ∈ Icc a b, W t ≠ 0) →
      (∀ t ∈ Ioo b (a + 2 * π), G 0 t = K 0 t) →
      ∀ t, G 0 t ∉ Clasper.GraphClasper.tubeCores μ := by
    intro G Y W hG hW hGout
    refine forall_apply_of_forall_Ico (a := a)
      (P := fun x => x ∉ Clasper.GraphClasper.tubeCores μ) fun t ht => ?_
    rcases le_or_gt t b with h | h
    · rw [hG.eq t ⟨ht.1, h⟩]
      exact hC.notMem_tubeCores hμ (hW t ⟨ht.1, h⟩)
        (mem_ball_zero_iff.1 (hG.mem t ⟨ht.1, h⟩).2)
    · rw [hGout t ⟨h, ht.2⟩]
      exact hoff t
  have hoff₂ := hoffG hK₂ (fun t _ => Complex.exp_ne_zero _) hout₂
  have hoff₃ := hoffG hK₃ (fun t _ => mul_ne_zero (Complex.exp_ne_zero _) (by
    rw [hγdef]; exact Complex.exp_ne_zero _)) fun t ht => (hout₃ t ht).trans (hout₂ t ht)
  -- the two are a turn
  have hpI : p ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hqI : q ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hturn : IsTurn μ (G₂ 0 0) (G₃ 0 0) := by
    refine ⟨i, 0, (X₂ p - inner ℝ c (r : ℂ)) / σ, v * (q - p) / σ, r, p, q, ε, hε,
      div_ne_zero (mul_pos hv (by linarith)).ne' hC.ne_zero, ?_, hr, hr1, hpq, by linarith,
      fun t ht => ?_, fun t ht => ?_⟩
    · rw [abs_div, abs_of_pos (mul_pos hv (by linarith : (0 : ℝ) < q - p)),
        div_lt_iff₀ (abs_pos.2 hC.ne_zero)]
      have h1 := (hK₂.mem p hpI).1.1
      have h2 := (hK₂.mem q hqI).1.2
      linarith [hC.width, hX₂lin q ⟨hpq.le, le_rfl⟩]
    · have htI : t ∈ Icc a b := ⟨hpI.1.trans ht.1, ht.2.trans hqI.2⟩
      have hsub : (q - p) ≠ 0 := by linarith
      have hang : (X₂ t - inner ℝ c (r : ℂ)) / σ =
          (X₂ p - inner ℝ c (r : ℂ)) / σ + v * (q - p) / σ * ((t - p) / (q - p)) := by
        rw [hX₂lin t ht]
        field_simp
        ring
      refine ⟨?_, ?_⟩
      · rw [hK₂.eq t htI, coreChart, hL₂mid t ht, hang]
        simp
      · have hγt : (Circle.exp (0 + ε * (2 * π) * smoothTransition ((t - p) / (q - p))) : ℂ) =
            γ t := by
          rw [hγdef, zero_add, Circle.coe_exp]
        rw [hK₃.eq t htI, coreChart, hL₂mid t ht, hγt, ← hang]
        have hlin : inner ℝ c ((r : ℂ) * γ t) = r * inner ℝ c (γ t) := by
          rw [← Complex.real_smul, real_inner_smul_right]
        have hlin1 : inner ℝ c (r : ℂ) = r * inner ℝ c (1 : ℂ) := by
          rw [← real_inner_smul_right, Complex.real_smul, mul_one]
        simp only [hX₃def, hd, inner_sub_right, hlin, hlin1]
        congr 2
        ring_nf
    · have key : ∀ s ∈ Icc a b, s < p ∨ q < s → G₃ 0 0 s = G₂ 0 0 s ∧
          ∀ y, G₂ 0 0 s ∉ μ y '' (univ ×ˢ closedBall (0 : ℂ) r) := by
        intro s hs h
        have h' : s ≤ p ∨ q ≤ s := h.imp le_of_lt le_of_lt
        constructor
        · rw [hK₃.eq s hs, hK₂.eq s hs]
          simp [hX₃def, hd0 s h', hγ1 s h']
        · intro y
          rw [hK₂.eq s hs]
          exact hμ.notMem_image_closedBall i y (hfar s hs h)
            ((hnorm₂ s hs).trans_le hC.le_one)
      rcases le_or_gt t b with h | h
      · exact key t ⟨(hpI.1.trans hpq.le).trans ht.1.le, h⟩ (.inr ht.1)
      rcases lt_or_ge t (a + 2 * π) with h' | h'
      · refine ⟨hout₃ t ⟨h, h'⟩, fun y => ?_⟩
        rw [hout₂ t ⟨h, h'⟩]
        exact hρ₀' r hrρ y _ ⟨t, ⟨h.le, h'.le⟩, rfl⟩
      · have := key (t - 2 * π) ⟨by linarith, by linarith [ht.2]⟩ (.inl (by linarith [ht.2]))
        rwa [((G₃ 0).periodic 0).sub_eq, ((G₂ 0).periodic 0).sub_eq] at this
  refine ⟨G₃ 0, X₃, _, fun t => L₂ t + ((((ε * (2 * π)) *
      smoothTransition ((t - p) / (q - p)) : ℝ) : ℂ) * Complex.I), δ, hδ, hK₃, hoff₃,
    fun t ht => (hout₃ t ht).trans (hout₂ t ht), ?_, fun t ht => ?_, fun t ht h => ?_,
    fun t ht h => ?_, hFK₂.trans (hF.turn _ _ hoff₂ hoff₃ hturn)⟩
  · exact hL₂.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))).mul
      contDiff_const)
  · rw [Complex.exp_add, hγdef]
  · refine ⟨by simp [hX₃def, hd0 t (.inl (by linarith)), hX₂end t ht (.inl h)], ?_⟩
    beta_reduce
    rw [hL₂end t (.inl h), smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith : (0 : ℝ) ≤ q - p))]
    simp
  · refine ⟨by simp [hX₃def, hd0 t (.inr (by linarith)), hX₂end t ht (.inr h)], ?_⟩
    beta_reduce
    rw [hL₂end t (.inr h), smoothTransition.one_of_one_le
      ((one_le_div (by linarith : (0 : ℝ) < q - p)).2 (by linarith))]
    simp

end SkeinStructure.NullType

end
