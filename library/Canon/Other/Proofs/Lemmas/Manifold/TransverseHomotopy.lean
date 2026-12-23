import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Homotopies of fields nowhere tangent to an arc

Two smooth fields along an arc of space are transversely homotopic when a smooth family of fields
joins them that is nowhere tangent to the arc and changes at the two ends only by positive
factors.

## Main definitions

* `Canon.IsTransverselyHomotopic`

## Main results

* `Canon.IsTransverselyHomotopic.of_linear`, `Canon.IsTransverselyHomotopic.trans`,
  `Canon.IsTransverselyHomotopic.map`.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The fields `n` and `n'` along the arc `c` are joined by a smooth family of fields that are
nowhere tangent to it and at both ends positive multiples of `n`. -/
def IsTransverselyHomotopic (c n n' : ℝ → E3) : Prop :=
  ∃ F : ℝ × ℝ → E3, ContDiffOn ℝ ∞ F (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv c t, F (u, t)]) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = n t ∧ F (1, t) = n' t) ∧
    ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ), ∃ a : ℝ, 0 < a ∧ F (u, t) = a • n t

namespace IsTransverselyHomotopic

variable {c n n' n'' : ℝ → E3}

/-- Fields whose segments are nowhere tangent are transversely homotopic. -/
theorem of_linear (hn : ContDiffOn ℝ ∞ n (Icc 0 1)) (hn' : ContDiffOn ℝ ∞ n' (Icc 0 1))
    (hli : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv c t, (1 - u) • n t + u • n' t])
    (hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ a : ℝ, 0 < a ∧ n' t = a • n t) :
    IsTransverselyHomotopic c n n' := by
  refine ⟨fun p ↦ (1 - p.1) • n p.2 + p.1 • n' p.2, ?_, hli, fun t _ ↦ by simp, ?_⟩
  · exact ((contDiffOn_const.sub contDiffOn_fst).smul
      (hn.comp contDiffOn_snd fun p hp ↦ hp.2)).add
      (contDiffOn_fst.smul (hn'.comp contDiffOn_snd fun p hp ↦ hp.2))
  · intro u hu t ht
    obtain ⟨a, ha, e⟩ := hend t ht
    refine ⟨1 - u + u * a, ?_, by show (1 - u) • n t + u • n' t = _; rw [e, smul_smul, add_smul]⟩
    rcases hu.1.eq_or_lt with rfl | h
    · simp
    · have := mul_pos h ha
      linarith [hu.2]

/-- A field nowhere tangent to the arc is transversely homotopic to itself. -/
protected theorem refl (hn : ContDiffOn ℝ ∞ n (Icc 0 1))
    (hli : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![deriv c t, n t]) :
    IsTransverselyHomotopic c n n :=
  of_linear hn hn (fun u _ t ht ↦ by rw [← add_smul, sub_add_cancel, one_smul]; exact hli t ht)
    fun t _ ↦ ⟨1, one_pos, (one_smul ℝ _).symm⟩

/-- The first field is smooth on the interval. -/
theorem contDiffOn_left (h : IsTransverselyHomotopic c n n') :
    ContDiffOn ℝ ∞ n (Icc 0 1) := by
  obtain ⟨F, hF, -, he, -⟩ := h
  exact (hF.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun t ht ↦ Set.mk_mem_prod (left_mem_Icc.2 zero_le_one) ht).congr fun t ht ↦ (he t ht).1.symm

/-- The second field is smooth on the interval. -/
theorem contDiffOn_right (h : IsTransverselyHomotopic c n n') :
    ContDiffOn ℝ ∞ n' (Icc 0 1) := by
  obtain ⟨F, hF, -, he, -⟩ := h
  exact (hF.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun t ht ↦ Set.mk_mem_prod (right_mem_Icc.2 zero_le_one) ht).congr fun t ht ↦ (he t ht).2.symm

theorem trans (h : IsTransverselyHomotopic c n n') (h' : IsTransverselyHomotopic c n' n'') :
    IsTransverselyHomotopic c n n'' := by
  have hn' := h.contDiffOn_right
  obtain ⟨F, hF, hli, he, hend⟩ := h
  obtain ⟨G, hG, hli', he', hend'⟩ := h'
  set σ := Real.smoothTransition with hσ
  have hσI : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hlo : ∀ u ≤ (1 : ℝ) / 2, σ (2 * u - 1) = 0 := fun u hu ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hhi : ∀ u, (1 : ℝ) / 2 ≤ u → σ (2 * u) = 1 := fun u hu ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  let H : ℝ × ℝ → E3 := fun p ↦ F (σ (2 * p.1), p.2) + G (σ (2 * p.1 - 1), p.2) - n' p.2
  have hcases : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
      H (u, t) = F (σ (2 * u), t) ∨ H (u, t) = G (σ (2 * u - 1), t) := fun u t ht ↦ by
    rcases le_total u (1 / 2) with hu | hu
    · left; simp [H, hlo u hu, (he' t ht).1]
    · right; simp [H, hhi u hu, (he t ht).2]
  refine ⟨H, ?_, fun u _ t ht ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩, fun u hu t ht ↦ ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (σ (2 * p.1), p.2) :=
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (σ (2 * p.1 - 1), p.2) :=
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd
    exact ((hF.comp h1.contDiffOn fun p hp ↦ ⟨hσI _, hp.2⟩).add
      (hG.comp h2.contDiffOn fun p hp ↦ ⟨hσI _, hp.2⟩)).sub
        (hn'.comp contDiffOn_snd fun p hp ↦ hp.2)
  · rcases hcases u t ht with e | e <;> rw [e]
    exacts [hli _ (hσI _) t ht, hli' _ (hσI _) t ht]
  · have e1 : σ (2 * 0) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    show F (σ (2 * 0), t) + G (σ (2 * 0 - 1), t) - n' t = n t
    rw [e1, hlo 0 (by norm_num), (he t ht).1, (he' t ht).1, add_sub_cancel_right]
  · have e1 : σ (2 * 1 - 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e2 : σ (2 * 1) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    show F (σ (2 * 1), t) + G (σ (2 * 1 - 1), t) - n' t = n'' t
    rw [e1, e2, (he t ht).2, (he' t ht).2, add_sub_cancel_left]
  · have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rcases hcases u t htI with e | e <;> rw [e]
    · exact hend _ (hσI _) t ht
    · obtain ⟨a, ha, ea⟩ := hend' _ (hσI (2 * u - 1)) t ht
      obtain ⟨b, hb, eb⟩ := hend 1 (right_mem_Icc.2 zero_le_one) t ht
      rw [(he t htI).2] at eb
      exact ⟨a * b, mul_pos ha hb, by rw [ea, eb, smul_smul]⟩

/-- Equal fields along arcs with equal velocities are as good. -/
theorem congr {c' m m' : ℝ → E3} (h : IsTransverselyHomotopic c n n')
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, deriv c' t = deriv c t) (hm : EqOn m n (Icc 0 1))
    (hm' : EqOn m' n' (Icc 0 1)) : IsTransverselyHomotopic c' m m' := by
  obtain ⟨F, hF, hli, he, hend⟩ := h
  refine ⟨F, hF, fun u hu t ht ↦ by rw [hc t ht]; exact hli u hu t ht,
    fun t ht ↦ ⟨(he t ht).1.trans (hm ht).symm, (he t ht).2.trans (hm' ht).symm⟩,
    fun u hu t ht ↦ ?_⟩
  rw [hm (by rcases ht with rfl | rfl <;> simp : t ∈ Icc (0 : ℝ) 1)]
  exact hend u hu t ht

/-- A smooth map with injective differentials carries a transverse homotopy along. -/
theorem map {g : E3 → E3} (h : IsTransverselyHomotopic c n n') (hg : ContDiff ℝ ∞ g)
    (hgi : ∀ x, Injective (fderiv ℝ g x)) (hc : ContDiff ℝ ∞ c) :
    IsTransverselyHomotopic (g ∘ c) (fun t ↦ fderiv ℝ g (c t) (n t))
      (fun t ↦ fderiv ℝ g (c t) (n' t)) := by
  obtain ⟨F, hF, hli, he, hend⟩ := h
  refine ⟨fun p ↦ fderiv ℝ g (c p.2) (F p), ?_, fun u hu t ht ↦ ?_,
    fun t ht ↦ ⟨by show fderiv ℝ g (c t) _ = _; rw [(he t ht).1],
      by show fderiv ℝ g (c t) _ = _; rw [(he t ht).2]⟩,
    fun u hu t ht ↦ ?_⟩
  · exact ((hg.fderiv_right (m := ∞) (by simp)).comp (hc.comp contDiff_snd)).contDiffOn.clm_apply hF
  · have hd : deriv (g ∘ c) t = fderiv ℝ g (c t) (deriv c t) :=
      fderiv_comp_deriv t (hg.differentiable (by simp) _) (hc.differentiable (by simp) t)
    rw [hd]
    refine LinearIndependent.pair_iff.2 fun a b hab ↦
      LinearIndependent.pair_iff.1 (hli u hu t ht) a b (hgi (c t) ?_)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  · obtain ⟨a, ha, e⟩ := hend u hu t ht
    exact ⟨a, ha, by show fderiv ℝ g (c t) (F (u, t)) = _; rw [e, map_smul]⟩

end IsTransverselyHomotopic

end Canon

end
