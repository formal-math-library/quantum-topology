import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Motions along the verticals

A change of height of compact support whose slope along the verticals exceeds `-1` is the end of
an ambient isotopy along the verticals.

## Main results

* `Canon.exists_verticalMotion`: the isotopy.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev up : E := EuclideanSpace.single 2 1

/-- Adding to the heights an amount of compact support with vertical slope greater than `-1` ends
an ambient isotopy along the verticals, which fixes the zeros of the amount. -/
theorem exists_verticalMotion {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hd : ∀ p, -1 < fderiv ℝ g p (EuclideanSpace.single 2 1)) :
    ∃ ψ : AmbientIsotopy, (∀ t p, g p = 0 → ψ.toFun t p = p) ∧
      ∀ p, ψ.toFun 1 p = p + g p • EuclideanSpace.single 2 1 := by
  set S := Real.smoothTransition with hS
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg.continuous
  have hgd := hg.differentiable (by simp)
  have hpos : ∀ (t : ℝ) (p : E), 0 < 1 + S t * fderiv ℝ g p up := fun t p => by
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    rcases le_total 0 (fderiv ℝ g p up) with h | h
    · positivity
    · have := hd p
      nlinarith
  have hline : ∀ (t : ℝ) (p : E), StrictMono fun u => u + S t * g (p + u • up) := fun t p => by
    refine strictMono_of_hasDerivAt_pos (f' := fun u => 1 + S t * fderiv ℝ g (p + u • up) up)
      (fun u => ?_) fun u => hpos t _
    exact (hasDerivAt_id u).add (((hgd _).hasFDerivAt.comp_hasDerivAt u
      ((((hasDerivAt_id u).smul_const up).const_add p).congr_deriv (one_smul ℝ up))).const_mul _)
  set F : ℝ × E → ℝ × E := fun q => (q.1, q.2 + (S q.1 * g q.2) • up) with hF
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk (contDiff_snd.add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hg.comp contDiff_snd)).smul contDiff_const))
  have hinj : Injective F := fun a b h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    set c := S a.1 * g a.2 - S b.1 * g b.2 with hcd
    have e : b.2 = a.2 + c • up := by
      rw [hcd, sub_smul, ← add_sub_assoc, eq_sub_iff_add_eq, ← h2]
    have he : c + S a.1 * g (a.2 + c • up) = 0 + S a.1 * g (a.2 + (0 : ℝ) • up) := by
      rw [← e, zero_smul, add_zero, zero_add, hcd, ← h1]
      ring
    have hc0 := (hline a.1 a.2).injective he
    refine Prod.ext h1 ?_
    rw [e, hc0, zero_smul, add_zero]
  have hsurj : Surjective F := fun q => by
    have hcont : Continuous fun u => u + S q.1 * g (q.2 + u • up) :=
      continuous_id.add (continuous_const.mul (hg.continuous.comp
        (continuous_const.add ((continuous_id' (X := ℝ)).smul (continuous_const (y := up))))))
    have hb : ∀ u : ℝ, |S q.1 * g (q.2 + u • up)| ≤ B := fun u => by
      rw [abs_mul]
      calc |S q.1| * |g (q.2 + u • up)| ≤ 1 * B :=
            mul_le_mul (abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg q.1],
              Real.smoothTransition.le_one q.1⟩) (hB _) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc
      (show -B ≤ B by linarith [(abs_nonneg _).trans (hb 0)]) hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from
        ⟨by linarith [(abs_le.1 (hb (-B))).2], by linarith [(abs_le.1 (hb B)).1]⟩)
    refine ⟨(q.1, q.2 + u • up), Prod.ext rfl ?_⟩
    show q.2 + u • up + (S q.1 * g (q.2 + u • up)) • up = q.2
    beta_reduce at hu
    rw [add_assoc, ← add_smul, hu, zero_smul, add_zero]
  have hdinj : ∀ q, Injective (fderiv ℝ F q) := by
    intro q
    have d := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk ((hasFDerivAt_snd (p := q)).add
      ((((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
        q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))).mul
        ((hgd q.2).hasFDerivAt.comp q (hasFDerivAt_snd (p := q))) |>.smul_const up))
    rw [show fderiv ℝ F q = _ from d.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [Prod.ext_iff] at hv
    obtain ⟨hv1, hv2⟩ := hv
    simp at hv1 hv2
    simp [hv1] at hv2
    set c := -(S q.1 * fderiv ℝ g q.2 v.2) with hcd
    have e : v.2 = c • up := by
      rw [hcd, neg_smul]
      exact eq_neg_of_add_eq_zero_left hv2
    have : c * (1 + S q.1 * fderiv ℝ g q.2 up) = 0 := by
      have := hcd
      rw [e, map_smul, smul_eq_mul] at this
      linear_combination this
    have hc0 : c = 0 := (mul_eq_zero.1 this).resolve_right (hpos _ _).ne'
    exact Prod.ext hv1 (by rw [e, hc0, zero_smul]; rfl)
  let A : ℝ × E → (ℝ × E) ≃L[ℝ] ℝ × E := fun q =>
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ F q).toLinearMap (hdinj q)).toContinuousLinearEquiv
  have hA : ∀ q, HasFDerivAt F (A q : ℝ × E →L[ℝ] ℝ × E) q := fun q =>
    (hFs.differentiable (by simp) q).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hopen : IsOpenMap F := IsLocalHomeomorph.isOpenMap (f := F) fun q =>
    ⟨hFs.contDiffAt.toOpenPartialHomeomorph F (hA q) (by simp),
      hFs.contDiffAt.mem_toOpenPartialHomeomorph_source (hA q) (by simp), rfl⟩
  let e := (Equiv.ofBijective F ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hFs.continuous hopen
  have hsymm : ContDiff ℝ ∞ e.symm := e.contDiff_symm (f₀' := A) hA hFs
  have hFe : ∀ q, F (e.symm q) = q := e.apply_symm_apply
  refine ⟨⟨fun t p => p + (S t * g p) • up, fun t p => (e.symm (t, p)).2,
    contDiff_snd.comp hFs, contDiff_snd.comp hsymm, fun t p => ?_, fun t p => ?_, fun p => ?_⟩,
    fun t p hp => ?_, fun p => ?_⟩
  · exact congrArg Prod.snd (e.symm_apply_apply (t, p))
  · have h1 : (e.symm (t, p)).1 = t := congrArg Prod.fst (hFe (t, p))
    have h2 := congrArg Prod.snd (hFe (t, p))
    simp only [hF, h1] at h2
    exact h2
  · simp [hS, Real.smoothTransition.zero]
  · simp [hp]
  · simp [hS, Real.smoothTransition.one]

end Canon
