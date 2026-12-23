import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Self-adjoint elements of a dense `*`-algebra

## Main results

* `Bicommutant.exists_isSelfAdjoint_forall_norm_apply_sub_lt`: a self-adjoint operator of the
  bicommutant of a unital `*`-subalgebra is approximated on finitely many vectors by self-adjoint
  elements of the subalgebra.
-/

open scoped InnerProductSpace

namespace Bicommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator of the bicommutant of a unital `*`-subalgebra is approximated, on
every finite family of vectors, by self-adjoint elements of the subalgebra. -/
theorem exists_isSelfAdjoint_forall_norm_apply_sub_lt {ι : Type*} [Fintype ι]
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) {x : H →L[ℂ] H}
    (hx : x ∈ Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H)))) (hxs : IsSelfAdjoint x)
    (ξ : ι → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ S, IsSelfAdjoint a ∧ ∀ i, ‖x (ξ i) - a (ξ i)‖ < ε := by
  let W : Set (PiLp 2 fun _ : ι => H) :=
    {w | ∃ a ∈ S, IsSelfAdjoint a ∧ WithLp.toLp 2 (fun i => a (ξ i)) = w}
  by_contra hne
  push Not at hne
  have ht : WithLp.toLp 2 (fun i => x (ξ i)) ∉ closure W := by
    intro hmem
    obtain ⟨w, ⟨a, haS, has, rfl⟩, hlt⟩ := Metric.mem_closure_iff.1 hmem ε hε
    obtain ⟨i, hi⟩ := hne a haS has
    rw [dist_eq_norm] at hlt
    exact (hlt.trans_le (hi.trans (PiLp.norm_apply_le (WithLp.toLp 2 (fun i => x (ξ i)) -
      WithLp.toLp 2 (fun i => a (ξ i))) i))).false
  have hlin : ∀ a ∈ S, IsSelfAdjoint a → ∀ b ∈ S, IsSelfAdjoint b → ∀ s t : ℝ,
      ∃ c ∈ S, IsSelfAdjoint c ∧ WithLp.toLp 2 (fun i => c (ξ i)) =
        s • WithLp.toLp 2 (fun i => a (ξ i)) + t • WithLp.toLp 2 (fun i => b (ξ i)) := by
    intro a ha has b hb hbs s t
    refine ⟨(s : ℂ) • a + (t : ℂ) • b, add_mem (SMulMemClass.smul_mem _ ha)
      (SMulMemClass.smul_mem _ hb), ?_, ?_⟩
    · exact (IsSelfAdjoint.smul (Complex.conj_ofReal s) has).add
        (IsSelfAdjoint.smul (Complex.conj_ofReal t) hbs)
    · ext i
      simp [← Complex.coe_smul]
  have hconv : Convex ℝ W := by
    rintro _ ⟨a, ha, has, rfl⟩ _ ⟨b, hb, hbs, rfl⟩ s t - - -
    obtain ⟨c, hc, hcs, h⟩ := hlin a ha has b hb hbs s t
    exact ⟨c, hc, hcs, h⟩
  obtain ⟨f, r, hfW, hft⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv.closure isClosed_closure ht
  let η := (InnerProductSpace.toDual ℂ (PiLp 2 fun _ : ι => H)).symm f
  let B : (H →L[ℂ] H) → ℂ := fun a => ∑ i, ⟪η i, a (ξ i)⟫_ℂ
  have hf : ∀ a : H →L[ℂ] H, f (WithLp.toLp 2 fun i => a (ξ i)) = B a := fun a => by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (y := f)]
    exact PiLp.inner_apply _ _
  have h0 : ∀ a ∈ S, IsSelfAdjoint a → (B a).re = 0 := by
    intro a ha has
    by_contra hre
    have hmul : ∀ s : ℝ, s * (B a).re < r := by
      intro s
      obtain ⟨c, hc, hcs, h⟩ := hlin a ha has a ha has s 0
      have h' := hfW _ (subset_closure ⟨c, hc, hcs, h⟩)
      rw [zero_smul, add_zero, ← Complex.coe_smul, map_smul, hf, smul_eq_mul] at h'
      simpa using h'
    have := hmul ((r + 1) / (B a).re)
    rw [div_mul_cancel₀ _ hre] at this
    linarith
  have hr : 0 < r := by
    simpa using hfW 0 (subset_closure ⟨0, zero_mem S, .zero _, by ext i; simp⟩)
  have hsymm : ∀ a : H →L[ℂ] H, (B (a + star a)).re =
      ∑ i, ((⟪η i, a (ξ i)⟫_ℂ).re + (⟪ξ i, a (η i)⟫_ℂ).re) := by
    intro a
    simp only [B, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_apply, inner_add_right, Complex.add_re, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (a (η i)), Complex.conj_re]
  have hx2 : (B (x + star x)).re = 2 * (B x).re := by
    rw [hxs.star_eq]
    simp only [B, add_apply, inner_add_right, Finset.sum_add_distrib, Complex.add_re]
    ring
  have hpos : 0 < (B x).re := by
    have := hr.trans hft
    rwa [show f _ = B x from hf x] at this
  set C := ∑ i, (‖η i‖ + ‖ξ i‖) + 1 with hC
  have hC0 : 0 < C := by
    rw [hC]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) one_pos
  obtain ⟨a, ha, hax⟩ := exists_forall_norm_apply_sub_lt (ι ⊕ ι) S hx
    (Sum.elim ξ fun i => η i) (div_pos hpos hC0)
  have hclose : |(B (x + star x)).re - (B (a + star a)).re| ≤ (C - 1) * ((B x).re / C) := by
    rw [hsymm, hsymm, ← Finset.sum_sub_distrib, hC, add_sub_cancel_right, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [add_sub_add_comm, ← Complex.sub_re, ← Complex.sub_re, ← inner_sub_right,
      ← inner_sub_right, add_mul]
    exact (abs_add_le _ _).trans (add_le_add
      ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hax (.inl i)).le (norm_nonneg _))))
      ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hax (.inr i)).le (norm_nonneg _)))))
  rw [hx2, h0 _ (add_mem ha (star_mem ha)) (.add_star_self a), sub_zero,
    abs_of_pos (by linarith)] at hclose
  have : (C - 1) * ((B x).re / C) < (B x).re := by
    rw [mul_div_assoc', div_lt_iff₀ hC0]
    nlinarith
  linarith

end Bicommutant
