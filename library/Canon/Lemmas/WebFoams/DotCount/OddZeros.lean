/-
A map which is near a linear isomorphism on a sphere has an odd number of zeros inside.
-/
import Canon.Lemmas.EulerStructure.Correspondence.SignSum

/-!
# An odd number of zeros

A smooth map which is nearer to a linear isomorphism than zero is, on the boundary of a ball, and
whose derivative is invertible at each zero in the ball has an odd number of zeros there.

## Main results

* `WebFoams.odd_ncard_zeros`: the number of zeros is odd.
-/

open Set Metric Module Function
open scoped Topology ContDiff NNReal

noncomputable section

namespace WebFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite sum of signs has the parity of the number of terms. -/
theorem finite_and_odd_ncard {α : Type*} {Z : Set α} {s : α → ℤ} (hs : ∀ x ∈ Z, s x = 1 ∨ s x = -1)
    (h : Odd (∑ᶠ x ∈ Z, s x)) : Z.Finite ∧ Odd Z.ncard := by
  classical
  have hf : Z.Finite := by
    by_contra hinf
    rw [finsum_mem_eq_zero_of_infinite] at h
    · exact absurd h (by decide)
    · refine fun hfin => hinf (hfin.subset fun x hx => ⟨hx, ?_⟩)
      rcases hs x hx with h1 | h1 <;> simp [h1]
  refine ⟨hf, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h
  rw [ncard_eq_toFinset_card Z hf]
  have h2 : Even (∑ x ∈ hf.toFinset, (s x - 1)) := Finset.even_sum _ fun x hx => by
    rcases hs x (hf.mem_toFinset.1 hx) with h1 | h1 <;> rw [h1] <;> decide
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 : Odd ((hf.toFinset.card : ℕ) : ℤ) := by
    have := h.sub_even h2
    rwa [sub_sub_cancel] at this
  exact_mod_cast h3

/-- The sign of a nonzero number. -/
theorem sign_eq_one_or {a : ℝ} (h : a ≠ 0) :
    (SignType.sign a : ℤ) = 1 ∨ (SignType.sign a : ℤ) = -1 := by
  rcases h.lt_or_gt with h | h <;> simp [h]

/-- **An odd number of zeros.** -/
theorem odd_ncard_zeros {r : ℝ} (hr : 0 < r) {F : E → E} (hF : ContDiff ℝ ∞ F)
    (L : E ≃L[ℝ] E) (hL : ∀ x, ‖x‖ = r → ‖F x - L x‖ < ‖L x‖)
    (h0 : ∀ x ∈ closedBall 0 r, F x = 0 → (fderiv ℝ F x).det ≠ 0) :
    {x ∈ closedBall 0 r | F x = 0}.Finite ∧ Odd {x ∈ closedBall 0 r | F x = 0}.ncard := by
  -- the condition on the sphere holds on a thin shell
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ioo 0 r, {x ∈ closedBall 0 r | ‖L x‖ ≤ ‖F x - L x‖} ⊆ ball 0 s := by
    refine exists_pos_lt_subset_ball hr ?_ fun x hx => ?_
    · exact isClosed_closedBall.inter (isClosed_le (by fun_prop)
        (hF.continuous.sub L.continuous).norm)
    · have h1 := mem_closedBall_zero_iff.1 hx.1
      exact mem_ball_zero_iff.2 (h1.lt_of_ne fun h => (hL x h).not_ge hx.2)
  let χ : ContDiffBump (0 : E) := ⟨s, (s + r) / 2, hs.1, by linarith [hs.2]⟩
  let G : E → E := fun x => L x + χ x • (F x - L x)
  have hG : ContDiff ℝ ∞ G := L.contDiff.add (χ.contDiff.smul (hF.sub L.contDiff))
  have hin : ∀ x ∈ ball (0 : E) s, G =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp [G, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hsh : ∀ x ∈ closedBall (0 : E) r, x ∉ ball 0 s → G x ≠ 0 ∧ F x ≠ 0 := fun x hx hx' => by
    have h1 : ‖F x - L x‖ < ‖L x‖ := not_le.1 fun h => hx' (hs' ⟨hx, h⟩)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : L x = -(χ x • (F x - L x)) := eq_neg_of_add_eq_zero_left h
      have h3 : ‖L x‖ ≤ ‖F x - L x‖ := by
        rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg χ.nonneg, ← h2]
        exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
      exact h1.not_ge h3
    · rw [h, zero_sub, norm_neg] at h1
      exact lt_irrefl _ h1
  have hout : ∀ x, x ∉ closedBall (0 : E) ((s + r) / 2) → G x = L x := fun x hx => by
    have h1 : χ x = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 fun h => hx (mem_closedBall.2 h)))
    simp [G, h1]
  have hZ : {x ∈ closedBall 0 r | F x = 0} = closedBall 0 ((s + r) / 2) ∩ G ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have hx' : x ∈ ball 0 s := by_contra fun h' => (hsh x hx h').2 h
      exact ⟨closedBall_subset_closedBall (by linarith [hs.2]) (ball_subset_closedBall hx'),
        ((hin x hx').eq_of_nhds).trans h⟩
    · rintro ⟨hx, h⟩
      have hx1 : x ∈ closedBall (0 : E) r := closedBall_subset_closedBall (by linarith [hs.2]) hx
      have hx' : x ∈ ball 0 s := by_contra fun h' => (hsh x hx1 h').1 h
      exact ⟨hx1, ((hin x hx').eq_of_nhds).symm.trans h⟩
  have hdet : ∀ x, (fderiv ℝ (L : E → E) x).det ≠ 0 := fun x => by
    rw [L.fderiv]
    exact (L.toLinearEquiv.isUnit_det').ne_zero
  have hd : ∀ x ∈ closedBall 0 ((s + r) / 2) ∩ G ⁻¹' {0}, (fderiv ℝ G x).det ≠ 0 := fun x hx => by
    rw [← hZ] at hx
    have hx' : x ∈ ball 0 s := by_contra fun h' => (hsh x hx.1 h').2 hx.2
    rw [(hin x hx').fderiv_eq]
    exact h0 x hx.1 hx.2
  have key := Degree.finsum_sign_eq isOpen_univ (isCompact_closedBall (0 : E) ((s + r) / 2))
    (subset_univ _) hG.contDiffOn L.contDiff.contDiffOn (fun x _ hx => hout x hx)
    (fun x _ hx h => hx (by
      rw [hout x hx] at h
      rw [(map_eq_zero_iff L L.injective).1 h]
      exact mem_closedBall_self (by linarith [hs.1]))) hd fun x _ => hdet x
  have hK : closedBall (0 : E) ((s + r) / 2) ∩ (L : E → E) ⁻¹' {0} = {0} := by
    ext x
    refine ⟨fun hx => (map_eq_zero_iff L L.injective).1 hx.2, ?_⟩
    rintro rfl
    exact ⟨mem_closedBall_self (by linarith [hs.1]), map_zero L⟩
  rw [hK, finsum_mem_singleton] at key
  rw [hZ]
  refine finite_and_odd_ncard (fun x hx => sign_eq_one_or (hd x hx)) ?_
  rw [key]
  rcases sign_eq_one_or (hdet 0) with h | h <;> rw [h] <;> decide

end WebFoams
