/-
The printed formula of the regulator, as we read and formalise it, is shown in Lean to be
no homomorphism on the extended pre-Bloch group.
-/
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.RingTheory.KTheory.ExtendedBloch.Sanity

/-!
# The formula `Li₂ (exp u) + u v / 2 - π²/6`

Read for logarithms `u` of `z` and `v` of `1 - z` on every sheet, this expression differs from
the regulator by `u (v - Log (1 - z))`, and its alternating sum over a lifted five-term
configuration need not vanish modulo `4π²`.

## Main results

* `Ptolemy.exists_fiveTerm_printed_ne_zero`: a configuration on which it does not vanish.
* `Ptolemy.not_exists_blochGroup_hom_printed`: it induces no homomorphism on the extended Bloch
  group.
-/

noncomputable section

open Complex
open scoped Real

namespace Ptolemy

/-- On some lifted five-term configuration the alternating sum of `Li₂ (exp u) + u v / 2 - π²/6`
is no multiple of `4π²`. -/
theorem exists_fiveTerm_printed_ne_zero :
    ∃ w : Fin 5 → ExtendedBloch.Cover, ExtendedBloch.IsLiftedFiveTerm w ∧
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • (QuotientAddGroup.mk (dilog (w i).proj +
        (w i).1.1 * (w i).1.2 / 2 - (π : ℂ) ^ 2 / 6) :
          ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) ≠ 0 := by
  obtain ⟨w, hw, e₀, e₁⟩ := ExtendedBlochSanity.exists_isLiftedFiveTerm (1 / 2) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  let a : Fin 5 → ℤ := ![0, 0, 0, 1, 1]
  let b : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
  let W : Fin 5 → ExtendedBloch.Cover := fun i => ExtendedBlochSanity.shift (a i) (b i) (w i)
  have hW : ExtendedBloch.IsLiftedFiveTerm W :=
    (ExtendedBlochSanity.isLiftedFiveTerm_shift_iff w hw a b).2 (by simp [a, b])
  -- Moving the branches from `w` to `W` adds `2πi log (1/2)` to the alternating sum.
  by_contra hall
  push Not at hall
  have hd := (sub_eq_zero.2 ((hall W hW).trans (hall w hw).symm))
  simp only [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_sum, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hd
  obtain ⟨m, hm⟩ := hd
  have hp : ∀ i, (W i).proj = (w i).proj := fun i => by
    simp [W, ExtendedBlochSanity.shift, ExtendedBloch.Cover.proj, exp_add,
      exp_int_mul_two_pi_mul_I]
  obtain ⟨-, -, -, -, k₃, k₄⟩ := hw
  have hlog : (m : ℂ) * (4 * (π : ℂ) ^ 2) = 2 * π * I * (w 0).1.1 := by
    rw [zsmul_eq_mul] at hm
    rw [hm, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [hp]
    simp [W, a, b, ExtendedBlochSanity.shift, k₃, k₄]
    ring
  rw [e₀] at hlog
  have h' := congrArg Complex.im hlog
  simp [pow_two, Real.pi_ne_zero, Complex.log_re] at h'
  norm_num at h'

/-- No homomorphism on the extended Bloch group has `Li₂ (exp u) + u v / 2 - π²/6` as its value on
flattenings: a five-term relation represents zero there. -/
theorem not_exists_blochGroup_hom_printed :
    ¬ ∃ R : ExtendedBloch.blochGroup →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2),
      ∀ (x : ExtendedBloch.Cover →₀ ℤ)
        (hx : ExtendedBloch.PreBlochGroup.mk x ∈ ExtendedBloch.blochGroup),
        R ⟨ExtendedBloch.PreBlochGroup.mk x, hx⟩ = x.sum fun w k => k •
          (QuotientAddGroup.mk (dilog w.proj + w.1.1 * w.1.2 / 2 - (π : ℂ) ^ 2 / 6) :
            ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  rintro ⟨R, hR⟩
  obtain ⟨w, hw, hne⟩ := exists_fiveTerm_printed_ne_zero
  have h0 := ExtendedBlochSanity.mk_fiveTerm w hw
  have h := hR _ (h0 ▸ zero_mem _)
  rw [show (⟨_, h0 ▸ zero_mem _⟩ : ExtendedBloch.blochGroup) = 0 from Subtype.ext h0,
    map_zero] at h
  refine hne ?_
  rw [h, ← Finsupp.sum_finsetSum_index (h := fun w k => k • _) (fun _ => zero_smul ℤ _)
    fun _ _ _ => add_smul _ _ _]
  exact Finset.sum_congr rfl fun i _ => by simp

end Ptolemy

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
