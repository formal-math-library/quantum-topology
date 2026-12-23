/-
How the spinors of a field of the disc and of its twist about the centre turn against each other.
-/
import Canon.Lemmas.Topology.SpinorTurn

/-!
# The pairing of a field with its twist turns once around the centre

Let `A w` be injective linear maps of `ℝ × ℂ` which depend continuously on the point `w` of the
disc.  The fields `A w (-1, 0)` and `A w (cos (π|w|), sin (π|w|) w / |w|)` agree on the boundary
circle and point in opposite directions at the centre alone, so the pairing of their spinors
vanishes there alone.  It is, up to a factor without zeros, a real linear function of `w`, so it
turns once if the determinants of the maps are positive.

## Main definitions

* `PoleDegree.twistVector`: the vector of the twist.

## Main results

* `PoleDegree.pairing_twist_ne_zero`: the pairing vanishes at the centre alone.
* `PoleDegree.winds_pairing_twist`: it turns once.
-/

open scoped ComplexConjugate
open Set Metric

noncomputable section

namespace PoleDegree

/-- A pair killed by the projection to the spinors of a vector is a spinor of the opposite one. -/
theorem isSpinor_neg_of_project_eq_zero {b : ℝ × ℂ} {s : ℂ × ℂ} (h0 : project b s = 0) :
    IsSpinor (-b) s := by
  have h1 : ((len b + b.1 : ℝ) : ℂ) * s.1 + conj b.2 * s.2 = 0 := congrArg Prod.fst h0
  have h2 : b.2 * s.1 + ((len b - b.1 : ℝ) : ℂ) * s.2 = 0 := congrArg Prod.snd h0
  unfold IsSpinor
  rw [show len (-b) = len b by simp [len]]
  simp only [Prod.fst_neg, Prod.snd_neg, map_neg]
  push_cast at h1 h2 ⊢
  exact ⟨by linear_combination -h1, by linear_combination -h2⟩

/-- The vector of the twist about the centre of the disc. -/
def twistVector (w : ℂ) : ℝ × ℂ :=
  (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)

/-- The twist vector has no zeros on the closed disc. -/
theorem twistVector_ne_zero {w : ℂ} (hw : ‖w‖ ≤ 1) : twistVector w ≠ 0 := by
  intro h
  have h1 : Real.cos (Real.pi * ‖w‖) = 0 := congrArg Prod.fst h
  have h2 : ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w = 0 := congrArg Prod.snd h
  have h3 : Real.sin (Real.pi * ‖w‖) = 0 := by
    rcases mul_eq_zero.1 h2 with h | rfl
    · rcases div_eq_zero_iff.1 (Complex.ofReal_eq_zero.1 h) with h | h
      · exact h
      · rw [h, mul_zero, Real.sin_zero]
    · simp
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * ‖w‖), sq_nonneg ‖w‖]

/-- Off the centre of the open disc the twist vector is not along the axis. -/
theorem twistVector_snd_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (h0 : w ≠ 0) :
    (twistVector w).2 ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 (div_ne_zero ?_ (norm_ne_zero_iff.2 h0))) h0
  exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (norm_pos_iff.2 h0))
    (mul_lt_of_lt_one_right Real.pi_pos hw)).ne'

/-- **The pairing of spinors of the two fields vanishes at the centre alone.** -/
theorem pairing_twist_ne_zero {A : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ} (hA : Function.Injective A) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) {s s' : ℂ × ℂ} (hs : IsSpinor (A (-1, 0)) s) (hs0 : s ≠ 0)
    (hs' : IsSpinor (A (twistVector w)) s') (hs0' : s' ≠ 0) : pairing s s' ≠ 0 := by
  intro h
  have key := opposite_of_pairing_eq_zero hs hs0 hs' hs0' h
  rw [← map_smul, ← map_smul, ← map_neg] at key
  have hv := hA key
  have h1 : len (A (-1, 0)) * (twistVector w).1 = len (A (twistVector w)) := by
    simpa using congrArg Prod.fst hv
  have h2 : (len (A (-1, 0)) : ℂ) * (twistVector w).2 = 0 := by
    simpa [Complex.real_smul] using congrArg Prod.snd hv
  have hla : 0 < len (A (-1, 0)) :=
    len_pos fun e => by simpa using hA (e.trans (map_zero _).symm)
  have hlb : 0 < len (A (twistVector w)) :=
    len_pos fun e => twistVector_ne_zero hw (hA (e.trans (map_zero _).symm))
  rcases hw.lt_or_eq with hlt | heq
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hla.ne') (twistVector_snd_ne_zero hlt h0) h2
  · have : (twistVector w).1 = -1 := by simp [twistVector, heq]
    rw [this] at h1
    linarith

/-- **On a small circle about the centre the pairing turns once**, if the determinants of the maps
are positive. -/
theorem winds_pairing_twist {A : ℂ → ℝ × ℂ →ₗ[ℝ] ℝ × ℂ}
    (hAc : ∀ v, ContinuousOn (fun w => A w v) (closedBall 0 1))
    (hAi : ∀ w, Function.Injective (A w))
    (hAp : ∀ w ∈ closedBall (0 : ℂ) 1, 0 < det₃ (A w (1, 0)) (A w (0, 1)) (A w (0, Complex.I)))
    {so st : ℂ → ℂ × ℂ} {b : ℂ → ℝ × ℂ} (hso : ContinuousOn so (closedBall 0 1))
    (hst : ContinuousOn st (closedBall 0 1)) (hb : ContinuousOn b (closedBall 0 1))
    (hbe : ∀ w ∈ closedBall (0 : ℂ) 1, b w = A w (twistVector w))
    (hsox : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (A w (-1, 0)) (so w) ∧ so w ≠ 0)
    (hstx : ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b w) (st w) ∧ st w ≠ 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Winds (fun θ => pairing (so (r * rim θ)) (st (r * rim θ))) 1 := by
  set ι : ℂ → ℂ := fun ζ => (r : ℂ) * ζ with hι
  have hιc : Continuous ι := continuous_const.mul continuous_id
  have hιn : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖ι ζ‖ < 1 := fun ζ hζ => by
    rw [hι, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hζ)) hr.2
  have hιm : MapsTo ι (closedBall 0 1) (closedBall 0 1) := fun ζ hζ =>
    mem_closedBall_zero_iff.2 (hιn ζ hζ).le
  have ho := hso.comp hιc.continuousOn hιm
  have ht := hst.comp hιc.continuousOn hιm
  have hb' := hb.comp hιc.continuousOn hιm
  set P : ℂ → ℂ × ℂ := fun ζ => project (b (ι ζ)) (orth (so (ι ζ))) with hP
  have hPc : ContinuousOn P (closedBall 0 1) := by
    have hl := continuous_len.comp_continuousOn hb'
    have h1 : ContinuousOn (fun ζ => -conj (so (ι ζ)).2) (closedBall 0 1) :=
      (Complex.continuous_conj.comp_continuousOn ho.snd).neg
    have h2 : ContinuousOn (fun ζ => conj (so (ι ζ)).1) (closedBall 0 1) :=
      Complex.continuous_conj.comp_continuousOn ho.fst
    exact (((Complex.continuous_ofReal.comp_continuousOn (hl.add hb'.fst)).mul h1).add
      ((Complex.continuous_conj.comp_continuousOn hb'.snd).mul h2)).prodMk
      ((hb'.snd.mul h1).add
        ((Complex.continuous_ofReal.comp_continuousOn (hl.sub hb'.fst)).mul h2))
  have hne : ∀ {ζ : ℂ}, ζ ∈ closedBall (0 : ℂ) 1 → b (ι ζ) ≠ 0 := fun {ζ} hζ e => by
    rw [hbe _ (hιm hζ)] at e
    exact twistVector_ne_zero (hιn ζ hζ).le (hAi _ (e.trans (map_zero _).symm))
  have hla : ∀ w, 0 < len (A w (-1, 0)) := fun w =>
    len_pos fun e => by simpa using hAi w (e.trans (map_zero _).symm)
  have hP0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, P ζ ≠ 0 := by
    intro ζ hζ h
    obtain ⟨ha, ha0⟩ := hsox _ (hιm hζ)
    have key := ha.orth.same_dir (isSpinor_neg_of_project_eq_zero h) (orth_ne_zero ha0)
    have hla := hla (ι ζ)
    have hlb := len_pos (hne hζ)
    simp only [show ∀ v : ℝ × ℂ, len (-v) = len v from fun v => by simp [len], smul_neg,
      neg_inj, hbe _ (hιm hζ)] at key hlb
    rw [← map_smul, ← map_smul] at key
    have hv := hAi _ key
    rcases eq_or_ne (ι ζ) 0 with h0 | h0
    · have h1 := congrArg Prod.fst hv
      rw [h0] at h1 hla hlb
      simp [twistVector] at h1 hlb
      linarith
    · have h2 := congrArg Prod.snd hv
      simp [Complex.real_smul, hla.ne'] at h2
      exact twistVector_snd_ne_zero (hιn ζ hζ) h0 h2
  set ν : ℂ → ℂ := fun ζ => (conj (st (ι ζ)).1 * (P ζ).1 + conj (st (ι ζ)).2 * (P ζ).2) /
    ((st (ι ζ)).1 * conj (st (ι ζ)).1 + (st (ι ζ)).2 * conj (st (ι ζ)).2) with hν
  have hfac : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      P ζ = (ν ζ * (st (ι ζ)).1, ν ζ * (st (ι ζ)).2) := fun ζ hζ =>
    exists_factor (hne hζ) (hstx _ (hιm hζ)).1 (hstx _ (hιm hζ)).2 (isSpinor_project _ _)
  have hν0 : ∀ ζ ∈ closedBall (0 : ℂ) 1, ν ζ ≠ 0 := fun ζ hζ h =>
    hP0 ζ hζ (by rw [hfac ζ hζ, h]; simp)
  have hνc : ContinuousOn ν (closedBall 0 1) :=
    ((((Complex.continuous_conj.comp_continuousOn ht.fst).mul hPc.fst).add
      ((Complex.continuous_conj.comp_continuousOn ht.snd).mul hPc.snd))).div
      ((ht.fst.mul (Complex.continuous_conj.comp_continuousOn ht.fst)).add
        (ht.snd.mul (Complex.continuous_conj.comp_continuousOn ht.snd)))
      fun ζ hζ => sum_conj_ne_zero (hstx _ (hιm hζ)).2
  -- the real linear map on the disc coordinate
  set M : ℂ → ℂ → ℂ := fun ζ z => turnForm (so (ι ζ)) (A (ι ζ) (0, z)) with hM
  set α : ℂ → ℂ := fun ζ => (M ζ 1 - Complex.I * M ζ Complex.I) / 2 with hα
  set β : ℂ → ℂ := fun ζ => (M ζ 1 + Complex.I * M ζ Complex.I) / 2 with hβ
  have hMc : ∀ z, ContinuousOn (fun ζ => M ζ z) (closedBall 0 1) := fun z => by
    have hv : ContinuousOn (fun ζ => A (ι ζ) (0, z)) (closedBall 0 1) :=
      (hAc (0, z)).comp hιc.continuousOn hιm
    have h1 : ContinuousOn (fun ζ => conj (so (ι ζ)).1) (closedBall 0 1) :=
      Complex.continuous_conj.comp_continuousOn ho.fst
    have h2 : ContinuousOn (fun ζ => conj (so (ι ζ)).2) (closedBall 0 1) :=
      Complex.continuous_conj.comp_continuousOn ho.snd
    exact (((Complex.continuous_ofReal.comp_continuousOn hv.fst).mul
      (continuousOn_const.mul (h1.mul h2))).add
      ((Complex.continuous_conj.comp_continuousOn hv.snd).mul (h1.pow 2))).sub
      (hv.snd.mul (h2.pow 2))
  have hlin : ∀ ζ z, M ζ z = α ζ * z + β ζ * conj z := fun ζ z => by
    have hz : ((0, z) : ℝ × ℂ) = z.re • ((0, 1) : ℝ × ℂ) + z.im • ((0, Complex.I) : ℝ × ℂ) := by
      simp [Complex.re_add_im]
    have e1 : M ζ z = (z.re : ℂ) * M ζ 1 + (z.im : ℂ) * M ζ Complex.I := by
      simp only [hM]
      rw [hz, map_add, map_smul, map_smul, turnForm_add, turnForm_smul, turnForm_smul]
    have e2 : conj z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [hα, hβ]
    rw [e1, e2]
    conv_rhs => rw [← Complex.re_add_im z]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf
    simp [Complex.I_sq]
  have hpos : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖β ζ‖ < ‖α ζ‖ := by
    intro ζ hζ
    obtain ⟨ha, ha0⟩ := hsox _ (hιm hζ)
    have hd := turnForm_det ha (A (ι ζ) (0, 1)) (A (ι ζ) (0, Complex.I))
    have hS : 0 < Complex.normSq (so (ι ζ)).1 + Complex.normSq (so (ι ζ)).2 := by
      refine lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        fun e => sum_conj_ne_zero ha0 ?_
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← e, Complex.ofReal_zero]
    have hdet : det₃ (A (ι ζ) (-1, 0)) (A (ι ζ) (0, 1)) (A (ι ζ) (0, Complex.I)) < 0 := by
      have h1 := hAp _ (hιm hζ)
      have hneg : A (ι ζ) (-1, 0) = -A (ι ζ) (1, 0) := by
        rw [← map_neg]
        simp
      rw [hneg]
      simp only [det₃, Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Complex.neg_im] at h1 ⊢
      linarith
    have him : 0 < (conj (M ζ 1) * M ζ Complex.I).im := by
      refine pos_of_mul_pos_right ?_ (hla (ι ζ)).le
      rw [hd]
      nlinarith [pow_pos hS 2]
    have h2 : ‖β ζ‖ ^ 2 < ‖α ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [hα, hβ, Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im] at him ⊢
      simp only [Complex.conj_re, Complex.conj_im] at him
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
  have h1 : Winds (fun θ => M (rim θ) (rim θ)) 1 := by
    have := winds_turning (α := α) (β := β)
      (((hMc 1).sub (continuousOn_const.mul (hMc Complex.I))).div_const 2)
      (((hMc 1).add (continuousOn_const.mul (hMc Complex.I))).div_const 2) hpos
    simpa only [← hlin] using this
  obtain ⟨ℓν, hℓν, heν, hnν⟩ := winds_of_ne_zero hνc hν0
  obtain ⟨ℓ1, hℓ1, he1, hn1⟩ := h1
  set σ : ℝ := Real.sin (Real.pi * r) / r * r with hσ
  have hσ0 : 0 < σ := mul_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr.1)
    (mul_lt_of_lt_one_right Real.pi_pos hr.2)) hr.1) hr.1
  refine ⟨fun θ => Complex.log σ + ℓ1 θ - ℓν θ, ((continuous_const.add hℓ1).sub hℓν),
    fun θ => ?_, ?_⟩
  · have hζ := rim_mem θ
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.2 hσ0.ne'),
      he1, heν, div_eq_iff (hν0 _ hζ)]
    have hν' : pairing (so (ι (rim θ))) (P (rim θ)) =
        ν (rim θ) * pairing (so (ι (rim θ))) (st (ι (rim θ))) := by
      rw [hfac _ hζ]
      unfold pairing
      ring
    rw [mul_comm (pairing _ _), ← hν', hP]
    dsimp only
    rw [pairing_project, hbe _ (hιm hζ)]
    have htv : twistVector (ι (rim θ)) =
        (-Real.cos (Real.pi * r)) • ((-1, 0) : ℝ × ℂ) + σ • ((0, rim θ) : ℝ × ℂ) := by
      have hn : ‖ι (rim θ)‖ = r := by
        rw [hι, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      unfold twistVector
      rw [hn]
      refine Prod.ext (by simp) ?_
      simp [hι, hσ, Complex.real_smul]
      ring
    rw [htv, map_add, map_smul, map_smul, turnForm_add, turnForm_smul, turnForm_smul,
      (hsox _ (hιm hζ)).1.turnForm_self, mul_zero, zero_add]
  · rw [show Complex.log σ + ℓ1 (2 * Real.pi) - ℓν (2 * Real.pi) -
      (Complex.log σ + ℓ1 0 - ℓν 0) = (ℓ1 (2 * Real.pi) - ℓ1 0) -
        (ℓν (2 * Real.pi) - ℓν 0) by ring, hn1, hnν]
    push_cast
    ring

end PoleDegree
