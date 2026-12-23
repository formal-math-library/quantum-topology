import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Twisting a vertical wall

A motion of the plane supported in the annulus `exp (-1) < ‖w‖ < exp 1` is carried to the wall
`‖z‖ = 1` of `ℂ × ℝ` by `w = exp t • z` and tapered off away from it: this gives a diffeomorphism
of space that keeps every vertical cylinder.

## Main results

* `Canon.Smoothing.exists_wallTwist`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

/-- One at the wall, zero away from it, in terms of the squared radius. -/
private def taper (q : ℝ) : ℝ :=
  Real.smoothTransition (10 * (q - 13 / 20)) * Real.smoothTransition (10 * (27 / 20 - q))

private lemma taper_one : taper 1 = 1 := by
  rw [taper, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

private lemma taper_eq_zero {q : ℝ} (h : q ≤ 13 / 20 ∨ 27 / 20 ≤ q) : taper q = 0 := by
  rcases h with h | h
  · rw [taper, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [taper, mul_comm, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma contDiff_taper : ContDiff ℝ ∞ taper :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

/-- The point of the punctured plane over a point off the axis. -/
private def unroll (x : ℂ × ℝ) : ℂ :=
  Real.exp x.2 • (‖x.1‖⁻¹ • x.1)

open Classical in
/-- A family of maps of the plane, acting on every vertical cylinder at its own time. -/
private def twist (F : ℝ → ℂ → ℂ) (x : ℂ × ℝ) : ℂ × ℝ :=
  if x.1 = 0 then x
  else (‖x.1‖ • (‖F (taper (‖x.1‖ ^ 2)) (unroll x)‖⁻¹ • F (taper (‖x.1‖ ^ 2)) (unroll x)),
    Real.log ‖F (taper (‖x.1‖ ^ 2)) (unroll x)‖)

variable {F G : ℝ → ℂ → ℂ} {K : Set ℂ}

private lemma norm_unroll {x : ℂ × ℝ} (hx : x.1 ≠ 0) : ‖unroll x‖ = Real.exp x.2 := by
  rw [unroll, norm_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma unroll_ne_zero {x : ℂ × ℝ} (hx : x.1 ≠ 0) : unroll x ≠ 0 :=
  norm_ne_zero_iff.1 (norm_unroll hx ▸ (Real.exp_pos _).ne')

private lemma twist_of_eq {x : ℂ × ℝ} (hx : x.1 ≠ 0) {s : ℝ} (hs : taper (‖x.1‖ ^ 2) = s)
    {w : ℂ} (hw : F s (unroll x) = w) :
    twist F x = (‖x.1‖ • (‖w‖⁻¹ • w), Real.log ‖w‖) := by
  rw [twist, if_neg hx, hs, hw]

private lemma twist_eq_self {x : ℂ × ℝ}
    (h : x.1 = 0 ∨ F (taper (‖x.1‖ ^ 2)) (unroll x) = unroll x) : twist F x = x := by
  by_cases hx : x.1 = 0
  · exact if_pos hx
  rw [twist_of_eq hx rfl (h.resolve_left hx), norm_unroll hx, Real.log_exp]
  refine Prod.ext ?_ rfl
  rw [unroll, inv_smul_smul₀ (Real.exp_pos _).ne',
    smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]

private lemma norm_twist_fst (hF : ∀ s w, w ≠ 0 → F s w ≠ 0) (x : ℂ × ℝ) :
    ‖(twist F x).1‖ = ‖x.1‖ := by
  by_cases hx : x.1 = 0
  · rw [twist, if_pos hx]
  · rw [twist, if_neg hx, norm_smul, norm_smul, norm_inv, norm_norm, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hF _ _ (unroll_ne_zero hx))), mul_one]

private lemma twist_twist (hF : ∀ s w, w ≠ 0 → F s w ≠ 0) (h : ∀ s w, G s (F s w) = w)
    (x : ℂ × ℝ) : twist G (twist F x) = x := by
  by_cases hx : x.1 = 0
  · simp [twist, hx]
  set w := F (taper (‖x.1‖ ^ 2)) (unroll x) with hw
  have hw0 : w ≠ 0 := hF _ _ (unroll_ne_zero hx)
  have hn := norm_twist_fst hF x
  have hx' : (twist F x).1 ≠ 0 := norm_ne_zero_iff.1 (hn ▸ norm_ne_zero_iff.2 hx)
  have hu : unroll (twist F x) = w := by
    rw [unroll, hn, twist_of_eq hx rfl hw.symm, inv_smul_smul₀ (norm_ne_zero_iff.2 hx),
      Real.exp_log (norm_pos_iff.2 hw0), smul_inv_smul₀ (norm_ne_zero_iff.2 hw0)]
  rw [twist_of_eq hx' (by rw [hn]) (show G (taper (‖x.1‖ ^ 2)) (unroll (twist F x)) = unroll x by
    rw [hu]; exact h _ _), hn, norm_unroll hx, Real.log_exp]
  refine Prod.ext ?_ rfl
  rw [unroll, inv_smul_smul₀ (Real.exp_pos _).ne', smul_inv_smul₀ (norm_ne_zero_iff.2 hx)]

private lemma contDiff_twist (hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (hF : ∀ s w, w ≠ 0 → F s w ≠ 0) (h0 : ∀ w, F 0 w = w) : ContDiff ℝ ∞ (twist F) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x.1 = 0
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have ho : IsOpen {y : ℂ × ℝ | ‖y.1‖ ^ 2 < 13 / 20} :=
      isOpen_lt (continuous_fst.norm.pow 2) continuous_const
    filter_upwards [ho.mem_nhds (show ‖x.1‖ ^ 2 < 13 / 20 by simp [hx])] with y hy
    refine twist_eq_self (.inr ?_)
    rw [taper_eq_zero (.inl (le_of_lt hy)), h0]
  have hn : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => ‖y.1‖) x := contDiffAt_fst.norm ℝ hx
  have hu : ContDiffAt ℝ ∞ unroll x :=
    (Real.contDiff_exp.contDiffAt.comp x contDiffAt_snd).smul
      ((hn.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_fst)
  have hw : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => F (taper (‖y.1‖ ^ 2)) (unroll y)) x :=
    hc.contDiffAt.comp (g := fun p : ℝ × ℂ => F p.1 p.2) x
      ((contDiff_taper.contDiffAt.comp x (hn.pow 2)).prodMk hu)
  have hw0 := hF (taper (‖x.1‖ ^ 2)) _ (unroll_ne_zero hx)
  have hwn : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => ‖F (taper (‖y.1‖ ^ 2)) (unroll y)‖) x :=
    hw.norm ℝ hw0
  refine ((hn.smul ((hwn.inv (norm_ne_zero_iff.2 hw0)).smul hw)).prodMk
    (hwn.log (norm_ne_zero_iff.2 hw0))).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hx] with y hy
  exact if_neg hy

/-- A motion of the plane supported in the annulus gives a diffeomorphism of space which keeps the
vertical cylinders and the slab of half height one, is the identity beyond radius `6 / 5`, and is
the motion on the wall. -/
theorem exists_wallTwist (T : LinkMotion 𝓘(ℝ, ℂ) ℂ)
    (hKA : K ⊆ {w | ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1)})
    (hfix : ∀ τ, ∀ w ∉ K, T.toFun τ w = w) :
    ∃ Θ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), (∀ x, ‖(Θ x).1‖ = ‖x.1‖) ∧
      (∀ x : ℂ × ℝ, 6 / 5 ≤ ‖x.1‖ → Θ x = x) ∧ (∀ x : ℂ × ℝ, |x.2| < 1 → |(Θ x).2| < 1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → Real.exp (Θ (z, 0)).2 • (Θ (z, 0)).1 = T.toFun 1 z := by
  have h0 : (0 : ℂ) ∉ K := fun h => by
    linarith [(hKA h).1, Real.exp_pos (-1), (norm_zero : ‖(0 : ℂ)‖ = 0)]
  have hne : ∀ s w, w ≠ 0 → T.toFun s w ≠ 0 := fun s w hw he =>
    hw (Function.LeftInverse.injective (T.left_inv s) (he.trans (hfix s 0 h0).symm))
  have hne' : ∀ s w, w ≠ 0 → T.invFun s w ≠ 0 := fun s w hw he => hw (by
    rw [← T.right_inv s w, he, hfix s 0 h0])
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.toFun p.1 p.2 := contMDiff_iff_contDiff.1 (by
    have := T.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hc' : ContDiff ℝ ∞ fun p : ℝ × ℂ => T.invFun p.1 p.2 := contMDiff_iff_contDiff.1 (by
    have := T.contMDiff_invFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this)
  have hinv0 : ∀ w, T.invFun 0 w = w := fun w => by
    conv_lhs => rw [← T.zero w, T.left_inv]
  refine ⟨⟨⟨twist T.toFun, twist T.invFun, twist_twist hne T.left_inv,
    twist_twist hne' T.right_inv⟩, (contDiff_twist hc hne T.zero).contMDiff,
    (contDiff_twist hc' hne' hinv0).contMDiff⟩, norm_twist_fst hne, fun x hx => ?_,
    fun x hx => ?_, fun z hz => ?_⟩
  · refine twist_eq_self (.inr ?_)
    rw [taper_eq_zero (.inr (by nlinarith)), T.zero]
  · show |(twist T.toFun x).2| < 1
    by_cases hx0 : x.1 = 0
    · rwa [twist_eq_self (.inl hx0)]
    rw [twist_of_eq hx0 rfl rfl]
    set s := taper (‖x.1‖ ^ 2)
    set w := T.toFun s (unroll x) with hw
    have hwA : ‖w‖ ∈ Ioo (Real.exp (-1)) (Real.exp 1) := by
      by_contra hwA
      have hwu : w = unroll x :=
        Function.LeftInverse.injective (T.left_inv s) ((hfix s w fun h => hwA (hKA h)).trans hw)
      rw [hwu, norm_unroll hx0] at hwA
      exact hwA ⟨Real.exp_lt_exp.2 (abs_lt.1 hx).1, Real.exp_lt_exp.2 (abs_lt.1 hx).2⟩
    have hpos : 0 < ‖w‖ := (Real.exp_pos _).trans hwA.1
    exact abs_lt.2 ⟨(Real.lt_log_iff_exp_lt hpos).2 hwA.1, (Real.log_lt_iff_lt_exp hpos).2 hwA.2⟩
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; norm_num)
    have hu : unroll (z, (0 : ℝ)) = z := by simp [unroll, hz]
    show Real.exp (twist T.toFun (z, 0)).2 • (twist T.toFun (z, 0)).1 = _
    rw [twist_of_eq (x := (z, (0 : ℝ))) hz0 (s := 1) (by simp [hz, taper_one])
      (congrArg (T.toFun 1) hu)]
    show Real.exp (Real.log _) • (‖z‖ • _) = _
    have hp : T.toFun 1 z ≠ 0 := hne 1 z hz0
    rw [Real.exp_log (norm_pos_iff.2 hp), hz, one_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 hp)]

end Canon.Smoothing

end
