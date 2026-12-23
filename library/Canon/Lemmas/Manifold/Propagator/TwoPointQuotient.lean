/-
Hadamard's quotient for a function of two points near the diagonal.
-/
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The quotient of a function of two points

For a function of two points smooth near a point of the diagonal, the increment in the second
point along a vector, divided by the length of the step, extends smoothly to the step zero, by the
second partial derivative.

## Main results

* `Hadamard.exists_twoPointQuotient`: the quotient.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Hadamard

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- A smooth function near a point agrees near it with a function smooth everywhere. -/
theorem exists_contDiff_eventuallyEq_of_contDiffAt {g : P → F} {p : P}
    (hg : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ g x) :
    ∃ g' : P → F, ContDiff ℝ ∞ g' ∧ g' =ᶠ[𝓝 p] g := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hg
  let χ : ContDiffBump p := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun x => χ x • g x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : ContDiffAt ℝ ∞ g x
    · exact χ.contDiffAt.smul hx
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        fun h => hx (hsub h)] with y hy
      have hd : ε ≤ dist y p := (not_le.1 fun h => hy (Metric.mem_closedBall.2 h)).le
      rw [χ.zero_of_le_dist hd, zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [show χ x = 1 from hx]

/-- **The two-point quotient.** For `g` smooth near `(a, a)` there are a smooth `H` and an open
`W` around `(a, a)` with `t • H (z, t, u) = g (z, z + t • u) - g (z, z)` for the pairs in `W`,
and `H (z, 0, u)` is the second partial derivative at `(z, z)` applied to `u`. -/
theorem exists_twoPointQuotient {g : P × P → F} {a : P}
    (hg : ∀ᶠ x in 𝓝 (a, a), ContDiffAt ℝ ∞ g x) :
    ∃ (H : P × ℝ × P → F) (W : Set (P × P)), ContDiff ℝ ∞ H ∧ IsOpen W ∧ (a, a) ∈ W ∧
      (∀ z t u, (z, z) ∈ W → (z, z + t • u) ∈ W →
        t • H (z, t, u) = g (z, z + t • u) - g (z, z)) ∧
      ∀ z u, (z, z) ∈ W → H (z, 0, u) = fderiv ℝ (fun w => g (z, w)) z u := by
  obtain ⟨g', hg', heq⟩ := exists_contDiff_eventuallyEq_of_contDiffAt hg
  obtain ⟨W, hW, hWo, haW⟩ := eventually_nhds_iff.1 heq
  have hD : ContDiff ℝ ∞ (fderiv ℝ g') := hg'.fderiv_right (by simp)
  let H : P × ℝ × P → F := fun q =>
    ∫ s in (0 : ℝ)..1, fderiv ℝ g' (q.1, q.1 + s • q.2.1 • q.2.2) (0, q.2.2)
  have hH : ContDiff ℝ ∞ H := contDiff_intervalIntegral_of_contDiff
    (ψ := fun (q : P × ℝ × P) (s : ℝ) => fderiv ℝ g' (q.1, q.1 + s • q.2.1 • q.2.2) (0, q.2.2))
    ((hD.comp (contDiff_fst.fst.prodMk (contDiff_fst.fst.add
      (contDiff_snd.smul (contDiff_fst.snd.fst.smul contDiff_fst.snd.snd))))).clm_apply
        (contDiff_const.prodMk contDiff_fst.snd.snd))
  have hpart : ∀ z x : P, HasFDerivAt (fun w => g' (z, w))
      ((fderiv ℝ g' (z, x)).comp (ContinuousLinearMap.inr ℝ P P)) x := fun z x =>
    ((hg'.differentiable (by simp)) (z, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right z x)
  refine ⟨H, W, hH, hWo, haW, fun z t u h1 h2 => ?_, fun z u h1 => ?_⟩
  · rw [← hW _ h1, ← hW _ h2]
    have hf : ContDiff ℝ ∞ fun x => g' (z, z + x) :=
      hg'.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
    have h := meanFDeriv_apply hf (t • u)
    rw [add_zero] at h
    show t • _ = _
    rw [← h, meanFDeriv, ContinuousLinearMap.intervalIntegral_apply,
      ← intervalIntegral.integral_smul]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      have hd : HasFDerivAt (fun x => g' (z, z + x))
          ((fderiv ℝ g' (z, z + s • t • u)).comp (ContinuousLinearMap.inr ℝ P P)) (s • t • u) :=
        (hpart z (z + s • t • u)).comp (s • t • u) ((hasFDerivAt_id (s • t • u)).const_add z)
      simp only [hd.fderiv, map_smul]
      rfl
    · exact ((hf.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuous.comp
        (continuous_id.smul continuous_const)).intervalIntegrable 0 1
  · have hev : (fun w => g (z, w)) =ᶠ[𝓝 z] fun w => g' (z, w) :=
      (((continuous_const.prodMk continuous_id).tendsto z).eventually
        (hWo.eventually_mem h1)).mono fun w hw => (hW _ hw).symm
    rw [hev.fderiv_eq, (hpart z z).fderiv]
    simp [H]

end Hadamard

end
