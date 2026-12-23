/-
Points of the belts of the tunnels of a book off the lower circles.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.UpperGraph

/-!
# Generic points of the belts

The lower circles of a frame of a book cross the belts of the tunnels in finitely many points, so
small changes of finitely many angles lead off them.

## Main results

* `RefinedNotions.OpenBookClass.exists_notMem_lower_belt`
-/

open Set Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **One point on each belt off the lower circles.** -/
theorem exists_notMem_lower_belt (hF : B.IsFrame F) {κ c : Fin B.number → ℝ}
    (hκ : ∀ j, κ j ^ 2 = 1) (hc : ∀ j, c j ∈ Ioo (0 : ℝ) 1) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ i j p, B.inclusion p = B.tunnel j (sidePoint 0
      (Circle.exp (π + κ j * Real.arccos (1 / 4 + ε * c j / 4)))) → p ∉ range (F.lower i) := by
  have hre (j : Fin B.number) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) : (Circle.exp
      (π + κ j * Real.arccos (1 / 4 + ε * c j / 4)) : ℂ).re = -(1 / 4 + ε * c j / 4) := by
    have h0 : 0 < ε * c j := mul_pos hε.1 (hc j).1
    have h1 : ε * c j < 1 := mul_lt_one_of_nonneg_of_lt_one_left hε.1.le hε.2 (hc j).2.le
    have h2 := Real.cos_arccos (x := 1 / 4 + ε * c j / 4) (by linarith) (by linarith)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_pi]
    rcases sq_eq_one_iff.1 (hκ j) with h | h
    · rw [h, one_mul, h2]
    · rw [h, neg_one_mul, Real.cos_neg, h2]
  have hinj (j : Fin B.number) : InjOn (fun ε : ℝ => B.tunnel j (sidePoint 0
      (Circle.exp (π + κ j * Real.arccos (1 / 4 + ε * c j / 4))))) (Ioo 0 1) :=
    fun ε hε ε' hε' h => by
      have h1 := congrArg (fun u : Circle => (u : ℂ).re)
        (sidePoint_injective (by simp) ((B.isPageTunnels.isTunnelCharts.1 j).2 h)).2
      simp only [hre j hε, hre j hε'] at h1
      exact mul_right_cancel₀ (hc j).1.ne' (by linarith)
  have hfin (j : Fin B.number) : {ε ∈ Ioo (0 : ℝ) 1 | ∃ i p, B.inclusion p = B.tunnel j
      (sidePoint 0 (Circle.exp (π + κ j * Real.arccos (1 / 4 + ε * c j / 4)))) ∧
        p ∈ range (F.lower i)}.Finite := by
    refine Finite.of_finite_image ((finite_curves_inter F.isCurveFamily_lower F.isCurveFamily_core
      F.crosses_lower_core).image B.inclusion |>.subset ?_) ((hinj j).mono fun ε hε => hε.1)
    rintro _ ⟨ε, ⟨hε, i, p, hp, hi⟩, rfl⟩
    obtain ⟨y, hy, hyp⟩ := (hF.range_core j).symm.subset (mem_range_self (Circle.exp
      (π + κ j * Real.arccos (1 / 4 + ε * c j / 4))))
    obtain rfl := B.injective_inclusion (hyp.trans hp.symm)
    exact ⟨y, ⟨mem_iUnion.2 ⟨i, hi⟩, mem_iUnion.2 ⟨_, hy⟩⟩, hp⟩
  obtain ⟨ε, hε, hn⟩ := ((Ioo_infinite (zero_lt_one (α := ℝ))).sdiff (finite_iUnion hfin)).nonempty
  exact ⟨ε, hε, fun i j p hp hi => hn (mem_iUnion.2 ⟨j, hε, i, p, hp, hi⟩)⟩

end RefinedNotions.OpenBookClass

end
