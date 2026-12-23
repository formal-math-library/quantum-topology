/-
Limits of approximate solutions of semilinear equations are smooth solutions.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.IntervalLimits
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingGreen

/-!
# Limits of approximate solutions

Let `T` be a solvable operator and `F` a map of smooth vectors which is smooth in every order of the
scale of `T` from the second on.  If smooth paths satisfy `v' = T v - F v` up to errors that tend to
zero in the second order, and if the paths converge there, then the limit is a smooth solution.

## Main result

* `SemilinearFlow.exists_smoothSolution`: the limits.
-/

open Set UniformSpace Topology Filter
open FarTopology.InstantonClosed.Cylinder (eq_of_inner_eq exists_eigenBasis)
open FurtherProofs.InstantonKnot (HasSmoothCore exists_derivative_of_contDiff)
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T} {F : S → S} {N : ℕ → Completion S → Completion S}

/-- **Limits of approximate solutions are smooth solutions.** -/
theorem exists_smoothSolution (hc : HasSmoothCore hT) (hN : ∀ n, ContDiff ℝ ∞ (N n))
    (hF : ∀ n v, N n (hT.embed (n + 2) v) = hT.embed (n + 2) (F v)) {v r : ℕ → ℝ → S}
    (hv : ∀ k t, HasDerivAt (fun s => hT.embed 2 (v k s))
      (hT.embed 2 (T (v k t) - F (v k t) + r k t)) t) {y : ℝ → Completion S} (hy : Continuous y)
    (hl : ∀ t, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (v p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 (y t)))
    (hr : ∀ t, Tendsto (fun p : ℕ × ℝ => hT.embed 2 (r p.1 p.2)) (atTop ×ˢ 𝓝 t) (𝓝 0)) :
    ∃ w : ℝ → S, (∀ t, hT.embed 2 (w t) = y t) ∧ (∀ n, ContDiff ℝ ∞ fun t => hT.embed n (w t)) ∧
      ∀ n t, HasDerivAt (fun s => hT.embed n (w s)) (hT.embed n (T (w t) - F (w t))) t := by
  obtain ⟨ι, b, x, lam, hb', hlam, -⟩ := exists_eigenBasis hT.toRegularOperator
  have hb : ∀ k, ∃ v : S, b k = v ∧ T v = -(-lam k) • v := fun i =>
    ⟨x i, (hb' i).symm, by simpa using hlam i⟩
  have hs : IsScaleField hT b (fun k => -lam k) univ N := by
    refine ⟨hb, isOpen_univ, fun x => by simp, fun n => (hN n).contDiffOn, fun n x _ => ?_⟩
    refine congrFun ((hT.denseRange_embed (n + 3)).equalizer
      (hT.inclusion.continuous.comp (hN (n + 1)).continuous)
      ((hN n).continuous.comp hT.inclusion.continuous) (funext fun v => ?_)) x
    have h1 := hT.inclusion_embed (n + 2) v
    simp only [Function.comp_apply]
    rw [h1, hF n]
    exact (congrArg hT.inclusion (hF (n + 1) v)).trans (hT.inclusion_embed (n + 2) _)
  have hd (k : ι) (t : ℝ) : HasDerivAt (fun t => ⟪b k, y t⟫)
      (⟪b k, -N 0 (y t)⟫ - -lam k * ⟪b k, y t⟫) t := by
    refine hasDerivAt_of_tendsto (l := atTop) (lam := fun i => -lam i) (fun n =>
      isSolution_embed hb (hv n)) isOpen_univ ((hN 0).continuous.comp hy).neg.continuousOn
        hy.continuousOn (fun t _ => hl t) (fun t _ => ?_) (mem_univ t)
    have h1 : Tendsto (fun p : ℕ × ℝ => -N 0 (hT.embed 2 (v p.1 p.2)) + hT.embed 2 (r p.1 p.2))
        (atTop ×ˢ 𝓝 t) (𝓝 (-N 0 (y t) + 0)) :=
      (((hN 0).continuous.tendsto _).comp (hl t)).neg.add (hr t)
    rw [add_zero] at h1
    refine tendsto_const_nhds.inner (h1.congr fun p => ?_)
    rw [hF 0, ← map_neg, ← map_add]
    congr 1
    abel
  obtain ⟨w, hw, hw'⟩ := hs.exists_section hc isOpen_univ hy.continuousOn (fun k t _ => hd k t)
    (fun t _ => mem_univ _) 2
  replace hw (t : ℝ) : hT.embed 2 (w t) = y t := hw t (mem_univ t)
  replace hw' (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (w t) := contDiffOn_univ.1 (hw' n)
  obtain ⟨w', h1⟩ := exists_derivative_of_contDiff hc hw'
  refine ⟨w, hw, hw', fun n t => ?_⟩
  have h2 : hT.embed 2 (w' t - T (w t)) = hT.embed 2 (-F (w t)) := by
    refine eq_of_inner_eq (b := b) fun k => ?_
    have h3 := isSolution_embed (lam := fun i => -lam i) hb (h1 2) k t
    simp only [hw] at h3
    have h4 := h3.unique (hd k t)
    rw [← hw t, hF 0, ← map_neg] at h4
    exact sub_left_injective h4
  rw [sub_eq_neg_add, ← sub_eq_iff_eq_add.1 (hT.embed_injective 2 h2)]
  exact h1 n t

end SemilinearFlow
