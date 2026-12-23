/-
Solutions of the equation in Coulomb gauge are smooth lines of triples.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.SmoothLines
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombLines
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint
import Canon.Lemmas.MonopoleFloer.Limits.Basic

/-!
# Lines on the blow-up and solutions

A line on the blow-up in Coulomb gauge solves a semilinear equation in every order of the scale.
Conversely, a continuous solution in one order is a smooth line.

## Main results

* `MonopoleFloer.IsCoulombFlow.isSolution_of_isSmoothLine`: lines are solutions in every order.
* `MonopoleFloer.IsCoulombFlow.exists_isSmoothLine`: solutions are smooth lines.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields contMDiff_timeDeriv contMDiff_slice)
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.InstantonKnot (eq_of_forall_inner_basis)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)} (h : IsCoulombFlow hT b lam J s q N) {ε : P}
  [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include h hu hu0

/-- **Lines on the blow-up are solutions** in every order. -/
theorem IsCoulombFlow.isSolution_of_isSmoothLine {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ v)
    (h0 : ∀ t, (extendedSection.symm ⇑(v t)).2.2 ≠ 0) (n : ℕ) :
    IsSolution b lam (fun t => -N n ε (hT.embed (n + 2) (v t)))
      fun t => hT.embed (n + 2) (v t) := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  choose w hw hN using fun t => h.exists_value ε (v t) (h0 t)
  have h1 := SemilinearFlow.isSolution_embed (v' := fun t => -w t) h.exists_eigenvector fun t =>
    hj.hasDerivAt_embed hv.isSmoothFamily (v := -w t) (fun y =>
      (hv.hasDerivAt t y (mem_univ t)).congr_deriv (congrArg Neg.neg (congrFun (hw t) y).symm))
      (n + 2)
  refine fun k t => (h1 k t).congr_deriv ?_
  beta_reduce
  rw [hN, ← map_neg, neg_add, ← sub_eq_add_neg]

/-- **Solutions are smooth lines** on the blow-up. -/
theorem IsCoulombFlow.exists_isSmoothLine [ConnectedSpace Y] {n : ℕ}
    {y : ℝ → Completion (FrameFields e.isFrame SpinorPair)}
    (hy : Continuous y) (hs : IsSolution b lam (fun t => -N n ε (y t)) y) (h0 : ∀ t, J (y t) ≠ 0) :
    ∃ v, IsSmoothLine (fun _ => coulombField e.isFrame u s (q ε)) univ v ∧
      ∀ t, hT.embed (n + 2) (v t) = y t := by
  have hj := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨v, hvy, hv⟩ := ((h.isScaleField ε).shift n).exists_section hc isOpen_univ hy.continuousOn
    (fun k t _ => hs k t) (fun t _ => h0 t) (n + 2)
  replace hvy (t : ℝ) : hT.embed (n + 2) (v t) = y t := hvy t (mem_univ t)
  have hvs := (hj.isSmoothFamily_iff hc).2 fun n => contDiffOn_univ.1 (hv n)
  have hvs' := contMDiff_timeDeriv hvs
  let v' (t : ℝ) : FrameFields e.isFrame SpinorPair := .mk e.isFrame _ (contMDiff_slice hvs' t)
  have hd (t : ℝ) (z : Y) : HasDerivAt (fun s => v s z) (v' t z) t :=
    FarTopology.InstantonClosed.hasDerivAt_timePartial hvs t z
  refine ⟨v, ⟨hvs, fun t z _ => ?_⟩, hvy⟩
  obtain ⟨w, hw, hN⟩ := h.exists_value ε (v t)
    ((h.apply_embed_eq_zero_iff hu0 (n + 2) (v t)).not.1 (by rw [hvy]; exact h0 t))
  have h1 : hT.embed (n + 2) (v' t - freeOperator hn (v t)) = -N n ε (hT.embed (n + 2) (v t)) := by
    refine eq_of_forall_inner_basis (b := b) fun k => ?_
    have h2 := SemilinearFlow.isSolution_embed h.exists_eigenvector
      (fun t => hj.hasDerivAt_embed hvs (hd t) (n + 2)) k t
    simp only [hvy] at h2 ⊢
    exact sub_left_injective (h2.unique (hs k t))
  rw [hN, ← map_neg] at h1
  have h2 := hT.embed_injective (n + 2) h1
  rw [neg_add, ← sub_eq_add_neg] at h2
  have h3 : v' t = -w := sub_left_injective h2
  refine (hd t z).congr_deriv ?_
  rw [h3]
  exact congrArg (fun f => -f z) hw

end MonopoleFloer
