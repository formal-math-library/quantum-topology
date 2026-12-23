/-
The vector field in Coulomb gauge at triples which converge.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombPoint

/-!
# The vector field in Coulomb gauge at triples which converge

The vector field of the flow in Coulomb gauge is continuous in all orders: if triples converge in
one order, and the parameters of the perturbations converge too, then the values of the vector field
converge in the order below.

## Main results

* `MonopoleFloer.IsCoulombFlow.tendsto_embed`: the values converge.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- **The vector field in Coulomb gauge is continuous**, with the loss of one order. -/
theorem IsCoulombFlow.tendsto_embed (h : IsCoulombFlow hT b lam J s q N) (hu0 : ∀ y, u y ≠ 0)
    {A : Type*} {l : Filter A} {ε : A → P} {ε₀ : P} (hε : Tendsto ε l (𝓝 ε₀))
    {x w : A → FrameFields e.isFrame SpinorPair} {x₀ w₀ : FrameFields e.isFrame SpinorPair} {n : ℕ}
    (hx : Tendsto (fun a => hT.embed (n + 3) (x a)) l (𝓝 (hT.embed (n + 3) x₀)))
    (h0 : (extendedSection.symm ⇑x₀).2.2 ≠ 0)
    (hw : ∀ᶠ a in l, ⇑(w a) =
      extendedSection (coulombField e.isFrame u s (q (ε a)) (extendedSection.symm ⇑(x a))))
    (hw₀ : ⇑w₀ = extendedSection (coulombField e.isFrame u s (q ε₀) (extendedSection.symm ⇑x₀))) :
    Tendsto (fun a => hT.embed (n + 2) (w a)) l (𝓝 (hT.embed (n + 2) w₀)) := by
  have hi := (hT.inclusion.continuous.tendsto _).comp hx
  have hb := (hT.baseMap.continuous.tendsto _).comp hx
  simp only [Function.comp_def, hT.inclusion_embed (n + 2)] at hi
  simp only [Function.comp_def, hT.baseMap_embed (n + 2)] at hb
  have hJ₀ : J (hT.embed (n + 2) x₀) ≠ 0 := mt (h.apply_embed_eq_zero_iff hu0 _ _).1 h0
  have key {ε : P} {x w : FrameFields e.isFrame SpinorPair} (hJ : J (hT.embed (n + 2) x) ≠ 0)
      (hw : ⇑w = extendedSection (coulombField e.isFrame u s (q ε) (extendedSection.symm ⇑x))) :
      hT.embed (n + 2) w =
        N n ε (hT.embed (n + 2) x) - hT.embed (n + 2) (freeOperator hn x) := by
    obtain ⟨w', hw', hN⟩ := h.exists_value ε x (mt (h.apply_embed_eq_zero_iff hu0 _ _).2 hJ)
    rw [hN, map_add, add_sub_cancel_right, FrameFields.ext' (hw.trans hw'.symm)]
  have hN : ContinuousAt (fun p : P × Completion (FrameFields e.isFrame SpinorPair) => N n p.1 p.2)
      (ε₀, hT.embed (n + 2) x₀) := ((h.contDiffOn n).contDiffAt (x := (ε₀, hT.embed (n + 2) x₀))
    ((isOpen_univ.prod (isOpen_ne_fun J.continuous continuous_const)).mem_nhds
      ⟨mem_univ ε₀, hJ₀⟩)).continuousAt
  rw [key hJ₀ hw₀]
  refine ((hN.tendsto.comp (hε.prodMk_nhds hi)).sub hb).congr' ?_
  filter_upwards [hw, ((J.continuous.tendsto _).comp hi).eventually_ne hJ₀] with a hw hJ
  exact (key hJ hw).symm

end MonopoleFloer
