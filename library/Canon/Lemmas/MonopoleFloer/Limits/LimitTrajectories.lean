/-
Lines on the blow-up with bounded rates are trajectories between critical points.
-/
import Canon.Lemmas.MonopoleFloer.Limits.LineOrbits
import Canon.Lemmas.MonopoleFloer.Limits.LineTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.RatedLimits
import Canon.Lemmas.MonopoleFloer.Limits.SpinorEnds

/-!
# Limit lines are trajectories

Lines on the blow-up with bounded rates converge at both ends, in every order.  So they are
trajectories between critical points, after gauge transformations which depend on the time.

## Main results

* `MonopoleFloer.IsRatedLine.exists_tendsto_embed`: **the ends of the lines**.
* `MonopoleFloer.IsRatedLine.exists_isTrajectory`: **lines are trajectories**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {q : Field Y → Field Y}
  (hq : IsTame e.isFrame u q) {A L : ℝ} {v w : ℝ → FrameFields e.isFrame SpinorPair}
  (hv : IsRatedLine u q A L q v w)

include hu hu0 hq hv

/-- Lines that converge in order zero do so in every order. -/
theorem IsRatedLine.exists_tendsto_of_embed_zero {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    {y : Completion (FrameFields e.isFrame SpinorPair)}
    (hy : Tendsto (fun t => hT.embed 0 (v t)) l (𝓝 y)) : ∃ x : FrameFields e.isFrame SpinorPair,
      ∀ m, Tendsto (fun t => hT.embed m (v t)) l (𝓝 (hT.embed m x)) := by
  obtain ⟨Q, hQ⟩ := exists_tendsToPerturbation hu hu0 ℝ q
  have key (τ : ℕ → ℝ) (hτ : Tendsto τ atTop l) : ∃ (φ : ℕ → ℕ)
      (x : FrameFields e.isFrame SpinorPair), hT.embed 0 x = y ∧
        ∀ m, Tendsto (fun n => hT.embed m (v (τ (φ n)))) atTop (𝓝 (hT.embed m x)) := by
    obtain ⟨M, hM⟩ := (hy.comp hτ).norm.bddAbove_range
    obtain ⟨φ, hφ, v', -, -, hlim⟩ := exists_subseq_isRatedLine hu hu0 hq hQ (hT := hT) (M := M)
      (fun n => hv.comp_const_add (τ n)) fun n => by
        rw [add_zero, ← Completion.norm_coe, ← hT.embed_zero]
        exact hM (mem_range_self n)
    have h (m : ℕ) := (hlim m).tendstoLocallyUniformlyOn.tendsto_at (mem_univ 0)
    simp only [add_zero] at h
    exact ⟨φ, v' 0, tendsto_nhds_unique (h 0) (hy.comp (hτ.comp hφ.tendsto_atTop)), h⟩
  obtain ⟨τ, hτ⟩ := l.exists_seq_tendsto
  obtain ⟨-, x, hx, -⟩ := key τ hτ
  refine ⟨x, fun m => tendsto_of_subseq_tendsto fun τ hτ => ?_⟩
  obtain ⟨φ, x', hx', h⟩ := key τ hτ
  obtain rfl : x' = x := hT.embed_injective 0 (hx'.trans hx.symm)
  exact ⟨φ, h m⟩

/-- **The ends of lines on the blow-up**, if the functional is Morse near them. -/
theorem IsRatedLine.exists_tendsto_embed {Ω : Set (Field Y)} (hM : IsMorse e.isFrame u q Ω)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈ Ω) :
    ∃ x x' : FrameFields e.isFrame SpinorPair, ∀ m,
      Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)) ∧
        Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x')) := by
  obtain ⟨⟨y, hy⟩, y', hy'⟩ := hv.exists_tendsto_embed_zero hu hu0 hq (hT := hT) hM hΩ
  obtain ⟨x, hx⟩ := hv.exists_tendsto_of_embed_zero hu hu0 hq hy
  obtain ⟨x', hx'⟩ := hv.exists_tendsto_of_embed_zero hu hu0 hq hy'
  exact ⟨x, x', fun m => ⟨hx m, hx' m⟩⟩

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : TameFamily e.isFrame u E}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N)
include hF

/-- **Lines on the blow-up are trajectories** between critical points, if the functional is Morse
near the ends. -/
theorem IsRatedLine.exists_isTrajectory_of_mem {Ω : Set (Field Y)} (hM : IsMorse e.isFrame u q Ω)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈ Ω) :
    ∃ (γ : _) (θ : _) (a b : CriticalClass e.isFrame u q) (c c' : BlownUp Y)
      (x x' : FrameFields e.isFrame SpinorPair), IsCoulombPath u γ θ v ∧ θ 0 = 0 ∧
      IsCoulombGauge e.isFrame u γ θ ∧ IsTrajectory e.isFrame u q a b γ ∧
      a.IsRepresentedBy e.isFrame u q c ∧ b.IsRepresentedBy e.isFrame u q c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      ∀ m, Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)) ∧
        Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x')) := by
  obtain ⟨x, x', h⟩ := hv.exists_tendsto_embed hu hu0 hq (hT := hT) hM hΩ
  obtain ⟨γ, θ, a, b, c, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    hv.exists_isTrajectory_of_tendsto hu hu0 hq hF hM hΩ (fun m => (h m).1) fun m => (h m).2
  exact ⟨γ, θ, a, b, c, c', x, x', h1, h2, h3, h4, h5, h6, h7, h8, h⟩

/-- **Lines on the blow-up are trajectories** between critical points, if all critical points are
nondegenerate. -/
theorem IsRatedLine.exists_isTrajectory
    (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c) :
    ∃ (γ : _) (θ : _) (a b : CriticalClass e.isFrame u q) (c c' : BlownUp Y)
      (x x' : FrameFields e.isFrame SpinorPair), IsCoulombPath u γ θ v ∧ θ 0 = 0 ∧
      IsCoulombGauge e.isFrame u γ θ ∧ IsTrajectory e.isFrame u q a b γ ∧
      a.IsRepresentedBy e.isFrame u q c ∧ b.IsRepresentedBy e.isFrame u q c' ∧
      ⇑x = extendedSection (0, c.toPair) ∧ ⇑x' = extendedSection (0, c'.toPair) ∧
      ∀ m, Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)) ∧
        Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x')) :=
  hv.exists_isTrajectory_of_mem hu hu0 hq hF (isMorse_of_isNondegenerate hu hu0 hq hc)
    (.of_forall fun _ => mem_univ _)

end MonopoleFloer
