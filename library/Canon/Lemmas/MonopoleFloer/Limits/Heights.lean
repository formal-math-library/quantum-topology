/-
A height for lines on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Limits.ClassHeights
import Canon.Lemmas.MonopoleFloer.Limits.FallingRate
import Canon.Lemmas.MonopoleFloer.Limits.LimitTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.RateContinuity
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses

/-!
# A height for lines on the blow-up

Lines on the blow-up with bounded rates run between rest points, which are critical points in
Coulomb gauge.  There are finitely many classes of them with bounded rates.  The number of classes
which are lower is a height that falls along the lines.

## Main results

* `MonopoleFloer.IsRatedLine.exists_limits`: the limits of the lines.
* `MonopoleFloer.exists_isDescending_rated`: **the height falls**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction)
open BrokenLines (IsDescending)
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
  (hq : IsTame e.isFrame u q) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily e.isFrame u E} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)}
  {N : ℕ → E → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}
  (hF : IsCoulombFlow hT b lam J 1 (fun ε => q + Q.map ε) N)

include hu hu0 hq hF

/-- **The limits of rated lines** are rest points with bounded rates, if the functional is Morse
near the ends. -/
theorem IsRatedLine.exists_limits {Ω : Set (Field Y)} (hM : IsMorse e.isFrame u q Ω) {A L : ℝ}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (hv : IsRatedLine u q A L q v w)
    (hΩ : ∀ᶠ t in atBot ⊔ atTop, (extendedSection.symm ⇑(w t)).2 ∈ Ω) :
    ∃ (γ : ℝ → BlownUp Y) (θ : ℝ → Y → ℝ) (a b : CriticalClass e.isFrame u q)
      (x x' : FrameFields e.isFrame SpinorPair), IsCoulombPath u γ θ v ∧
      IsCoulombGauge e.isFrame u γ θ ∧ IsTrajectory e.isFrame u q a b γ ∧
      a.IsRestPoint x ∧ b.IsRestPoint x' ∧
      |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2)| ≤ L ∧
      |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x').2)| ≤ L ∧
      ∀ m, Tendsto (fun t => hT.embed m (v t)) atBot (𝓝 (hT.embed m x)) ∧
        Tendsto (fun t => hT.embed m (v t)) atTop (𝓝 (hT.embed m x')) := by
  obtain ⟨γ, θ, a, b, c, c', x, x', h1, -, hγθ, h2, h3, h3', h4, h4', h5⟩ :=
    hv.exists_isTrajectory_of_mem hu hu0 hq hF hM hΩ
  have h6 {a : CriticalClass e.isFrame u q} {c : BlownUp Y} (h : a.IsRepresentedBy e.isFrame u q c)
      {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair)) :
      pairPoint e.toFun (extendedSection.symm ⇑x).2 = c := by
    rw [hx, LinearEquiv.symm_apply_apply, pairPoint_toPair h.1.1]
  have h7 {a : CriticalClass e.isFrame u q} {c : BlownUp Y} (h : a.IsRepresentedBy e.isFrame u q c)
      {x : FrameFields e.isFrame SpinorPair} (hx : ⇑x = extendedSection (0, c.toPair)) :
      (extendedSection.symm ⇑x).2.2 ≠ 0 := by
    rw [hx, LinearEquiv.symm_apply_apply]
    exact smul_ne_zero (by linarith [h.1.1.2.1]) (spinor_ne_zero h.1.1)
  have h8 := hF.coulombField_eq_zero_of_tendsto hu hu0 (ε := 0) (v := v)
    (by simpa using hv.toIsSmoothLine) (fun t => ne_zero_of_radius_pairPoint_nonneg
      (hv.radius_nonneg t)) (h7 h3 h4) (h7 h3' h4') (h5 2).1 (h5 2).2
  simp only [map_zero, add_zero] at h8
  have hx : a.IsRestPoint x := ⟨h8.1, by rw [h6 h3 h4]; exact h3.1.1.2.1, by rwa [h6 h3 h4]⟩
  have hx' : b.IsRestPoint x' := ⟨h8.2, by rw [h6 h3' h4']; exact h3'.1.1.2.1, by rwa [h6 h3' h4']⟩
  refine ⟨γ, θ, a, b, x, x', h1, hγθ, h2, hx, hx', ?_, ?_, h5⟩
  · exact le_of_tendsto (tendsto_rate_pairPoint hu hu0 hq (fun _ => hv.radius_nonneg _)
      hx.radius_nonneg fun m => (h5 m).1.comp (tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop)).abs (.of_forall fun _ => hv.abs_rate_le _)
  · exact le_of_tendsto (tendsto_rate_pairPoint hu hu0 hq (fun _ => hv.radius_nonneg _)
      hx'.radius_nonneg fun m => (h5 m).2.comp tendsto_natCast_atTop_atTop).abs
        (.of_forall fun _ => hv.abs_rate_le _)

variable (hJ : IsCircleAction b lam J)
  (hc : ∀ c, IsCriticalPoint e.isFrame u q c → IsNondegenerate e.isFrame u q c)
  (hf : HasFlatConnection e.isFrame u) (A L : ℝ)

include hc hf

/-- **A height for lines on the blow-up**: the number of the classes which are lower. -/
theorem exists_isDescending_rated : ∃ h, IsDescending
    (orbitPoint hJ hT '' {x | coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0 ∧
      0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius ∧
      |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2)| ≤ L})
    ((fun v t => orbitPoint hJ hT (v t)) '' {v | ∃ w, IsRatedLine u q A L q v w}) h ∧
    ∀ (a : CriticalClass e.isFrame u q) p p', a.IsOrbit hT hJ p → a.IsOrbit hT hJ p' →
      h p = h p' := by
  obtain ⟨H, hH⟩ := exists_classHeight hu hu0 hq hf
  have hF' := finite_criticalClass hu hu0 hq hc L
  have h0 : {x : FrameFields e.isFrame SpinorPair |
      coulombField e.isFrame u 1 q (extendedSection.symm ⇑x) = 0 ∧
      0 ≤ (pairPoint e.toFun (extendedSection.symm ⇑x).2).radius ∧
      |rate e.isFrame u q (pairPoint e.toFun (extendedSection.symm ⇑x).2)| ≤ L} =
      {x | ∃ a ∈ {s : CriticalClass e.isFrame u q | ∃ c, s.IsRepresentedBy e.isFrame u q c ∧
        |rate e.isFrame u q c| ≤ L}, a.IsRestPoint x} := by
    ext x
    refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨a, ⟨c, hc, hL⟩, h1⟩ =>
      ⟨h1.coulombField_eq_zero, h1.radius_nonneg, ?_⟩⟩
    · have h4 := ((coulombField_eq_zero_iff hu hu0 hq h2).1 h1).2.1
      exact ⟨_, ⟨_, ⟨h4, rfl⟩, h3⟩, h1, h2, h4, rfl⟩
    · rwa [(hc.rate_eq hu hu0 hq h1.isRepresentedBy).2]
  rw [h0]
  refine exists_isDescending hu hu0 hq hF.exists_phase hF' H (fun v ⟨w, hv⟩ => hv.isSmoothFamily)
    fun v ⟨w, hv⟩ => ?_
  obtain ⟨γ, θ, a, b, x, x', h1, -, h2, hx, hx', h3, h3', h4⟩ := hv.exists_limits hu hu0 hq hF
    (isMorse_of_isNondegenerate hu hu0 hq hc) (.of_forall fun _ => mem_univ _)
  refine ⟨a, ⟨_, hx.isRepresentedBy, h3⟩, b, ⟨_, hx'.isRepresentedBy, h3'⟩, x, x', hx, hx',
    tendsto_orbitPoint hJ (h4 2).1, tendsto_orbitPoint hJ (h4 2).2, (hH a b γ h2).imp_right
      fun h5 => hv.eq_of_forall_eq hu hu0 hq h2 h5 fun t => ⟨_, h1.mem_gaugeGroup t,
        h1.pairPoint_eq hn hu0 h2.2.1 t⟩⟩

end MonopoleFloer
