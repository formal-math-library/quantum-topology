/-
Lemmas only: the local term at a hyperbolic crossing.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Class
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.LocalTerm
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.ReferenceExists
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Smoothing

/-!
# Hyperbolic crossings

Along a family of branes on `Circle × ℂ` in a six-manifold, a hyperbolic crossing and the nodal
curve over it have a local term
(`SkeinsOnBranes.WeightedScheme.exists_hasLocalTerm_hyperbolicCrossing`): the framed
boundaries on the two sides and that of the smoothed curve form a skein triple.
-/

open Set Filter Topology Skein Module SkeinStructure.CrossingWindow
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

open Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

/-- **The local term at a hyperbolic crossing.** -/
theorem exists_hasLocalTerm_hyperbolicCrossing (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h : IsHyperbolicCrossing B S.time S.curve S.moduli S.weight γ t₀ c) :
    ∃ P, S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P := by
  obtain ⟨d⟩ := h.nonempty_data ht₀
  obtain ⟨R⟩ := d.nonempty_reference
  obtain ⟨μ, hμ, -, hle, hp, hm, bp, m, bz, hz, hbp, hbpf, hcore, hloc, hrel⟩ :=
    R.isExactBand.exists_triple (HyperbolicData.isOrientedBall_chart d.mem_times)
      (HyperbolicData.injective_chart d.mem_times) one_pos
  refine d.exists_hasLocalTerm h hdim hγ ⟨OrientedLinkClass.mk _ hp, OrientedLinkClass.mk _ hm,
    OrientedLinkClass.mk _ hz, ?_, ?_⟩
  · rw [← Homfly.FramedSkein.mk_eq_ofClass, ← Homfly.FramedSkein.mk_eq_ofClass,
      ← Homfly.FramedSkein.mk_eq_ofClass]
    exact hrel (framingVar (Circle × ℂ)) (genusVar (Circle × ℂ)) (unknotValue (Circle × ℂ))
  filter_upwards [R.eventually_hasLink_curveAt hγ hμ hle hp,
    R.eventually_hasLink_curveAt hγ hμ hle hm,
    (R.eventually_hasLink_smoothAt hγ hμ hle hbp hbpf hz hcore hloc).filter_mono
      (nhdsWithin_mono _ sdiff_subset)] with t hpt hmt hzt
  exact ⟨fun hemb _ L hL => ⟨fun hg => hpt (by linarith) hemb L hL,
    fun hg => hmt (by linarith) hemb L hL⟩, hzt⟩

end SkeinsOnBranes.WeightedScheme

end
