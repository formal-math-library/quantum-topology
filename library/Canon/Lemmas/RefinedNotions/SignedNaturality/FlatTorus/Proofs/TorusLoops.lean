/-
Loops of discs on a diagram of genus one have the point measure of their domain as half the index.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.EulerTurns
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.MovedSection
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FloerAnalysis.Stab.ModelSection
import Canon.Lemmas.RefinedNotions.SignedNaturality.FlatTorus.Proofs.LeastLoops
import Canon.Lemmas.RefinedNotions.SignedNaturality.FlatTorus.Turns
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusDiffeomorph

/-!
# Loops on diagrams of genus one

A torus has a field of quartic directions without zeros, against which no circle of a diagram turns.
So the domain of a class of discs from a generator to itself has no Euler measure, and if it is at
least half the index of the class, it is constant.

## Main results

* `RefinedNotions.SignedNaturality.exists_section_torus`: the field.
* `RefinedNotions.SignedNaturality.eq_of_isMaslovIndex_torus`: domains bounded below.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerTheory.AbsoluteGrading Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The constant is a continuous field of quartic directions of the flat torus. -/
theorem continuousOn_quarticComponent_torus {φ : OpenPartialHomeomorph AngleTorus ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus) :
    ContinuousOn (quarticComponent (fun _ => 1) φ) φ.source := by
  intro p hp
  have hm := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  have hs := mem_chart_source ℂ p
  refine ContinuousAt.continuousWithinAt ?_
  have hN := ((chartAt ℂ p).open_source.inter φ.open_source).mem_nhds ⟨hs, hp⟩
  have h := ((continuousOn_chartSlope hm hφ).continuousAt (prod_mem_nhds hN hN)).comp
    (f := fun q : AngleTorus => (q, q)) (x := p) (continuous_id.prodMk continuous_id).continuousAt
  refine (h.pow 4).congr ?_
  filter_upwards [hN] with q hq
  rw [quarticComponent_change hm hφ _ hq.1 hq.2, Stab.quarticComponent_torus_const 1 hq.1, mul_one]
  rfl

/-- **A field of quartic directions without zeros** on a torus: simple closed curves that wind
along a map to the circle do not turn against it. -/
theorem exists_section_torus {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (hS : Surface.IsOfType S 1 0 0) :
    ∃ σ : S → ℂ, (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (quarticComponent σ φ) φ.source) ∧ (∀ p, σ p ≠ 0) ∧
      ∀ c : C(Circle, S), ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → Injective c → (∀ t, velocity c t ≠ 0) →
        ∀ u : C(S, Circle), Circle.degree (u.comp c) ≠ 0 → circleTurning σ c = 0 := by
  have := SmoothEmbedding.isManifold_real S
  have := SmoothEmbedding.isManifold_real AngleTorus
  obtain ⟨e, he⟩ := FurtherProofs.FloerNaturality.exists_diffeomorph_of_genus
    Grid.isOfType_angleTorus' hS
  refine ⟨moveSection e fun _ => 1, fun φ hφ => continuousOn_quarticComponent_moveSection e
    (fun _ h => continuousOn_quarticComponent_torus h) hφ, fun p h0 => one_ne_zero
      ((moveSection_eq_zero_iff e he (e.symm p)).1 (by rwa [e.apply_symm_apply])),
    fun c hc hi hv u hu => ?_⟩
  let c' : C(Circle, AngleTorus) := ⟨e.symm ∘ c, e.symm.continuous.comp c.continuous⟩
  have hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' := e.symm.contMDiff.comp hc
  have hL : ∀ L : ℂ →L[ℝ] ℂ, 0 < L.det → ∀ v ≠ 0, L v ≠ 0 := fun L hL v hv h0 => by
    have h := re_apply_div_clmHol_pos hL hv
    rw [h0, zero_div, Complex.zero_re] at h
    exact h.false
  have hv' : ∀ t, velocity c' t ≠ 0 := fun t h0 => hL _ (BP.det_mfderiv_symm_pos e he (c t)) _
    (hv t) ((MOV.velocity_comp hc e.symm.contMDiff t).symm.trans h0)
  have hcc : c = e ∘ c' := funext fun t => (e.apply_symm_apply (c t)).symm
  rw [hcc, circleTurning_moveSection e he (fun _ h => continuousOn_quarticComponent_torus h) hc' hv'
    fun _ => one_ne_zero]
  refine circleTurning_torus ((hc'.comp contMDiff_circleExp).of_le (by simp)) hv'
    (e.symm.injective.comp hi) fun h0 => hu ?_
  rw [← degree_eq_zero_of_torusPeriod c' h0 (u.comp ⟨e, e.continuous⟩)]
  congr 1
  ext t
  simp [c']

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (hd : D.d = 1) {x : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1} {g : D.Surface → ℤ}
  (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g)
include hd hg

/-- The domain of a loop on a torus has no Euler measure. -/
theorem eulerMeasure_eq_zero_torus : eulerMeasure (range ∘ D.lower) (range ∘ D.upper) g = 0 := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have h1 := DomainDetermines.one_le_k D
  have hS : Surface.IsOfType D.Surface 1 0 0 := by
    have := D.d_add_one
    have := (Fintype.card_le_one_iff_subsingleton (α := Fin D.k)).2 inferInstance
    rw [Fintype.card_fin] at this
    exact (show D.genus = 1 by omega) ▸ D.isOfType
  have := hS.compactSpace
  obtain ⟨σ, hσ, hσ0, hσc⟩ := exists_section_torus hS
  obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps ⟨0, h1⟩
  have hP := hg.isPeriodicDomain (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) (B := ∅) (by simp)
  choose A hA using exists_hasJump_of_isPeriodicDomain ha hb D.crosses hP
  choose B hB using exists_hasJump_of_isPeriodicDomain hb ha (MOV.crosses_symm D.crosses)
    (isPeriodicDomain_swap hP)
  have h := four_mul_eulerMeasure_eq ha hb D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun R hR s hs => hg.eqOn_region ha.isClosed_range hb.isClosed_range hR hs) hσ
    (Z := ∅) (fun p _ => hσ0 p) (by simp) (by simp) (A := A) (B := B)
    (fun i θ hθ => hA i θ fun h => (mem_iUnion.1 h).elim hθ)
    (fun i θ hθ => hB i θ fun h => (mem_iUnion.1 h).elim hθ)
  rw [Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun i _ => ?_] at h
  · simpa using h
  · exact mul_eq_zero_of_right _ (hσc ⟨D.upper i, hb.continuous i⟩
      (D.upper_isSmoothEmbedding i).contMDiff (hb.injective i) (hb.velocity_ne_zero i) (V i)
      (by simp [hV]))
  · exact mul_eq_zero_of_right _ (hσc ⟨D.lower i, ha.continuous i⟩
      (D.lower_isSmoothEmbedding i).contMDiff (ha.injective i) (ha.velocity_ne_zero i) (U i)
      (by simp [hU]))

/-- **Loops on a torus** whose domain is at least half the index have a constant domain. -/
theorem eq_of_isMaslovIndex_torus {m : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ (2 * m))
    (hle : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), m ≤ g p) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g p = m := by
  have h := D.maslovIndex_eq_measures x x hμ hg
  rw [eulerMeasure_eq_zero_torus hd hg] at h
  refine eq_of_pointMeasure hg hle ?_
  rw [show (D.d : ℚ) = 1 by exact_mod_cast hd]
  push_cast at h
  linarith

end RefinedNotions.SignedNaturality
