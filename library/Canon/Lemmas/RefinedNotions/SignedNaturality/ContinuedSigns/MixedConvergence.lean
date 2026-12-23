/-
The families between a family over the triangle and those that converge to it converge.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniformCoefficients
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.MixedFamily
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence of mixed families

Let families over the triangle converge uniformly, with one derivative, to a family that takes its
values on a compact set, and let each be tamed together with it.  Then the families between them
converge to it as well, uniformly in the weight.

## Main results

* `RefinedNotions.exists_forall_close_comp`: composition with a smooth map keeps functions close.
* `RefinedNotions.comeTogether_mixedFamily`: the convergence.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.Scaling
open FurtherTheory.FloerNaturality (ComeTogether)
open Supplements.StructureJoinings HeegaardFloer.NearlySymmetricContractible
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)

noncomputable section

namespace RefinedNotions

/-- **Composition keeps functions close.**  Near a compact set of values and derivatives, functions
that are close with one derivative stay so after composition with a smooth map. -/
theorem exists_forall_close_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}
    {O : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) {S : Set (F × (E →L[ℝ] F))}
    (hS : IsCompact S) (hSO : ∀ a ∈ S, a.1 ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ S, ∀ b : F × (E →L[ℝ] F), ‖b.1 - a.1‖ ≤ δ → ‖b.2 - a.2‖ ≤ δ →
      ‖g b.1 - g a.1‖ ≤ ε ∧
        ‖(fderiv ℝ g b.1).comp b.2 - (fderiv ℝ g a.1).comp a.2‖ ≤ ε := by
  let Φ : F × (E →L[ℝ] F) → G × (E →L[ℝ] G) := fun b => (g b.1, (fderiv ℝ g b.1).comp b.2)
  have hΦ : ∀ a ∈ S, ContinuousAt Φ a := fun a ha => by
    have hga := hg.contDiffAt (hO.mem_nhds (hSO a ha))
    exact (hga.continuousAt.comp_of_eq continuousAt_fst rfl).prodMk
      (((hga.continuousAt_fderiv (by simp)).comp_of_eq continuousAt_fst rfl).clm_comp
        continuousAt_snd)
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_uniformity_dist.1
    (hS.uniformContinuousAt_of_continuousAt Φ hΦ (Metric.dist_mem_uniformity hε))
  refine ⟨δ / 2, half_pos hδ, fun a ha b h₁ h₂ => ?_⟩
  have h : dist (Φ a) (Φ b) < ε := hU (a := a) (b := b) (by
    rw [dist_comm, dist_eq_norm]
    exact (max_le h₁ h₂).trans_lt (half_lt_self hδ)) ha
  rw [dist_comm, dist_eq_norm] at h
  exact ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le⟩

variable {d : ℕ}

/-- Combinations of near structures with near derivatives are near, uniformly in the weight. -/
theorem exists_forall_close_betweenMap
    {S : Set ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] (Coord d →L[ℝ] Coord d)))}
    (hS : IsCompact S) (hd : ∀ a ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, (s, a.1, a.1) ∈ betweenDomain d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ S,
      ∀ b : (Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] (Coord d →L[ℝ] Coord d)),
      ‖b.1 - a.1‖ ≤ δ → ‖b.2 - a.2‖ ≤ δ →
        ‖betweenMap (s, a.1, b.1) - betweenMap (s, a.1, a.1)‖ ≤ ε ∧
          ‖(fderiv ℝ betweenMap (s, a.1, b.1)).comp
              ((0 : Coord d →L[ℝ] ℝ).prod (a.2.prod b.2)) -
            (fderiv ℝ betweenMap (s, a.1, a.1)).comp
              ((0 : Coord d →L[ℝ] ℝ).prod (a.2.prod a.2))‖ ≤ ε := by
  let L : (Coord d →L[ℝ] Coord d) →L[ℝ]
      ℝ × ((Coord d →L[ℝ] Coord d) × (Coord d →L[ℝ] Coord d)) :=
    (0 : (Coord d →L[ℝ] Coord d) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))
  have hc : Continuous fun q : ℝ × ((Coord d →L[ℝ] Coord d) ×
      (Coord d →L[ℝ] (Coord d →L[ℝ] Coord d))) => ((q.1, q.2.1, q.2.1), L.comp q.2.2) :=
    (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.fst)).prodMk
      (continuous_const.clm_comp continuous_snd.snd)
  obtain ⟨δ, hδ, h⟩ := exists_forall_close_comp isOpen_betweenDomain contDiffOn_betweenMap
    ((isCompact_Icc.prod hS).image hc) (by
      rintro _ ⟨⟨s, a⟩, ⟨hs, ha⟩, rfl⟩
      exact hd a ha s hs) hε
  refine ⟨δ, hδ, fun s hs a ha b h₁ h₂ => ?_⟩
  refine h _ (mem_image_of_mem _ (mk_mem_prod hs ha))
    ((s, a.1, b.1), (0 : Coord d →L[ℝ] ℝ).prod (a.2.prod b.2)) ?_ ?_
  · simpa [Prod.norm_def] using h₁
  · refine (ContinuousLinearMap.opNorm_le_bound _ hδ.le fun v => ?_)
    have := (b.2 - a.2).le_of_opNorm_le h₂ v
    simpa [Prod.norm_def, L] using this

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative of the slice of a smooth function is continuous. -/
theorem continuousOn_fderiv_slice {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {x₀ : X}
    (hK : ContDiffOn ℝ ∞ (familyCoefficients K x₀) (familyDomain (Fin d → ℂ) x₀)) :
    ContinuousOn (fun q : ℂ × (Fin d → ℂ) =>
      fderiv ℝ (fun y => coefficients (fun _ => K q.1) x₀ (0, y)) q.2)
      (familyDomain (Fin d → ℂ) x₀) := by
  have hu : UniqueDiffOn ℝ (familyDomain (Fin d → ℂ) x₀) :=
    FamilySpace.uniqueDiffOn_puncturedTriangle.prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  refine ((hK.continuousOn_fderivWithin hu (by simp)).clm_comp
    (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℂ (Fin d → ℂ)))).congr fun q hq => ?_
  exact ((((hK.differentiableOn (by simp)) _ hq).hasFDerivWithinAt.comp q.2
    ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2).hasFDerivWithinAt
      (s := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
    (show MapsTo (Prod.mk q.1) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target
      (familyDomain (Fin d → ℂ) x₀) from fun _ hv => ⟨hq.1, hv⟩)).hasFDerivAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq.2)).fderiv

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X}

/-- In a chart the derivative of the coefficients of the families between comes from those of the
two families. -/
theorem AreTamedTogether.fderiv_coefficients {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : AreTamedTogether Tα Tβ Tγ K K') (t : ℝ) {z : ℂ} (hz : z ∈ puncturedTriangle) (x₀ : X)
    {y : Fin d → ℂ} (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    fderiv ℝ (fun y => coefficients (fun _ => mixedFamily K K' t z) x₀ (0, y)) y =
      (fderiv ℝ (betweenMap (d := d)) (t.smoothTransition, coefficients (fun _ => K z) x₀ (0, y),
        coefficients (fun _ => K' z) x₀ (0, y))).comp ((0 : (Fin d → ℂ) →L[ℝ] ℝ).prod
          ((fderiv ℝ (fun y => coefficients (fun _ => K z) x₀ (0, y)) y).prod
            (fderiv ℝ (fun y => coefficients (fun _ => K' z) x₀ (0, y)) y))) := by
  have hO := isOpen_extChartAt_target (I := 𝓘(ℝ, Fin d → ℂ)) x₀
  have hd : ∀ {M : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X},
      FarFloer.Signs.IsSmoothTriangleFamily M →
      HasFDerivAt (fun y => coefficients (fun _ => M z) x₀ (0, y))
        (fderiv ℝ (fun y => coefficients (fun _ => M z) x₀ (0, y)) y) y := fun hM =>
    ((((contDiffOn_coefficients_family hM x₀).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun v hv => ⟨hz, hv⟩).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hy)).hasFDerivAt
  have hb := ((contDiffOn_betweenMap (d := d)).contDiffAt (isOpen_betweenDomain.mem_nhds
    (h.mem_betweenDomain (s := t.smoothTransition) ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩ hz x₀ hy))).differentiableAt (by simp)
  refine ((hb.hasFDerivAt.comp y ((hasFDerivAt_const _ y).prodMk ((hd h.left).prodMk
    (hd h.right)))).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [hO.mem_nhds hy] with v hv using h.coefficients_eq hz x₀ hv

/-- **The families between converge**, uniformly in the weight. -/
theorem comeTogether_mixedFamily {ι : Type*} {f : Filter ι}
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : ∀ n, AreTamedTogether Tα Tβ Tγ K₀ (K n))
    (hval : ∃ C ⊆ puncturedTriangle, IsCompact C ∧
      ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, K₀ z = K₀ z')
    (hF : ComeTogether (f ×ˢ 𝓟 puncturedTriangle) (fun k => K k.1 k.2) fun k => K₀ k.2) :
    ComeTogether ((f ×ˢ (⊤ : Filter ℝ)) ×ˢ 𝓟 puncturedTriangle)
      (fun k => mixedFamily K₀ (K k.1.1) k.1.2 k.2) fun k => K₀ k.2 := by
  intro x₀ C hC hCt ε hε
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨n₀⟩⟩
  · exact Eventually.of_forall fun k => isEmptyElim k.1.1
  obtain ⟨C₀, hC₀, hC₀c, hv⟩ := hval
  have h₀ := (h n₀).refl
  have hs₀ := contDiffOn_coefficients_family h₀.left x₀
  have hdom : C₀ ×ˢ C ⊆ familyDomain (Fin d → ℂ) x₀ := prod_mono hC₀ hCt
  obtain ⟨δ, hδ, hclose⟩ := exists_forall_close_betweenMap
    ((hC₀c.prod hC).image_of_continuousOn
      ((hs₀.continuousOn.prodMk (continuousOn_fderiv_slice hs₀)).mono hdom)) (by
        rintro _ ⟨q, hq, rfl⟩ s hs
        exact h₀.mem_betweenDomain hs (hC₀ hq.1) x₀ (hCt hq.2)) hε
  have hev := eventually_prod_principal_iff.1 (hF x₀ C hC hCt δ hδ)
  refine eventually_prod_principal_iff.2 ((tendsto_fst.eventually hev).mono
    fun k hk z hz y hy => ?_)
  obtain ⟨z', hz', e⟩ := hv z hz
  have hy' := hCt hy
  have := hclose k.2.smoothTransition ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩ _ (mem_image_of_mem _ (mk_mem_prod hz' hy))
    (coefficients (fun _ => K k.1 z) x₀ (0, y),
      fderiv ℝ (fun y => coefficients (fun _ => K k.1 z) x₀ (0, y)) y)
  simp only [← e] at this
  obtain ⟨h₁, h₂⟩ := this (hk z hz y hy).1 (hk z hz y hy).2
  rw [← (h k.1).coefficients_eq hz x₀ hy', ← h₀.coefficients_eq hz x₀ hy',
    h₀.mixedFamily_self hz] at h₁
  rw [← (h k.1).fderiv_coefficients k.2 hz x₀ hy', ← h₀.fderiv_coefficients k.2 hz x₀ hy',
    h₀.mixedFamily_self hz] at h₂
  exact ⟨h₁, h₂⟩

end RefinedNotions
