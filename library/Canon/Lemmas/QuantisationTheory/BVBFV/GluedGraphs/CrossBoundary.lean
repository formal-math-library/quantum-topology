/-
The propagator between the pieces of a glued manifold is smooth up to both boundaries.
-/
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.LeafChart

/-!
# The propagator between the pieces up to the boundaries

Two points off the seam, one of each piece, may both lie on the boundary, so their coordinates fill
a quadrant.  There each of the two propagators joined at a seam point extends smoothly across the
hyperplane of its own point; the product of the extensions is smooth on an open set, and so is its
integral over the seam point.

## Main definitions

* `QuantisationTheory.BVBFV.crossPairForm`: the propagator between the pieces as a form.

## Main results

* `QuantisationTheory.BVBFV.contDiffOn_seamFibre_of_extension`: smoothness on a set where the
  readings extend smoothly to an open one.
* `QuantisationTheory.BVBFV.isSmoothFormOn_crossPairForm`: smoothness up to both boundaries.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Extension

variable {n q : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin n)) S]
  [IsManifold (𝓡 n) ∞ S] [T2Space S] [CompactSpace S] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {oS : Manifold.Orientation (𝓡 n) S}
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {s U : Set Q}
  {F : Q → S → List (HomForm (E × EuclideanSpace ℝ (Fin n)))}

/-- **The integrated form is smooth where the readings extend smoothly to an open set.** -/
theorem contDiffOn_seamFibre_of_extension (hU : IsOpen U) (hs : s ⊆ U)
    (h : ∀ c : S, ∃ Φ : Q × EuclideanSpace ℝ (Fin n) →
        (E × EuclideanSpace ℝ (Fin n)) [⋀^Fin (q + n)]→L[ℝ] ℝ,
      ContDiffOn ℝ ∞ Φ (U ×ˢ (extChartAt (𝓡 n) c).target) ∧
        ∀ p ∈ s ×ˢ (extChartAt (𝓡 n) c).target, seamReading q (F p.1) c p.2 = Φ p) :
    ContDiffOn ℝ ∞ (fun ζ => seamFibre oS q (F ζ)) s := by
  simp only [seamFibre_eq_sum]
  refine ContDiffOn.sum fun c _ => ?_
  obtain ⟨Φ, hΦ, hΦF⟩ := h c
  obtain ⟨hK, hKt⟩ := isCompact_weightSupport (n := n) c
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set D : Q → EuclideanSpace ℝ (Fin n) → E [⋀^Fin q]→L[ℝ] ℝ := fun ζ =>
    (extChartAt (𝓡 n) c).target.indicator fun z =>
      seamPointWeight oS c ((extChartAt (𝓡 n) c).symm z) • standardSlot n E q (Φ (ζ, z))
  have hD0 : ∀ (ζ : Q) {z : EuclideanSpace ℝ (Fin n)},
      z ∉ extChartAt (𝓡 n) c '' tsupport ((Manifold.chartPartition (𝓡 n) S).1 c) →
        D ζ z = 0 := by
    intro ζ z hz
    refine indicator_apply_eq_zero.2 fun ht => ?_
    have h0 : (Manifold.chartPartition (𝓡 n) S).1 c ((extChartAt (𝓡 n) c).symm z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hy => hz ⟨_, hy, (extChartAt (𝓡 n) c).right_inv ht⟩
    rw [seamPointWeight, h0, zero_mul, zero_smul]
  have hD : ContDiffOn ℝ ∞ (↿D) (U ×ˢ univ) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases ht : p.2 ∈ (extChartAt (𝓡 n) c).target
    · have hn := (hU.prod (isOpen_extChartAt_target c)).mem_nhds ⟨hp.1, ht⟩
      refine (((contDiffAt_seamPointWeight (oS := oS) ht).comp p contDiffAt_snd).smul
        ((standardSlot n E q).contDiff.contDiffAt.comp p
          (hΦ.contDiffAt hn))).congr_of_eventuallyEq ?_
      filter_upwards [hn] with r hr
      show D r.1 r.2 = _
      simp only [D, indicator_of_mem hr.2]
      rfl
    · refine (contDiffAt_const (c := (0 : E [⋀^Fin q]→L[ℝ] ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds fun h => ht (hKt h))] with r hr
      exact hD0 r.1 hr
  refine ((AngularForm.contDiffOn_integral (f := D) (R := fun _ => R) hU hD continuousOn_const
    fun ζ _ z hz => hR z (by_contra fun h => hz (hD0 ζ h))).mono hs).congr fun ζ hζ =>
      integral_congr_ae (Eventually.of_forall fun z => ?_)
  show seamDensity oS q (F ζ) c z = D ζ z
  by_cases hz : z ∈ (extChartAt (𝓡 n) c).target
  · simp only [seamDensity, D, indicator_of_mem hz, standardSlot_apply, hΦF (ζ, z) ⟨hζ, hz⟩]
  · simp only [seamDensity, D, indicator_of_notMem hz]

end Extension

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **The propagator between the pieces**, as a form on pairs of a point of the second piece and a
point of the first. -/
def crossPairForm : (p : P₂.M × P₁.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ :=
  fun p => seamFibre G.seamOrientation n (crossEdges G c₁ c₂ p.1 p.2)

/-- It is read in charts as the fibre integral in coordinates. -/
theorem formInChartB_crossPairForm {x₀ : P₂.M} {y₀ : P₁.M} {u w : PointVector n}
    (hu : u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) x₀).symm ⁻¹' (range (seamPointSnd G))ᶜ)
    (hw : w ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target ∩
      (extChartAt (𝓡∂ (n + 1)) y₀).symm ⁻¹' (range (seamPointFst G))ᶜ) :
    Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀) (crossPairForm G c₁ c₂)
      (u, w) = crossReading G c₁ c₂ x₀ y₀ (u, w) := by
  refine Eq.trans ?_ (seamFibre_crossEdges_comp G c₁ c₂ hu.2 hw.2
    ((tangentCoordChange (𝓡∂ (n + 1)) x₀ ((extChartAt (𝓡∂ (n + 1)) x₀).symm u)
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm u)).prodMap
      (tangentCoordChange (𝓡∂ (n + 1)) y₀ ((extChartAt (𝓡∂ (n + 1)) y₀).symm w)
        ((extChartAt (𝓡∂ (n + 1)) y₀).symm w)))).symm
  rw [Manifold.formInChartB, show (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, y₀)).symm
    (u, w) = ((extChartAt (𝓡∂ (n + 1)) x₀).symm u, (extChartAt (𝓡∂ (n + 1)) y₀).symm w) by
      rw [extChartAt_prod]; rfl]
  refine congrArg (ContinuousAlternatingMap.compContinuousLinearMap _) ?_
  exact tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡∂ (n + 1)) (p := (x₀, y₀))
    (z := ((extChartAt (𝓡∂ (n + 1)) x₀).symm u, (extChartAt (𝓡∂ (n + 1)) y₀).symm w))
    ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target hu.1, mem_extChartAt_source _⟩
    ⟨(extChartAt (𝓡∂ (n + 1)) y₀).map_target hw.1, mem_extChartAt_source _⟩

/-- **The propagator between the pieces is smooth off the seam**, up to both boundaries. -/
theorem isSmoothFormOn_crossPairForm :
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      ((range (seamPointSnd G))ᶜ ×ˢ (range (seamPointFst G))ᶜ) (crossPairForm G c₁ c₂) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨O₂, hO₂, hxO, hsub₂⟩ := exists_isOpen_coordinates
    (isCompact_range (contMDiff_seamPointSnd G).continuous).isClosed hx
  obtain ⟨O₁, hO₁, hyO, hsub₁⟩ := exists_isOpen_coordinates
    (isCompact_range (contMDiff_seamPointFst G).continuous).isClosed hy
  set ℓ : PointVector n →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (n + 1))
  have hh : range (𝓡∂ (n + 1)) = {u : PointVector n | 0 ≤ ℓ u} := range_pointModel
  set s := (O₂ ∩ range (𝓡∂ (n + 1))) ×ˢ (O₁ ∩ range (𝓡∂ (n + 1)))
  have hmain : ContDiffOn ℝ ∞ (crossReading G c₁ c₂ x y) s := by
    refine contDiffOn_seamFibre_of_extension (hO₂.prod hO₁)
      (prod_mono inter_subset_left inter_subset_left) fun c => ?_
    set T := (extChartAt (𝓡 n) c).target
    have hT : IsOpen T := isOpen_extChartAt_target c
    obtain ⟨gS, hgS, hgSe⟩ := exists_contDiffOn_extension_halfSpace_of_isOpen
      (ℓ.comp (ContinuousLinearMap.fst ℝ (PointVector n) (SeamVector n)))
      (e := (EuclideanSpace.single (0 : Fin (n + 1)) 1, 0)) (by simp [ℓ]) (hO₂.prod hT)
      (f := legSnd G c₂ x c) (contDiffOn_formInChartB_pullback gf₂.isPropagator.1
        (contMDiff_id.prodMap (contMDiff_seamPointSnd G)) (x, c) (by
          rw [extChartAt_prod]
          exact fun z hz => ⟨(hsub₂ ⟨hz.1.1, hh ▸ hz.2⟩).1, hz.1.2⟩) fun z hz => by
          rw [extChartAt_prod]
          exact fun he => (hsub₂ ⟨hz.1.1, hh ▸ hz.2⟩).2 ⟨_, he.symm⟩)
    obtain ⟨gF, hgF, hgFe⟩ := exists_contDiffOn_extension_halfSpace_of_isOpen
      (ℓ.comp (ContinuousLinearMap.snd ℝ (SeamVector n) (PointVector n)))
      (e := (0, EuclideanSpace.single (0 : Fin (n + 1)) 1)) (by simp [ℓ]) (hT.prod hO₁)
      (f := legFst G c₁ y c) (contDiffOn_formInChartB_pullback gf₁.isPropagator.1
        ((contMDiff_seamPointFst G).prodMap contMDiff_id) (c, y) (by
          rw [extChartAt_prod]
          exact fun z hz => ⟨hz.1.1, (hsub₁ ⟨hz.1.2, hh ▸ hz.2⟩).1⟩) fun z hz => by
          rw [extChartAt_prod]
          exact fun he => (hsub₁ ⟨hz.1.2, hh ▸ hz.2⟩).2 ⟨_, he⟩)
    let a : Bool → (PointVector n × PointVector n) × SeamVector n →
        ((PointVector n × PointVector n) × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ := fun b p =>
      bif b then (gS (p.1.1, p.2)).compContinuousLinearMap pairVectorSnd
      else (gF (p.2, p.1.2)).compContinuousLinearMap pairVectorFst
    have ha : ∀ b ∈ [true, false], ContDiffOn ℝ ∞ (a b) ((O₂ ×ˢ O₁) ×ˢ T) := by
      intro b _
      cases b
      · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorFst).contDiff
          |>.comp_contDiffOn (hgF.comp
            (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
              fun p (hp : p ∈ (O₂ ×ˢ O₁) ×ˢ T) => ⟨hp.2, hp.1.2⟩)
      · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM pairVectorSnd).contDiff
          |>.comp_contDiffOn (hgS.comp
            ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
              fun p (hp : p ∈ (O₂ ×ˢ O₁) ×ˢ T) => ⟨hp.1.1, hp.2⟩)
    refine ⟨_, contDiffOn_wedgeForm (fun _ : Bool => n) a (N := n + n) [true, false] ha,
      fun p hp => ?_⟩
    have h₁ := hp.1.1
    have h₂ := hp.1.2
    rw [seamReading_crossEdgesInChart G c₁ c₂ x y c (hsub₂ h₁).1 (hsub₁ h₂).1 hp.2]
    simp only [List.map_cons, List.map_nil, a, cond_true, cond_false]
    rw [hgSe ⟨⟨h₁.1, hp.2⟩, show 0 ≤ ℓ p.1.1 from hh.subset h₁.2⟩,
      hgFe ⟨⟨hp.2, h₂.1⟩, show 0 ≤ ℓ p.1.2 from hh.subset h₂.2⟩]
  have hz : extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, y) (x, y) ∈ s := by
    rw [extChartAt_prod]
    exact ⟨⟨hxO, mem_range_self _⟩, hyO, mem_range_self _⟩
  refine ((hmain.congr fun p hp => formInChartB_crossPairForm G c₁ c₂ (hsub₂ hp.1)
    (hsub₁ hp.2)) _ hz).mono_of_mem_nhdsWithin ?_
  rw [ModelWithCorners.range_prod, extChartAt_prod]
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds ((hO₂.prod hO₁).mem_nhds
    ⟨hxO, hyO⟩)) self_mem_nhdsWithin) fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩

end QuantisationTheory.BVBFV
