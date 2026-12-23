/-
The joined propagator between the pieces in coordinates of the two points.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.LegSide
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.PieceCoordinates
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# The propagator between the pieces in coordinates

The two propagators joined at a seam point are, in coordinates of the two points, the joined
families of forms at a seam point, that of the first piece with its points exchanged.  On a seam
point the vectors in coordinates are those of the seam.

## Main results

* `QuantisationTheory.BVBFV.continuousOn_familyReading_seamPairForm`: continuity in the seam point.
* `QuantisationTheory.BVBFV.fibrePairing_seamPairForm`: the propagator between the pieces.
* `QuantisationTheory.BVBFV.collarTangent_seamInclusion`: the vectors at the seam.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {Q : PolarisedManifold n} {S : Type} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S]

/-- At a point off the seam the form is continuous in the seam point. -/
theorem continuousOn_familyReading_seamPairForm {η : Q.PairForm n}
    (hη : IsSmoothOnTwoPoints Q η) {j : S → Q.M} (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {x₀ : Q.M} {Φ : PointVector n → PointVector n} {u : PointVector n}
    (hu : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hoff : (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) ∉ range j) (c : S) :
    ContinuousOn (fun z => familyReading (seamPairForm η j x₀ Φ) c (u, z))
      (extChartAt (𝓡 n) c).target := by
  refine ContinuousOn.congr ?_ fun z hz => familyReading_seamPairForm η hj hu hz
  have h1 := contDiffOn_formInChartB_pullback hη (contMDiff_id.prodMap hj) (x₀, c)
    (s := {Φ u} ×ˢ (extChartAt (𝓡 n) c).target)
    (by rintro ⟨a, b⟩ ⟨rfl, hb⟩; rw [extChartAt_prod]; exact ⟨hu, hb⟩)
    (by rintro ⟨a, b⟩ ⟨rfl, hb⟩; rw [extChartAt_prod]; exact fun h => hoff ⟨_, h.symm⟩)
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM ((fderiv ℝ Φ u).prodMap
    (ContinuousLinearMap.id ℝ (SeamVector n)))).continuous.comp_continuousOn
      (h1.continuousOn.comp (f := fun z => (Φ u, z)) (by fun_prop)
        fun z hz => ⟨rfl, hz⟩)

/-- **Vectors of the seam in coordinates.** -/
theorem collarTangent_seamInclusion {j : S → Q.M} (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {x₀ : Q.M} {Φ : PointVector n → PointVector n} {T : Set (PointVector n)} (hT : IsOpen T)
    (hΦ : ContDiffOn ℝ ∞ Φ T)
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) {s₀ : S}
    (hseam : ∀ a, seamInclusion a ∈ T → a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a))
    {s : S} (hs : s ∈ (extChartAt (𝓡 n) s₀).source)
    (hsT : seamInclusion (extChartAt (𝓡 n) s₀ s) ∈ T) (v : SeamVector n) :
    collarTangent x₀ Φ (seamInclusion (extChartAt (𝓡 n) s₀ s))
        (seamInclusion (mfderiv (𝓡 n) 𝓘(ℝ, SeamVector n) (extChartAt (𝓡 n) s₀) s v)) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) j s v := by
  set e₀ := extChartAt (𝓡 n) s₀
  set e := extChartAt (𝓡∂ (n + 1)) x₀
  have hjs : e.symm (Φ (seamInclusion (e₀ s))) = j s := by rw [(hseam _ hsT).2, e₀.left_inv hs]
  have hsrc : j s ∈ e.source :=
    hjs ▸ e.map_target (hmem _ hsT (seamInclusion_zero _).ge)
  have hcont : ContinuousAt (fun r => seamInclusion (e₀ r)) s :=
    seamInclusion.continuous.continuousAt.comp (continuousAt_extChartAt' (by simpa [e₀] using hs))
  have hev : e ∘ j =ᶠ[𝓝 s] Φ ∘ seamInclusion ∘ e₀ := by
    filter_upwards [hcont.preimage_mem_nhds (hT.mem_nhds hsT),
      (isOpen_extChartAt_source s₀).mem_nhds hs] with r hr hrs
    have h := (hseam _ hr).2
    rw [e₀.left_inv hrs] at h
    simp only [comp_apply]
    rw [← h, e.right_inv (hmem _ hr (seamInclusion_zero _).ge)]
  have hde₀ : MDifferentiableAt (𝓡 n) 𝓘(ℝ, SeamVector n) e₀ s :=
    mdifferentiableAt_extChartAt (by simpa [e₀] using hs)
  have hΦ' : DifferentiableAt ℝ Φ (seamInclusion (e₀ s)) :=
    (hΦ.contDiffAt (hT.mem_nhds hsT)).differentiableAt (by simp)
  have hd : mfderiv (𝓡 n) 𝓘(ℝ, PointVector n) (e ∘ j) s =
      ((fderiv ℝ Φ (seamInclusion (e₀ s))).comp seamInclusion).comp
        (mfderiv (𝓡 n) 𝓘(ℝ, SeamVector n) e₀ s) := by
    have hcomp : DifferentiableAt ℝ (Φ ∘ seamInclusion) (e₀ s) :=
      hΦ'.comp _ seamInclusion.differentiableAt
    rw [hev.mfderiv_eq, show Φ ∘ seamInclusion ∘ e₀ = (Φ ∘ seamInclusion) ∘ e₀ from rfl,
      mfderiv_comp s hcomp.mdifferentiableAt hde₀, mfderiv_eq_fderiv,
      fderiv_comp _ hΦ' seamInclusion.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  rw [mfderiv_comp s (mdifferentiableAt_extChartAt (by simpa [e, extChartAt_source] using hsrc))
    (hj.mdifferentiableAt (by simp)),
    Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by simpa [e, extChartAt_source] using hsrc)]
    at hd
  rw [collarTangent, hjs]
  refine (congrArg (tangentCoordChange (𝓡∂ (n + 1)) x₀ (j s) (j s))
    (DFunLike.congr_fun hd v).symm).trans ?_
  exact (tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source (j s), hsrc⟩, mem_extChartAt_source (j s)⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source (j s)))

/-- Vectors of seam coordinates in coordinates of the piece. -/
theorem collarTangent_seamInclusion_coordinates {j : S → Q.M}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {x₀ : Q.M} {Φ : PointVector n → PointVector n} {T : Set (PointVector n)} (hT : IsOpen T)
    (hΦ : ContDiffOn ℝ ∞ Φ T)
    (hmem : ∀ u ∈ T, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) {s₀ : S}
    (hseam : ∀ a, seamInclusion a ∈ T → a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a))
    {a : SeamVector n} (ha : seamInclusion a ∈ T) (b : SeamVector n) :
    collarTangent x₀ Φ (seamInclusion a) (seamInclusion b) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) j ((extChartAt (𝓡 n) s₀).symm a)
        (tangentCoordChange (𝓡 n) s₀ ((extChartAt (𝓡 n) s₀).symm a)
          ((extChartAt (𝓡 n) s₀).symm a) b) := by
  set e₀ := extChartAt (𝓡 n) s₀
  have hat := (hseam a ha).1
  have hs := e₀.map_target hat
  have h := collarTangent_seamInclusion hj hT hΦ hmem hseam hs (by rwa [e₀.right_inv hat])
    (tangentCoordChange (𝓡 n) s₀ (e₀.symm a) (e₀.symm a) b)
  rw [e₀.right_inv hat,
    Manifold.mfderiv_extChartAt_eq_tangentCoordChange (by simpa [e₀] using hs)] at h
  refine Eq.trans ?_ h
  refine congrArg (fun r => collarTangent x₀ Φ (seamInclusion a) (seamInclusion r)) ?_
  exact ((tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans
    (tangentCoordChange_self hs)).symm

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **The propagator between the pieces in coordinates.** -/
theorem fibrePairing_seamPairForm {x₀ : P₂.M} {y₀ : P₁.M} {Φ Ψ : PointVector n → PointVector n}
    (q : PointVector n × PointVector n)
    (hx : (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1) ∉ range (seamPointSnd G))
    (hy : (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2) ∉ range (seamPointFst G)) :
    fibrePairing G.seamOrientation (seamPairForm c₂.gaugeData.eta (seamPointSnd G) x₀ Φ)
        (seamPairForm (transposeForm c₁.gaugeData.eta) (seamPointFst G) y₀ Ψ) q =
      (seamFibre G.seamOrientation n (crossEdges G c₁ c₂
        ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ q.1))
        ((extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ q.2)))).compContinuousLinearMap
          ((collarTangent x₀ Φ q.1).prodMap (collarTangent y₀ Ψ q.2)) := by
  rw [← seamFibre_crossEdges_comp G c₁ c₂ hx hy, fibrePairing]
  refine congrArg (seamFibre G.seamOrientation n) (funext fun s => ?_)
  simp only [pairEdges, crossEdges, List.map_cons, List.map_nil, HomForm.comp, propagatorAt]
  refine congrArg₂ (fun a b => [a, b]) ?_ ?_
  · refine Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun v => ?_))
    rfl
  · refine Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun v => ?_))
    exact transposeForm_apply c₁.gaugeData.eta _ _

end QuantisationTheory.BVBFV

end
