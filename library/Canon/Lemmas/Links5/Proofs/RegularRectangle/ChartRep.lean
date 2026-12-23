/-
The representative of a section in a chart family along a rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRep
import Canon.Lemmas.FloerAnalysis.TRI.AugmentedTriangle
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCharts
import Canon.Lemmas.Links5.Proofs.RegularRectangle.LocalChart
import Canon.Lemmas.Published5.RegularRectangle.HeightCutoff

/-!
# Representatives from charts along rectangles

A section of a chart family along a rectangle gives a representative: the map of the section, the
fibre derivatives there as frame and the term of order zero of the linearised equation as
potential.  It is smooth off the two vertices on the edge, and the section of a holomorphic
rectangle solves the equation up to the edges, so that the operator of its representative is the
linearised equation.

## Main results

* `Links5.contMDiffOn_frame_triangleRep`, `Links5.contDiffOn_potential_triangleRep`: smoothness.
* `Links5.chartEquation_of_section`: the equation up to the edges.
* `Links5.isTriangleLinearization_of_section`: the linearisation.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (IsTriangleLinearization triangleOperator triangleWeight)
open FarFloer.Signs hiding contDiffOn_potential_triangleRep

noncomputable section

namespace Links5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}

/-- A smooth map on the rectangle is smooth within the strip at each of its points. -/
theorem contDiffWithinAt_strip_of_rectangle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℝ → F} (hg : ContDiffOn ℝ ∞ g (Published5.rectangleStrip h)) {p : ℝ × ℝ}
    (hp : p ∈ Published5.rectangleStrip h) : ContDiffWithinAt ℝ ∞ g strip p :=
  (hg p hp).mono_of_mem_nhdsWithin (Published5.rectangleStrip_mem_nhdsWithin hp)

section Coefficients

variable {R' : ℝ} (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) univ ρ R'
  (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
  (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
include hab

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The coefficients of the equation in the chart are smooth. -/
theorem contDiffOn_chartA_chartB :
    ContDiffOn ℝ ∞ (fun a => GLUB.chartA Φ (fun _ => K (stripPoint a.1)) a)
        (Published5.rectangleStrip h ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun a => GLUB.chartB Φ (fun _ => K (stripPoint a.1)) a)
        (Published5.rectangleStrip h ×ˢ ball 0 ρ) := by
  have hin : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2))) (Published5.rectangleStrip h ×ˢ ball 0 ρ) :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      (q.1, ((0 : EuclideanSpace ℝ (Fin 0)), q.2))) (Published5.rectangleStrip h ×ˢ ball 0 ρ)
      (Punctured.puncturedStrip ({0, h} : Finset ℝ) ×ˢ univ ×ˢ ball 0 ρ) := fun q hq =>
    ⟨rectangleStrip_eq h ▸ hq.1, mem_univ _, hq.2⟩
  constructor
  · refine (ContDiffOn.comp hab.contDiffOn_lead hin hmaps).congr fun q _ => ?_
    simp only [Function.comp_apply, triangleLead, trianglePoint,
      ← Orientation.stripPoint_eq_stripMap]
  · refine (ContDiffOn.comp hab.contDiffOn_zero hin hmaps).congr fun q _ => ?_
    simp only [Function.comp_apply, triangleZero, trianglePoint,
      ← Orientation.stripPoint_eq_stripMap]

end Coefficients

variable (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (hf : ContDiffOn ℝ ∞ f (Published5.rectangleStrip h))
  (hsmall : ∀ p ∈ Published5.rectangleStrip h, ‖f p‖ < ρ)

include hf hsmall

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The potential is smooth** where the coefficients in the chart are. -/
theorem contDiffOn_potential_triangleRep {R' : ℝ}
    (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) :
    ContDiffOn ℝ ∞ (triangleRep Φ K f).potential (Published5.rectangleStrip h) := by
  obtain ⟨FA, hFA⟩ : ∃ FA : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ∀ q, FA q = GLUB.chartA Φ (fun _ => K (stripPoint q.1)) q := ⟨_, fun _ => rfl⟩
  obtain ⟨FB, hFB⟩ : ∃ FB : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ,
      ∀ q, FB q = GLUB.chartB Φ (fun _ => K (stripPoint q.1)) q := ⟨_, fun _ => rfl⟩
  obtain ⟨hsA, hsB⟩ := contDiffOn_chartA_chartB hab
  rw [← funext hFA] at hsA
  rw [← funext hFB] at hsB
  have hA := contDiffOn_fderiv_along Published5.uniqueDiffOn_rectangleStrip hf hsmall hsA
  have hB := contDiffOn_fderiv_along Published5.uniqueDiffOn_rectangleStrip hf hsmall hsB
  have hd : ContDiffOn ℝ ∞
      (fun p => fderivWithin ℝ f strip p ((0 : ℝ), (1 : ℝ))) (Published5.rectangleStrip h) :=
    fun p hp => (((contDiffWithinAt_strip_of_rectangle hf hp).fderivWithin_right
      Orientation.uniqueDiffOn_strip (m := ∞) le_rfl hp.1).clm_apply contDiffWithinAt_const).mono
        sdiff_subset
  refine contDiffOn_clm_apply.2 fun w => ?_
  refine (((hA.clm_apply (contDiffOn_const (c := w))).clm_apply hd).add
    (hB.clm_apply (contDiffOn_const (c := w)))).congr fun p _ => ?_
  rw [potential_triangleRep]
  simp only [Transverse.chartPotential, hFA, hFB, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]

include hc

/-- **The frame is smooth** into the tangent bundle. -/
theorem contMDiffOn_frame_triangleRep :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(triangleRep Φ K f).map a.1, (triangleRep Φ K f).frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (Published5.rectangleStrip h ×ˢ univ) := by
  have hTm := (hc.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    hc.isOpen_source.uniqueMDiffOn).congr fun q hq =>
      (tangentMapWithin_eq_tangentMap (hc.isOpen_source.uniqueMDiffWithinAt hq)
        ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hq)).mdifferentiableAt
          (by simp))).symm
  have hin : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) =>
      ((a.1, f a.1), ((0 : ℝ × ℝ), a.2))) (Published5.rectangleStrip h ×ˢ univ) :=
    ((contDiffOn_fst.prodMk (hf.comp contDiffOn_fst fun a ha => ha.1)).prodMk
      (contDiffOn_const.prodMk contDiffOn_snd))
  exact (hTm.comp ((contMDiff_tangentBundleModelSpaceHomeomorph_symm
    (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (n := ∞)).comp_contMDiffOn hin.contMDiffOn)
    fun a ha => hc.subset_source ⟨ha.1, mem_ball_zero_iff.2 (hsmall _ ha.1)⟩).congr
      fun a ha => rfl

variable {u : C(closedBall (0 : ℂ) 1, X)}
  (hu : IsHolomorphicRectangle Ta Tb Tc Td h K (diskExtension u))
  (hξ : ∀ p ∈ Published5.rectangleStrip h, stripForm u p = Φ (p, f p))
include hu hξ

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The section of a holomorphic rectangle solves the equation in the chart inside the strip. -/
theorem chartEquation_interior {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    fderiv ℝ f p (1, 0) +
      GLUB.chartA Φ (fun _ => K (stripPoint p)) (p, f p) (fderiv ℝ f p (0, 1)) +
        GLUB.chartB Φ (fun _ => K (stripPoint p)) (p, f p) = 0 := by
  have hopen := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).prod (isOpen_univ (X := ℝ))
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Published5.rectangleStrip h :=
    fun q hq => Published5.mem_rectangleStrip_of_mem_interior hq
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) :=
    hu.smooth.mono fun w hw => ⟨ball_subset_closedBall hw,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hw⟩
  have hV : (p, f p) ∈ V := hc.subset_source ⟨hI hp, mem_ball_zero_iff.2 (hsmall p (hI hp))⟩
  have hev : stripForm u =ᶠ[𝓝 p] fun q => Φ (q, f q) :=
    mem_of_superset (hopen.mem_nhds hp) fun q hq => hξ q (hI hq)
  refine (GLUB.equation_iff_chart_equation (J := fun _ => K (stripPoint p))
    ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp))
    (((hf.mono hI).contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp))
    (hc.isInvertible _ hV)).1 ?_
  have h₀ := mfderiv_cornerForm_equation norm_one hu.sq hsm hu.holomorphic (p := p) hp.1
  rw [← stripForm_eq_cornerForm, hξ p (hI hp)] at h₀
  simp only [discChart, one_mul, ← Orientation.stripPoint_eq_stripMap] at h₀
  simp only [GLUB.flatDeriv]
  rw [← hev.mfderiv_eq]
  exact h₀

variable {R' : ℝ} (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) univ ρ R'
  (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
  (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
include hab

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The equation in the chart up to the edges.** -/
theorem chartEquation_of_section {p : ℝ × ℝ} (hp : p ∈ Published5.rectangleStrip h) :
    fderivWithin ℝ f strip p (1, 0) +
      GLUB.chartA Φ (fun _ => K (stripPoint p)) (p, f p) (fderivWithin ℝ f strip p (0, 1)) +
        GLUB.chartB Φ (fun _ => K (stripPoint p)) (p, f p) = 0 := by
  obtain ⟨hA, hB⟩ := contDiffOn_chartA_chartB hab
  have hin : ContinuousOn (fun q => (q, f q)) (Published5.rectangleStrip h) :=
    continuousOn_id.prodMk hf.continuousOn
  have hmaps : MapsTo (fun q => (q, f q)) (Published5.rectangleStrip h)
      (Published5.rectangleStrip h ×ˢ ball 0 ρ) := fun q hq =>
    ⟨hq, mem_ball_zero_iff.2 (hsmall q hq)⟩
  have hD : ContinuousOn (fderivWithin ℝ f strip) (Published5.rectangleStrip h) := fun p hp =>
    (((contDiffWithinAt_strip_of_rectangle hf hp).fderivWithin_right Orientation.uniqueDiffOn_strip
      (m := 0) (by simp) hp.1).continuousWithinAt).mono sdiff_subset
  refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (f := fun p => fderivWithin ℝ f strip p (1, 0) +
      GLUB.chartA Φ (fun _ => K (stripPoint p)) (p, f p) (fderivWithin ℝ f strip p (0, 1)) +
        GLUB.chartB Φ (fun _ => K (stripPoint p)) (p, f p)) (g := fun _ => 0) (fun q hq => ?_)
    (((hD.clm_apply continuousOn_const).add ((hA.continuousOn.comp hin hmaps).clm_apply
      (hD.clm_apply continuousOn_const))).add (hB.continuousOn.comp hin hmaps)) continuousOn_const
    (fun q hq => Published5.mem_rectangleStrip_of_mem_interior hq)
    (sdiff_subset.trans Orientation.strip_subset_closure_interior) hp
  have hn : strip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
    (prod_mono Ioo_subset_Icc_self subset_rfl)
  simp only [fderivWithin_of_mem_nhds hn]
  exact chartEquation_interior hc hf hsmall hu hξ hq

omit hab in
/-- **The linearisation.**  The operator of the representative of the section of a holomorphic
rectangle is the linearised equation. -/
theorem isTriangleLinearization_of_section
    (hK : ∀ z ∈ ball (0 : ℂ) 1, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => K z) :
    IsTriangleLinearization (triangleRep Φ K f) K := by
  intro ξ hξ' p hp
  have hI : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Published5.rectangleStrip h :=
    fun q hq => Published5.mem_rectangleStrip_of_mem_interior hq
  have hT : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ FarFloer.ContactIndependence.triangleStrip :=
    fun q hq => FarFloer.ContactIndependence.mem_triangleStrip_of_mem_interior hq
  have hz : stripPoint p ∈ ball (0 : ℂ) 1 := by
    rw [Orientation.stripPoint_eq_stripMap, mem_ball_zero_iff]
    simpa [discChart] using norm_discChart_lt (r := 1) norm_one (w := p.1 + p.2 * Complex.I)
      (by simpa using hp.1)
  have hJ := hK _ hz
  obtain ⟨J, hJd⟩ : ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, J = fun _ => K (stripPoint p) :=
    ⟨_, rfl⟩
  rw [← hJd] at hJ
  have heq := chartEquation_interior hc hf hsmall hu hξ hp
  rw [← hJd] at heq
  have h := isLinearizedAt_chartRep_of_rectangleChart (J := J) hc hJ (hf.mono hI)
    (fun q hq => hsmall q (hI hq)) (hξ'.1.2.1.mono hT) hp heq
  have hJs : ∀ s : ℝ, J s = K (stripPoint p) := fun s => by rw [hJd]
  have hop : triangleOperator (triangleRep Φ K f) K ξ p = triangleWeight p •
      (Transverse.chartRep Φ J f).operator J ξ p := by
    rw [triangleOperator, if_pos (hT hp), Transverse.operator_chartRep Φ J f ξ (hT hp).1,
      potential_triangleRep]
    subst hJd
    rfl
  rw [hop, map_smul, frame_triangleRep_eq J, map_triangleRep_eq J]
  refine congrArg (triangleWeight p • ·) ?_
  have hC : ∀ (z : X) (w : Fin d → ℂ), familyInChart 𝓘(ℝ, Fin d → ℂ) K z (stripPoint p, w) =
      pathInChart 𝓘(ℝ, Fin d → ℂ) J z (p.1, w) := fun z w => by
    simp only [familyInChart, pathInChart, hJs]
    rfl
  simp only [StripRep.frameInChart, frame_triangleRep_eq J, hC, ← hJs p.1]
  rw [map_triangleRep_eq J]
  exact h

end Links5

end
