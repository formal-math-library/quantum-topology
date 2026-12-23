/-
The frame of a holomorphic rectangle in a chart family.
-/
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.EdgeBound
import Canon.Lemmas.Links5.Proofs.RegularRectangle.ChartEnds
import Canon.Lemmas.Links5.Proofs.RegularRectangle.RectangleField

/-!
# The frame of a rectangle in a chart family

A holomorphic rectangle that is a decaying section of a chart family has a frame: the derivative of
the chart in the fibre.  Its operator is that of two fields on the strip with two punctures.

## Main results

* `Links5.isRectangleFrame_triangleRep`: the frame.
* `Links5.isStripField_triangleRep`: the two fields.
-/

open Set Metric HeegaardFloer
open FloerAnalysis hiding rectangleStrip triangleStrip
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Punctured (puncturedStrip moveTime cornerFactor)
open FloerAnalysis.Transverse (endMap)
open FarFloer.ContactIndependence FarFloer.Signs
open Published5 (rectangleStrip)
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R R' : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {f : ℝ × ℝ → Fin d → ℂ}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The structures of a rectangle have limits at its four ends. -/
def SettlesAtEnds (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ) : Prop :=
  SettlesAt K id (-1) ∧ SettlesAt K id 1 ∧
    ∀ c ∈ ({0, h} : Set ℝ), SettlesAt K (Published5.vertexPoint c) (-1)

variable (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
  (hf : f ∈ Published5.rectangleSections d h)
  (hsmall : ∀ p ∈ rectangleStrip h, ‖f p‖ < ρ)
  (hab : Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ) univ ρ R'
    (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
  (hu : IsHolomorphicRectangle Ta Tb Tc Td h K (diskExtension u))
  (hξ : ∀ p ∈ rectangleStrip h, stripForm u p = Φ (p, f p))
  (hK : SettlesAtEnds K h)
include hc hf hsmall hab hu hξ hK

/-- **The four ends** of the representative of the section. -/
theorem ends_triangleRep :
    ((triangleRep Φ K f).HasEnd x (-1) ∧ StructuresConverge h Φ K f id (-1)) ∧
    ((Published5.vertexRep (triangleRep Φ K f) K 0).HasEnd y (-1) ∧
      StructuresConverge h Φ K f (Published5.vertexPoint 0) (-1)) ∧
    ((Published5.vertexRep (triangleRep Φ K f) K h).HasEnd z (-1) ∧
      StructuresConverge h Φ K f (Published5.vertexPoint h) (-1)) ∧
    ((triangleRep Φ K f).HasEnd v 1 ∧ StructuresConverge h Φ K f id 1) := by
  have hs := mem_rectangleSections_iff.1 hf
  have heq := fun p hp => chartEquation_of_section hc hf.1.2.1 hsmall hu hξ hab (p := p) hp
  have hp : ∀ c ∈ ({0, h} : Finset ℝ), EndLimit (f ∘ Published5.vertexPoint c) (fun _ => 0) (-1) :=
    fun c hc => vertexPoint_eq_puncturePoint c ▸ hs.endLimit_puncture c hc
  have h₁ := hasEnd_strip hc hsmall heq (k := 0) (.inl ⟨rfl, rfl⟩) (hs.endLimit (-1)) hK.1
  have h₂ := hasEnd_vertex hc hsmall heq (k := 1) (.inl ⟨rfl, rfl⟩) hf.1.2.1 (hp 0 (by simp))
    (hK.2.2 0 (by simp))
  have h₃ := hasEnd_vertex hc hsmall heq (k := 2) (.inr ⟨rfl, rfl⟩) hf.1.2.1 (hp h (by simp))
    (hK.2.2 h (by simp))
  have h₄ := hasEnd_strip hc hsmall heq (k := 3) (.inr ⟨rfl, rfl⟩) (hs.endLimit 1) hK.2.1
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- **The frame.** -/
theorem isRectangleFrame_triangleRep
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => K z) :
    Published5.IsRectangleFrame (triangleRep Φ K f) K h Ta Tb Tc Td x y z v u := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_triangleRep hc hf hsmall hab hu hξ hK
  have hV : ∀ p ∈ rectangleStrip h, (p, f p) ∈ V := fun p hp =>
    hc.subset_source ⟨hp, mem_ball_zero_iff.2 (hsmall p hp)⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, contMDiffOn_frame_triangleRep hc hf.1.2.1 hsmall,
    contDiffOn_potential_triangleRep hf.1.2.1 hsmall hab, fun t => ⟨?_, fun ht => ?_,
      fun ht ht' => ?_, fun ht => ?_⟩, ⟨e₁.1, e₂.1, e₃.1, e₄.1⟩,
    Published5.isRectangleLinearization_iff.2
      (isTriangleLinearization_of_section hc hf.1.2.1 hsmall hu hξ hJ)⟩
  · rw [map_triangleRep, ← hξ p hp, Orientation.stripPoint_eq_stripMap]
    rfl
  · have hi := hc.isInvertible _ (hV p hp)
    exact ⟨ContinuousLinearMap.ext fun v => hi.self_apply_inverse v,
      ContinuousLinearMap.ext fun v => hi.inverse_apply_self v⟩
  · have hp : ((1 : ℝ), t) ∈ rectangleStrip h := ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, by simp⟩
    exact fibreDeriv_image_realVectors hc hp (hsmall _ hp) (hf.2 t).2 (hc.edge_one t)
  · have hp : ((0 : ℝ), t) ∈ rectangleStrip h := ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by
      simp [ht.ne, (ht.trans hc.height_pos).ne]⟩
    exact fibreDeriv_image_realVectors hc hp (hsmall _ hp) (hf.2 t).1 (hc.edge_lower t ht)
  · have hp : ((0 : ℝ), t) ∈ rectangleStrip h := ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by
      simp [ht.ne', ht'.ne]⟩
    exact fibreDeriv_image_realVectors hc hp (hsmall _ hp) (hf.2 t).1 (hc.edge_middle t ht ht')
  · have hp : ((0 : ℝ), t) ∈ rectangleStrip h := ⟨⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩, by
      simp [ht.ne', (hc.height_pos.trans ht).ne']⟩
    exact fibreDeriv_image_realVectors hc hp (hsmall _ hp) (hf.2 t).1 (hc.edge_upper t ht)

/-- **The two fields.** -/
theorem isStripField_triangleRep :
    IsStripField ({0, h} : Finset ℝ) (frameStructure (triangleRep Φ K f) K)
      (triangleRep Φ K f).potential := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := ends_triangleRep hc hf hsmall hab hu hξ hK
  have e := rectangleStrip_eq_puncturedStrip h
  have hlead : ∀ q, frameStructure (triangleRep Φ K f) K q =
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, f q) :=
    frameStructure_triangleRep
  have hreal := (mem_rectangleSections_iff.1 hf).edge
  have hA : ContDiffOn ℝ ∞ (frameStructure (triangleRep Φ K f) K) (rectangleStrip h) :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk ((contDiffOn_const
      (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk hf.1.2.1)) fun q hq =>
        ⟨e ▸ hq, mem_univ _, mem_ball_zero_iff.2 (hsmall q hq)⟩).congr fun q _ => hlead q
  have hB := contDiffOn_potential_triangleRep hf.1.2.1 hsmall hab
  have hstr : ∀ σ : ℤˣ, ∃ z, (triangleRep Φ K f).HasEnd z σ ∧ StructuresConverge h Φ K f id σ :=
    fun σ => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [⟨_, e₄⟩, ⟨_, e₁⟩]
  have hvert : ∀ c ∈ ({0, h} : Finset ℝ), ∃ z,
      (Published5.vertexRep (triangleRep Φ K f) K c).HasEnd z (-1) ∧
        StructuresConverge h Φ K f (Published5.vertexPoint c) (-1) := fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact ⟨_, e₂⟩
    · obtain rfl := Finset.mem_singleton.1 hc
      exact ⟨_, e₃⟩
  have hlim : ∀ {g : ℝ × ℝ → ℝ × ℝ} {σ : ℤˣ}, StructuresConverge h Φ K f g σ →
      ∃ a, EndLimit (frameStructure (triangleRep Φ K f) K ∘ g) a σ ∧ ∀ s, s = 0 ∨ s = 1 → ∀ v,
        TorusChart.coordIm d v = 0 → TorusChart.coordIm d (a s v) = 0 → v = 0 := by
    rintro g σ ⟨a, ha, hedge⟩
    refine ⟨a, ha, fun s hs w hw hAw => ?_⟩
    obtain ⟨p, hp, he, hA⟩ := hedge s hs
    refine hab.totallyReal p (e ▸ hp) he ((0 : EuclideanSpace ℝ (Fin 0)), 0)
      ⟨mem_univ _, mem_ball_self hc.radius_pos⟩ (fun k => rfl) w (fun k => congrFun hw k)
      fun k => ?_
    simp only [triangleLead, trianglePoint, ← Orientation.stripPoint_eq_stripMap]
    exact congrFun (hA ▸ hAw) k
  refine ⟨e ▸ hA, e ▸ hB, fun q hq w => ?_, exists_edge_bound (e ▸ hA).continuousOn
    (fun q hq he w hw hAw => ?_) (fun σ => ?_) (fun c hc => ?_), fun σ => ?_, fun c hc => ?_⟩
  · rw [hlead]
    exact hab.sq_lead q hq ((0 : EuclideanSpace ℝ (Fin 0)), f q)
      ⟨mem_univ _, mem_ball_zero_iff.2 (hsmall q (e ▸ hq))⟩ w
  · rw [hlead] at hAw
    exact hab.totallyReal q hq he ((0 : EuclideanSpace ℝ (Fin 0)), f q)
      ⟨mem_univ _, mem_ball_zero_iff.2 (hsmall q (e ▸ hq))⟩ (hreal q he) w
      (fun k => congrFun hw k) fun k => congrFun hAw k
  · exact hlim (hstr σ).choose_spec.2
  · exact vertexPoint_eq_puncturePoint c ▸ hlim (hvert c hc).choose_spec.2
  · obtain ⟨_, hend, a, ha, -⟩ := hstr σ
    obtain ⟨T, -, -, -, hbA, -⟩ := ha.exists_bounds
    obtain ⟨T', hbB⟩ := exists_hasBoundedDerivs_of_hasEnd hend
      (hB.mono (Published5.endRegion_subset_rectangleStrip σ))
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hbA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hbB⟩
  · obtain ⟨_, hend, a, ha, -⟩ := hvert c hc
    obtain ⟨T, -, -, -, hbA, -⟩ := ha.exists_bounds
    rw [vertexPoint_eq_puncturePoint] at hbA
    obtain ⟨N, hNA, hNB, hN0⟩ := ((eventually_contDiffOn_puncture (e ▸ hA) c).and
      ((eventually_contDiffOn_puncture (e ▸ hB) c).and (Filter.eventually_ge_atTop 0))).exists
    have hpot : (Published5.vertexRep (triangleRep Φ K f) K c).potential =
        cornerField (frameStructure (triangleRep Φ K f) K ∘ moveTime (-c))
          ((triangleRep Φ K f).potential ∘ moveTime (-c)) := by
      funext q
      show (ContinuousLinearMap.comp (scaleBy _ (frameStructure _ _ (Published5.vertexPoint c q)))
        ((triangleRep Φ K f).potential (Published5.vertexPoint c q))) = _
      rw [vertexPoint_eq_puncturePoint]
      rfl
    have hP : ContDiffOn ℝ ∞ (Published5.vertexRep (triangleRep Φ K f) K c).potential
        (Orientation.endRegion (-1) N) := by
      have hk := contDiffOn_cornerDerivative.mono fun q (hq : q ∈ Orientation.endRegion (-1) N) =>
        show q.2 < 0 by have := hq.2; simp at this; linarith
      refine contDiffOn_clm_apply.2 fun w => ?_
      have hPc := hNB.clm_apply (contDiffOn_const (c := w))
      refine (((Complex.reCLM.contDiff.comp_contDiffOn hk).smul hPc).sub
        ((Complex.imCLM.contDiff.comp_contDiffOn hk).smul (hNA.clm_apply hPc))).congr fun q _ => ?_
      rw [hpot, cornerField, scaleBy_conj, ContinuousLinearMap.comp_apply,
        Punctured.cornerFactor_apply]
      rfl
    obtain ⟨T', hbB⟩ := exists_hasBoundedDerivs_of_hasEnd hend hP
    rw [hpot] at hbB
    exact ⟨max T T', Transverse.hasBoundedDerivs_mono (le_max_left _ _) hbA,
      Transverse.hasBoundedDerivs_mono (le_max_right _ _) hbB⟩

end Links5

end
