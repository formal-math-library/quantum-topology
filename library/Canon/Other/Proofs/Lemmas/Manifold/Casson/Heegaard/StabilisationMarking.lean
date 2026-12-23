import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.HandleTorus
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Markings
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.UpperSection
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationNumber

/-!
# Markings of a stabilisation

A Heegaard splitting and a stabilisation of it have markings whose words, after a rotation of the
pairs of the new ones, differ by the stabilisation of word families. So in a homology sphere the
two intersection numbers differ by a sign.

## Main results

* `Canon.CassonHeegaard.IsStabilisation.exists_marking_stabilise`
* `Canon.CassonHeegaard.IsStabilisation.exists_intersectionNumber_eq_neg`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval commutatorElement

namespace Canon.CassonHeegaard

open StabilisedModel

section

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {g : ℕ} {U V U' V' : Set M}

/-- A splitting and its stabilisation have markings whose words stabilise after a rotation of the
pairs of the new one. -/
theorem IsStabilisation.exists_marking_stabilise (hs : IsStabilisation U V U' V')
    (o : ManifoldOrientation (𝓡 3) M) (h : IsHeegaardSplitting g U V)
    (h' : IsHeegaardSplitting (g + 1) U' V') :
    ∃ (m : HeegaardMarking o g U V) (m' : HeegaardMarking o (g + 1) U' V'),
      m'.leftWord ∘ Prod.map (finRotate (g + 1)) id = stabiliseLeft m.leftWord ∧
      m'.rightWord ∘ Prod.map (finRotate (g + 1)) id = stabiliseRight m.rightWord := by
  obtain ⟨φ, hφ⟩ := hs.exists_isHandleChart o
  obtain ⟨e, he, hez, hcov, hend, hf, hpos⟩ := hφ.exists_handleTorus h'
  have hgood : ∀ x : ↥(U' ∩ V'), x ∉ e '' {z | (z, (0 : ℝ)) ∈ farTorus} →
      ∀ v, φ v = (x : M) → v ∉ unknottedHandle ∧ v ∉ footStrip := by
    intro x hx v hv
    obtain ⟨z, hz, rfl⟩ := surface_subset_image_torusMap (hφ.mem_surface_iff.1 (hv ▸ x.2))
    exact ⟨fun hK => hx (hcov x ⟨_, hK, hv⟩), torusMap_notMem_footStrip hz fun hfar =>
      hx ⟨z, hfar, Subtype.ext ((hez z hz).trans hv)⟩⟩
  refine hφ.exists_markings h h' he hcov hend hpos (fun p q hp hq => ?_) fun x x' hxx' hx => ?_
  · obtain ⟨⟨hpφ, hqφ⟩, hpi, hqi, hpq, hax⟩ := hφ.crossing_torusCircles hez hp hq
    exact ⟨hpφ, hqφ,
      hasCrossing_of_isPositiveAt p q hf hpos (by simp [torusChart, torusBase]) hax hpi hqi hpq,
      hφ.map_torusCircle_right hez hp, hφ.map_torusCircle_left hez hq⟩
  · obtain ⟨j, hj⟩ := hφ.exists_upperHom h.isClosed_right x x' hxx' (hgood x hx)
    exact ⟨j, fun c c' hcc hc => hj c c' hcc fun t => hgood (c t) (hc t)⟩

end

/-- In a homology sphere a splitting and its stabilisation have markings whose intersection
numbers differ by a sign. -/
theorem IsStabilisation.exists_intersectionNumber_eq_neg {M : OrientedHomologySphere} {g : ℕ}
    {U V U' V' : Set M.carrier} (hs : IsStabilisation U V U' V')
    (h : IsHeegaardSplitting g U V) (h' : IsHeegaardSplitting (g + 1) U' V') :
    ∃ (m : HeegaardMarking M.orientation g U V)
      (m' : HeegaardMarking M.orientation (g + 1) U' V'),
      intersectionNumber m'.leftWord m'.rightWord =
        -intersectionNumber m.leftWord m.rightWord := by
  have := M.isIntegralHomologySphere.connectedSpace
  obtain ⟨m, m', hl, hr⟩ := hs.exists_marking_stabilise M.orientation h h'
  refine ⟨m, m', ?_⟩
  have hrot : intersectionNumber (m'.leftWord ∘ Prod.map (finRotate (g + 1)) id)
      (m'.rightWord ∘ Prod.map (finRotate (g + 1)) id) =
      intersectionNumber m'.leftWord m'.rightWord := by
    simpa [Function.comp_def] using intersectionNumber_changeMarking (wV := m'.rightWord)
      m'.lift_leftWord_orientableWord
      (FreeGroup.freeGroupCongr ((finRotate (g + 1)).prodCongr (Equiv.refl (Fin 2))))
      (c := ⁅FreeGroup.of ((0 : Fin (g + 1)), (0 : Fin 2)), FreeGroup.of (0, 1)⁆⁻¹)
      (by rw [inv_inv]; exact SurfaceWord.map_finRotate_orientableWord g)
  rw [← hrot, hl, hr, m.isSplittingPair.intersectionNumber_stabilise]

end Canon.CassonHeegaard

end
