/-
Isotopic ideal triangulations of an oriented surface have the same faces.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.QuantumTrace.Bridge.SecondLift
import Canon.Lemmas.QuantumTrace.Components.Smooth
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.QuantumTrace.Isotopy.SameLift
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Isotopic ideal triangulations of an oriented surface have the same faces

An isotopy between two ideal triangulations (`Surface.IdealTriangulation.IsIsotopic`) is asked to
carry edges onto edges, and nothing is said of the faces: a triangulation is isotopic to its
mirror image, which has the same edges and lists the sides of every face in the opposite order.
When the two triangulations are smooth for one orientation of a connected surface, the faces
follow: the sides of corresponding faces correspond in their cyclic order.

The proof lifts both triangulations to the universal cover of the first one, where isotopic
triangulations have the same labels (`FareySet.label_eq_map_of_isIsotopic`) and where the faces
and the cyclic order of their sides can be read off the labels
(`FareySet.exists_homeomorph_faceMap_of_label_eq_map`).

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_image_faceSet_of_isIsotopic`: isotopic smooth ideal
  triangulations of a connected oriented surface are isotopic with their faces and with the cyclic
  order of the sides.
-/

open scoped Manifold ContDiff

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F F' E E' : Type*}

/-- Isotopic smooth ideal triangulations of a connected oriented surface are isotopic with their
faces, for faces indexed by initial segments of the integers. -/
theorem IsSmooth.exists_image_faceSet_of_isIsotopic_fin [ConnectedSpace S] {n n' : ℕ}
    {lam : IdealTriangulation S (Fin n) E} {lam' : IdealTriangulation S (Fin n') E'}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hlam' : lam'.IsSmooth (𝓡∂ 2) o) {σ : E ≃ E'}
    (hiso : lam.IsIsotopic lam' σ) :
    ∃ (τ : Fin n ≃ Fin n') (k : S ≃ₜ S), (Homeomorph.refl S).IsotopicB k ∧
      (∀ e, k '' lam.edgeSet e = lam'.edgeSet (σ e)) ∧
      (∀ f, k '' lam.faceSet f = lam'.faceSet (τ f)) ∧
      ∀ f, ∃ r, ∀ j, lam'.side (τ f) (j + r) = σ (lam.side f j) := by
  have : T2Space S := lam.t2Space
  have : LocallyCompactSpace S := lam.locallyCompactSpace
  have : LocallyConnectedSpace S := lam.locallyConnectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_marking_of_connected lam
  obtain ⟨G', C', X', _, _, _, _, _, _, p', cusp', T', π', hπ', hL'⟩ :=
    FareySet.IdealTriangulation.exists_marking_of_connected lam'
  have : LocallyPathConnectedSpace X :=
    T.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X' :=
    T'.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace
  have := T.isFareyAction
  obtain ⟨label₁, π₁, hT₁, hπ₁, hL₁⟩ :=
    T.exists_isLabelling_isCornerMap_hasFaceLifts hlam hπ hL T' hlam' hπ' hL'
  have hend : ∀ l : Filter X, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
      Filter.Tendsto p l (Filter.cocompact S) → ∃ c : C, l ≤ cusp c :=
    fun l hl hc ht => T.exists_le_cusp l hl ht hc
  have hlabel := FareySet.label_eq_map_of_isIsotopic T.isQuotientCoveringMap T.disjoint_cusp
    T.map_smul_cusp T.tendsto_cusp hend T.isLabelling hT₁ hπ hπ₁ hL hL₁ hiso
  obtain ⟨τ, r, k, -, hside, hk, hedge, hface⟩ :=
    FareySet.exists_homeomorph_faceMap_of_label_eq_map T.isQuotientCoveringMap T.disjoint_cusp
      T.map_smul_cusp hend T.isLabelling hπ hπ₁ hL hL₁ σ hlabel
  refine ⟨τ, k, hk, hedge, fun f => ?_, fun f => ⟨r f, hside f⟩⟩
  obtain ⟨ψ, hψ, -⟩ := hface f
  ext s
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨ψ x, (hψ x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨ψ.symm x, rfl⟩, by rw [hψ, ψ.apply_symm_apply]⟩

/-- **Isotopic ideal triangulations of an oriented surface have the same faces.**  Let two ideal
triangulations of a connected surface be smooth for one orientation of the surface, and let them
be isotopic, the edge `e` of the first corresponding to the edge `σ e` of the second.  Then there
are a bijection `τ` between their faces and a homeomorphism of the surface, isotopic to the
identity, which carries every edge and every face of the first triangulation onto the
corresponding one of the second, and the sides of corresponding faces correspond in their cyclic
order. -/
theorem IsSmooth.exists_image_faceSet_of_isIsotopic [ConnectedSpace S]
    {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S F' E'}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (hlam' : lam'.IsSmooth (𝓡∂ 2) o) {σ : E ≃ E'}
    (hiso : lam.IsIsotopic lam' σ) :
    ∃ (τ : F ≃ F') (k : S ≃ₜ S), (Homeomorph.refl S).IsotopicB k ∧
      (∀ e, k '' lam.edgeSet e = lam'.edgeSet (σ e)) ∧
      (∀ f, k '' lam.faceSet f = lam'.faceSet (τ f)) ∧
      ∀ f, ∃ r, ∀ j, lam'.side (τ f) (j + r) = σ (lam.side f j) := by
  have := lam.finite_faces
  have := lam'.finite_faces
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨n', ⟨ε'⟩⟩ := Finite.exists_equiv_fin F'
  have hiso' : (lam.reindexBoth ε.symm (Equiv.refl E)).IsIsotopic
      (lam'.reindexBoth ε'.symm (Equiv.refl E')) σ := by
    obtain ⟨h, hh, he⟩ := hiso
    exact ⟨h, hh, fun e => by simpa only [reindexBoth_edgeSet, Equiv.refl_apply] using he e⟩
  obtain ⟨τ, k, hk, hedge, hface, hside⟩ :=
    (hlam.reindexBoth ε.symm (Equiv.refl E)).exists_image_faceSet_of_isIsotopic_fin
      (hlam'.reindexBoth ε'.symm (Equiv.refl E')) hiso'
  have hset : ∀ f, (lam.reindexBoth ε.symm (Equiv.refl E)).faceSet f = lam.faceSet (ε.symm f) :=
    fun _ => rfl
  have hset' : ∀ f,
      (lam'.reindexBoth ε'.symm (Equiv.refl E')).faceSet f = lam'.faceSet (ε'.symm f) :=
    fun _ => rfl
  refine ⟨(ε.trans τ).trans ε'.symm, k, hk, fun e => ?_, fun f => ?_, fun f => ?_⟩
  · simpa only [reindexBoth_edgeSet, Equiv.refl_apply] using hedge e
  · have h := hface (ε f)
    rwa [hset, hset', ε.symm_apply_apply] at h
  · obtain ⟨r, hr⟩ := hside (ε f)
    refine ⟨r, fun j => ?_⟩
    have h := hr j
    rw [reindexBoth_side, reindexBoth_side, ε.symm_apply_apply] at h
    exact h

end IdealTriangulation

end Surface
