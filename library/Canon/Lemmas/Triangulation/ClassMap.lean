/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Simplices of class `C¹` under local diffeomorphisms

A triangulation whose simplices are the images under local diffeomorphisms of simplices of
triangulations of class `C¹`, along injective maps of the vertices, is of class `C¹`.

## Main results

* `TriangulationB.IsOfClass.exists_extension_image`
-/

open Set AbstractSimplicialComplex Filter
open scoped Manifold Topology

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {T : TriangulationB M} {T' : TriangulationB N}

/-- The image of a simplex of a triangulation of class `C¹` under a local diffeomorphism meets the
condition of being of class `C¹`. -/
theorem IsOfClass.exists_extension_image (hT : T.IsOfClass I 1) {f : M → N}
    {n : WithTop ℕ∞} (hf : IsLocalDiffeomorph I I n f) (hn : 1 ≤ n)
    {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : Function.Injective ι)
    (happly : ∀ (y : T.complex.stdRealization) (y' : T'.complex.stdRealization),
      (∀ v, (y' : Fin T'.numVertices → ℝ) (ι v) = (y : Fin T.numVertices → ℝ) v) →
        T'.toHomeomorph y' = f (T.toHomeomorph y))
    {t : Finset (Fin T.numVertices)} (ht : t ∈ T.complex.faces) :
    ∃ g : (Fin T'.numVertices → ℝ) → N,
      (∀ y : T'.complex.stdRealization,
        (y : Fin T'.numVertices → ℝ) ∈ closedFace (t.image ι) → g y = T'.toHomeomorph y) ∧
      ContMDiffOn 𝓘(ℝ, Fin T'.numVertices → ℝ) I 1 g (closedFace (t.image ι)) ∧
      ∀ y ∈ closedFace (t.image ι), ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T'.numVertices → ℝ) I g (closedFace (t.image ι)) y L →
        ∀ v : Fin T'.numVertices → ℝ,
          (∀ i, i ∉ t.image ι → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  classical
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 t ht
  -- the restriction of the coordinates to the vertices of `T`, and their extension by zero
  let p : (Fin T'.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun v => ContinuousLinearMap.proj (ι v)
  let e : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T'.numVertices → ℝ) :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ fun v => Pi.single (ι v) 1)
  have he : ∀ z v, e z (ι v) = z v := fun z v => by
    simp [e, Fintype.linearCombination_apply, Finset.sum_apply, Pi.single_apply, hι.eq_iff]
  have he0 : ∀ z i, (∀ v, ι v ≠ i) → e z i = 0 := fun z i hi => by
    simp [e, Fintype.linearCombination_apply, Finset.sum_apply, fun v => (hi v).symm]
  have hsumT : ∀ w : Fin T'.numVertices → ℝ, (∀ i, i ∉ t.image ι → w i = 0) →
      ∑ v, w (ι v) = ∑ i, w i := fun w hw =>
    Finset.sum_of_injOn ι hι.injOn (fun _ _ => Finset.mem_univ _) (fun i _ hi => hw i fun h => by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h
      exact hi ⟨v, Finset.mem_coe.2 (Finset.mem_univ v), rfl⟩) fun _ _ => rfl
  have hp : ∀ y ∈ closedFace (t.image ι), p y ∈ closedFace t := fun y hy =>
    ⟨⟨fun v => hy.1.1 (ι v), (hsumT y hy.2).trans hy.1.2⟩, fun v hv => hy.2 _ fun h => hv (by
      obtain ⟨v', hv', hvv'⟩ := Finset.mem_image.1 h
      rwa [← hι hvv'])⟩
  have hep : ∀ w : Fin T'.numVertices → ℝ, (∀ i, i ∉ t.image ι → w i = 0) → e (p w) = w :=
    fun w hw => funext fun i => by
      by_cases hi : ∃ v, ι v = i
      · obtain ⟨v, rfl⟩ := hi
        exact he _ v
      · rw [he0 _ i fun v hv => hi ⟨v, hv⟩, hw i fun h => by
          obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
          exact hi ⟨v, hv⟩]
  have hmem : ∀ z ∈ closedFace t, e z ∈ closedFace (t.image ι) := fun z hz => by
    have h0 : ∀ i, i ∉ t.image ι → e z i = 0 := fun i hi => by
      by_cases h : ∃ v, ι v = i
      · obtain ⟨v, rfl⟩ := h
        rw [he]
        exact hz.2 v fun hv => hi (Finset.mem_image_of_mem ι hv)
      · exact he0 _ i fun v hv => h ⟨v, hv⟩
    refine ⟨⟨fun i => ?_, ?_⟩, h0⟩
    · by_cases h : ∃ v, ι v = i
      · obtain ⟨v, rfl⟩ := h
        exact (he z v).symm ▸ hz.1.1 v
      · exact (he0 _ i fun v hv => h ⟨v, hv⟩).ge
    · rw [← hsumT _ h0]
      simpa only [he] using hz.1.2
  refine ⟨f ∘ g ∘ p, fun y hy => ?_, (hf.contMDiff.of_le hn).comp_contMDiffOn
    (hgc.comp p.contMDiff.contMDiffOn hp), fun y hy L hL v hv hv0 hLv => ?_⟩
  · have hy' : p y ∈ T.complex.stdRealization :=
      closedFace_subset_realization T.complex ht (hp _ hy)
    rw [Function.comp_apply, Function.comp_apply, hg ⟨_, hy'⟩ (hp _ hy)]
    exact (happly ⟨_, hy'⟩ y fun _ => rfl).symm
  -- a local inverse of `f` recovers `g` from its image
  have hy0 : p y ∈ closedFace t := hp y hy
  set ψ := (hf (g (p y))).localInverse with hψ
  have hfst : (f ∘ g ∘ p) (e (p y)) = f (g (p y)) := by
    rw [Function.comp_apply, Function.comp_apply, hep y hy.2]
  have hL' : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ((f ∘ g ∘ p) ∘ e) (closedFace t)
      (p y) (L.comp e) :=
    HasMFDerivWithinAt.comp (p y) (g := f ∘ g ∘ p) (by rwa [hep y hy.2])
      e.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      (show closedFace t ⊆ e ⁻¹' closedFace (t.image ι) from hmem)
  have hψd : MDifferentiableAt I I ψ (((f ∘ g ∘ p) ∘ e) (p y)) := by
    rw [Function.comp_apply (f := f ∘ g ∘ p), hfst]
    exact ((hf (g (p y))).contmdiffOn_localInverse.contMDiffAt
      ((hf (g (p y))).localInverse_open_source.mem_nhds
        (hf (g (p y))).localInverse_mem_source)).mdifferentiableAt
        (zero_lt_one.trans_le hn).ne'
  have hpe : ∀ z, p (e z) = z := fun z => funext fun v => he z v
  have hψg : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace t) (p y)
      ((mfderiv I I ψ (((f ∘ g ∘ p) ∘ e) (p y))).comp (L.comp e)) := by
    refine (hψd.hasMFDerivAt.comp_hasMFDerivWithinAt (p y) hL').congr_of_eventuallyEq ?_ ?_
    · have hsrc : ∀ᶠ z in 𝓝[closedFace t] (p y), g z ∈ ψ.target :=
        (hgc.continuousOn (p y) hy0).eventually_mem
          ((hf (g (p y))).localInverse.open_target.mem_nhds
            (hf (g (p y))).localInverse_mem_target)
      filter_upwards [hsrc] with z hz
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, hpe]
      exact ((hf (g (p y))).localInverse_left_inv hz).symm
    · rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, hpe]
      exact ((hf (g (p y))).localInverse_left_inv (hf (g (p y))).localInverse_mem_target).symm
  have hv' := hinj (p y) hy0 _ hψg (p v)
    (fun i hi => hv _ fun h => hi (by
      obtain ⟨i', hi', hii'⟩ := Finset.mem_image.1 h
      rwa [← hι hii']))
    ((hsumT v hv).trans hv0) (by
      show mfderiv I I ψ (((f ∘ g ∘ p) ∘ e) (p y)) (L (e (p v))) = 0
      rw [hep v hv, hLv]
      exact map_zero _)
  rw [← hep v hv, hv', map_zero]

end TriangulationB
