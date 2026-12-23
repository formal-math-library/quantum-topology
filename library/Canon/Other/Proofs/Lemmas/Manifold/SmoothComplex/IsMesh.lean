import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Basic

/-!
# Meshes

A mesh in a 3-manifold is a smooth complex whose map is smooth near the whole space of the complex.
So a smooth function on the manifold has with it a differential on each face, and where the space
is in a larger vector space it extends to a smooth function there.

## Main definitions

* `Canon.IsMesh`
* `Canon.IsSmoothNear`: a function on the vector space that is smooth near the space of a complex.

## Main results

* `Canon.IsMesh.isSmoothNear`, `Canon.IsSmoothNear.exists_contDiff`: smooth functions read on the
  complex extend.
* `Canon.isMesh_id`: a finite complex of space is a mesh.
-/

open Set Filter Geometry
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : SimplicialComplex ℝ E} {φ : E → M}

/-- A finite complex with a map into a 3-manifold which is injective on its space, smooth near it,
and on each face has injective differential along the face. -/
structure IsMesh (K : SimplicialComplex ℝ E) (φ : E → M) : Prop where
  /-- The complex is finite. -/
  finite : K.faces.Finite
  /-- The map is injective on the space. -/
  injOn : InjOn φ K.space
  /-- The map is smooth near the space. -/
  contMDiffOn : ∃ U, IsOpen U ∧ K.space ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ φ U
  /-- The differential is injective along each face. -/
  injective_mfderiv : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
    ∀ w ∈ vectorSpan ℝ (s : Set E), mfderiv 𝓘(ℝ, E) (𝓡 3) φ x w = 0 → w = 0

/-- A function is smooth on a neighbourhood of the space of a complex. -/
def IsSmoothNear (K : SimplicialComplex ℝ E) (f : E → ℝ) : Prop :=
  ∃ U, IsOpen U ∧ K.space ⊆ U ∧ ContDiffOn ℝ ∞ f U

namespace IsSmoothNear

variable {f : E → ℝ}

/-- A smooth function is smooth near every space. -/
theorem of_contDiff (hf : ContDiff ℝ ∞ f) : IsSmoothNear K f :=
  ⟨univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩

/-- It is smooth at each point of the space. -/
theorem contDiffAt (hf : IsSmoothNear K f) {x : E} (hx : x ∈ K.space) : ContDiffAt ℝ ∞ f x :=
  let ⟨_, hU, hKU, hd⟩ := hf
  hd.contDiffAt (hU.mem_nhds (hKU hx))

/-- It is continuous at each point of the space. -/
theorem continuousAt (hf : IsSmoothNear K f) {x : E} (hx : x ∈ K.space) : ContinuousAt f x :=
  (hf.contDiffAt hx).continuousAt

/-- It is continuous on the space. -/
theorem continuousOn (hf : IsSmoothNear K f) : ContinuousOn f K.space :=
  fun _ hx => (hf.continuousAt hx).continuousWithinAt

/-- Near a compact part of the space it agrees with a smooth function. -/
theorem exists_contDiff_of_isCompact [FiniteDimensional ℝ E] (hf : IsSmoothNear K f) {C : Set E}
    (hC : IsCompact C) (hCK : C ⊆ K.space) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝ˢ C] f := by
  obtain ⟨U, hU, hKU, hd⟩ := hf
  obtain ⟨χ, hχ, hχ1, -, hχU⟩ := exists_contDiff_bump hC hU (hCK.trans hKU)
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.2 fun x => ?_,
    hχ1.mono fun x hx => by simp [hx]⟩
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hd.contDiffAt (hU.mem_nhds hx))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hχU h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- Near the space of a finite complex it agrees with a smooth function. -/
theorem exists_contDiff [FiniteDimensional ℝ E] (hf : IsSmoothNear K f) (hK : K.faces.Finite) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝ˢ K.space] f :=
  hf.exists_contDiff_of_isCompact
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) subset_rfl

end IsSmoothNear

namespace IsMesh

/-- A mesh is a smooth complex. -/
theorem isSmoothComplex (hK : IsMesh K φ) : IsSmoothComplex K φ := by
  obtain ⟨U, hU, hKU, hφ⟩ := hK.contMDiffOn
  exact ⟨hK.finite, hK.injOn, fun s hs => ⟨φ, U, hU, (K.convexHull_subset_space hs).trans hKU,
    hφ, fun _ _ => rfl, hK.injective_mfderiv s hs⟩⟩

/-- A smooth function read on the complex is smooth near its space. -/
theorem isSmoothNear (hK : IsMesh K φ) {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothNear K (f ∘ φ) :=
  let ⟨U, hU, hKU, hφ⟩ := hK.contMDiffOn
  ⟨U, hU, hKU, contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hφ)⟩

end IsMesh

/-- A finite complex of space is a mesh. -/
theorem isMesh_id {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite) :
    IsMesh K id where
  finite := hK
  injOn := injOn_id _
  contMDiffOn := ⟨univ, isOpen_univ, subset_univ _, contMDiffOn_id⟩
  injective_mfderiv s _ x _ w _ h := by
    rw [mfderiv_id] at h
    exact h

end Canon
