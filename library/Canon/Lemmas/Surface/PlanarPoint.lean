/-
Points of a topological space that have a neighbourhood homeomorphic to an open subset of the
plane.
-/
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Planar points

A point of a topological space is *planar* when it has an open neighbourhood homeomorphic to an
open subset of the plane `EuclideanSpace ℝ (Fin 2)`.  In a surface with boundary the planar
points are the interior points, so the boundary is the set of points that are not planar; this
describes the boundary of a surface in terms of its topology alone.

## Main statements

* `Surface.IsPlanarAt`: the predicate.
* `Surface.isPlanarAt_homeomorph_iff`, `Surface.nonplanarHomeomorph`: homeomorphisms preserve
  planar points, and restrict to homeomorphisms between the sets of points that are not planar.
* `Surface.IsPlanarAt.mem_nhds_of_subtype`: a subset that is planar at a point where the ambient
  space is planar is a neighbourhood of that point (invariance of domain).
* `Surface.not_isPlanarAt_of_mem_closure_compl`: a subset is not planar at a planar point of the
  ambient space that lies in the closure of its complement.
-/

open Topology Set

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The point `x` has an open neighbourhood homeomorphic to an open subset of the plane: it lies
in the source of a partial homeomorphism into `EuclideanSpace ℝ (Fin 2)` with open source and
open target. -/
def IsPlanarAt (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ e.source

/-- An open embedding preserves planar points. -/
theorem IsPlanarAt.map {f : X → Y} (hf : IsOpenEmbedding f) {x : X} (hx : IsPlanarAt x) :
    IsPlanarAt (f x) := by
  obtain ⟨e, he⟩ := hx
  have : Nonempty X := ⟨x⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).symm.trans e, ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_range_self, mem_preimage,
    true_and]
  rwa [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- An open embedding reflects planar points. -/
theorem IsPlanarAt.comap {f : X → Y} (hf : IsOpenEmbedding f) {x : X} (hx : IsPlanarAt (f x)) :
    IsPlanarAt x := by
  obtain ⟨e, he⟩ := hx
  have : Nonempty X := ⟨x⟩
  refine ⟨(hf.toOpenPartialHomeomorph f).trans e, ?_⟩
  simpa using he

/-- Under an open embedding a point is planar exactly when its image is. -/
theorem isPlanarAt_iff_of_isOpenEmbedding {f : X → Y} (hf : IsOpenEmbedding f) {x : X} :
    IsPlanarAt (f x) ↔ IsPlanarAt x :=
  ⟨IsPlanarAt.comap hf, IsPlanarAt.map hf⟩

/-- A homeomorphism preserves and reflects planar points. -/
theorem isPlanarAt_homeomorph_iff (e : X ≃ₜ Y) {x : X} : IsPlanarAt (e x) ↔ IsPlanarAt x :=
  isPlanarAt_iff_of_isOpenEmbedding e.isOpenEmbedding

/-- Every point of the plane is planar. -/
theorem isPlanarAt_euclideanSpace (v : EuclideanSpace ℝ (Fin 2)) : IsPlanarAt v :=
  ⟨OpenPartialHomeomorph.refl _, mem_univ v⟩

/-- A point of an open subset is planar in the subset exactly when it is planar in the whole
space. -/
theorem isPlanarAt_subtype_iff {s : Set Y} (hs : IsOpen s) {x : s} :
    IsPlanarAt (x : Y) ↔ IsPlanarAt x :=
  isPlanarAt_iff_of_isOpenEmbedding hs.isOpenEmbedding_subtypeVal

/-- A planar point of the ambient space that is an interior point of a subset is a planar point
of the subset. -/
theorem IsPlanarAt.of_mem_interior {A : Set Y} {a : Y} (ha : a ∈ interior A)
    (h : IsPlanarAt a) : IsPlanarAt (⟨a, interior_subset ha⟩ : A) := by
  have h1 : IsPlanarAt (⟨a, ha⟩ : interior A) := (isPlanarAt_subtype_iff isOpen_interior).1 h
  have hemb : IsOpenEmbedding (inclusion (interior_subset : interior A ⊆ A)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    exact isOpen_interior.preimage continuous_subtype_val
  exact h1.map hemb

/-- A homeomorphism restricts to a homeomorphism between the sets of points that are not
planar. -/
def nonplanarHomeomorph (e : X ≃ₜ Y) : {x : X // ¬ IsPlanarAt x} ≃ₜ {y : Y // ¬ IsPlanarAt y} :=
  e.subtype fun _ => not_congr (isPlanarAt_homeomorph_iff e).symm

/-- If a point `a` of a subset `A` is planar both in the ambient space and in `A` with the
subspace topology, then `A` is a neighbourhood of `a`.  This rests on invariance of domain in
the plane. -/
theorem IsPlanarAt.mem_nhds_of_subtype {A : Set Y} {a : Y} (ha : a ∈ A) (hY : IsPlanarAt a)
    (hA : IsPlanarAt (⟨a, ha⟩ : A)) : A ∈ 𝓝 a := by
  obtain ⟨φ, hφ⟩ := hY
  obtain ⟨ψ, hψ⟩ := hA
  set V : Set (EuclideanSpace ℝ (Fin 2)) :=
    ψ.target ∩ ψ.symm ⁻¹' (Subtype.val ⁻¹' φ.source) with hV
  have hVo : IsOpen V :=
    ψ.isOpen_inter_preimage_symm (φ.open_source.preimage continuous_subtype_val)
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => φ ((ψ.symm v : A) : Y) with hf
  have hfc : ContinuousOn f V := by
    have h1 : ContinuousOn (fun v => ((ψ.symm v : A) : Y)) V :=
      continuous_subtype_val.comp_continuousOn (ψ.continuousOn_symm.mono inter_subset_left)
    exact φ.continuousOn.comp h1 (fun v hv => hv.2)
  have hfi : InjOn f V := by
    intro v hv w hw hvw
    have h1 : ((ψ.symm v : A) : Y) = ((ψ.symm w : A) : Y) := φ.injOn hv.2 hw.2 hvw
    exact ψ.symm.injOn hv.1 hw.1 (Subtype.ext h1)
  have hopen : IsOpen (f '' V) :=
    isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin hVo hfc hfi
  have hsub : f '' V ⊆ φ.target := by
    rintro _ ⟨v, hv, rfl⟩
    exact φ.map_source hv.2
  have hopen' : IsOpen (φ.symm '' (f '' V)) := φ.isOpen_image_symm_of_subset_target hopen hsub
  have hA' : φ.symm '' (f '' V) ⊆ A := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have : φ.symm (f v) = ((ψ.symm v : A) : Y) := φ.left_inv hv.2
    rw [this]
    exact (ψ.symm v).2
  have hmem : a ∈ φ.symm '' (f '' V) := by
    refine ⟨f (ψ ⟨a, ha⟩), ⟨ψ ⟨a, ha⟩, ⟨ψ.map_source hψ, ?_⟩, rfl⟩, ?_⟩
    · simp only [mem_preimage, ψ.left_inv hψ]
      exact hφ
    · simp only [hf, ψ.left_inv hψ]
      exact φ.left_inv hφ
  exact mem_nhds_iff.2 ⟨_, hA', hopen', hmem⟩

/-- A point of a subset `A` that lies in the closure of the complement of `A` and is planar in
the ambient space is not planar in `A`: a surface is not planar at a boundary point. -/
theorem not_isPlanarAt_of_mem_closure_compl {A : Set Y} {a : Y} (ha : a ∈ A) (hY : IsPlanarAt a)
    (hcl : a ∈ closure Aᶜ) : ¬ IsPlanarAt (⟨a, ha⟩ : A) := by
  intro hA
  have h1 : A ∈ 𝓝 a := IsPlanarAt.mem_nhds_of_subtype ha hY hA
  rw [closure_compl] at hcl
  exact hcl (mem_interior_iff_mem_nhds.2 h1)

end Surface
