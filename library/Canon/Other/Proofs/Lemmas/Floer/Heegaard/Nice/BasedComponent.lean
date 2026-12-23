import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Spreading over a part of a diagram

A family of regions that is closed under adjacency off the alpha circles fills the component of
the complement of the alpha circles that it meets, so it holds a region with a base point. The
complement of the circles is dense, as a circle on a surface has empty interior.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.interior_range_eq_empty`: an embedded circle has no interior;
* `Canon.Floer.Heegaard.CurveSystem.closure_complement`: the complement is dense;
* `Canon.Floer.Heegaard.CurveSystem.exists_base_mem_of_closed`: the spreading.
-/

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard.CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- An embedded circle in a surface has empty interior. -/
theorem interior_range_eq_empty {f : Circle → S} (hf : Topology.IsEmbedding f) :
    interior (range f) = ∅ := by
  classical
  let g : S → ℂ := fun x => if h : x ∈ range f then ((hf.toHomeomorph.symm ⟨x, h⟩ : Circle) : ℂ)
    else 0
  have hS : HasPlaneCharts S := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simp⟩
  have hg : ContinuousOn g (interior (range f)) := by
    refine ContinuousOn.mono ?_ interior_subset
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range f).domRestrict g = fun x => ((hf.toHomeomorph.symm x : Circle) : ℂ) :=
      funext fun x => dif_pos x.2
    rw [this]
    exact continuous_subtype_val.comp hf.toHomeomorph.symm.continuous
  have hi : InjOn g (interior (range f)) := fun x hx y hy h => by
    simp only [g, dif_pos (interior_subset hx), dif_pos (interior_subset hy)] at h
    exact congrArg Subtype.val (hf.toHomeomorph.symm.injective (Subtype.ext h))
  have hopen := isOpen_image_of_planeCharts hS hasPlaneCharts_plane isOpen_interior hg hi
  have hsub : g '' interior (range f) ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [g, dif_pos (interior_subset hx), mem_sphere_zero_iff_norm]
    exact Circle.norm_coe _
  exact image_eq_empty.1 (subset_empty_iff.1 ((interior_maximal hsub hopen).trans
    (interior_sphere _ one_ne_zero).le))

variable {m k : ℕ} {H : CurveSystem S m k}

/-- The complement of finitely many circles is dense. -/
theorem closure_complement [T2Space S]
    (hA : ∀ i, ∃ f : Circle → S, Topology.IsEmbedding f ∧ range f = H.alpha i)
    (hB : ∀ i, ∃ f : Circle → S, Topology.IsEmbedding f ∧ range f = H.beta i) :
    closure H.complement = univ := by
  let c : Fin m ⊕ Fin m → Set S := Sum.elim H.alpha H.beta
  have hc : ∀ i, IsClosed (c i) ∧ interior (c i) = ∅ := by
    rintro (i | i)
    · obtain ⟨f, hf, hr⟩ := hA i
      rw [show c (.inl i) = range f from hr.symm]
      exact ⟨(isCompact_range hf.continuous).isClosed, interior_range_eq_empty hf⟩
    · obtain ⟨f, hf, hr⟩ := hB i
      rw [show c (.inr i) = range f from hr.symm]
      exact ⟨(isCompact_range hf.continuous).isClosed, interior_range_eq_empty hf⟩
  have hd : Dense (⋂ i, (c i)ᶜ) := by
    have aux : ∀ t : Finset (Fin m ⊕ Fin m),
        IsOpen (⋂ i ∈ t, (c i)ᶜ) ∧ Dense (⋂ i ∈ t, (c i)ᶜ) := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t _ ih =>
        rw [Finset.set_biInter_insert]
        exact ⟨(hc a).1.isOpen_compl.inter ih.1,
          (interior_eq_empty_iff_dense_compl.1 (hc a).2).inter_of_isOpen_left ih.2
            (hc a).1.isOpen_compl⟩
    simpa using (aux Finset.univ).2
  have : H.complement = ⋂ i, (c i)ᶜ := by
    ext x
    simp [complement, alphaUnion, betaUnion, c]
  rw [this, hd.closure_eq]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- A non-empty family of regions closed under adjacency off a closed set `A` of curves, each
component off which has a base point, holds a region with a base point. -/
theorem exists_base_mem_of_closed [Finite H.Region] (hdense : closure H.complement = univ)
    {A : Set S} (hA : H.complement ⊆ Aᶜ) (hw : ∀ i, H.base i ∈ H.complement)
    (hbase : ∀ z ∉ A, ∃ i, H.base i ∈ connectedComponentIn Aᶜ z) (X : Set H.Region)
    (hX : X.Nonempty)
    (hclosed : ∀ R ∈ X, ∀ R' : H.Region,
      ((closure (H.regionSet R) ∩ closure (H.regionSet R')) \ A).Nonempty → R' ∈ X) :
    ∃ R ∈ X, ∃ i, H.base i ∈ H.regionSet R := by
  obtain ⟨R₀, hR₀⟩ := hX
  obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R₀
  obtain ⟨i, hi⟩ := hbase z (hA hz)
  refine ⟨ConnectedComponents.mk ⟨H.base i, hw i⟩, ?_, i, ⟨_, rfl, rfl⟩⟩
  set C := connectedComponentIn Aᶜ z
  have hCA : C ⊆ Aᶜ := connectedComponentIn_subset _ _
  have hclos : ∀ T : Set H.Region, IsClosed (⋃ R ∈ T, closure (H.regionSet R)) := fun T =>
    (Set.toFinite T).isClosed_biUnion fun _ _ => isClosed_closure
  have hcover : C ⊆ (⋃ R ∈ X, closure (H.regionSet R)) ∪ ⋃ R ∈ Xᶜ, closure (H.regionSet R) := by
    intro x _
    have : x ∈ ⋃ R : H.Region, closure (H.regionSet R) := by
      rw [← closure_iUnion_of_finite]
      have hsub : H.complement ⊆ ⋃ R : H.Region, H.regionSet R := fun y hy =>
        mem_iUnion.2 ⟨ConnectedComponents.mk ⟨y, hy⟩, ⟨y, hy⟩, rfl, rfl⟩
      exact closure_mono hsub (hdense ▸ mem_univ x)
    obtain ⟨R, hR⟩ := mem_iUnion.1 this
    by_cases h : R ∈ X
    exacts [Or.inl (mem_iUnion₂.2 ⟨R, h, hR⟩), Or.inr (mem_iUnion₂.2 ⟨R, h, hR⟩)]
  by_contra hiX
  obtain ⟨y, hyC, hy1, hy2⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    _ _ (hclos X) (hclos Xᶜ) hcover
    ⟨z, mem_connectedComponentIn (hA hz), mem_iUnion₂.2 ⟨_, hR₀, subset_closure ⟨_, rfl, rfl⟩⟩⟩
    ⟨H.base i, hi, mem_iUnion₂.2 ⟨_, hiX, subset_closure ⟨_, rfl, rfl⟩⟩⟩
  obtain ⟨R, hR, hyR⟩ := mem_iUnion₂.1 hy1
  obtain ⟨R', hR', hyR'⟩ := mem_iUnion₂.1 hy2
  exact hR' (hclosed R hR R' ⟨y, ⟨hyR, hyR'⟩, hCA hyC⟩)

end Canon.Floer.Heegaard.CurveSystem
