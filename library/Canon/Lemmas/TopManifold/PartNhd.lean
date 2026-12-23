/-
Open neighbourhoods of a codimension zero part of the boundary that deform into it.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.Topology.DeformsInto

/-!
# Neighbourhoods of a part of the boundary

A codimension zero part of the boundary of a compact manifold has an open neighbourhood in the
manifold that deforms into it: a collar of the boundary of the rest thickens the part inside the
boundary, and a collar of the boundary thickens this set into the manifold.

## Main results

* `Set.DeformsInto.trans`: two deformations, one after the other.
* `BlobComplex.BoundaryPart.exists_partNhd`: the neighbourhood.
-/

open Set Topology
open scoped unitInterval

noncomputable section

/-- Two deformations can be done one after the other. -/
theorem Set.DeformsInto.trans {X : Type*} [TopologicalSpace X] {Q T U : Set X}
    (h : DeformsInto Q T) (h' : DeformsInto T U) (hTQ : T ⊆ Q) (hUT : U ⊆ T) :
    DeformsInto Q U := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  obtain ⟨K, k0, kQ, kT, k1⟩ := h'
  let A : C(Q, T) := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  let G₁ : ContinuousMap.Homotopy (ContinuousMap.id Q)
      (⟨fun x => ⟨H (1, x), hQ _⟩, by fun_prop⟩ : C(Q, Q)) :=
    { toFun := fun p => ⟨H p, hQ p⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (h0 x)
      map_one_left := fun x => rfl }
  let G₂ : ContinuousMap.Homotopy (⟨fun x => ⟨H (1, x), hQ _⟩, by fun_prop⟩ : C(Q, Q))
      (⟨fun x => ⟨K (1, A x), hTQ (kQ _)⟩, by fun_prop⟩ : C(Q, Q)) :=
    { toFun := fun p => ⟨K (p.1, A p.2), hTQ (kQ _)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (k0 _)
      map_one_left := fun x => rfl }
  refine ⟨⟨fun p => ((G₁.trans G₂) p : X), by fun_prop⟩, fun x => ?_, fun p => ?_,
    fun t x hx => ?_, fun x => ?_⟩
  · show ((G₁.trans G₂) (0, x) : X) = x
    rw [ContinuousMap.Homotopy.apply_zero]
    rfl
  · exact ((G₁.trans G₂) p).2
  · show ((G₁.trans G₂) (t, x) : X) = x
    have hH : ∀ s, H (s, x) = x := fun s => hT s x (hUT hx)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with ht
    · exact hH _
    · show K (_, A x) = x
      have hA : ((A x : T) : X) = x := hH 1
      rw [kT _ (A x) (by rw [hA]; exact hx)]
      exact hA
  · show ((G₁.trans G₂) (1, x) : X) ∈ U
    rw [ContinuousMap.Homotopy.apply_one]
    exact k1 _

namespace BlobComplex.BoundaryPart

variable {m : ℕ} {M : Manifold (m + 2)} {Y : Manifold (m + 1)} (p : BoundaryPart M Y)

/-- Inside the boundary a part has an open neighbourhood that deforms into it. -/
theorem exists_partNhd_boundary :
    ∃ N : Set M.boundary, IsOpen N ∧ range p.incl ⊆ N ∧ N.DeformsInto (range p.incl) := by
  obtain ⟨κ, hκ, hκ0, hκb, hκo⟩ :=
    TopManifold.exists_boundaryCollar p.rest.isTopologicalManifold
  have hR : IsClosedEmbedding p.restIncl :=
    p.restIncl.continuous.isClosedEmbedding p.restIncl_injective
  have hI : IsClosed (range p.incl) := (isCompact_range p.incl.continuous).isClosed
  set O : Set p.rest := κ '' {q | (q.2 : ℝ) < 1} with hO
  have hsrc : {q : TopManifold.boundary (m + 1) p.rest × I | (q.2 : ℝ) < 1} =
      univ ×ˢ {t : I | (t : ℝ) < 1} := by ext q; simp
  have hbot : κ '' (univ ×ˢ ({0} : Set I)) = TopManifold.boundary (m + 1) p.rest := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      rw [hκ0]
      exact y.2
    · exact fun hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, hκ0 _⟩
  have hdO : O.DeformsInto (TopManifold.boundary (m + 1) p.rest) := by
    have h := ((deformsInto_of_subset (Subset.refl
      (univ : Set (TopManifold.boundary (m + 1) p.rest)))).prod
        deformsInto_Iio_zero).image hκ.isEmbedding
    rw [hbot, ← hsrc] at h
    exact h
  have hmeet : p.restIncl ⁻¹' range p.incl ⊆ O := fun a ha => by
    have ha' : a ∈ p.rest.rim := (p.restIncl_mem_range_incl_iff a).1 ha
    exact ⟨(⟨a, ha'⟩, 0), by simp, hκ0 _⟩
  have hcov : range p.incl ∪ range p.restIncl = univ := eq_univ_of_forall p.mem_range_or
  refine ⟨range p.incl ∪ p.restIncl '' O, isOpen_union_image hR hcov hκo hmeet,
    subset_union_left, ?_⟩
  have hTI : p.restIncl '' TopManifold.boundary (m + 1) p.rest ⊆ range p.incl := by
    rintro _ ⟨a, ha, rfl⟩
    exact (p.restIncl_mem_range_incl_iff a).2 ha
  have h := DeformsInto.union hI hR.isClosed_range (Subset.refl _) (image_subset_range _ _)
    (Subset.refl _)
    (image_mono (fun a (ha : a ∈ TopManifold.boundary (m + 1) p.rest) =>
      show a ∈ O from ⟨(⟨a, ha⟩, 0), by simp, hκ0 _⟩))
    (fun x ⟨⟨hx, a, ha⟩, _⟩ => ⟨hx, a, (p.restIncl_mem_range_incl_iff a).1 (ha ▸ hx), ha⟩)
    (deformsInto_of_subset (Subset.refl (range p.incl))) (hdO.image hR.isEmbedding)
  rwa [union_eq_left.2 hTI] at h

/-- **A part of the boundary has an open neighbourhood in the manifold that deforms into it.** -/
theorem exists_partNhd :
    ∃ Q : Set M, IsOpen Q ∧ (range fun y => (p.incl y).1) ⊆ Q ∧
      Q.DeformsInto (range fun y => (p.incl y).1) := by
  obtain ⟨κ, hκ, hκ0, -, hκo⟩ := TopManifold.exists_boundaryCollar M.isTopologicalManifold
  obtain ⟨N, hN, hpN, hd⟩ := p.exists_partNhd_boundary
  set V : Set (TopManifold.boundary (m + 2) M × I) := N ×ˢ {t : I | (t : ℝ) < 1}
  have hbot : κ '' (range p.incl ×ˢ ({0} : Set I)) = range fun y => (p.incl y).1 := by
    ext x
    constructor
    · rintro ⟨⟨b, t⟩, ⟨⟨y, rfl⟩, ht⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨y, (hκ0 _).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(p.incl y, 0), ⟨mem_range_self y, rfl⟩, hκ0 _⟩
  refine ⟨κ '' V, ?_, hbot ▸ image_mono (prod_mono hpN fun t ht => ?_),
    hbot ▸ (hd.prod deformsInto_Iio_zero).image hκ.isEmbedding⟩
  · obtain ⟨U, hU, hUe⟩ := hκ.isInducing.isOpen_iff.1
      (hN.prod (isOpen_lt continuous_subtype_val continuous_const) : IsOpen V)
    have : κ '' V = U ∩ κ '' {q | (q.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(hUe.symm ▸ hq : q ∈ κ ⁻¹' U), q, hq.2, rfl⟩
      · rintro ⟨hx, q, -, rfl⟩
        exact ⟨q, hUe.subset hx, rfl⟩
    exact this ▸ hU.inter hκo
  · rw [mem_singleton_iff.1 ht]
    show ((0 : I) : ℝ) < 1
    simp

end BlobComplex.BoundaryPart

end
