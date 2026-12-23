/-
Baer's theorem on a surface with an ideal triangulation.
-/
import Canon.Lemmas.Surface.IdealTriangulationCount
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer

/-!
# Homotopic homeomorphisms of a triangulated surface

A connected surface without boundary that has an ideal triangulation is a closed surface less
finitely many points, of negative Euler characteristic.  By Baer's theorem a homeomorphism of it
that acts on the fundamental group as an inner automorphism is isotopic to the identity.

* `Surface.IdealTriangulation.exists_isOfType_of_isPlanarAt`: the type of the surface.
* `Surface.IdealTriangulation.isotopicThrough_one_of_induces`: Baer's theorem.
-/

open Set Topology TopologicalSpace
open scoped Manifold
open Homeomorph (IsotopicThrough)

namespace Surface.IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S]

/-- An ideal triangulation of a surface without boundary has no boundary edge. -/
theorem not_isBoundaryEdge_of_isPlanarAt (T : IdealTriangulation S F E)
    (hS : ∀ s : S, IsPlanarAt s) (e : E) : ¬ T.IsBoundaryEdge e := by
  rintro ⟨p, hp, huniq⟩
  obtain ⟨s, f, k, x, hk, hx, rfl⟩ := T.edgeSet_nonempty e
  have : Fact (SideLeTwo T.side) := ⟨T.side_le_two⟩
  have hR := Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) (S := IdealRealization T.side)
    finrank_euclideanSpace_fin
  rw [IdealRealization.boundary_eq] at hR
  have h := (Set.ext_iff.1 hR (IdealRealization.mk T.side f x)).1
    ⟨f, x, k, rfl, hx, fun q hq => (huniq q (hq.trans hk)).trans (huniq (f, k) hk).symm⟩
  have h' := (hS (T.toHomeomorph (IdealRealization.mk T.side f x))).map
    T.toHomeomorph.symm.isOpenEmbedding
  rw [T.toHomeomorph.symm_apply_apply] at h'
  exact h h'

/-- A connected surface without boundary that has an ideal triangulation is a closed surface less
finitely many points, of negative Euler characteristic. -/
theorem exists_isOfType_of_isPlanarAt [ConnectedSpace S] (T : IdealTriangulation S F E)
    (hS : ∀ s : S, IsPlanarAt s) : ∃ g n : ℕ, IsOfType S g 0 n ∧ 2 < 2 * g + n := by
  classical
  have := T.finite_faces
  have := T.finite_edges
  have := Fintype.ofFinite F
  have := Fintype.ofFinite E
  have : ConnectedSpace (IdealRealization T.side) := T.toHomeomorph.symm.surjective.connectedSpace
    T.toHomeomorph.symm.continuous
  obtain ⟨g, hg, -⟩ := IdealRealization.exists_isOfType T.side_le_two T.side_surjective fun p => by
    by_contra! h
    exact T.not_isBoundaryEdge_of_isPlanarAt hS (T.side p.1 p.2)
      ⟨p, rfl, fun q hq => by_contra fun hne => h q hne hq⟩
  have hX := hg.of_homeomorph T.toHomeomorph
  refine ⟨g, _, hX, ?_⟩
  have h := T.card_edges_add_six_of_isOfType hX
  obtain ⟨s⟩ : Nonempty S := ConnectedSpace.toNonempty
  obtain ⟨f, -, -⟩ := T.exists_faceMap_eq s
  have : Nonempty E := ⟨T.side f 0⟩
  have := Nat.card_pos (α := E)
  omega

/-- **Baer's theorem on a triangulated surface.** A homeomorphism of a connected surface without
boundary that has an ideal triangulation is isotopic to the identity if it acts on the fundamental
group as an inner automorphism. -/
theorem isotopicThrough_one_of_induces [ConnectedSpace S] (T : IdealTriangulation S F E)
    (hS : ∀ s : S, IsPlanarAt s) {η : S ≃ₜ S} {x : S}
    (hη : η.Induces (MonoidHom.id (FundamentalGroup S x)) 1) : IsotopicThrough ⊤ η 1 := by
  obtain ⟨g, n, ⟨D, P, -, -, -, hP, ⟨d₀⟩⟩, hgn⟩ := T.exists_isOfType_of_isPlanarAt hS
  let U : Opens (standard g) :=
    ⟨((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ, by
      rw [iUnion_of_empty, empty_union]; exact P.finite_toSet.isClosed.isOpen_compl⟩
  let d : S ≃ₜ U := d₀
  have hUc : (U : Set (standard g))ᶜ = P := by
    show (((⋃ j, D j '' Metric.ball 0 1) ∪ (P : Set (standard g)))ᶜ)ᶜ = P
    rw [compl_compl, iUnion_of_empty, empty_union]
  have hU : IsPuncturedSurface (Subtype.val : U → standard g) g n :=
    ⟨isOfType_of_homeomorph_standard (Homeomorph.refl (standard g)),
      U.isOpen.isOpenEmbedding_subtypeVal, by
        rw [Subtype.range_coe_subtype]; exact hUc ▸ P.finite_toSet, by
        rw [Subtype.range_coe_subtype]
        exact (congrArg ncard hUc).trans ((ncard_coe_finset P).trans hP)⟩
  let fU : U ≃ₜ U := (d.symm.trans η).trans d
  have hd : ∀ a, fU (d a) = d (η a) := fun a => by simp [fU]
  have h := hU.isotopicThrough_one_of_induces (by omega) (hη.push_surjective (k := (d : C(S, U))) hd
    (FundamentalGroup.map_homeomorph_bijective d x).2)
  exact h.transfer d hd

end Surface.IdealTriangulation
