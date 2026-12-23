/-
Manifolds cut along families of 2-spheres and capped off, and the maps of surgery along 2-spheres.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Irreducible
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.CutDecomposition
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.SphereTier
import Canon.Published3.Manifold3.SphereReduction

/-!
# Families of 2-spheres and surgery

Let `F` be a finite family of disjoint spheres in a compact 3-manifold `X`.  A map from `X` to a
compact 3-manifold `Y` which is an open embedding off the spheres and misses only finitely many
points is the map of surgery along the spheres: the missing points are the centres of balls, and
there are two of them for every sphere.

## Main results

* `Published3.Links.isPuncturing_iff_isSphereSurgeryMap`: the two ways to describe surgery.
* `Published3.Links.isCutAlong_iff_isSphereSurgeryMap`: `UniversalPairing.IsCutAlong` for compact
  manifolds is surgery that preserves the orientation.
* `Published3.Links.isSphereReduction_iff_isAdequateCollection`: in
  `UniversalPairing.IsSphereReduction` the spheres are an adequate collection with no 3-sphere among
  its labels, and the map is smooth, preserves the orientation and fixes the boundary.
-/

open Function KneserMilnor Metric Set Topology TopManifold
open scoped ContDiff Manifold

namespace Published3.Links

universe u

section Topological

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {F : Set (Set X)} {f : X → Y}
  {c : F → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X}

omit [TopologicalSpace X] in
/-- The spheres at height zero in collars of the members of a family. -/
theorem compl_cutSpheres (hc : ∀ S, (range fun x => c S (x, 0)) = S) :
    (cutSpheres c)ᶜ = cut F := by
  rw [cutSpheres, iUnion_congr hc, cut, sUnion_eq_iUnion]

/-- A map between compact 3-manifolds that is an open embedding off finitely many disjoint spheres
and misses finitely many points is the map of surgery along these spheres. -/
theorem isPuncturing_iff_isSphereSurgeryMap [CompactSpace X] [T2Space X] [CompactSpace Y]
    (hY : IsTopologicalManifold 3 Y) :
    IsSphereFamily F ∧ IsPuncturing (cut F) f ↔
      ∃ c : F → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X,
        (∀ S, (range fun x => c S (x, 0)) = S) ∧ IsSphereSurgeryMap c f := by
  constructor
  · rintro ⟨hF, hf⟩
    obtain ⟨c, hc, hcS, hd⟩ := UniversalPairing.exists_disjoint_collars hF
    have := hF.finite.to_subtype
    have h := (UniversalPairing.SphereGluing.hasEnds_univ X).sdiff hc (fun _ => subset_univ _)
      (fun _ j => j.elim) hd
    rw [← compl_eq_univ_sdiff, ← cutSpheres, compl_cutSpheres hcS] at h
    obtain ⟨b, hb, hbf, -, hr⟩ := h.exists_charts hY hf
    refine ⟨c, hcS, this, hc, hd, by rw [compl_cutSpheres hcS]; exact hf.1, fun k => b (.inr k),
      fun k => hb _, fun i x t ht => ⟨hbf (.inr (i, true)) x t ht, hbf (.inr (i, false)) x t ht⟩,
      ?_⟩
    rw [compl_cutSpheres hcS, hr]
    ext y
    simp
  · rintro ⟨c, hcS, h⟩
    refine ⟨⟨h.finite, fun S hS T hT hne => ?_, fun S hS => ⟨c ⟨S, hS⟩, h.isOpenEmbedding_collar _,
      hcS _⟩⟩, compl_cutSpheres hcS ▸ h.isOpenEmbedding_compl, ?_⟩
    · have hd := h.disjoint_collar (i := ⟨S, hS⟩) (j := ⟨T, hT⟩) fun e => hne (Subtype.ext_iff.1 e)
      exact hd.mono ((hcS ⟨S, hS⟩).superset.trans (range_comp_subset_range (·, 0) _))
        ((hcS ⟨T, hT⟩).superset.trans (range_comp_subset_range (·, 0) _))
    · obtain ⟨b, -, -, hr⟩ := h.exists_ball
      have := h.finite
      rw [← compl_cutSpheres hcS, hr]
      exact finite_range _

end Topological

/-- For compact manifolds, `UniversalPairing.IsCutAlong F g` says that `g` is the map of surgery
along the spheres of `F`, with some collars of them, and that it preserves the orientation.  (For
other manifolds it also allows new points that close ends of `M` itself.) -/
theorem isCutAlong_iff_isSphereSurgeryMap {M M' : OrientedManifold.{u} 3} [CompactSpace M.carrier]
    [CompactSpace M'.carrier] {F : Set (Set M.carrier)} {g : M.carrier → M'.carrier} :
    UniversalPairing.IsCutAlong F g ↔
      (∃ c : F → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M.carrier,
        (∀ S, (range fun x => c S (x, 0)) = S) ∧ IsSphereSurgeryMap c g) ∧
      M.orientation.PreservesOn M'.orientation g (cut F) := by
  have := M.isTopologicalManifold.t2Space
  rw [← isPuncturing_iff_isSphereSurgeryMap M'.isTopologicalManifold]
  exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.3⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- For manifolds bounded by the same surface, `UniversalPairing.IsSphereReduction F f` says that
the spheres of `F`, with some collars of them, are an adequate collection with no 3-sphere among its
labels, and that the map `f` of the surgery fixes the boundary and, off the spheres, is smooth and
preserves the orientation. -/
theorem isSphereReduction_iff_isAdequateCollection {S : BordismB.ClosedOrientedManifold 2}
    {A A' : BordismB.SigmaManifold S} {F : Set (Set A.carrier)} {f : A.carrier → A'.carrier} :
    UniversalPairing.IsSphereReduction F f ↔
      (∃ c : F → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → A.carrier,
        (∀ S, (range fun x => c S (x, 0)) = S) ∧ IsAdequateCollection c f) ∧
      (∀ y : A'.carrier,
        IsEmpty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      (∀ p, f (A.boundaryMap p) = A'.boundaryMap p) ∧
      ∀ x ∈ cut F, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x ∧
        A.orientation.PreservesAt A'.orientation f x := by
  have key := isPuncturing_iff_isSphereSurgeryMap (F := F) (f := f)
    (UniversalPairing.isTopologicalManifold_carrier A')
  constructor
  · rintro ⟨hF, hf, hi, he⟩
    obtain ⟨c, hcS, h⟩ := key.1 ⟨hF, hf.isPuncturing⟩
    exact ⟨⟨c, hcS, h, hi⟩, he, fun p => hf.apply_boundaryMap p (notMem_empty p),
      fun x hx => ⟨hf.isLocalDiffeomorphAt x hx, hf.preservesAt x hx⟩⟩
  · rintro ⟨⟨c, hcS, h, hi⟩, he, hb, hx⟩
    obtain ⟨hF, hf⟩ := key.2 ⟨c, hcS, h⟩
    refine ⟨hF, ⟨isOpen_compl_iff.1 hF.isOpen_cut, hf, fun p => iff_of_false ?_ (notMem_empty p),
      fun p _ => hb p, fun x h => (hx x h).1, fun x h => (hx x h).2⟩, hi, he⟩
    rintro ⟨T, hT, hp⟩
    obtain ⟨x, hx⟩ := (hcS ⟨T, hT⟩).superset hp
    obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial
      (EuclideanSpace ℝ (Fin 3))
    have h1 : A.boundaryMap p ∈ boundary 3 A.carrier :=
      (UniversalPairing.boundary_eq_range A).superset ⟨p, rfl⟩
    rw [← hx, mem_boundary_iff_of_isOpenEmbedding (h.isOpenEmbedding_collar _),
      ← mem_boundary_iff_of_isOpenEmbedding hr, boundary_euclideanSpace] at h1
    exact h1

end Published3.Links
