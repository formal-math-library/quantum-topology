import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereData
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Nonzero
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitSum
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Straighten
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Trees

/-!
# The manifold presented by a chain mail

The chain mail of an oriented triangulation of a three-manifold `M`, with its framings, is drawn
by the word of the triangulation. The dual handlebody is placed along it, which cuts the surgered
manifold along spheres round the vertices and the tetrahedra into `M`, its reverse and the sphere.
So the chain mail presents the manifold of the split union of presentations of `M` and of its
reverse and of two fewer unknots framed zero than there are vertices and tetrahedra. Both occur,
as an oriented triangulation has tetrahedra.

## Main results

* `Canon.ChainMail.nonempty_simplex_three`, `nontrivial_vertices`
* `Canon.ChainMail.exists_splitPresentation`: a chain mail with cells presents the split union;
* `Canon.ChainMail.exists_chainMail_presentation`: so some link of the chain-mail word does.

## See more

* J. D. Roberts, *Skein theory and Turaev–Viro invariants*, Topology 34 (1995)
-/

open Set Metric
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.ChainMail

variable {n : ℕ} {T : OrientedSingularManifold (Fin n)} {M : Type} [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {h : Space T ≃ₜ M}

/-- An oriented triangulation of a nonempty three-manifold has a tetrahedron. -/
theorem nonempty_simplex_three [Nonempty M] (hT : T.IsOrientedTriangulation h o) :
    Nonempty (T.Simplex 3) := by
  by_contra he
  rw [not_nonempty_iff] at he
  obtain ⟨x⟩ := ‹Nonempty M›
  have h0 := IsFundamentalCycle.hasLocalOrientationClass hT x
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h0
  have h1 := h0.neg
  rw [neg_zero] at h1
  exact h0.not_neg h1

/-- An oriented triangulation of a nonempty three-manifold has at least two vertices. -/
theorem nontrivial_vertices [Nonempty M] (hT : T.IsOrientedTriangulation h o) :
    Nontrivial (Fin n) := by
  obtain ⟨t⟩ := nonempty_simplex_three hT
  exact ⟨t 0, t 1, fun e => zero_ne_one (t.injective e)⟩

/-- A chain mail whose manifold is glued from the pieces along the cells presents the manifold of
the split union of `A`, `B` and `v + t - 2` unknots framed zero, where `v` and `t` count the
vertices and the tetrahedra and `A`, `B` present the triangulated manifold and its reverse. -/
theorem exists_splitPresentation {L : SpatialFramedLink}
    {P : Placement T L} {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {h : Space T ≃ₜ M.carrier} (hT : T.IsOrientedTriangulation h M.orientation)
    (C : CellDiscs P M h)
    (hglued : ∀ N : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
      C.sphereData.IsGlued N)
    {A B : SpatialFramedLink} (hA : A.IsSurgeryPresentation M.orientation)
    (hB : B.IsSurgeryPresentation (-M.orientation)) :
    ∃ (Q : ℕ → SpatialFramedLink) (j : ℕ),
      j + 2 = Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 3) ∧
      A.IsSplitUnion B (Q 0) ∧
      (∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∀ N N' : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
        (Q j).IsSurgeryPresentation N'.orientation →
          AreOrientedHomeomorphic N.orientation N'.orientation := by
  have : Nonempty M.carrier := ConnectedSpace.toNonempty
  obtain ⟨t⟩ := nonempty_simplex_three hT
  obtain ⟨N₀, hN₀⟩ := SpatialFramedLink.exists_isSurgeryPresentation L
  obtain ⟨Q, hQ0, hQ, huniv⟩ :=
    SphereGluingData.exists_presents_isGlued Smoothing.handleStraightens_zero
    C.sphereData
    (s₀ := Sum.inl (t 0)) (s₂ := Sum.inr t) rfl rfl rfl rfl hA hB
    (AreOrientedHomeomorphic.refl _) (hglued N₀ hN₀)
  refine ⟨Q, _, ?_, hQ0, hQ, fun N N' hN hN' =>
    (hN.areOrientedHomeomorphic hN₀).trans (huniv N' hN').symm⟩
  have := nontrivial_vertices hT
  have h2 : 1 < n := by simpa using Fintype.one_lt_card (α := Fin n)
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Kuperberg.card_simplex_zero]
  omega

open SlicedTangle in
/-- **The chain mail of a triangulation presents the double.** For an oriented triangulation of
`M` there is a framed link drawn by the word of its chain mail which presents the manifold of the
split union of `A`, `B` and `v + t - 2` unknots framed zero, where `A` and `B` present `M` and its
reverse and `v` and `t` count the vertices and the tetrahedra. -/
theorem exists_chainMail_presentation
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {h : Space T ≃ₜ M} (hT : T.IsOrientedTriangulation h o)
    {A B : SpatialFramedLink} (hA : A.IsSurgeryPresentation o)
    (hB : B.IsSurgeryPresentation (-o)) :
    ∃ (m : ℕ) (e : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin m) (L : SpatialFramedLink)
      (Q : ℕ → SpatialFramedLink) (j : ℕ),
      j + 2 = Fintype.card (T.Simplex 0) + Fintype.card (T.Simplex 3) ∧
      (word T (e ∘ Sum.inl) (e ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
      A.IsSplitUnion B (Q 0) ∧
      (∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∀ N N' : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
        (Q j).IsSurgeryPresentation N'.orientation →
          AreOrientedHomeomorphic N.orientation N'.orientation := by
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  have : Nontrivial (Fin n) := nontrivial_vertices hT
  let e := Fintype.equivFin (T.Simplex 1 ⊕ T.Simplex 2)
  obtain ⟨L, hL, ⟨P₀⟩⟩ := exists_placement (T := T) e
  obtain ⟨P, hP⟩ := P₀.exists_banded
  obtain ⟨C⟩ := nonempty_cellDiscs Smoothing.handleStraightens_zero P X h hT
  obtain ⟨Q, j, hj, h0, hQ, hN⟩ :=
    exists_splitPresentation (M := X) hT C (fun N hN => C.isGlued_sphereData hP N hN) hA hB
  exact ⟨_, e, L, Q, j, hj, hL, h0, hQ, hN⟩

end Canon.ChainMail

end
