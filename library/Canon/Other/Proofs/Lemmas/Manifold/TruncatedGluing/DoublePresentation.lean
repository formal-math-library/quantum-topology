import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitSum
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Straighten
import Canon.Other.Proofs.Lemmas.Manifold.Double.Existence
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleCopies
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleDiscsExists
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleGluing
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.VertexDisc
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Word

/-!
# The chain mail of a truncated complex presents the double

Let an ordered complex `S` be cut off at a set `I` of ideal vertices, no two adjacent, to a
connected manifold `M` with non-empty boundary. The chain mail of `S` presents the double of `M`
with one fewer handle `S² × S¹` than there are vertices off `I` and tetrahedra.

## Main results

* `Canon.TruncatedGluing.exists_idealHomeomorph`: the cut-off complex is the manifold;
* `Canon.TruncatedGluing.exists_presentation`: the chain mail presents the double.

## See more

* J. D. Roberts, *Skein theory and Turaev–Viro invariants*, Topology 34 (1995)
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.TruncatedGluing

variable {n : ℕ} {S : OrientedSingularManifold (Fin n)} {I : Set (Fin n)} {M : Type}
  [TopologicalSpace M]

/-- When the gluing of `S` cut off at `I` triangulates `M`, the cut-off complex is homeomorphic to
`M`, the cuts going onto the boundary. -/
theorem exists_idealHomeomorph [ChartedSpace (EuclideanHalfSpace 3) M] (T : GluedTriangulation M)
    (hT : T.toTetrahedralGluing = gluingOfComplex S I)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    ∃ e : idealSpace S I ≃ₜ M,
      ∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x.1 ∈ truncationSet S I := by
  obtain ⟨G, g, hM, hg⟩ := T
  obtain rfl : G = gluingOfComplex S I := hT
  refine ⟨(gluedHomeomorph hlink).symm.trans g, fun x => ?_⟩
  rw [← manifoldBoundary_eq_boundary, ← hg, Homeomorph.trans_apply,
    g.injective.mem_set_image, ← gluedHomeomorph_mem_truncationSet_iff hlink,
    Homeomorph.apply_symm_apply]

/-- When the cut-off complex is non-empty and every vertex has a connected link there is a
tetrahedron. -/
theorem nonempty_tetrahedron [Nonempty M] (e : idealSpace S I ≃ₜ M)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    Nonempty (S.Simplex 3) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨s, hs, -⟩ := ChainMail.exists_support (e.symm x).1
  obtain ⟨t, -⟩ := exists_tetrahedron_of_linked hlink hs
  exact ⟨t⟩

/-- A complex with a tetrahedron has two vertices. -/
theorem nontrivial_vertices [Nonempty M] (e : idealSpace S I ≃ₜ M)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) :
    Nontrivial (Fin n) := by
  obtain ⟨t⟩ := nonempty_tetrahedron e hlink
  exact ⟨t 0, t 1, fun h => zero_ne_one (t.injective h)⟩

/-- The cut-off complex of a connected manifold is connected. -/
theorem isPreconnected_idealSpace [PreconnectedSpace M] (e : idealSpace S I ≃ₜ M) :
    IsPreconnected (idealSpace S I) :=
  have : PreconnectedSpace (idealSpace S I) :=
    e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  isPreconnected_iff_preconnectedSpace.2 this

open SlicedTangle ChainMail in
/-- **The chain mail presents the double.** Let `S` be cut off at `I`, no two vertices of which are
adjacent, to a connected manifold `M` with non-empty boundary, and let `A` present the double `D`
of `M`. Some link drawn by the word of the chain mail of `S` presents the manifold of `A` with
`v + t - 1` split unknots framed zero, `v` counting the vertices off `I`, `t` the tetrahedra. -/
theorem exists_presentation
    (hI : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset (Fin n)) ∉ S.faces)
    (hlink : ∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected)
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hb : ((𝓡∂ 3).boundary M).Nonempty) {o : ManifoldOrientation (𝓡∂ 3) M}
    (T : GluedTriangulation M) (hT : T.toTetrahedralGluing = gluingOfComplex S I)
    {D : ClosedOrientedManifold 3} (hD : IsDouble o D.orientation)
    {A : SpatialFramedLink} {D' : ClosedOrientedManifold 3}
    (hA : A.IsSurgeryPresentation D'.orientation)
    (hDD : AreOrientedHomeomorphic D'.orientation D.orientation) :
    ∃ (m : ℕ) (lab : S.Simplex 1 ⊕ S.Simplex 2 ≃ Fin m) (L : SpatialFramedLink)
      (Q : ℕ → SpatialFramedLink) (j : ℕ),
      j + 1 = Nat.card {v : Fin n // v ∉ I} + Fintype.card (S.Simplex 3) ∧
      (word S (lab ∘ Sum.inl) (lab ∘ Sum.inr) :
        SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).linkDiagram.RepresentsFramed L ∧
      Q 0 = A ∧ (∀ i < j, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∀ N N' : ClosedOrientedManifold 3, L.IsSurgeryPresentation N.orientation →
        (Q j).IsSurgeryPresentation N'.orientation →
          AreOrientedHomeomorphic N.orientation N'.orientation := by
  have H := Smoothing.handleStraightens_zero
  have : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨e, he⟩ := exists_idealHomeomorph T hT hlink
  have : ConnectedSpace D.carrier := hD.connectedSpace hb
  have := nontrivial_vertices e hlink
  obtain ⟨t⟩ := nonempty_tetrahedron e hlink
  let lab := Fintype.equivFin (S.Simplex 1 ⊕ S.Simplex 2)
  obtain ⟨L, hL, ⟨P₀⟩⟩ := exists_placement (T := S) lab
  obtain ⟨P, hP⟩ := P₀.exists_banded
  obtain ⟨h₀, h₀', hd₀⟩ := exists_isDoubleCopies hI e he hD
  obtain ⟨h, h', hd, g, hg, hpres⟩ :=
    exists_preserving_copies hd₀ P t hlink (isPreconnected_idealSpace e)
  have hM : IsTopologicalManifoldWithBoundary 3 M := T.boundaryHomeomorph.2.1
  obtain ⟨C⟩ := nonempty_doubleDiscs H P hd (fun v hv => by
    obtain ⟨d, hdo, hcell, -, hoff⟩ := exists_vertexDisc hM e hv
    exact ⟨d, hdo, hcell, hoff⟩) hg hpres
  obtain ⟨N₀, hN₀⟩ := SpatialFramedLink.exists_isSurgeryPresentation L
  obtain ⟨Q, hQ0, hQ, huniv⟩ := SphereGluingData.exists_presents_isGlued_two H (C.sphereData hd)
    (s₂ := Sum.inr t) rfl rfl hA hDD
    (AreOrientedHomeomorphic.refl _) (C.isGlued_sphereData hd hP hg hpres N₀ hN₀)
  refine ⟨_, lab, L, Q, _, ?_, hL, hQ0, hQ, fun N N' hN hN' =>
    (hN.areOrientedHomeomorphic hN₀).trans (huniv N' hN').symm⟩
  have : 0 < Fintype.card (S.Simplex 3) := Fintype.card_pos_iff.2 ⟨t⟩
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := S.Simplex 3)]
  omega

end Canon.TruncatedGluing

end
