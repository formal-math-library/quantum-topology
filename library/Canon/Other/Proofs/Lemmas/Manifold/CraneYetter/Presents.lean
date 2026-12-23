import Canon.Other.Proofs.Lemmas.Manifold.CombinatorialFour.Facets
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Glued
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.StarPieces
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.VertexGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed

/-!
# Surgery on a picture of the level set gives glued spheres

Where the level set of a combinatorial 4-manifold is pictured in stars with one region inside each
4-simplex, surgery on the link gives a manifold glued from one three-sphere for each vertex and
one more, along one pair of discs for each edge and one for each 4-simplex, and these pairs connect
the spheres.

## Main results

* `Canon.CraneYetter.StarPicture.exists_isGlued_spheres`
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CraneYetter

open Link Link.IsOpenTubeFamily

/-- **Surgery on the picture gives glued spheres.** If a level set of a combinatorial 4-manifold
is pictured in stars with regions carried by the 4-simplices, then surgery on the link is glued
from three-spheres for the vertices and one more, connected by a pair of discs for each edge and
each 4-simplex. -/
theorem StarPicture.exists_isGlued_spheres {V : Type} [DecidableEq V] [Fintype V]
    {W : OrientedCombinatorialFourManifold V} {c : ℝ} (h0 : 0 < c) (h1 : c < 1)
    {L : Link} {κ τ : Type} [Finite κ] [Finite τ] {A : ArchSystem L κ}
    (P : StarPicture A (W.Simplex 4) τ (levelSet W.toAbstractSimplicialComplex c))
    (hcarried : ∀ t, ∀ y ∈ P.region t, ∀ v ∉ t.vertices, y.1 v = 0)
    {N : ClosedOrientedManifold 3} {ψ : SphereThree → N.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → N.carrier}
    (g : L.IsSurgeryGluing N.orientation A.tube ψ σ) :
    ∃ D : SphereGluingData (Option V) (W.Simplex 1 ⊕ W.Simplex 4),
      (∀ a, AreOrientedHomeomorphic (D.part a).orientation (ManifoldOrientation.sphere 3)) ∧
      D.IsConnected ∧ D.IsGlued N := by
  have := g.connectedSpace
  rcases isEmpty_or_nonempty V with hV | hV
  · -- without vertices there is only the further sphere
    have : IsEmpty (W.Simplex 1 ⊕ W.Simplex 4) :=
      ⟨Sum.rec (fun e ↦ isEmptyElim (e.1 0)) fun t ↦ isEmptyElim (t.1 0)⟩
    have : IsEmpty (W.Simplex 4) := ⟨fun t ↦ isEmptyElim (t.1 0)⟩
    have : IsEmpty (levelSet W.toAbstractSimplicialComplex c) :=
      ⟨fun y ↦ by
        obtain ⟨v, -⟩ := (W.toAbstractSimplicialComplex.isRelLowerSet_faces
          (PLSmoothing.positiveSupport_mem_faces y.2.1)).1
        exact isEmptyElim v⟩
    obtain ⟨_, fY, fO, -, -, -, hfO, hsurj, -, hinjO, -⟩ :=
      P.exists_pieceMaps g isOpen_univ dense_univ
    simp only [iUnion_of_empty, compl_empty, image_univ, range_eq_empty,
      empty_union] at hfO hsurj hinjO
    obtain ⟨D, hD, hsphere, hglued⟩ := SphereGluingData.exists_isGlued_of_sphereMaps
      (fun (s : W.Simplex 1 ⊕ W.Simplex 4) _ ↦ (isEmptyElim s : Option V))
      (fun s _ ↦ isEmptyElim s) (fun s ↦ isEmptyElim s) (fun u ↦ isEmptyElim u.1)
      (fun _ ↦ fO) (fun a ↦ by simpa using hfO)
      (fun y ↦ ⟨none, by simpa using hsurj.symm.subset (mem_univ y)⟩)
      fun a x _ b y _ ↦ by
        obtain rfl : a = b := Subsingleton.elim a b
        simpa using hinjO.eq_iff (mem_univ x) (mem_univ y)
    exact ⟨D, hsphere, D.isConnected_of_reflTransGen fun a b ↦
      Subsingleton.elim a b ▸ Relation.ReflTransGen.refl, hglued⟩
  have hV : 3 ≤ Fintype.card V :=
    le_trans (by norm_num) (W.five_le_card_of_mem_faces
      (W.singleton_mem (Classical.arbitrary V)))
  obtain ⟨disc, fY, fO, hdisc, hdisj, hfY, hfO, hsurj, hinjY, hinjO, hiff⟩ :=
    P.exists_pieceMaps g (isOpen_soleChamber (K := W.toAbstractSimplicialComplex) (c := c))
      (EdgeBalls.dense_soleChamber h0 h1 hV)
  obtain ⟨piece', disc', f, hd, hd', hf, hfsurj, heq, hconn⟩ :=
    EdgeBalls.exists_gluing h0 h1 hV (fun i ↦ (hdisc i).1)
      (fun i ↦ (hdisc i).2.trans inter_subset_left) hdisj
      (fun i ↦ P.isOpenEmbedding_star i) P.disjoint_star hfY hfO hsurj hinjY hinjO hiff
      (simplex := fun t ↦ t.vertices) (fun t ↦ t.2.2)
      (fun t z v hv ↦ hcarried t _ ((hdisc t).2 (mem_range_self z)).2 v hv) fun v ↦
        (W.exists_simplex_four_superset (W.singleton_mem v)).imp fun t ht ↦
          ht (Finset.mem_singleton_self v)
  obtain ⟨D, hD, hsphere, hglued⟩ :=
    SphereGluingData.exists_isGlued_of_sphereMaps piece' disc' hd hd' f hf hfsurj heq
  exact ⟨D, hsphere, D.isConnected_of_reflTransGen (hD.symm ▸ hconn), hglued⟩

end Canon.CraneYetter

end
