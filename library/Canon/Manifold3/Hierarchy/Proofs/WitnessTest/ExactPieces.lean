/-
Spheres and discs among listed surfaces, from a list.
-/
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.RankWeight
import Canon.Surface.ConjugacyProblem.Proofs.Double.Boundary

/-!
# Spheres and discs among listed surfaces

The search that decides exactness on the sides of a list decides it on listed triangles.  A
connected listed surface with exact cocycles mod 2 is a sphere or, with a rim edge, a disc.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.isExactPiece`, `hasFreeEdge`, with their primitive recursion;
* `NormalSurfaces.Haken.Hierarchy.isExactPiece_of_simplyConnected`;
* `NormalSurfaces.Haken.Hierarchy.hasFreeEdge_iff`;
* `NormalSurfaces.Haken.Hierarchy.nonempty_homeomorph_of_isExactPiece`.
-/

open Set Topology Metric NormalSurface TetrahedralGluing Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- Every edge cocycle mod 2 on the listed triangles is exact. -/
def isExactPiece (e : ℕ × List (List ℕ)) : Bool :=
  (boxList ((e.1 + 1) * (e.1 + 1)) 1).all fun s => !(e.2.all (isSideCocycle (e.1 + 1) s)) ||
    (boxList (e.1 + 1) 1).any fun f => e.2.all (isSideDifference (e.1 + 1) s f)

/-- Some pair of labels spans an edge in one triangle only. -/
def hasFreeEdge (e : ℕ × List (List ℕ)) : Bool := decide (Conjugacy.rimPairs e ≠ [])

/-- The test of exactness is primitive recursive. -/
theorem primrec_isExactPiece : Primrec isExactPiece := by
  have hn : Primrec fun e : ℕ × List (List ℕ) => e.1 + 1 := Primrec.succ.comp Primrec.fst
  have hc : Primrec fun q : (ℕ × List (List ℕ)) × List ℕ =>
      q.1.2.all (isSideCocycle (q.1.1 + 1) q.2) :=
    primrec_list_all (Primrec.snd.comp Primrec.fst) (primrec_isSideCocycle
      (hn.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hd : Primrec₂ fun (q : (ℕ × List (List ℕ)) × List ℕ) (f : List ℕ) =>
      q.1.2.all (isSideDifference (q.1.1 + 1) q.2 f) :=
    (primrec_list_all (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (primrec_isSideDifference (hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
        Primrec.snd).to₂).to₂
  exact primrec_list_all (primrec_boxList.comp (Primrec.nat_mul.comp hn hn) (Primrec.const 1))
    (Primrec.or.comp (Primrec.not.comp hc)
      (primrec_list_any (primrec_boxList.comp (hn.comp Primrec.fst) (Primrec.const 1)) hd)).to₂

/-- The labels of a face are primitive recursive. -/
theorem primrec_faceLabels {α : Type*} [Primcodable α] {c : α → ℕ × List (List ℕ)}
    {m : α → List ℕ} (hc : Primrec c) (hm : Primrec m) :
    Primrec fun x => Conjugacy.faceLabels (c x) (m x) :=
  primrec_list_filter (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp hc)))
    (primrec_list_any (hm.comp Primrec.fst)
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.to₂).to₂

/-- The test of a free edge is primitive recursive. -/
theorem primrec_hasFreeEdge : Primrec hasFreeEdge := by
  have hat : ∀ {α : Type} [Primcodable α] {c : α → ℕ × List (List ℕ)} {a b : α → ℕ}
      {m : α → List ℕ}, Primrec c → Primrec a → Primrec b → Primrec m →
      Primrec fun x => Conjugacy.isTriangleAt (c x) (a x) (b x) (m x) :=
    fun hc ha hb hm =>
      have hl := primrec_faceLabels hc hm
      have hlab : ∀ {a}, Primrec a → Primrec fun x => Conjugacy.hasLabel _ (a x) := fun ha =>
        primrec_list_any hl (Primrec.eq.comp Primrec.snd (ha.comp Primrec.fst)).decide.to₂
      Primrec.and.comp (Primrec.and.comp
        (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.const 3)).decide (hlab ha))
        (hlab hb)
  have hrim : Primrec₂ fun (e : ℕ × List (List ℕ)) (p : ℕ × ℕ) =>
      Conjugacy.isRimPair e p.1 p.2 := by
    have hp1 : Primrec fun q : (ℕ × List (List ℕ)) × ℕ × ℕ => q.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hp2 : Primrec fun q : (ℕ × List (List ℕ)) × ℕ × ℕ => q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hany : Primrec₂ fun (q : (ℕ × List (List ℕ)) × ℕ × ℕ) (m : List ℕ) =>
        Conjugacy.isTriangleAt q.1 q.2.1 q.2.2 m :=
      (hat (Primrec.fst.comp Primrec.fst) (hp1.comp Primrec.fst) (hp2.comp Primrec.fst)
        Primrec.snd).to₂
    have h0 : Primrec fun q : (((ℕ × List (List ℕ)) × ℕ × ℕ) × List ℕ) × List ℕ => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have huniq : Primrec₂ fun (q : ((ℕ × List (List ℕ)) × ℕ × ℕ) × List ℕ) (m : List ℕ) =>
        !(Conjugacy.isTriangleAt q.1.1 q.1.2.1 q.1.2.2 q.2 &&
          Conjugacy.isTriangleAt q.1.1 q.1.2.1 q.1.2.2 m) ||
        decide (Conjugacy.faceLabels q.1.1 q.2 = Conjugacy.faceLabels q.1.1 m) :=
      (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
          (hat (Primrec.fst.comp h0) (hp1.comp h0) (hp2.comp h0) (Primrec.snd.comp Primrec.fst))
          (hat (Primrec.fst.comp h0) (hp1.comp h0) (hp2.comp h0) Primrec.snd)))
        (Primrec.eq.comp
          (primrec_faceLabels (Primrec.fst.comp h0) (Primrec.snd.comp Primrec.fst))
          (primrec_faceLabels (Primrec.fst.comp h0) Primrec.snd)).decide).to₂
    have hmem : Primrec fun q : (ℕ × List (List ℕ)) × ℕ × ℕ => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact Primrec.and.comp (Primrec.and.comp
      (Primrec.not.comp (Primrec.eq.comp hp1 hp2).decide) (primrec_list_any hmem hany))
      (primrec_list_all hmem (primrec_list_all (hmem.comp Primrec.fst) huniq).to₂)
  have hr : Primrec fun e : ℕ × List (List ℕ) => List.range (e.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)
  exact (Primrec.eq.comp (primrec_list_filter (Primrec.list_flatMap hr
    (Primrec.list_map (hr.comp Primrec.fst)
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂) hrim)
    (Primrec.const [])).not.decide

variable {e : ℕ × List (List ℕ)}

/-- **The search decides exactness on the triangles.** -/
theorem isExactPiece_iff (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1) :
    isExactPiece e = true ↔ HasExactCocycles (Conjugacy.listComplex e) := by
  classical
  have hmem : ∀ u ∈ e.2, ∀ i : Fin 3, u.getD i 0 ∈ u := fun u hu i => by
    rw [List.getD_eq_getElem _ _ (i.2.trans_eq (he u hu).1.symm)]
    exact List.getElem_mem _
  have hlt : ∀ u ∈ e.2, ∀ i : Fin 3, u.getD i 0 < e.1 + 1 := fun u hu i =>
    Nat.lt_succ_of_le ((he u hu).2.2 _ (hmem u hu i))
  refine exactSearch_iff (test := fun p => e.2.all p) (· ∈ e.2)
    (fun p => List.all_eq_true) hlt (fun u hu => ?_) (fun t ht => ?_)
  · have hin : ∀ i : Fin 3, (⟨_, hlt u hu i⟩ : Fin (e.1 + 1)) ∈ Conjugacy.faceOfList e u :=
      fun i => Conjugacy.mem_faceOfList.2 (hmem u hu i)
    exact ⟨_, Conjugacy.map_faceOfList_mem hu ⟨_, hin 0⟩,
      fun i => Finset.mem_map_of_mem _ (hin i)⟩
  · obtain ⟨s, rfl⟩ := Conjugacy.exists_map_eq_of_mem_faces e ht
    obtain ⟨-, u, hu, hs⟩ := (Conjugacy.mem_faces_listComplex e).1 ht
    refine ⟨u, hu, fun x hx => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hx
    have hidx : u.idxOf (v : ℕ) < u.length := List.idxOf_lt_length_of_mem (hs v hv)
    refine ⟨⟨_, hidx.trans_eq (he u hu).1⟩, congrArg Canon.unitVertex (Fin.ext ?_)⟩
    show (v : ℕ) = u.getD (u.idxOf (v : ℕ)) 0
    rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]

/-- Simply connected listed triangles have exact cocycles. -/
theorem isExactPiece_of_simplyConnected
    (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e))
    [SimplyConnectedSpace (tetrahedraSpace e)] : isExactPiece e = true := by
  have := hM.locallyPathConnectedSpace
  rw [isExactPiece_iff he]
  let h := Homeomorph.setCongr (Conjugacy.space_listComplex e)
  have : SimplyConnectedSpace (Conjugacy.listComplex e).space :=
    h.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
  have : LocallyPathConnectedSpace (Conjugacy.listComplex e).space :=
    h.isOpenEmbedding.locallyPathConnectedSpace
  refine hasExactCocycles_of_simplyConnected (Conjugacy.finite_faces_listComplex e) fun x => ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

/-- There is a free edge exactly when the surface has boundary. -/
theorem hasFreeEdge_iff (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e)) :
    hasFreeEdge e = true ↔ (Canon.manifoldBoundary 2 (tetrahedraSpace e)).Nonempty := by
  classical
  have hT := TopManifold.IsTopologicalManifold.ofOther hM
  rw [hasFreeEdge, decide_eq_true_iff, ← TopManifold.boundary_eq_other_of_other hM]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨i, j, -, -, hij⟩ := (Conjugacy.isRimPair_iff hT).1 (List.mem_filter.1 hp).2
    obtain ⟨-, t, ht, het⟩ := Canon.TriangleSurface.mem_edges.1
      (Canon.TriangleSurface.boundary_subset_edges hij)
    have hi : Canon.unitVertex i ∈ tetrahedraSpace e :=
      (Conjugacy.space_listComplex e).subset ((Conjugacy.listComplex e).subset_space
        ((Canon.mem_topFaces _).1 ht).1 (het (Finset.mem_insert_self _ _)))
    exact ⟨⟨_, hi⟩, (Conjugacy.mem_boundary_iff_mem_edge hT _).2
      ⟨_, hij, subset_convexHull ℝ _ (Finset.mem_insert_self _ _)⟩⟩
  · rintro hne h
    rw [Conjugacy.boundary_eq_empty_of_rimPairs hT h] at hne
    exact not_nonempty_empty hne

/-- **Exact connected surfaces are spheres and discs.** -/
theorem nonempty_homeomorph_of_isExactPiece
    (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e))
    [ConnectedSpace (tetrahedraSpace e)] (hex : isExactPiece e = true) :
    Nonempty (tetrahedraSpace e ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
      Nonempty (tetrahedraSpace e ≃ₜ closedBall (0 : ℂ) 1) := by
  have := compactSpace_tetrahedraSpace (d := e)
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace e) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ := (inferInstance : Nonempty (tetrahedraSpace e))
  have hone : Canon.homTwoCard (tetrahedraSpace e) = 1 := by
    rw [Canon.homTwoCard_eq x, Nat.card_eq_one_iff_unique]
    exact ⟨subsingleton_of_forall_eq 1 fun φ => ((isExactPiece_iff he).1 hex).hom_eq_one
      (Conjugacy.finite_faces_listComplex e) (Conjugacy.space_listComplex e).superset
      (fun s hs _ => ((Conjugacy.listComplex e).convexHull_subset_space hs).trans
        (Conjugacy.space_listComplex e).subset)
      (TopManifold.IsTopologicalManifold.ofOther hM).semilocallySimplyConnected x φ, ⟨1⟩⟩
  rcases (Canon.manifoldBoundary 2 (tetrahedraSpace e)).eq_empty_or_nonempty with hb | hb
  · exact .inl (Canon.nonempty_homeomorph_sphere_of_homTwoCard_eq_one hM hb hone)
  · have : SimplyConnectedSpace (tetrahedraSpace e) := by
      refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
      have : Subsingleton (FundamentalGroup (tetrahedraSpace e) y) :=
        not_nontrivial_iff_subsingleton.1 fun _ => by
          have := hM.two_le_homTwoCard hb y
          omega
      exact Path.Homotopic.Quotient.exact
        (Subsingleton.elim (α := FundamentalGroup (tetrahedraSpace e) y) _ _)
    exact .inr (Canon.nonempty_homeomorph_closedBall_of_simplyConnected hM hb)

end NormalSurfaces.Haken.Hierarchy
