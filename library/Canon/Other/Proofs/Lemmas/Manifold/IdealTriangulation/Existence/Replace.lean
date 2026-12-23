import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Marking
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Polygon

/-!
# Replacing some faces of a triangulation by one polygon

Faces, edges and marked points of an ideal triangulation that together fill the inside of one
polygon, and possibly some new arcs, are replaced by the fan of that polygon; this gives an ideal
triangulation with fewer or the same marked points.

## Main definitions

* `Canon.IdealArc.unmark`: an arc seen in the surface with fewer marked points.

## Main results

* `Canon.IdealTriangulation.exists_replace_region`
-/

noncomputable section

open Set Function

namespace Canon

variable {S : MarkedSurface} {V V' : Finset S.carrier}

/-- An ideal arc whose ends stay marked, seen in the surface with fewer marked points. -/
def IdealArc.unmark (a : IdealArc (S.withMarked V)) (hV : V' ⊆ V)
    (h : a 0 ∈ V' ∧ a 1 ∈ V') : IdealArc (S.withMarked V') :=
  { toFun := a.toFun
    continuousOn := a.continuousOn
    zero_mem := h.1
    one_mem := h.2
    injOn := a.injOn
    notMem_marked := fun t ht hm => a.notMem_marked t ht (hV hm)
    contMDiffOn := a.contMDiffOn
    immersion := a.immersion
    interior_or_boundary := a.interior_or_boundary }

namespace IdealTriangulation

/-- The faces in `F`, the edges in `D` and the points of `V` outside `V'` are replaced by the fan
of a polygon with the same inside, up to new arcs. -/
theorem exists_replace_region (hV : V' ⊆ V) (T : IdealTriangulation (S.withMarked V))
    {κ : Type} [Fintype κ] (new : κ → IdealArc (S.withMarked V'))
    (hnew : Pairwise fun x y => Disjoint (new x).inner (new y).inner)
    (F : Set (Fin T.numFaces)) (D : Set (Fin T.numEdges))
    (hends : ∀ i ∉ D, T.edge i 0 ∈ V' ∧ T.edge i 1 ∈ V')
    (hkeep : ∀ f ∉ F, ∀ n, T.side f n ∉ D)
    {k : ℕ} (hk : 0 < k) {G : EuclideanPlane → S.carrier}
    (rim : Fin (k + 2) → {i // i ∉ D} ⊕ κ)
    (hGc : ContinuousOn G stdTriangle) (hGi : InjOn G stdTriangleInterior)
    (hGint : MapsTo G stdTriangleInterior S.interior)
    (hsplit : Disjoint (⋃ x, (new x).inner) (G '' stdTriangleInterior))
    (hregion : (⋃ x, (new x).inner) ∪ G '' stdTriangleInterior =
      (⋃ f ∈ F, T.face f '' stdTriangleInterior) ∪ (⋃ i ∈ D, (T.edge i).inner) ∪
        ((V : Set S.carrier) \ V'))
    (hmark : ∀ j ≤ k + 2, G (polygonRim ((k : ℝ) + 2) (j : ℕ)) ∈ V')
    (hrim : ∀ j : Fin (k + 2), BijOn (fun t => G (polygonRim ((k : ℝ) + 2) t))
      (Ioo ((j : ℕ) : ℝ) (((j : ℕ) : ℝ) + 1))
      (Sum.elim (fun i => (T.edge i.1).inner) (fun x => (new x).inner) (rim j)))
    (hrimcount : ∀ i : {i // i ∉ D},
      {p : Fin T.numFaces × Fin 3 | p.1 ∈ F ∧ T.side p.1 p.2 = i}.ncard =
        {j | rim j = .inl i}.ncard)
    (hnewcount : ∀ x, ((new x).IsBoundary → {j | rim j = .inr x}.ncard = 1) ∧
      ((new x).IsInterior → {j | rim j = .inr x}.ncard = 2)) :
    ∃ T' : IdealTriangulation (S.withMarked V'),
      ∃ e : ({i // i ∉ D} ⊕ κ) ⊕ Fin (k - 1) ≃ Fin T'.numEdges,
        (∀ i, (T'.edge (e (.inl (.inl i)))).toFun = (T.edge i.1).toFun) ∧
          (∀ x, T'.edge (e (.inl (.inr x))) = new x) ∧
          ∀ q : Fin (k - 1), T'.edge (e (.inr q)) 0 = G (polygonRim ((k : ℝ) + 2) 0) ∧
            T'.edge (e (.inr q)) 1 =
              G (polygonRim ((k : ℝ) + 2) ((((q : ℕ) + 2 : ℕ)) : ℝ)) := by
  classical
  set R := (⋃ f ∈ F, T.face f '' stdTriangleInterior) ∪ (⋃ i ∈ D, (T.edge i).inner) ∪
    ((V : Set S.carrier) \ V') with hR
  have hinR : ∀ x, (new x).inner ⊆ R := fun x y hy =>
    hregion.subset (.inl (mem_iUnion.2 ⟨x, hy⟩))
  have hGR : G '' stdTriangleInterior ⊆ R := fun y hy => hregion.subset (.inr hy)
  have hfaceR : ∀ f ∉ F, Disjoint (T.face f '' stdTriangleInterior) R := fun f hf => by
    rw [disjoint_left]
    rintro y hy ((h | h) | h)
    · obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (T.face_disjoint (fun e : f = g => hf (e ▸ hg))) hy hyg
    · obtain ⟨i, -, hyi⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (T.edge_face_disjoint i f) hyi hy
    · obtain ⟨z, hz, rfl⟩ := hy
      exact T.notMem_marked f z hz h.1
  have hedgeR : ∀ i ∉ D, Disjoint (T.edge i).inner R := fun i hi => by
    rw [disjoint_left]
    rintro y hy ((h | h) | h)
    · obtain ⟨g, -, hyg⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (T.edge_face_disjoint i g) hy hyg
    · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (T.edge_disjoint fun e => hi (by rwa [e])) hy hyl
    · obtain ⟨t, ht, rfl⟩ := hy
      exact (T.edge i).notMem_marked t ht h.1
  have hmarkR : ∀ y ∈ R, y ∉ V' := by
    rintro y ((h | h) | h) hy
    · obtain ⟨g, -, z, hz, rfl⟩ := mem_iUnion₂.1 h
      exact T.notMem_marked g z hz (hV hy)
    · obtain ⟨i, -, t, ht, rfl⟩ := mem_iUnion₂.1 h
      exact (T.edge i).notMem_marked t ht (hV hy)
    · exact h.2 hy
  let edge : {i // i ∉ D} ⊕ κ → IdealArc (S.withMarked V') :=
    Sum.elim (fun i => (T.edge i.1).unmark hV (hends i.1 i.2)) new
  have hinner : ∀ x, (edge x).inner =
      Sum.elim (fun i => (T.edge i.1).inner) (fun y => (new y).inner) x := by
    rintro (i | x) <;> rfl
  let side : {f // f ∉ F} → Fin 3 → {i // i ∉ D} ⊕ κ := fun f n =>
    .inl ⟨T.side f.1 n, hkeep f.1 f.2 n⟩
  have hcount : ∀ i : {i // i ∉ D},
      {p : {f // f ∉ F} × Fin 3 | side p.1 p.2 = .inl i}.ncard + {j | rim j = .inl i}.ncard =
        {p : Fin T.numFaces × Fin 3 | T.side p.1 p.2 = i}.ncard := fun i => by
    rw [← hrimcount i, ← ncard_image_of_injective
      {p : {f // f ∉ F} × Fin 3 | side p.1 p.2 = .inl i}
      (Subtype.val_injective.prodMap (injective_id (α := Fin 3))), ← ncard_union_eq ?_]
    · refine congrArg Set.ncard (subset_antisymm ?_ fun p hp => ?_)
      · rintro p (⟨q, hq, rfl⟩ | hp)
        exacts [congrArg Subtype.val (Sum.inl.inj hq), hp.2]
      · by_cases h : p.1 ∈ F
        · exact .inr ⟨h, hp⟩
        · exact .inl ⟨(⟨p.1, h⟩, p.2), congrArg Sum.inl (Subtype.ext hp), rfl⟩
    · rw [disjoint_left]
      rintro _ ⟨q, -, rfl⟩ ⟨h, -⟩
      exact q.1.2 h
  obtain ⟨T', e, he, hchord⟩ := exists_idealTriangulation_of_polygon (S := S.withMarked V') edge
    side (fun f => T.face f.1) (fun f => T.face_continuousOn f.1) (fun f => T.face_injOn f.1)
    (fun f z hz => ⟨T.face_mem_interior f.1 hz, fun h => T.notMem_marked f.1 z hz (hV h)⟩)
    (fun f n => T.face_side f.1 n)
    (by
      rintro (i | x) (j | y) hne <;> simp only [hinner, Sum.elim_inl, Sum.elim_inr]
      · exact T.edge_disjoint fun e => hne (congrArg Sum.inl (Subtype.ext e))
      · exact (hedgeR i.1 i.2).mono_right (hinR y)
      · exact ((hedgeR j.1 j.2).mono_right (hinR x)).symm
      · exact hnew fun e => hne (congrArg Sum.inr e))
    (fun f g hne => T.face_disjoint fun e => hne (Subtype.ext e))
    (by
      rintro (i | x) f <;> simp only [hinner, Sum.elim_inl, Sum.elim_inr]
      · exact T.edge_face_disjoint _ _
      · exact ((hfaceR f.1 f.2).mono_right (hinR x)).symm)
    hk rim hGc hGi
    (fun z hz => ⟨hGint hz, hmarkR _ (hGR (mem_image_of_mem G hz))⟩) hmark
    (fun j => by rw [hinner]; exact hrim j)
    (by
      rintro (i | x) <;> simp only [hinner, Sum.elim_inl, Sum.elim_inr]
      · exact (hedgeR i.1 i.2).mono_right hGR
      · exact hsplit.mono_left (subset_iUnion (fun y => (new y).inner) x))
    (fun f => (hfaceR f.1 f.2).mono_right hGR)
    (fun y => by
      by_cases hy : y ∈ R
      · rcases hregion.superset hy with h | h
        · obtain ⟨x, hx⟩ := mem_iUnion.1 h
          exact .inr (.inl ⟨.inr x, hx⟩)
        · exact .inr (.inr (.inr h))
      rcases T.cover y with h | ⟨i, h⟩ | ⟨f, h⟩
      · exact .inl (by_contra fun h' => hy (.inr ⟨h, h'⟩))
      · exact .inr (.inl ⟨.inl ⟨i, fun hi => hy (.inl (.inr (mem_biUnion hi h)))⟩, h⟩)
      · exact .inr (.inr (.inl ⟨⟨f, fun hf => hy (.inl (.inl (mem_biUnion hf h)))⟩, h⟩)))
    (fun x hx => by
      rcases x with i | x
      · rw [hcount]; exact T.ncard_boundary i.1 hx
      · rw [show {p : {f // f ∉ F} × Fin 3 | side p.1 p.2 = .inr x} = ∅ by simp [side],
          ncard_empty, zero_add]
        exact (hnewcount x).1 hx)
    (fun x hx => by
      rcases x with i | x
      · rw [hcount]; exact T.ncard_interior i.1 hx
      · rw [show {p : {f // f ∉ F} × Fin 3 | side p.1 p.2 = .inr x} = ∅ by simp [side],
          ncard_empty, zero_add]
        exact (hnewcount x).2 hx)
  exact ⟨T', e, fun i => congrArg IdealArc.toFun (he (.inl i)), fun x => he (.inr x), hchord⟩

end IdealTriangulation

end Canon

end
