/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Swap
import Canon.Lemmas.StateSum.Graded.OpenGauge

/-!
# Renaming the vertices of a manifold with boundary

The state sum of the deletion of the apex `q` of a cone over the boundary is compared
with that of its image under a renaming of the vertices, which may reverse the orders of the
boundary simplices.  The weights at the boundary triangles change by the maps of the symmetry
of the label model, through a rule that refers to the renaming and to the cone at `q` alone, so
that complexes with the same cone at `q` get the same new weights.

* `StateSum.coneTriples`, `StateSum.IsConeTriangle`: the positively ordered triangles of the
  cone.
* `StateSum.LabelModel.lowerFaceWeights`: the new weights for a renaming that moves one vertex
  down.
* `StateSum.LabelModel.faceSum_map_deletion_of_forall_lt`: the renaming of one vertex.
-/

open PreAbstractSimplicialComplex TensorNetwork

universe u v w x

namespace StateSum

section Cone

variable {V : Type*}

/-- The ordered triples that a positive ordering starting with `q` continues with. -/
def coneTriples (P : Set (Fin 4 → V)) (q : V) : Set (V × V × V) :=
  {r | ![q, r.1, r.2.1, r.2.2] ∈ P}

/-- A triple of vertices that, in this order or with the first two exchanged, belongs to a
family of triples. -/
def IsConeTriangle (G : Set (V × V × V)) (x y z : V) : Prop :=
  (x, y, z) ∈ G ∨ (y, x, z) ∈ G

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)} {q : V}
  {x y z : V}

/-- The entries of a triangle of the cone at `q` span a face with `q`. -/
theorem insert_mem_of_isConeTriangle (hP : K.IsOrientation P)
    (h : IsConeTriangle (coneTriples P q) x y z) : ({q, x, y, z} : Finset V) ∈ K.faces := by
  rcases h with h | h
  · convert (hP.1 _ h).2 using 1
    ext w
    simp [Fin.exists_fin_succ, eq_comm]
  · convert (hP.1 _ h).2 using 1
    ext w
    simp [Fin.exists_fin_succ, eq_comm]
    tauto

/-- A triangle of the cone at `q` is given by vertices of the complex that differ from `q`. -/
theorem mem_vertices_of_isConeTriangle (hP : K.IsOrientation P)
    (h : IsConeTriangle (coneTriples P q) x y z) :
    x ∈ K.vertices ∧ y ∈ K.vertices ∧ z ∈ K.vertices ∧ x ≠ q ∧ y ≠ q ∧ z ≠ q := by
  have hm := insert_mem_of_isConeTriangle hP h
  refine ⟨subset_vertices_of_mem hm (by simp), subset_vertices_of_mem hm (by simp),
    subset_vertices_of_mem hm (by simp), ?_⟩
  rcases h with h | h
  · have := (hP.1 _ h).1
    exact ⟨fun e => absurd (@this 1 0 e) (by decide), fun e => absurd (@this 2 0 e) (by decide),
      fun e => absurd (@this 3 0 e) (by decide)⟩
  · have := (hP.1 _ h).1
    exact ⟨fun e => absurd (@this 2 0 e) (by decide), fun e => absurd (@this 1 0 e) (by decide),
      fun e => absurd (@this 3 0 e) (by decide)⟩

end Cone

section Ordered

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {P : Set (Fin 4 → V)}
  {q : V}

/-- A triangle of the deletion of `q` belongs to the cone at `q` exactly when it spans a face
with `q`. -/
theorem isConeTriangle_iff (hP : K.IsOrientation P) (t : (K.deletion q).OrdTriangle) :
    IsConeTriangle (coneTriples P q) t.1.1 t.1.2.1 t.1.2.2 ↔ insert q t.verts ∈ K.faces := by
  refine ⟨fun h => insert_mem_of_isConeTriangle hP h, fun h => ?_⟩
  by_cases ht : coneTuple q t ∈ P
  · exact Or.inl ht
  · refine Or.inr ?_
    have hswap := (hP.comp_swap_mem_iff (coneTuple_injective t.verts_mem.2)
      (by rw [image_coneTuple]; exact h) (i := 1) (j := 2) (by decide)).2 ht
    change ![q, t.1.2.1, t.1.1, t.1.2.2] ∈ P
    convert hswap using 1
    funext i
    fin_cases i <;> rfl

end Ordered

namespace LabelModel

variable {k : Type u} [Field k] {J : Type v} {I₀ : Type w} [Fintype I₀]
  {M : LabelModel.{u, v, w, x} k J I₀} (D : M.SwapData)
  {V W : Type*} [LinearOrder V] [LinearOrder W]

/-- The image of an increasing triangle with labels under a map that moves at most one of its
vertices down: the increasing triangle on the images, a reversed edge getting the dual label. -/
def sortedImage (f : V → W) (r : V × V × V × J × J × J) : W × W × W × J × J × J :=
  let (x, y, z, a, b, c) := r
  if f y < f x then (f y, f x, f z, b, a, D.star c)
  else if f z < f x then (f z, f x, f y, c, D.star a, D.star b)
  else if f z < f y then (f x, f z, f y, D.star a, c, b)
  else (f x, f y, f z, a, b, c)

open Classical in
/-- The weights of the boundary triangles of the image under a map `f` that moves one vertex
down: at the image of a triangle of the family `G` the pairing of the transported families with
the vector, or the covector, whose coordinates are the old weight; elsewhere one. -/
noncomputable def lowerFaceWeights (f : V → W) (G : Set (V × V × V)) (β : FaceWeights k J I₀ V) :
    FaceWeights k J I₀ W :=
  fun a b c la lb lc j =>
    Function.extend
      (fun r : {r : V × V × V × J × J × J //
          r.1 < r.2.1 ∧ r.2.1 < r.2.2.1 ∧ IsConeTriangle G r.1 r.2.1 r.2.2.1} =>
        sortedImage D f r.1)
      (fun r =>
        let (x, y, z, p, q, s) := r.1
        if (x, y, z) ∈ G then
          M.pairing p q s (∑ i, β x y z p q s i • M.B p q s i) (lowerB' M D f x y z p q s j)
        else
          M.pairing p q s (lowerB M D f x y z p q s j) (∑ i, β x y z p q s i • M.B' p q s i))
      (fun _ => 1) (a, b, c, la, lb, lc)

variable {D} {f : V → W} {U : Set V}

omit [LinearOrder V] in
/-- The vertices of the image of an increasing triangle are the images of its vertices. -/
theorem sortedImage_verts (r : V × V × V × J × J × J) :
    ({(sortedImage D f r).1, (sortedImage D f r).2.1, (sortedImage D f r).2.2.1} : Finset W) =
      {f r.1, f r.2.1, f r.2.2.1} := by
  obtain ⟨x, y, z, a, b, c⟩ := r
  unfold sortedImage
  ext w
  dsimp only
  split_ifs <;> simp <;> tauto

/-- An increasing triangle with labels on points where the map is injective is determined by
its image. -/
theorem sortedImage_injective (hf : Set.InjOn f U) {r r' : V × V × V × J × J × J}
    (hr : r.1 < r.2.1 ∧ r.2.1 < r.2.2.1) (hr' : r'.1 < r'.2.1 ∧ r'.2.1 < r'.2.2.1)
    (hU : r.1 ∈ U ∧ r.2.1 ∈ U ∧ r.2.2.1 ∈ U) (hU' : r'.1 ∈ U ∧ r'.2.1 ∈ U ∧ r'.2.2.1 ∈ U)
    (h : sortedImage D f r = sortedImage D f r') : r = r' := by
  have hs := sortedImage_verts (D := D) (f := f) r
  rw [h, sortedImage_verts] at hs
  obtain ⟨x, y, z, a, b, c⟩ := r
  obtain ⟨x', y', z', a', b', c'⟩ := r'
  simp only at hr hr' hU hU' hs
  have hset : ({x, y, z} : Finset V) = {x', y', z'} := by
    have hsub : ∀ {u₁ u₂ u₃ w₁ w₂ w₃ : V}, u₁ ∈ U → u₂ ∈ U → u₃ ∈ U → w₁ ∈ U → w₂ ∈ U → w₃ ∈ U →
        ({f u₁, f u₂, f u₃} : Finset W) ⊆ {f w₁, f w₂, f w₃} →
          ({u₁, u₂, u₃} : Finset V) ⊆ {w₁, w₂, w₃} := by
      intro u₁ u₂ u₃ w₁ w₂ w₃ h₁ h₂ h₃ k₁ k₂ k₃ hh u hu
      have hu' : f u ∈ ({f w₁, f w₂, f w₃} : Finset W) := hh (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl <;> simp)
      have huU : u ∈ U := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' ⊢
      exact hu'.imp (hf huU k₁) (Or.imp (hf huU k₂) (hf huU k₃))
    exact Finset.Subset.antisymm
      (hsub hU.1 hU.2.1 hU.2.2 hU'.1 hU'.2.1 hU'.2.2 hs.symm.subset)
      (hsub hU'.1 hU'.2.1 hU'.2.2 hU.1 hU.2.1 hU.2.2 hs.subset)
  have hl : [x, y, z] = [x', y', z'] := by
    refine List.Perm.eq_of_pairwise (le := (· < ·))
      (fun a b _ _ hab hba => absurd hba (lt_asymm hab)) ?_ ?_ ?_
    · simp [hr.1, hr.2, hr.1.trans hr.2]
    · simp [hr'.1, hr'.2, hr'.1.trans hr'.2]
    · refine List.perm_of_nodup_nodup_toFinset_eq ?_ ?_ (by simpa using hset)
      · simp [hr.1.ne, hr.2.ne, (hr.1.trans hr.2).ne]
      · simp [hr'.1.ne, hr'.2.ne, (hr'.1.trans hr'.2).ne]
  simp only [List.cons.injEq, and_true] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  unfold sortedImage at h
  simp only at h
  split_ifs at h <;> simp_all

section Step

variable {K : PreAbstractSimplicialComplex V}

/-- The labelled image triangle of an ordered triangle, on which the map moves at most one vertex
down, is `sortedImage`. -/
theorem sortedImage_eq (hf : Set.InjOn f K.vertices) {v : V}
    (hlow : ∀ x ∈ K.vertices, ∀ y ∈ K.vertices, x < y → y ≠ v → f x < f y)
    (ℓ : K.OrdEdge → J) (t : K.OrdTriangle) :
    sortedImage D f (t.1.1, t.1.2.1, t.1.2.2, ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) =
      ((ordTriangleEquivMap hf t).1.1, (ordTriangleEquivMap hf t).1.2.1,
        (ordTriangleEquivMap hf t).1.2.2, mapLabel hf D.star ℓ (ordTriangleEquivMap hf t).edge0,
        mapLabel hf D.star ℓ (ordTriangleEquivMap hf t).edge1,
        mapLabel hf D.star ℓ (ordTriangleEquivMap hf t).edge2) := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hm⟩ := t
  have hv : ∀ u ∈ ({x, y, z} : Finset V), u ∈ K.vertices := fun u hu =>
    subset_vertices_of_mem hm hu
  have hxz : x < z := lt_trans hxy hyz
  have gy : y ≠ v → f x < f y := hlow x (hv x (by simp)) y (hv y (by simp)) hxy
  have gz : z ≠ v → f x < f z ∧ f y < f z := fun hz =>
    ⟨hlow x (hv x (by simp)) z (hv z (by simp)) hxz hz,
      hlow y (hv y (by simp)) z (hv z (by simp)) hyz hz⟩
  have hmem : ∀ a b c : W, ({a, b, c} : Finset W) = ({x, y, z} : Finset V).image f →
      ({a, b, c} : Finset W) ∈ (K.map f).faces := fun a b c e => mem_faces_map.2 ⟨_, hm, e.symm⟩
  unfold sortedImage
  simp only
  by_cases h1 : f y < f x
  · have hy : y = v := by_contra fun hy => lt_asymm h1 (gy hy)
    have h2 := (gz fun hz => hyz.ne (hy.trans hz.symm)).1
    have e : ({f y, f x, f z} : Finset W) = ({x, y, z} : Finset V).image f := by
      ext w
      simp
      tauto
    have key : ordTriangleEquivMap hf ⟨(x, y, z), hxy, hyz, hm⟩ =
        ⟨(f y, f x, f z), h1, h2, hmem _ _ _ e⟩ := ordTriangleEquivMap_eq hf e
    rw [if_pos h1, key]
    have e0 : ordEdgeEquivMap hf (OrdTriangle.edge1 ⟨(x, y, z), hxy, hyz, hm⟩) =
        OrdTriangle.edge0 ⟨(f y, f x, f z), h1, h2, hmem _ _ _ e⟩ := ordEdgeEquivMap_eq hf (by
      simp [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, Finset.image_insert])
    have e1 : ordEdgeEquivMap hf (OrdTriangle.edge0 ⟨(x, y, z), hxy, hyz, hm⟩) =
        OrdTriangle.edge1 ⟨(f y, f x, f z), h1, h2, hmem _ _ _ e⟩ := ordEdgeEquivMap_eq hf (by
      simp [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, Finset.image_insert])
    have e2 : ordEdgeEquivMap hf (OrdTriangle.edge2 ⟨(x, y, z), hxy, hyz, hm⟩) =
        OrdTriangle.edge2 ⟨(f y, f x, f z), h1, h2, hmem _ _ _ e⟩ := ordEdgeEquivMap_eq hf (by
      simp [OrdEdge.verts, OrdTriangle.edge2, Finset.image_insert, Finset.pair_comm])
    rw [← e0, ← e1, ← e2, mapLabel_map_of_lt hf _ _ (show f x < f z from h2),
      mapLabel_map_of_lt hf _ _ (show f y < f z from h1.trans h2),
      mapLabel_map_of_gt hf _ _ (show f y < f x from h1)]
  · have hxy' : f x < f y := (lt_or_gt_of_ne fun e => hxy.ne (hf (hv x (by simp))
      (hv y (by simp)) e)).resolve_right h1
    rw [if_neg h1]
    by_cases h2 : f z < f x
    · have e : ({f z, f x, f y} : Finset W) = ({x, y, z} : Finset V).image f := by
        ext w
        simp
        tauto
      have key : ordTriangleEquivMap hf ⟨(x, y, z), hxy, hyz, hm⟩ =
          ⟨(f z, f x, f y), h2, hxy', hmem _ _ _ e⟩ := ordTriangleEquivMap_eq hf e
      rw [if_pos h2, key]
      have e0 : ordEdgeEquivMap hf (OrdTriangle.edge2 ⟨(x, y, z), hxy, hyz, hm⟩) =
          OrdTriangle.edge0 ⟨(f z, f x, f y), h2, hxy', hmem _ _ _ e⟩ := ordEdgeEquivMap_eq hf (by
        simp [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge2, Finset.image_insert])
      have e1 : ordEdgeEquivMap hf (OrdTriangle.edge0 ⟨(x, y, z), hxy, hyz, hm⟩) =
          OrdTriangle.edge1 ⟨(f z, f x, f y), h2, hxy', hmem _ _ _ e⟩ := ordEdgeEquivMap_eq hf (by
        simp [OrdEdge.verts, OrdTriangle.edge0, OrdTriangle.edge1, Finset.image_insert,
          Finset.pair_comm])
      have e2 : ordEdgeEquivMap hf (OrdTriangle.edge1 ⟨(x, y, z), hxy, hyz, hm⟩) =
          OrdTriangle.edge2 ⟨(f z, f x, f y), h2, hxy', hmem _ _ _ e⟩ := ordEdgeEquivMap_eq hf (by
        simp [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, Finset.image_insert,
          Finset.pair_comm])
      rw [← e0, ← e1, ← e2, mapLabel_map_of_lt hf _ _ (show f x < f y from hxy'),
        mapLabel_map_of_gt hf _ _ (show f z < f y from h2.trans hxy'),
        mapLabel_map_of_gt hf _ _ (show f z < f x from h2)]
    · have hxz' : f x < f z := (lt_or_gt_of_ne fun e => hxz.ne (hf (hv x (by simp))
        (hv z (by simp)) e)).resolve_right h2
      rw [if_neg h2]
      by_cases h3 : f z < f y
      · have e : ({f x, f z, f y} : Finset W) = ({x, y, z} : Finset V).image f := by
          ext w
          simp
          tauto
        have key : ordTriangleEquivMap hf ⟨(x, y, z), hxy, hyz, hm⟩ =
            ⟨(f x, f z, f y), hxz', h3, hmem _ _ _ e⟩ := ordTriangleEquivMap_eq hf e
        rw [if_pos h3, key]
        have e0 : ordEdgeEquivMap hf (OrdTriangle.edge0 ⟨(x, y, z), hxy, hyz, hm⟩) =
            OrdTriangle.edge0 ⟨(f x, f z, f y), hxz', h3, hmem _ _ _ e⟩ :=
          ordEdgeEquivMap_eq hf (by
            simp [OrdEdge.verts, OrdTriangle.edge0, Finset.image_insert, Finset.pair_comm])
        have e1 : ordEdgeEquivMap hf (OrdTriangle.edge2 ⟨(x, y, z), hxy, hyz, hm⟩) =
            OrdTriangle.edge1 ⟨(f x, f z, f y), hxz', h3, hmem _ _ _ e⟩ :=
          ordEdgeEquivMap_eq hf (by
            simp [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, Finset.image_insert])
        have e2 : ordEdgeEquivMap hf (OrdTriangle.edge1 ⟨(x, y, z), hxy, hyz, hm⟩) =
            OrdTriangle.edge2 ⟨(f x, f z, f y), hxz', h3, hmem _ _ _ e⟩ :=
          ordEdgeEquivMap_eq hf (by
            simp [OrdEdge.verts, OrdTriangle.edge1, OrdTriangle.edge2, Finset.image_insert])
        rw [← e0, ← e1, ← e2, mapLabel_map_of_gt hf _ _ (show f z < f y from h3),
          mapLabel_map_of_lt hf _ _ (show f x < f y from hxy'),
          mapLabel_map_of_lt hf _ _ (show f x < f z from hxz')]
      · have hyz' : f y < f z := (lt_or_gt_of_ne fun e => hyz.ne (hf (hv y (by simp))
          (hv z (by simp)) e)).resolve_right h3
        have e : ({f x, f y, f z} : Finset W) = ({x, y, z} : Finset V).image f := by
          simp [Finset.image_insert]
        have key : ordTriangleEquivMap hf ⟨(x, y, z), hxy, hyz, hm⟩ =
            ⟨(f x, f y, f z), hxy', hyz', hmem _ _ _ e⟩ := ordTriangleEquivMap_eq hf e
        rw [if_neg h3, key]
        have e0 : ordEdgeEquivMap hf (OrdTriangle.edge0 ⟨(x, y, z), hxy, hyz, hm⟩) =
            OrdTriangle.edge0 ⟨(f x, f y, f z), hxy', hyz', hmem _ _ _ e⟩ :=
          ordEdgeEquivMap_eq hf (by
            simp [OrdEdge.verts, OrdTriangle.edge0, Finset.image_insert])
        have e1 : ordEdgeEquivMap hf (OrdTriangle.edge1 ⟨(x, y, z), hxy, hyz, hm⟩) =
            OrdTriangle.edge1 ⟨(f x, f y, f z), hxy', hyz', hmem _ _ _ e⟩ :=
          ordEdgeEquivMap_eq hf (by
            simp [OrdEdge.verts, OrdTriangle.edge1, Finset.image_insert])
        have e2 : ordEdgeEquivMap hf (OrdTriangle.edge2 ⟨(x, y, z), hxy, hyz, hm⟩) =
            OrdTriangle.edge2 ⟨(f x, f y, f z), hxy', hyz', hmem _ _ _ e⟩ :=
          ordEdgeEquivMap_eq hf (by
            simp [OrdEdge.verts, OrdTriangle.edge2, Finset.image_insert])
        rw [← e0, ← e1, ← e2, mapLabel_map_of_lt hf _ _ (show f y < f z from hyz'),
          mapLabel_map_of_lt hf _ _ (show f x < f z from hxz'),
          mapLabel_map_of_lt hf _ _ (show f x < f y from hxy')]

/-- **Renaming one vertex of a manifold with boundary.**  For a map `f` that is injective on the
vertices and the apex `q` and keeps the order of every pair of other vertices whose upper one is
not `v`, the state sum of the deletion of `q` is that of its image for the pulled back
edge weights, the weights at the boundary triangles becoming `lowerFaceWeights`. -/
theorem faceSum_map_deletion_of_forall_lt {P : Set (Fin 4 → V)} {q : V}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P)
    (hf : Set.InjOn f (insert q K.vertices)) {v : V}
    (hlow : ∀ x ∈ K.vertices, x ≠ q → ∀ y ∈ K.vertices, y ≠ q → x < y → y ≠ v → f x < f y)
    {S : V → V → J → k} {de' : W → W → J → k}
    (hS : ∀ e : (K.deletion q).OrdEdge, ∀ j, S e.1.2 e.1.1 (D.star j) = S e.1.1 e.1.2 j)
    (hde : ∀ x ∈ K.vertices, ∀ y ∈ K.vertices, de' (f x) (f y) = S x y)
    {β : FaceWeights k J I₀ V}
    (hβ : ∀ t : (K.deletion q).OrdTriangle, insert q t.verts ∉ K.faces →
      β t.1.1 t.1.2.1 t.1.2.2 = fun _ _ _ _ => 1) :
    faceSum M.gp M.gn de' (lowerFaceWeights D f (coneTriples P q) β)
        ((K.map f).deletion (f q)) ((f ∘ ·) '' P) =
      faceSum M.gp M.gn S β (K.deletion q) P := by
  classical
  have hf₀ : Set.InjOn f (K.deletion q).vertices :=
    hf.mono fun x hx => Or.inr (vertices_deletion_subset hx)
  have hlow₀ : ∀ x ∈ (K.deletion q).vertices, ∀ y ∈ (K.deletion q).vertices,
      x < y → y ≠ v → f x < f y := fun x hx y hy =>
    hlow x hx.1 (fun e => hx.2 (Finset.mem_singleton.2 e.symm)) y hy.1
      fun e => hy.2 (Finset.mem_singleton.2 e.symm)
  have hv : ∀ e : (K.deletion q).OrdEdge, e.1.1 ∈ K.vertices ∧ e.1.2 ∈ K.vertices := fun e =>
    ⟨subset_vertices_of_mem e.verts_mem.1 (by simp [OrdEdge.verts]),
      subset_vertices_of_mem e.verts_mem.1 (by simp [OrdEdge.verts])⟩
  simp only [← deletion_map hf]
  -- only the orderings that avoid `q` matter
  have hsign : ∀ σ : (K.deletion q).OrdTetrahedron,
      σ.toFun ∈ P ↔ σ.toFun ∈ deleteOrderings P q := fun σ =>
    ⟨fun h => ⟨h, fun i hi => σ.verts_mem.2 (σ.image_toFun ▸ mem_image_univ_iff.2 ⟨i, hi⟩)⟩,
      fun h => h.1⟩
  have hsign' : ∀ σ : ((K.deletion q).map f).OrdTetrahedron,
      σ.toFun ∈ (f ∘ ·) '' P ↔ σ.toFun ∈ (f ∘ ·) '' deleteOrderings P q := by
    intro σ
    refine ⟨?_, fun ⟨w, hw, e⟩ => ⟨w, hw.1, e⟩⟩
    rintro ⟨w, hw, e⟩
    refine ⟨w, ⟨hw, fun i hi => ?_⟩, e⟩
    have hm : σ.verts ∈ ((K.map f).deletion (f q)).faces := by
      rw [← deletion_map hf]
      exact σ.verts_mem
    refine hm.2 (σ.image_toFun ▸ mem_image_univ_iff.2 ⟨i, ?_⟩)
    rw [← e]
    exact congrArg f hi
  rw [faceSum_congr M.gp M.gn (fun _ => rfl) (fun _ => rfl) hsign',
    faceSum_congr (K := K.deletion q) M.gp M.gn (fun _ => rfl) (fun _ => rfl) hsign]
  unfold faceSum
  rw [← finsum_comp_equiv (mapLabel hf₀ D.star)]
  refine finsum_congr fun ℓ => ?_
  -- the value of the new weights at the image of a triangle
  let key := fun r : {r : V × V × V × J × J × J //
      r.1 < r.2.1 ∧ r.2.1 < r.2.2.1 ∧ IsConeTriangle (coneTriples P q) r.1 r.2.1 r.2.2.1} =>
    sortedImage D f r.1
  have hkey : ∀ {r r' : V × V × V × J × J × J}, r.1 < r.2.1 ∧ r.2.1 < r.2.2.1 →
      r'.1 < r'.2.1 ∧ r'.2.1 < r'.2.2.1 →
      r.1 ∈ K.vertices ∧ r.2.1 ∈ K.vertices ∧ r.2.2.1 ∈ K.vertices →
      r'.1 ∈ K.vertices ∧ r'.2.1 ∈ K.vertices ∧ r'.2.2.1 ∈ K.vertices →
      sortedImage D f r = sortedImage D f r' → r = r' :=
    sortedImage_injective (hf.mono fun x hx => Or.inr hx)
  have hU : ∀ {x y z : V}, IsConeTriangle (coneTriples P q) x y z →
      x ∈ K.vertices ∧ y ∈ K.vertices ∧ z ∈ K.vertices := fun h =>
    ⟨(mem_vertices_of_isConeTriangle hP h).1, (mem_vertices_of_isConeTriangle hP h).2.1,
      (mem_vertices_of_isConeTriangle hP h).2.2.1⟩
  have hinj : Function.Injective key := fun r r' h => Subtype.ext
    (hkey ⟨r.2.1, r.2.2.1⟩ ⟨r'.2.1, r'.2.2.1⟩ (hU r.2.2.2) (hU r'.2.2.2) h)
  let β₀ := fun (t : (K.deletion q).OrdTriangle) i =>
    β t.1.1 t.1.2.1 t.1.2.2 (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i
  let β₁ := fun (t : (K.deletion q).OrdTriangle) j =>
    lowerFaceWeights D f (coneTriples P q) β (ordTriangleEquivMap hf₀ t).1.1
      (ordTriangleEquivMap hf₀ t).1.2.1 (ordTriangleEquivMap hf₀ t).1.2.2
      (mapLabel hf₀ D.star ℓ (ordTriangleEquivMap hf₀ t).edge0)
      (mapLabel hf₀ D.star ℓ (ordTriangleEquivMap hf₀ t).edge1)
      (mapLabel hf₀ D.star ℓ (ordTriangleEquivMap hf₀ t).edge2) j
  have hin : ∀ t : (K.deletion q).OrdTriangle, insert q t.verts ∈ K.faces → ∀ j, β₁ t j =
      if coneTuple q t ∈ P then
        M.pairing _ _ _ (∑ i, β₀ t i • M.B (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i)
          (swapB' M D f ℓ t j)
      else M.pairing _ _ _ (swapB M D f ℓ t j)
        (∑ i, β₀ t i • M.B' (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2) i) := by
    intro t ht j
    simp only [β₁, lowerFaceWeights, ← sortedImage_eq hf₀ hlow₀ ℓ t]
    exact hinj.extend_apply _ _
      ⟨(t.1.1, t.1.2.1, t.1.2.2, ℓ t.edge0, ℓ t.edge1, ℓ t.edge2), t.2.1, t.2.2.1,
        (isConeTriangle_iff hP t).2 ht⟩
  have hout : ∀ t : (K.deletion q).OrdTriangle, insert q t.verts ∉ K.faces →
      (∀ i, β₀ t i = 1) ∧ ∀ j, β₁ t j = 1 := by
    intro t ht
    refine ⟨fun i => by simp only [β₀, hβ t ht], fun j => ?_⟩
    simp only [β₁, lowerFaceWeights, ← sortedImage_eq hf₀ hlow₀ ℓ t]
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨r, hr⟩
    have hr' : r.1 = (t.1.1, t.1.2.1, t.1.2.2, ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) :=
      hkey ⟨r.2.1, r.2.2.1⟩ ⟨t.2.1, t.2.2.1⟩ (hU r.2.2.2)
        ⟨subset_vertices_of_mem t.verts_mem.1 (by simp [OrdTriangle.verts]),
          subset_vertices_of_mem t.verts_mem.1 (by simp [OrdTriangle.verts]),
          subset_vertices_of_mem t.verts_mem.1 (by simp [OrdTriangle.verts])⟩ hr
    have := r.2.2.2
    rw [hr'] at this
    exact ht ((isConeTriangle_iff hP t).1 this)
  congr 1
  · have hgauge := M.finsum_deletion_eq hK hP ℓ (swapB M D f ℓ) (swapB' M D f ℓ)
      (isDualPair_swapB M D f ℓ) β₀ β₁
      (fun t ht j => by
        rw [hin t (image_coneTuple q t ▸ (hP.1 _ ht).2) j, if_pos ht])
      (fun t ht ht' j => by rw [hin t ht j, if_neg ht']) hout
    refine Eq.trans ?_ hgauge
    rw [← finsum_comp_equiv (mapState hf₀)]
    refine finsum_congr fun s => ?_
    congr 1
    · rw [← finprod_comp_equiv (ordTetrahedronEquivMap hf₀)]
      exact finprod_congr fun σ => tetScalar_map M hf₀ D (hP.deletion q) ℓ s σ
        (OrdTetrahedron.isLoweringPattern_of_forall_lt hf₀ (fun u hu x hx y hy =>
          hlow₀ x (subset_vertices_of_mem hu hx) y (subset_vertices_of_mem hu hy)) σ)
    · rw [← finprod_comp_equiv (ordTriangleEquivMap hf₀)]
      refine finprod_congr fun t => ?_
      simp only [faceScalar, mapState_map]
      rfl
  · rw [← finprod_comp_equiv (ordEdgeEquivMap hf₀)]
    refine finprod_congr fun e => ?_
    obtain ⟨hx, hy⟩ := hv e
    rcases map_lt_or_map_lt hf₀ e.verts_mem (by simp [OrdEdge.verts]) (by simp [OrdEdge.verts])
      e.2.1.ne with h | h
    · have he : ordEdgeEquivMap hf₀ e = ⟨(f e.1.1, f e.1.2), h,
          mem_faces_map.2 ⟨_, e.verts_mem, by simp [OrdEdge.verts, Finset.image_insert]⟩⟩ :=
        ordEdgeEquivMap_eq hf₀ (by simp [OrdEdge.verts, Finset.image_insert])
      rw [mapLabel_map_of_lt hf₀ D.star ℓ h, he, hde _ hx _ hy]
    · have he : ordEdgeEquivMap hf₀ e = ⟨(f e.1.2, f e.1.1), h,
          mem_faces_map.2 ⟨_, e.verts_mem, by
            simp [OrdEdge.verts, Finset.image_insert, Finset.pair_comm]⟩⟩ :=
        ordEdgeEquivMap_eq hf₀ (by simp [OrdEdge.verts, Finset.image_insert, Finset.pair_comm])
      rw [mapLabel_map_of_gt hf₀ D.star ℓ h, he, hde _ hy _ hx, hS]

end Step

end LabelModel

end StateSum
