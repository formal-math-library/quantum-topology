/-
The tree of the reflection group of a cut piece.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Tree
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# The reflection group of a piece along a tree of pieces

A tree of pieces attaches to every vertex the parent faces with a half there. These sets decompose
the graph of the parent along the tree, so the reflection group of the parent acts on a tree over
the given one. The reflection groups of the kept faces at a vertex and across an edge are the
stabilisers of the vertex and of the edge, and two translates of edges are the same edge exactly
when they are equal in that tree.

## Main results

* `Manifold3.Pattern.TreeOfPieces.isTreeDecomposition`: the decomposition.
* `Manifold3.Pattern.TreeOfPieces.mem_vertexGroup_iff`,
  `Manifold3.Pattern.TreeOfPieces.mem_edgeGroup_iff`: the two groups as stabilisers.
* `Manifold3.Pattern.TreeOfPieces.sameEdge_iff`: equality of translated edges.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open CoxeterExtension

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType}
  (𝒯 : TreeOfPieces G D σ V K N)

/-- The parent faces with a half at a vertex. -/
def parentFaces (x : V) : Set F := {u | ∃ k, 𝒯.kv k = x ∧ 𝒯.old k = u}

/-- The sets of parent faces move with the vertices. -/
theorem smul_mem_parentFaces (g : G) {x : V} {u : F} (hu : u ∈ 𝒯.parentFaces x) :
    g • u ∈ 𝒯.parentFaces (g • x) := by
  obtain ⟨k, rfl, rfl⟩ := hu
  exact ⟨g • k, 𝒯.kv_smul g k, 𝒯.old_smul g k⟩

/-- The sets of parent faces decompose the graph of the parent along the tree. -/
theorem isTreeDecomposition : IsTreeDecomposition 𝒯.T D 𝒯.parentFaces where
  isTree := 𝒯.isTree
  exists_mem u := by
    obtain ⟨k, hk⟩ := 𝒯.old_surjective u
    exact ⟨_, k, rfl, hk⟩
  exists_mem_of_adj h := by
    obtain ⟨k, k', hkv, hk, hk'⟩ := 𝒯.adj_lift h
    exact ⟨𝒯.kv k, ⟨k, rfl, hk⟩, k', hkv.symm, hk'⟩
  mem_of_mem_path {u x y} p hp hx hy w hw := by
    classical
    obtain ⟨q⟩ := 𝒯.connected_old u ⟨x, hx⟩ ⟨y, hy⟩
    let q' : 𝒯.T.Walk x y := q.map (SimpleGraph.Embedding.induce _).toHom
    have hq : p = q'.toPath.val :=
      congrArg Subtype.val
        ((𝒯.isTree.isAcyclic.subsingleton_path x y).elim ⟨p, hp⟩ q'.toPath)
    rw [hq] at hw
    have hw' : w ∈ q'.support := q'.support_toPath_subset_support hw
    have hmap : w ∈ q.support.map _ := (SimpleGraph.Walk.support_map _ q) ▸ hw'
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hmap
    exact z.2

variable (hD : IsInvariant G D)

/-- The group of the kept faces at a vertex: fixing the vertex, the reflections of faces there. -/
theorem mem_vertexGroup_iff {x : V} {z : Ext hD} :
    z ∈ 𝒯.vertexGroup hD x ↔ z.right • x = x ∧ z.left ∈ setGroup D (𝒯.parentFaces x) :=
  mem_map_incl_sup_closure_gen_iff hD (MulAction.stabilizer G x) _ (fun g hg u hu => by
    have := 𝒯.smul_mem_parentFaces g hu
    rwa [show g • x = x from hg] at this) z

/-- The group of an edge: fixing both ends, the reflections of the faces crossing it. -/
theorem mem_edgeGroup_iff {e : V × V} {z : Ext hD} :
    z ∈ 𝒯.edgeGroup hD e ↔ (z.right • e.1 = e.1 ∧ z.left ∈ setGroup D (𝒯.parentFaces e.1)) ∧
      z.right • e.2 = e.2 ∧ z.left ∈ setGroup D (𝒯.parentFaces e.2) := by
  have hset : {u | ∃ k k', 𝒯.kv k = e.1 ∧ 𝒯.kv k' = e.2 ∧ 𝒯.old k = u ∧ 𝒯.old k' = u} =
      𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 :=
    Set.ext fun u => ⟨fun ⟨k, k', h₁, h₂, h₃, h₄⟩ => ⟨⟨k, h₁, h₃⟩, k', h₂, h₄⟩,
      fun ⟨⟨k, h₁, h₃⟩, k', h₂, h₄⟩ => ⟨k, k', h₁, h₂, h₃, h₄⟩⟩
  rw [edgeGroup, hset, mem_map_incl_sup_closure_gen_iff hD _ _ (fun g hg u hu => ?_),
    Subgroup.mem_inf, ← setGroup_inf, Subgroup.mem_inf, MulAction.mem_stabilizer_iff,
    MulAction.mem_stabilizer_iff]
  · tauto
  · have h₁ := 𝒯.smul_mem_parentFaces g hu.1
    have h₂ := 𝒯.smul_mem_parentFaces g hu.2
    rw [show g • e.1 = e.1 from (Subgroup.mem_inf.1 hg).1] at h₁
    rw [show g • e.2 = e.2 from (Subgroup.mem_inf.1 hg).2] at h₂
    exact ⟨h₁, h₂⟩

/-- The action of the reflection group of the parent on its tree. -/
abbrev treeHom : Ext hD →* Equiv.Perm (Development D 𝒯.parentFaces) :=
  developmentHom hD fun g {_ _} => 𝒯.smul_mem_parentFaces g

/-- The group of a vertex is its stabiliser. -/
theorem mem_vertexGroup_iff_treeHom {x : V} {z : Ext hD} :
    z ∈ 𝒯.vertexGroup hD x ↔
      𝒯.treeHom hD z (Development.cell 1 x) = Development.cell 1 x :=
  (𝒯.mem_vertexGroup_iff hD).trans (developmentHom_cell_one_eq_iff hD _ z x).symm

/-- The group of an edge fixes both its ends. -/
theorem mem_edgeGroup_iff_treeHom {e : V × V} {z : Ext hD} :
    z ∈ 𝒯.edgeGroup hD e ↔
      𝒯.treeHom hD z (Development.cell 1 e.1) = Development.cell 1 e.1 ∧
        𝒯.treeHom hD z (Development.cell 1 e.2) = Development.cell 1 e.2 := by
  rw [mem_edgeGroup_iff, treeHom, developmentHom_cell_one_eq_iff, developmentHom_cell_one_eq_iff]

/-- For edges at a common start, an element of its group carries the second to the first exactly
when they are the same edge. -/
theorem sameEdge_iff {e d : V × V} {g : Ext hD} (hd : d.1 = e.1)
    (hg : g ∈ 𝒯.vertexGroup hD e.1) :
    𝒯.SameEdge hD e d g ↔
      𝒯.treeHom hD g (Development.cell 1 d.2) = Development.cell 1 e.2 := by
  obtain ⟨hfix, hleft⟩ := (𝒯.mem_vertexGroup_iff hD).1 hg
  rw [treeHom, developmentHom_cell, map_one, mul_one, Development.cell_eq_cell, mul_one,
    Subgroup.inv_mem_iff]
  constructor
  · rintro ⟨γ, -, hγd, hmem⟩
    obtain ⟨-, hr, hl⟩ := (𝒯.mem_edgeGroup_iff hD).1 hmem
    have hγ : (g * (incl hD γ)⁻¹).right = g.right * γ⁻¹ := by simp
    have hl' : (g * (incl hD γ)⁻¹).left = g.left := by simp [incl]
    have hd₂ : γ • d.2 = e.2 := congrArg Prod.snd hγd
    rw [hγ, mul_smul, inv_smul_eq_iff.2 hd₂.symm] at hr
    rw [hl'] at hl
    exact ⟨hr, hr.symm ▸ hl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨g.right, hfix, Prod.ext (by rw [Prod.smul_fst, hd, hfix]) h₁, ?_⟩
    rw [mem_edgeGroup_iff]
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, right_incl,
      mul_inv_cancel, one_smul, true_and]
    have hl' : (g * (incl hD g.right)⁻¹).left = g.left := by simp [incl]
    rw [hl']
    exact ⟨hleft, h₁ ▸ h₂⟩

end Manifold3.Pattern.TreeOfPieces

end
