/-
The reflection group of the kept faces of a child.
-/
import Canon.Lemmas.Manifold3.Pattern.TreeDecomposition

/-!
# Kept faces

The faces of a child piece that come from the parent form a full subgraph both of the child and of
the parent, so their reflection group embeds in both, with the group of the vertex as image in the
parent.  Through it a representation of a child restricts to the vertex group.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.keptToParent`, `Manifold3.Pattern.TreeOfPieces.keptToChild`: the
  two embeddings.

## Main results

* `Manifold3.Pattern.TreeOfPieces.range_keptToParent`: the image is the vertex group.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open CoxeterExtension

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType}
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- The kept faces at a vertex. -/
abbrev Kept (x : V) : Type := {k : K // 𝒯.kv k = x}

/-- The stabiliser of a vertex moves its kept faces. -/
instance (x : V) : MulAction (MulAction.stabilizer G x) (𝒯.Kept x) where
  smul g k := ⟨(g : G) • k.1, by rw [𝒯.kv_smul, k.2]; exact g.2⟩
  one_smul k := Subtype.ext (one_smul G k.1)
  mul_smul g h k := Subtype.ext (mul_smul (g : G) (h : G) k.1)

/-- Adjacency of kept faces. -/
def keptGraph (x : V) : SimpleGraph (𝒯.Kept x) :=
  𝒯.D'.comap fun k => Sum.inl k.1

/-- The graph of the kept faces is invariant. -/
theorem isInvariant_keptGraph (x : V) :
    IsInvariant (MulAction.stabilizer G x) (𝒯.keptGraph x) :=
  fun g _ _ h => 𝒯.adj'_smul (g : G) h

/-- The reflection group of the kept faces in that of the parent. -/
def keptToParent (x : V) : Ext (𝒯.isInvariant_keptGraph x) →* Ext hD :=
  map (𝒯.isInvariant_keptGraph x) hD (MulAction.stabilizer G x).subtype (fun k => 𝒯.old k.1)
    (fun g k => 𝒯.old_smul (g : G) k.1)
    fun k k' h => (𝒯.adj_old (k.2.trans k'.2.symm)).1 h

/-- The reflection group of the kept faces in that of the child. -/
def keptToChild (x : V) :
    Ext (𝒯.isInvariant_keptGraph x) →* Ext (𝒯.isInvariant_childGraph x) :=
  map (𝒯.isInvariant_keptGraph x) (𝒯.isInvariant_childGraph x) (MonoidHom.id _)
    (fun k => 𝒯.keptFace x k) (fun _ _ => rfl) fun _ _ h => h

/-- A reflection of a kept face in the parent. -/
@[simp] theorem keptToParent_gen (x : V) (k : 𝒯.Kept x) :
    𝒯.keptToParent hD x (gen (𝒯.isInvariant_keptGraph x) k) = gen hD (𝒯.old k.1) :=
  map_gen _ _ _ _ _ _ k

/-- An element of the stabiliser in the parent. -/
@[simp] theorem keptToParent_incl (x : V) (g : MulAction.stabilizer G x) :
    𝒯.keptToParent hD x (incl (𝒯.isInvariant_keptGraph x) g) = incl hD (g : G) :=
  map_incl _ _ _ _ _ _ g

/-- A reflection of a kept face in the child. -/
@[simp] theorem keptToChild_gen (x : V) (k : 𝒯.Kept x) :
    𝒯.keptToChild x (gen (𝒯.isInvariant_keptGraph x) k) =
      gen (𝒯.isInvariant_childGraph x) (𝒯.keptFace x k) :=
  map_gen _ _ _ _ _ _ k

/-- An element of the stabiliser in the child. -/
@[simp] theorem keptToChild_incl (x : V) (g : MulAction.stabilizer G x) :
    𝒯.keptToChild x (incl (𝒯.isInvariant_keptGraph x) g) =
      incl (𝒯.isInvariant_childGraph x) g :=
  map_incl _ _ _ _ _ _ g

/-- The embedding into the parent is injective. -/
theorem keptToParent_injective (x : V) : Function.Injective (𝒯.keptToParent hD x) :=
  map_injective _ _ _ _ _ _ Subtype.val_injective
    (fun k k' h => Subtype.ext (𝒯.old_injective (k.2.trans k'.2.symm) h))
    fun k k' h => (𝒯.adj_old (k.2.trans k'.2.symm)).2 h

/-- The embedding into the child is injective. -/
theorem keptToChild_injective (x : V) : Function.Injective (𝒯.keptToChild x) :=
  map_injective _ _ _ _ _ _ Function.injective_id
    (fun _ _ h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) fun _ _ h => h

/-- The image in the parent is the group of the vertex. -/
theorem range_keptToParent (x : V) : (𝒯.keptToParent hD x).range = 𝒯.vertexGroup hD x := by
  have hrange : Set.range (fun k : 𝒯.Kept x => 𝒯.old k.1) = 𝒯.parentFaces x :=
    Set.ext fun u => ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk, hu⟩ => ⟨⟨k, hk⟩, hu⟩⟩
  refine (Development.stabilizer_cell_one hD (fun g {_ _} => 𝒯.smul_mem_parentFaces g)
    (𝒯.isInvariant_keptGraph x) (MulAction.stabilizer G x).subtype (fun k => 𝒯.old k.1)
    (fun g k => 𝒯.old_smul (g : G) k.1)
    (fun k k' h => (𝒯.adj_old (k.2.trans k'.2.symm)).1 h)
    (fun g => by simp [MulAction.mem_stabilizer_iff]) hrange).symm.trans ?_
  ext z
  exact (𝒯.mem_vertexGroup_iff_treeHom hD).symm

end Manifold3.Pattern.TreeOfPieces

end
