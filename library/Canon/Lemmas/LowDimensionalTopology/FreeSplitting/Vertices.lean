/-
Indecomposable stabilisers in trees with free edges correspond under isomorphisms.
-/
import Canon.Lemmas.GroupTheory.TreeAction.HandleAddition
import Canon.Lemmas.GroupTheory.TreeAction.FreeProductFactor

/-!
# Vertices of free splittings

A free splitting of a group is an action on a tree with free edges, as that of the fundamental
group of a manifold on the tree dual to a system of discs; the stabilisers of the vertices are the
groups of the pieces.  When these are indecomposable, an isomorphism of two such groups carries the
nontrivial stabilisers of one splitting onto those of the other, each to one, and a subgroup with an
invariant part of the tree, as that of a boundary component, keeps its pieces in that part.  This
is Kurosh's uniqueness of the factors of free products, read on trees.

## Main definitions

* `LowDimensionalTopology.FixesVertexInTrees S`: the group fixes a vertex of each tree with free edges.

## Main results

* `LowDimensionalTopology.existsUnique_stabilizer_eq_map`: stabilisers correspond.
* `LowDimensionalTopology.mem_of_stabilizer_eq_map`: so do their parts in invariant parts of the trees.

This file contains lemmas and an auxiliary definition only.
-/

open MulAction SimpleGraph TreeAction

universe u

namespace LowDimensionalTopology

/-- A group fixes a vertex of every tree on whose edges it acts freely, as indecomposable groups
other than the integers do. -/
def FixesVertexInTrees (S : Type u) [Group S] : Prop :=
  ∀ (Y : Type u) [MulAction S Y] (T : SimpleGraph Y), IsFreeOnEdges S T →
    ∃ y : Y, ∀ s : S, s • y = y

variable {G : Type u} [Group G] {V : Type u} [MulAction G V] {T : SimpleGraph V}

/-- A subgroup that fixes a vertex in every tree fixes one in a connected part that it keeps. -/
theorem FixesVertexInTrees.exists_mem_le_stabilizer {S : Subgroup G} (hS : FixesVertexInTrees S)
    (hT : IsFreeOnEdges G T) {W : Set V} (hW : W.Nonempty) (hWc : (T.induce W).Preconnected)
    (hSW : ∀ s ∈ S, ∀ v ∈ W, s • v ∈ W) : ∃ v ∈ W, S ≤ stabilizer G v := by
  let act : MulAction S W :=
    { smul := fun s v => ⟨(s : G) • (v : V), hSW _ s.2 _ v.2⟩
      one_smul := fun v => Subtype.ext (one_smul G (v : V))
      mul_smul := fun s t v => Subtype.ext (mul_smul (s : G) (t : G) (v : V)) }
  have : Nonempty W := hW.to_subtype
  obtain ⟨⟨v, hv⟩, hfix⟩ := hS W (T.induce W)
    ⟨⟨{ preconnected := hWc }, hT.isTree.isAcyclic.induce W⟩,
      fun s x y h => hT.adj (s : G) h,
      fun s x y h hs => Subtype.ext <| hT.eq_one (g := (s : G)) (show T.Adj (x : V) y from h)
        (congrArg (Sym2.map (Subtype.val : W → V)) hs)⟩
  exact ⟨v, hv, fun s hs => congrArg Subtype.val (hfix ⟨s, hs⟩)⟩

/-- A subgroup that fixes a vertex in every tree lies in a stabiliser. -/
theorem FixesVertexInTrees.exists_le_stabilizer {S : Subgroup G} (hS : FixesVertexInTrees S)
    (hT : IsFreeOnEdges G T) : ∃ v : V, S ≤ stabilizer G v := by
  have : Nonempty V := hT.isTree.connected.nonempty
  obtain ⟨v, -, h⟩ := hS.exists_mem_le_stabilizer hT Set.univ_nonempty
    (T.induceUnivIso.symm.connected_iff.1 hT.isTree.connected).preconnected
    (fun _ _ _ _ => Set.mem_univ _)
  exact ⟨v, h⟩

/-- A nontrivial subgroup is in the stabiliser of one vertex at most. -/
theorem eq_of_le_stabilizer (hT : IsFreeOnEdges G T) {S : Subgroup G} (hS : S ≠ ⊥) {v w : V}
    (hv : S ≤ stabilizer G v) (hw : S ≤ stabilizer G w) : v = w := by
  obtain ⟨s, hs, hs1⟩ := S.bot_or_exists_ne_one.resolve_left hS
  exact hT.eq_of_smul_eq hs1 (hv hs) (hw hs)

/-- Being indecomposable passes along isomorphisms. -/
theorem FixesVertexInTrees.of_mulEquiv {S S' : Type u} [Group S] [Group S']
    (hS : FixesVertexInTrees S) (e : S ≃* S') : FixesVertexInTrees S' := fun Y _ U hU => by
  obtain ⟨y, hy⟩ := @hS Y (MulAction.compHom Y e.toMonoidHom) U (hU.comap e.toMonoidHom e.injective)
  exact ⟨y, fun s => by simpa [MulAction.compHom_smul_def] using hy (e.symm s)⟩

variable {G' : Type u} [Group G'] {V' : Type u} [MulAction G' V'] {T' : SimpleGraph V'}

/-- **The stabilisers of two splittings correspond**: an isomorphism carries a nontrivial
indecomposable stabiliser onto that of exactly one vertex, when the nontrivial stabilisers of the
other splitting are indecomposable. -/
theorem existsUnique_stabilizer_eq_map (hT : IsFreeOnEdges G T) (hT' : IsFreeOnEdges G' T')
    (φ : G ≃* G') (hind' : ∀ w : V', stabilizer G' w ≠ ⊥ → FixesVertexInTrees (stabilizer G' w))
    {v : V} (hv : stabilizer G v ≠ ⊥) (hind : FixesVertexInTrees (stabilizer G v)) :
    ∃! w : V', stabilizer G' w = (stabilizer G v).map φ.toMonoidHom := by
  have hne : (stabilizer G v).map φ.toMonoidHom ≠ ⊥ := fun h =>
    hv ((Subgroup.map_eq_bot_iff_of_injective _ φ.injective).1 h)
  obtain ⟨w, hw⟩ := (hind.of_mulEquiv ((stabilizer G v).equivMapOfInjective φ.toMonoidHom
    φ.injective)).exists_le_stabilizer hT'
  have hw0 : stabilizer G' w ≠ ⊥ := fun h => hne (le_bot_iff.1 (h ▸ hw))
  obtain ⟨u, hu⟩ := ((hind' w hw0).of_mulEquiv ((stabilizer G' w).equivMapOfInjective
    φ.symm.toMonoidHom φ.symm.injective)).exists_le_stabilizer hT
  have hvu : stabilizer G v ≤ (stabilizer G' w).map φ.symm.toMonoidHom := fun g hg =>
    ⟨φ g, hw ⟨g, hg, rfl⟩, φ.symm_apply_apply g⟩
  obtain rfl := eq_of_le_stabilizer hT hv le_rfl (hvu.trans hu)
  have heq : stabilizer G' w = (stabilizer G v).map φ.toMonoidHom :=
    le_antisymm (fun g hg => ⟨φ.symm g, hu ⟨g, hg, rfl⟩, φ.apply_symm_apply g⟩) hw
  exact ⟨w, heq, fun w' hw' => eq_of_le_stabilizer hT' hne hw'.ge heq.ge⟩

omit [MulAction G' V'] in
/-- A subgroup kept by `φ` up to its image meets corresponding stabilisers in corresponding
groups. -/
theorem inf_map_eq_map_inf (φ : G ≃* G') (H S : Subgroup G) :
    H.map φ.toMonoidHom ⊓ S.map φ.toMonoidHom = (H ⊓ S).map φ.toMonoidHom :=
  (Subgroup.map_inf H S φ.toMonoidHom φ.injective).symm

/-- **Invariant parts correspond**: when `φ` carries the subgroup `H` onto the subgroup of an
invariant connected part `W'`, a vertex where `H` has a nontrivial indecomposable stabiliser goes to
a vertex of `W'`. -/
theorem mem_of_stabilizer_eq_map (hT' : IsFreeOnEdges G' T') (φ : G ≃* G') {H : Subgroup G}
    {W' : Set V'} (hW : W'.Nonempty) (hWc : (T'.induce W').Preconnected)
    (hHW : ∀ h ∈ H.map φ.toMonoidHom, ∀ v ∈ W', h • v ∈ W')
    {v : V} (hv : H ⊓ stabilizer G v ≠ ⊥)
    (hind : FixesVertexInTrees (H ⊓ stabilizer G v : Subgroup G))
    {w : V'} (hw : stabilizer G' w = (stabilizer G v).map φ.toMonoidHom) :
    w ∈ W' ∧ H.map φ.toMonoidHom ⊓ stabilizer G' w =
      (H ⊓ stabilizer G v).map φ.toMonoidHom := by
  refine ⟨?_, by rw [hw, inf_map_eq_map_inf]⟩
  obtain ⟨x, hx, hxs⟩ := (hind.of_mulEquiv ((H ⊓ stabilizer G v).equivMapOfInjective φ.toMonoidHom
    φ.injective)).exists_mem_le_stabilizer hT' hW hWc
    (fun s hs => hHW s (Subgroup.map_mono inf_le_left hs))
  have hne : (H ⊓ stabilizer G v).map φ.toMonoidHom ≠ ⊥ := fun h =>
    hv ((Subgroup.map_eq_bot_iff_of_injective _ φ.injective).1 h)
  have hwx : w = x := eq_of_le_stabilizer hT' hne (hw ▸ Subgroup.map_mono inf_le_right) hxs
  exact hwx ▸ hx

end LowDimensionalTopology
