/-
Tests for surfaces with fixed vertices and edges for an action of the fundamental group on a
tree.
-/
import Canon.Manifold3.TreeAction
import Canon.Manifold3.EssentialSystem.Sanity
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.NonManifolds
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Lemmas.TopManifold.ProdCircle
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Tests for `Manifold3.HasFixedVerticesAndEdges`

In the comments below a surface with fixed vertices and edges for an action is said, as in the
sources, to be associated to the action.

* the helper `conjLoop`: its relation to the change of base point of Mathlib, its dependence on
  the path, and its behaviour under continuous maps;
* the definition in the words of the sources: in a 3-manifold with a properly embedded surface
  and an action on a tree by automorphisms without inversions, the image in `π₁(M, x₀)` of the
  fundamental group of each piece of the complement fixes a vertex, and that of each piece of
  the surface fixes an edge;
* the extreme cases: the empty surface is associated to an action exactly when the whole group
  fixes a vertex, and every properly embedded surface is associated to an action that fixes an
  edge;
* the choices are harmless: one path to the base point for each point is enough, one point in
  each path component of the complement and of the surface is enough, the base point can be
  moved, and only the part of the surface in the path component of the base point matters;
* the convention on edges: fixing both ends of an edge is the same as mapping the edge to
  itself, the action being without inversions;
* the surfaces of the literature: a surface that is dual to an equivariant map from the
  universal cover to the tree is associated to the action, and so is a surface that is the
  preimage, under a map to another space, of a subset for which the two conditions hold;
* the standard example: a fibre of a map to the circle is associated to the action on the line
  by winding numbers.  For the torus `(S¹ × S¹) × {u}` in the 3-torus this gives an essential
  surface associated to an action without fixed vertex, and for the meridian disc of the solid
  torus an essential surface with boundary; the empty set and the tori in the other directions
  are not associated to this action;
* the tree and the action: nothing is associated to an action on a triangle; in the 3-torus, the
  torus `(S¹ × S¹) × {u}` is not associated to an action through permutations of the vertices
  of the line that are not automorphisms, nor to an action through a reflection that exchanges
  the ends of an edge, although the two conditions on stabilisers hold for both;
* an edge, not only a vertex: in the 3-torus, the torus `(S¹ × S¹) × {u}` is not associated to
  the action through the winding number around the first factor and the reflection `n ↦ -n` of
  the line, although the whole fundamental group fixes the vertex `0`: a loop of the torus acts
  by the reflection, which fixes no edge;
* the space and the surface: nothing is associated to an action in a space that is not a
  3-manifold, such as a surface or the disjoint union of the 3-torus and a point; the whole
  space and a closed half-plane of `ℝ³` are not associated to any action, while the plane of
  `ℝ³` is associated to the trivial action on the line;
* an action with vertex stabilisers that are not trivial: the fundamental group of the
  complement of two parallel lines in 3-space acts on the line through two reflections, and the
  plane that separates the two lines is associated to this action, with different fixed vertices
  on its two sides.
-/

namespace Manifold3.TreeActionSanity

open Set FundamentalGroup

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-! ### The helper `conjLoop` -/

/-- The class of `p · ℓ · p⁻¹` is the image of the class of `ℓ` under the change of base point
of Mathlib along the reversed path. -/
theorem conjLoop_eq_mulEquivOfPath {x₀ a : M} (p : Path x₀ a) (ℓ : Path a a) :
    conjLoop p ℓ =
      fundamentalGroupMulEquivOfPath p.symm (fromPath (Path.Homotopic.Quotient.mk ℓ)) :=
  mk_trans_trans_symm p ℓ

/-- For the constant path, `conjLoop` gives the class of the loop. -/
theorem conjLoop_refl {a : M} (ℓ : Path a a) :
    conjLoop (Path.refl a) ℓ = fromPath (Path.Homotopic.Quotient.mk ℓ) :=
  mk_refl_trans_trans_symm ℓ

/-- The constant loop gives the identity. -/
theorem conjLoop_refl_right {x₀ a : M} (p : Path x₀ a) : conjLoop p (Path.refl a) = 1 := by
  rw [conjLoop_eq_mulEquivOfPath]
  exact map_one _

/-- Another path to the base point gives a conjugate class. -/
theorem conjLoop_eq_conj {x₀ a : M} (p p' : Path x₀ a) (ℓ : Path a a) :
    conjLoop p' ℓ =
      fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm)) * conjLoop p ℓ *
        (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm)))⁻¹ :=
  mk_trans_trans_symm_eq_conj p p' ℓ

/-- Moving the end point along a path `q`. -/
theorem conjLoop_trans {x₀ a a' : M} (p : Path x₀ a) (q : Path a a') (ℓ : Path a' a') :
    conjLoop (p.trans q) ℓ = conjLoop p ((q.trans ℓ).trans q.symm) :=
  mk_trans_trans_symm_trans p q ℓ

/-- A continuous map carries `conjLoop` to `conjLoop` of the image path and loop. -/
theorem map_conjLoop (f : C(M, N)) {x₀ a : M} (p : Path x₀ a) (ℓ : Path a a) :
    FundamentalGroup.map f x₀ (conjLoop p ℓ) =
      conjLoop (p.map f.continuous) (ℓ.map f.continuous) :=
  map_mk_trans_trans_symm f p ℓ

/-! ### The definition in the words of the sources -/

/-- The two stabiliser conditions, for a subset `S` of a space `M` and a homomorphism `ρ` from
`π₁(M, x₀)` to a group acting on the vertices of a graph `T`: the loops off `S` at each point off
`S` fix a vertex, and the loops inside `S` at each point of `S` fix two adjacent vertices, all
loops being carried to the base point along any path. -/
def StabiliserConditions (T : SimpleGraph V) (x₀ : M) (ρ : FundamentalGroup M x₀ →* Γ)
    (S : Set M) : Prop :=
  (∀ (a : M) (p : Path x₀ a), a ∉ S →
      ∃ v : V, ∀ ℓ : Path a a, (∀ t, ℓ t ∉ S) → ρ (conjLoop p ℓ) • v = v) ∧
  ∀ (a : M) (p : Path x₀ a), a ∈ S →
    ∃ v w : V, T.Adj v w ∧ ∀ ℓ : Path a a, (∀ t, ℓ t ∈ S) →
      ρ (conjLoop p ℓ) • v = v ∧ ρ (conjLoop p ℓ) • w = w

/-- The fundamental group acts on the graph `T` through `ρ` *by automorphisms without
inversions*: every `ρ γ` preserves adjacency and none exchanges the ends of an edge. -/
def ActsWithoutInversions (T : SimpleGraph V) {x₀ : M} (ρ : FundamentalGroup M x₀ →* Γ) : Prop :=
  (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → T.Adj (ρ γ • v) (ρ γ • w)) ∧
  ∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → ¬ (ρ γ • v = w ∧ ρ γ • w = v)

/-- The parts of the definition: a properly embedded surface in a 3-manifold, an action on a tree
by automorphisms without inversions, and the two stabiliser conditions. -/
theorem hasFixedVerticesAndEdges_iff (T : SimpleGraph V) (x₀ : M) (ρ : FundamentalGroup M x₀ →* Γ)
    (S : Set M) :
    HasFixedVerticesAndEdges T x₀ ρ S ↔
      TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
        T.IsTree ∧ ActsWithoutInversions T ρ ∧ StabiliserConditions T x₀ ρ S :=
  ⟨fun ⟨hM, hS, hT, hΓ, hinv, h1, h2⟩ => ⟨hM, hS, hT, ⟨hΓ, hinv⟩, h1, h2⟩,
    fun ⟨hM, hS, hT, ⟨hΓ, hinv⟩, h1, h2⟩ => ⟨hM, hS, hT, hΓ, hinv, h1, h2⟩⟩

/-- The two stabiliser conditions read with fundamental groups of subspaces: for every point `a`
off `S` and every path `p` from the base point to `a`, the image of the fundamental group of the
complement of `S` at `a`, carried to the base point along `p`, fixes a vertex; for every point
`a` of `S`, the image of the fundamental group of `S` at `a` fixes two adjacent vertices.  The
fundamental group of a subspace at `a` is that of its path component through `a`. -/
theorem stabiliserConditions_iff_fundamentalGroup_subtype (T : SimpleGraph V) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* Γ) (S : Set M) :
    StabiliserConditions T x₀ ρ S ↔
      (∀ (a : M) (p : Path x₀ a) (ha : a ∈ Sᶜ), ∃ v : V,
          ∀ β : FundamentalGroup ↥Sᶜ ⟨a, ha⟩,
            ρ (fundamentalGroupMulEquivOfPath p.symm
              (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) • v = v) ∧
        ∀ (a : M) (p : Path x₀ a) (ha : a ∈ S), ∃ v w : V, T.Adj v w ∧
          ∀ β : FundamentalGroup ↥S ⟨a, ha⟩,
            ρ (fundamentalGroupMulEquivOfPath p.symm
                (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) • v = v ∧
              ρ (fundamentalGroupMulEquivOfPath p.symm
                (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) • w =
                w := by
  refine and_congr (forall₃_congr fun a p ha => exists_congr fun v => ?_)
      (forall₃_congr fun a p ha => exists₂_congr fun v w => and_congr Iff.rfl ?_)
  · exact forall_loop_iff_forall_map_subtype (A := Sᶜ) p ha fun g => ρ g • v = v
  · exact forall_loop_iff_forall_map_subtype (A := S) p ha fun g => ρ g • v = v ∧ ρ g • w = w

/-- The definition in the words of the sources: `M` is a 3-manifold and `S` a properly embedded
surface, the fundamental group acts on the tree `T` by automorphisms without inversions, the
image of the fundamental group of each piece of the complement of `S` fixes a vertex, and the
image of the fundamental group of each piece of `S` fixes the two ends of an edge. -/
theorem hasFixedVerticesAndEdges_iff_fundamentalGroup_subtype (T : SimpleGraph V) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* Γ) (S : Set M) :
    HasFixedVerticesAndEdges T x₀ ρ S ↔
      TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
      T.IsTree ∧
      (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → T.Adj (ρ γ • v) (ρ γ • w)) ∧
      (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → ¬ (ρ γ • v = w ∧ ρ γ • w = v)) ∧
      (∀ (a : M) (p : Path x₀ a) (ha : a ∈ Sᶜ), ∃ v : V,
          ∀ β : FundamentalGroup ↥Sᶜ ⟨a, ha⟩,
            ρ (fundamentalGroupMulEquivOfPath p.symm
              (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) • v = v) ∧
        ∀ (a : M) (p : Path x₀ a) (ha : a ∈ S), ∃ v w : V, T.Adj v w ∧
          ∀ β : FundamentalGroup ↥S ⟨a, ha⟩,
            ρ (fundamentalGroupMulEquivOfPath p.symm
                (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) • v = v ∧
              ρ (fundamentalGroupMulEquivOfPath p.symm
                (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) • w =
                w := by
  rw [hasFixedVerticesAndEdges_iff, stabiliserConditions_iff_fundamentalGroup_subtype]
  exact ⟨fun ⟨hM, hS, hT, ⟨hΓ, hinv⟩, h⟩ => ⟨hM, hS, hT, hΓ, hinv, h⟩,
    fun ⟨hM, hS, hT, hΓ, hinv, h⟩ => ⟨hM, hS, hT, ⟨hΓ, hinv⟩, h⟩⟩

/-! ### The setting: a properly embedded surface in a 3-manifold -/

/-- A surface associated to an action lies in a 3-manifold: nothing is associated to an action
in a nonempty manifold of another dimension, such as a surface. -/
theorem not_hasFixedVerticesAndEdges_of_isTopologicalManifold {n : ℕ} [NeZero n] [Nonempty M]
    (hM : TopManifold.IsTopologicalManifold n M) (hn : n ≠ 3) (T : SimpleGraph V) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* Γ) (S : Set M) : ¬ HasFixedVerticesAndEdges T x₀ ρ S :=
  fun h => hn (hM.dim_unique h.1)

/-- The whole space is not a surface: it is not associated to any action. -/
theorem not_hasFixedVerticesAndEdges_univ [Nonempty M] (T : SimpleGraph V) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* Γ) : ¬ HasFixedVerticesAndEdges T x₀ ρ (univ : Set M) := by
  intro h
  have h1 := h.2.1.interior_eq_empty (by norm_num)
  rw [interior_univ] at h1
  exact (univ_nonempty (α := M)).ne_empty h1

/-! ### Extreme cases -/

/-- If the empty surface is associated to an action, the whole group fixes a vertex. -/
theorem exists_forall_smul_eq_of_hasFixedVerticesAndEdges_empty {T : SimpleGraph V} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Γ} (h : HasFixedVerticesAndEdges T x₀ ρ (∅ : Set M)) :
    ∃ v : V, ∀ g, ρ g • v = v := by
  obtain ⟨-, -, -, -, -, h1, -⟩ := h
  obtain ⟨v, hv⟩ := h1 x₀ (Path.refl x₀) (notMem_empty _)
  refine ⟨v, fun g => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (toPath g)
  have h1 := hv ℓ fun t => notMem_empty _
  rw [conjLoop_refl, hℓ] at h1
  exact h1

/-- The empty surface in a 3-manifold is associated to an action on a tree by automorphisms
without inversions exactly when the whole group fixes a vertex. -/
theorem hasFixedVerticesAndEdges_empty_iff (hM : TopManifold.IsTopologicalManifold 3 M) {T : SimpleGraph V}
    (hT : T.IsTree) {x₀ : M} {ρ : FundamentalGroup M x₀ →* Γ} (hρ : ActsWithoutInversions T ρ) :
    HasFixedVerticesAndEdges T x₀ ρ (∅ : Set M) ↔ ∃ v : V, ∀ g, ρ g • v = v := by
  refine ⟨exists_forall_smul_eq_of_hasFixedVerticesAndEdges_empty, ?_⟩
  rintro ⟨v, hv⟩
  exact ⟨hM, TopManifold.isProperSubmanifold_empty (by norm_num), hT, hρ.1, hρ.2,
    fun a p _ => ⟨v, fun ℓ _ => hv _⟩, fun a p ha => ha.elim⟩

/-- If the whole group fixes an edge of the tree, every properly embedded surface is associated
to the action: the notion has content only for actions without such an edge. -/
theorem hasFixedVerticesAndEdges_of_forall_smul_eq (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {T : SimpleGraph V} (hT : T.IsTree) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Γ} (hρ : ActsWithoutInversions T ρ) {v w : V}
    (hvw : T.Adj v w) (h : ∀ g, ρ g • v = v ∧ ρ g • w = w) : HasFixedVerticesAndEdges T x₀ ρ S :=
  ⟨hM, hS, hT, hρ.1, hρ.2, fun _ _ _ => ⟨v, fun _ _ => (h _).1⟩,
    fun _ _ _ => ⟨v, w, hvw, fun _ _ => h _⟩⟩

/-- A surface through the base point is not associated to any action on a graph without edges,
such as the tree with one vertex. -/
theorem not_hasFixedVerticesAndEdges_bot {x₀ : M} (ρ : FundamentalGroup M x₀ →* Γ) {S : Set M}
    (h : x₀ ∈ S) : ¬ HasFixedVerticesAndEdges (⊥ : SimpleGraph V) x₀ ρ S := by
  rintro ⟨-, -, -, -, -, -, h2⟩
  obtain ⟨v, w, hvw, -⟩ := h2 x₀ (Path.refl x₀) h
  exact hvw

/-- **Non-example: the graph has to be a tree.**  A triangle is not a tree, and no subset of any
space is associated to an action on it. -/
theorem not_hasFixedVerticesAndEdges_triangle {Γ : Type*} [Group Γ] [MulAction Γ (Fin 3)] {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Γ) (S : Set M) :
    ¬ HasFixedVerticesAndEdges (⊤ : SimpleGraph (Fin 3)) x₀ ρ S := by
  rintro ⟨-, -, hT, -⟩
  have h := hT.card_edgeFinset
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simp at h

/-- Only the part of the surface in the path component of the base point matters: a properly
embedded surface with the same points in that component as a surface associated to an action is
associated to it too. -/
theorem hasFixedVerticesAndEdges_of_inter_pathComponent_eq {T : SimpleGraph V} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Γ} {S S' : Set M} (h : HasFixedVerticesAndEdges T x₀ ρ S)
    (hS' : TopManifold.IsProperSubmanifold 3 2 S')
    (hSS' : S' ∩ pathComponent x₀ = S ∩ pathComponent x₀) :
    HasFixedVerticesAndEdges T x₀ ρ S' := by
  have key : ∀ {a : M} (p : Path x₀ a) (ℓ : Path a a) (t : unitInterval),
      ℓ t ∈ pathComponent x₀ := by
    intro a p ℓ t
    have hI : PathConnectedSpace unitInterval :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
    have h1 : range ℓ ⊆ pathComponent a :=
      (isPathConnected_range ℓ.continuous).subset_pathComponent ⟨0, ℓ.source⟩
    rw [pathComponent_congr (show a ∈ pathComponent x₀ from ⟨p⟩)] at h1
    exact h1 (mem_range_self t)
  have key0 : ∀ {a : M} (p : Path x₀ a), a ∈ pathComponent x₀ := fun p => ⟨p⟩
  have hiff : ∀ b ∈ pathComponent x₀, (b ∈ S' ↔ b ∈ S) := by
    intro b hb
    have h1 : b ∈ S' ∩ pathComponent x₀ ↔ b ∈ S ∩ pathComponent x₀ := by rw [hSS']
    exact ⟨fun hbS => (h1.1 ⟨hbS, hb⟩).1, fun hbS => (h1.2 ⟨hbS, hb⟩).1⟩
  obtain ⟨hM, -, hT, hΓ, hinv, h1, h2⟩ := h
  refine ⟨hM, hS', hT, hΓ, hinv, fun a p ha => ?_, fun a p ha => ?_⟩
  · obtain ⟨v, hv⟩ := h1 a p fun h => ha ((hiff a (key0 p)).2 h)
    exact ⟨v, fun ℓ hℓ => hv ℓ fun t h => hℓ t ((hiff _ (key p ℓ t)).2 h)⟩
  · obtain ⟨v, w, hvw, hv⟩ := h2 a p ((hiff a (key0 p)).1 ha)
    exact ⟨v, w, hvw, fun ℓ hℓ => hv ℓ fun t => (hiff _ (key p ℓ t)).1 (hℓ t)⟩

/-! ### The choices are harmless -/

/-- The paths to the base point: for a properly embedded surface in a 3-manifold and an action on
a tree by automorphisms without inversions it is enough to check the two stabiliser conditions
along one path for each point in the path component of the base point. -/
theorem hasFixedVerticesAndEdges_iff_exists_path (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {T : SimpleGraph V} (hT : T.IsTree) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Γ} (hρ : ActsWithoutInversions T ρ) :
    HasFixedVerticesAndEdges T x₀ ρ S ↔
      (∀ a, a ∉ S → Joined x₀ a → ∃ (p : Path x₀ a) (v : V),
          ∀ ℓ : Path a a, (∀ t, ℓ t ∉ S) → ρ (conjLoop p ℓ) • v = v) ∧
        ∀ a, a ∈ S → Joined x₀ a → ∃ (p : Path x₀ a) (v w : V), T.Adj v w ∧
          ∀ ℓ : Path a a, (∀ t, ℓ t ∈ S) →
            ρ (conjLoop p ℓ) • v = v ∧ ρ (conjLoop p ℓ) • w = w := by
  have key : ∀ {a : M} (p p' : Path x₀ a) (ℓ : Path a a) (v : V), ρ (conjLoop p ℓ) • v = v →
      ρ (conjLoop p' ℓ) • ρ (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm))) • v =
        ρ (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm))) • v := by
    intro a p p' ℓ v hv
    rw [conjLoop_eq_conj p p' ℓ, map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, hv]
  constructor
  · rintro ⟨-, -, -, -, -, h1, h2⟩
    exact ⟨fun a ha hj => ⟨hj.somePath, h1 a hj.somePath ha⟩,
      fun a ha hj => ⟨hj.somePath, h2 a hj.somePath ha⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hM, hS, hT, hρ.1, hρ.2, fun a p' ha => ?_, fun a p' ha => ?_⟩
    · obtain ⟨p, v, hv⟩ := h1 a ha ⟨p'⟩
      exact ⟨_, fun ℓ hℓ => key p p' ℓ v (hv ℓ hℓ)⟩
    · obtain ⟨p, v, w, hvw, hv⟩ := h2 a ha ⟨p'⟩
      exact ⟨_, _, hρ.1 _ v w hvw, fun ℓ hℓ =>
        ⟨key p p' ℓ v (hv ℓ hℓ).1, key p p' ℓ w (hv ℓ hℓ).2⟩⟩

/-- The points: a vertex fixed by the loops at `a` inside a set `A` is fixed by the loops inside
`A` at every point joined to `a` by a path `q` inside `A`, the path to the base point being
prolonged by `q`.  With `A` the complement of `S`, or `S` itself, this shows that each of the two
conditions has to be checked at one point only of each path component. -/
theorem smul_conjLoop_trans_eq {x₀ a a' : M} (ρ : FundamentalGroup M x₀ →* Γ) {A : Set M}
    (p : Path x₀ a) (q : Path a a') (hq : ∀ t, q t ∈ A) {v : V}
    (hv : ∀ ℓ : Path a a, (∀ t, ℓ t ∈ A) → ρ (conjLoop p ℓ) • v = v)
    (ℓ : Path a' a') (hℓ : ∀ t, ℓ t ∈ A) : ρ (conjLoop (p.trans q) ℓ) • v = v := by
  rw [conjLoop_trans]
  exact hv _ (trans_trans_symm_mem hq hℓ)

/-- One direction of the change of base point. -/
theorem hasFixedVerticesAndEdges_comp_mulEquivOfPath {T : SimpleGraph V} {x₀ x₁ : M} (c : Path x₁ x₀)
    {ρ : FundamentalGroup M x₀ →* Γ} {S : Set M} (h : HasFixedVerticesAndEdges T x₀ ρ S) :
    HasFixedVerticesAndEdges T x₁
      (ρ.comp (fundamentalGroupMulEquivOfPath c).toMonoidHom) S := by
  have key : ∀ {a : M} (p : Path x₁ a) (ℓ : Path a a),
      (ρ.comp (fundamentalGroupMulEquivOfPath c).toMonoidHom) (conjLoop p ℓ) =
        ρ (conjLoop (c.symm.trans p) ℓ) := by
    intro a p ℓ
    show ρ (fundamentalGroupMulEquivOfPath c (conjLoop p ℓ)) = _
    have h1 := mk_trans_trans_symm_trans_left c.symm p ℓ
    rw [Path.symm_symm] at h1
    exact congrArg ρ h1.symm
  obtain ⟨hM, hS, hT, hΓ, hinv, h1, h2⟩ := h
  refine ⟨hM, hS, hT, fun γ => hΓ _, fun γ => hinv _, fun a p ha => ?_, fun a p ha => ?_⟩
  · obtain ⟨v, hv⟩ := h1 a (c.symm.trans p) ha
    exact ⟨v, fun ℓ hℓ => by rw [key]; exact hv ℓ hℓ⟩
  · obtain ⟨v, w, hvw, hv⟩ := h2 a (c.symm.trans p) ha
    exact ⟨v, w, hvw, fun ℓ hℓ => by rw [key]; exact hv ℓ hℓ⟩

/-- The base point: a surface is associated to an action of the fundamental group at `x₀`
exactly when it is associated to the same action of the fundamental group at `x₁`, the two groups
being identified along a path. -/
theorem hasFixedVerticesAndEdges_comp_mulEquivOfPath_iff (T : SimpleGraph V) {x₀ x₁ : M} (c : Path x₁ x₀)
    (ρ : FundamentalGroup M x₀ →* Γ) (S : Set M) :
    HasFixedVerticesAndEdges T x₁ (ρ.comp (fundamentalGroupMulEquivOfPath c).toMonoidHom) S ↔
      HasFixedVerticesAndEdges T x₀ ρ S := by
  refine ⟨fun h => ?_, hasFixedVerticesAndEdges_comp_mulEquivOfPath c⟩
  have h1 := hasFixedVerticesAndEdges_comp_mulEquivOfPath c.symm h
  have h2 : (ρ.comp (fundamentalGroupMulEquivOfPath c).toMonoidHom).comp
      (fundamentalGroupMulEquivOfPath c.symm).toMonoidHom = ρ := by
    ext g
    show ρ (fundamentalGroupMulEquivOfPath c (fundamentalGroupMulEquivOfPath c.symm g)) = ρ g
    have h3 := fundamentalGroupMulEquivOfPath_symm_apply c.symm g
    rw [Path.symm_symm] at h3
    rw [h3]
  rwa [h2] at h1

/-! ### The convention on edges -/

/-- The second stabiliser condition says that the loops inside `S` map an edge to itself: the
action being without inversions, an edge that is mapped to itself has both ends fixed. -/
theorem hasFixedVerticesAndEdges_iff_edge (T : SimpleGraph V) (x₀ : M) (ρ : FundamentalGroup M x₀ →* Γ)
    (S : Set M) :
    HasFixedVerticesAndEdges T x₀ ρ S ↔
      TopManifold.IsTopologicalManifold 3 M ∧ TopManifold.IsProperSubmanifold 3 2 S ∧
      T.IsTree ∧
      (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → T.Adj (ρ γ • v) (ρ γ • w)) ∧
      (∀ (γ : FundamentalGroup M x₀) (v w : V), T.Adj v w → ¬ (ρ γ • v = w ∧ ρ γ • w = v)) ∧
      (∀ (a : M) (p : Path x₀ a), a ∉ S →
          ∃ v : V, ∀ ℓ : Path a a, (∀ t, ℓ t ∉ S) → ρ (conjLoop p ℓ) • v = v) ∧
        ∀ (a : M) (p : Path x₀ a), a ∈ S → ∃ e ∈ T.edgeSet,
          ∀ ℓ : Path a a, (∀ t, ℓ t ∈ S) → Sym2.map (fun v => ρ (conjLoop p ℓ) • v) e = e := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr_right fun hinv => and_congr Iff.rfl (forall₃_congr fun a p ha => ?_)))))
  constructor
  · rintro ⟨v, w, hvw, h⟩
    refine ⟨s(v, w), hvw, fun ℓ hℓ => ?_⟩
    rw [Sym2.map_mk, (h ℓ hℓ).1, (h ℓ hℓ).2]
  · rintro ⟨e, he, h⟩
    induction e using Sym2.ind with
    | _ v w =>
      refine ⟨v, w, he, fun ℓ hℓ => ?_⟩
      have h1 := h ℓ hℓ
      rw [Sym2.map_mk, Sym2.eq_iff] at h1
      rcases h1 with h1 | h1
      · exact h1
      · exact (hinv _ v w he h1).elim

/-! ### Surfaces dual to an equivariant map -/

/-- The homotopy `h` *pushes the subset `S` off itself*: it starts at the inclusion of `S` into
`M` and ends outside `S`. -/
def IsPushOff (S : Set M) (h : C(S × unitInterval, M)) : Prop :=
  (∀ s : S, h (s, 0) = s) ∧ ∀ s : S, h (s, 1) ∉ S

/-- The family `f` of vertices of the graph `T`, one for every path from the base point `x₀`,
that is, one for every point of the universal cover of `M`, is *dual to the subset `S`*, for the
action through `ρ` and for the two sides of `S` given by the homotopies `hL` and `hR`:

* `f p` depends only on the homotopy class of the path `p`;
* `f` is equivariant in the form `f (γ · p) = ρ [γ] • f p` for every loop `γ` at the base
  point, where `γ · p` is `γ` followed by `p` (the form for the left action of Mathlib's
  fundamental group, which has an inverse and needs no condition on the group, is
  `IsEquivariantDualVertexMap` below);
* `f` does not change along a path that avoids `S`;
* `f` takes adjacent values on the two sides of `S`, that is, at the ends of the two tracks,
  under `hL` and under `hR`, of a point of `S`. -/
def IsDualVertexMap (T : SimpleGraph V) {x₀ : M} (ρ : FundamentalGroup M x₀ →* Γ) (S : Set M)
    (hL hR : C(S × unitInterval, M)) (f : ∀ a : M, Path x₀ a → V) : Prop :=
  (∀ (a : M) (p q : Path x₀ a), p.Homotopic q → f a p = f a q) ∧
  (∀ (γ : Path x₀ x₀) (a : M) (p : Path x₀ a),
    f a (γ.trans p) = ρ (fromPath (Path.Homotopic.Quotient.mk γ)) • f a p) ∧
  (∀ (a b : M) (p : Path x₀ a) (r : Path a b), (∀ t, r t ∉ S) → f b (p.trans r) = f a p) ∧
  ∀ (s : S) (p : Path x₀ (s : M)) (cL : Path (s : M) (hL (s, 1)))
    (cR : Path (s : M) (hR (s, 1))), (∀ t, cL t = hL (s, t)) → (∀ t, cR t = hR (s, t)) →
    T.Adj (f _ (p.trans cL)) (f _ (p.trans cR))

/-- **Surfaces dual to an equivariant map to the tree are associated.**  Let `S` be a properly
embedded surface in a 3-manifold whose fundamental group acts on a tree `T` by automorphisms
without inversions, let two homotopies `hL` and `hR` push `S` off itself, to its two
sides, and let every path `p` from the base point, that is, every point of the universal cover
of `M`, be given a vertex `f p` so that `f` is dual to `S`: it depends only on the homotopy class
of `p`, is equivariant for `ρ`, does not change along a path that avoids `S`, and takes adjacent
values on the two sides of `S`.  Then `S` is associated to the action.

This is what a surface gives that is the preimage of the midpoints of the edges under an
equivariant map from the universal cover to the tree, transverse to these midpoints: `f p` is
the vertex nearest to the image of the end point of the lift of `p`. -/
theorem hasFixedVerticesAndEdges_of_dual (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {T : SimpleGraph V} (hT : T.IsTree) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Γ} (hρ : ActsWithoutInversions T ρ)
    {hL hR : C(S × unitInterval, M)}
    (hLS : IsPushOff S hL) (hRS : IsPushOff S hR) {f : ∀ a : M, Path x₀ a → V}
    (hfd : IsDualVertexMap T ρ S hL hR f) : HasFixedVerticesAndEdges T x₀ ρ S := by
  obtain ⟨hL0, hL1⟩ := hLS
  obtain ⟨hR0, hR1⟩ := hRS
  obtain ⟨hf, hρf, hconst, hadj⟩ := hfd
  -- a loop at the end of a path acts on the value at the path as the path followed by the loop
  have key : ∀ (a : M) (p : Path x₀ a) (ℓ : Path a a),
      ρ (conjLoop p ℓ) • f a p = f a (p.trans ℓ) := by
    intro a p ℓ
    rw [conjLoop, ← hρf]
    refine hf a _ _ ?_
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  -- the value at a path pushed off `S` is fixed by the loops inside `S`
  have side : ∀ (h : C(S × unitInterval, M)), (∀ s : S, h (s, 0) = s) →
      (∀ s : S, h (s, 1) ∉ S) →
      ∀ (a : M) (ha : a ∈ S) (p : Path x₀ a) (c : Path a (h (⟨a, ha⟩, 1))),
        (∀ t, c t = h (⟨a, ha⟩, t)) → ∀ ℓ : Path a a, (∀ t, ℓ t ∈ S) →
          ρ (conjLoop p ℓ) • f _ (p.trans c) = f _ (p.trans c) := by
    intro h h0 h1 a ha p c hc ℓ hℓ
    let ℓ' : Path (h (⟨a, ha⟩, 1)) (h (⟨a, ha⟩, 1)) :=
      { toFun := fun t => h (⟨ℓ t, hℓ t⟩, 1)
        continuous_toFun := h.continuous.comp
          ((ℓ.continuous.subtype_mk hℓ).prodMk continuous_const)
        source' := by
          congr 2
          exact Subtype.ext ℓ.source
        target' := by
          congr 2
          exact Subtype.ext ℓ.target }
    have h2 : (ℓ.trans c).Homotopic (c.trans ℓ') :=
      Path.Homotopic.trans_track h h0 ha ℓ hℓ c hc ℓ' fun t => rfl
    rw [conjLoop, ← hρf, ← hconst _ _ (p.trans c) ℓ' fun t => h1 _]
    refine hf _ _ _ ?_
    rw [← Path.Homotopic.Quotient.eq] at h2 ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at h2 ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans, h2]
  refine ⟨hM, hS, hT, hρ.1, hρ.2, fun a p ha => ⟨f a p, fun ℓ hℓ => ?_⟩, fun a p ha => ?_⟩
  · rw [key, hconst a a p ℓ hℓ]
  · obtain ⟨cL, hcL⟩ : ∃ c : Path a (hL (⟨a, ha⟩, 1)), ∀ t, c t = hL (⟨a, ha⟩, t) :=
      ⟨⟨⟨fun t => hL (⟨a, ha⟩, t), hL.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        hL0 ⟨a, ha⟩, rfl⟩, fun t => rfl⟩
    obtain ⟨cR, hcR⟩ : ∃ c : Path a (hR (⟨a, ha⟩, 1)), ∀ t, c t = hR (⟨a, ha⟩, t) :=
      ⟨⟨⟨fun t => hR (⟨a, ha⟩, t), hR.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        hR0 ⟨a, ha⟩, rfl⟩, fun t => rfl⟩
    exact ⟨_, _, hadj ⟨a, ha⟩ p cL cR hcL hcR, fun ℓ hℓ =>
      ⟨side hL hL0 hL1 a ha p cL hcL ℓ hℓ, side hR hR0 hR1 a ha p cR hcR ℓ hℓ⟩⟩

/-- The family `f` of vertices of the graph `T`, one for every path from the base point `x₀`, is
*dual to the subset `S` and equivariant for the left action*: the four conditions of
`IsDualVertexMap` hold, the second one in the form `f (γ · p) = (ρ [γ])⁻¹ • f p` for every loop
`γ` at the base point, where `γ · p` is `γ` followed by `p`.

The product `[γ₁] * [γ₂]` of Mathlib's fundamental group is the class of `γ₂` followed by `γ₁`,
so the class `[γ]` acts on the universal cover, from the left, by putting the inverse of `γ` in
front of a path.  This is the equivariance of a map from the universal cover to the tree, and
every homomorphism `ρ` allows it (`exists_equivariant_family`); the form without the inverse in
`IsDualVertexMap` can hold only if `ρ [γ₁ · γ₂]` and `ρ [γ₂ · γ₁]` move the values of `f` in the
same way, as they do when the image of `ρ` is commutative. -/
def IsEquivariantDualVertexMap (T : SimpleGraph V) {x₀ : M} (ρ : FundamentalGroup M x₀ →* Γ)
    (S : Set M) (hL hR : C(S × unitInterval, M)) (f : ∀ a : M, Path x₀ a → V) : Prop :=
  (∀ (a : M) (p q : Path x₀ a), p.Homotopic q → f a p = f a q) ∧
  (∀ (γ : Path x₀ x₀) (a : M) (p : Path x₀ a),
    f a (γ.trans p) = (ρ (fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ • f a p) ∧
  (∀ (a b : M) (p : Path x₀ a) (r : Path a b), (∀ t, r t ∉ S) → f b (p.trans r) = f a p) ∧
  ∀ (s : S) (p : Path x₀ (s : M)) (cL : Path (s : M) (hL (s, 1)))
    (cR : Path (s : M) (hR (s, 1))), (∀ t, cL t = hL (s, t)) → (∀ t, cR t = hR (s, t)) →
    T.Adj (f _ (p.trans cL)) (f _ (p.trans cR))

/-- The first two conditions of `IsEquivariantDualVertexMap` can be met for every homomorphism
`ρ`, whatever the group `Γ`: for paths `η a` from the base point to the points of `M` and a
vertex `v₀`, the family `p ↦ (ρ [p · (η a)⁻¹])⁻¹ • v₀` depends only on the homotopy class of the
path and is equivariant.  So the equivariance is the one of a left action of the fundamental
group, for all actions and not only for those of commutative groups. -/
theorem exists_equivariant_family {x₀ : M} (ρ : FundamentalGroup M x₀ →* Γ)
    (η : ∀ a : M, Path x₀ a) (v₀ : V) :
    ∃ f : ∀ a : M, Path x₀ a → V,
      (∀ (a : M) (p : Path x₀ a),
        f a p = (ρ (fromPath (Path.Homotopic.Quotient.mk (p.trans (η a).symm))))⁻¹ • v₀) ∧
      (∀ (a : M) (p q : Path x₀ a), p.Homotopic q → f a p = f a q) ∧
      ∀ (γ : Path x₀ x₀) (a : M) (p : Path x₀ a),
        f a (γ.trans p) = (ρ (fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ • f a p := by
  refine ⟨fun a p => (ρ (fromPath (Path.Homotopic.Quotient.mk (p.trans (η a).symm))))⁻¹ • v₀,
    fun a p => rfl, fun a p q hpq => ?_, fun γ a p => ?_⟩
  · have h : Path.Homotopic.Quotient.mk (p.trans (η a).symm) =
        Path.Homotopic.Quotient.mk (q.trans (η a).symm) := by
      rw [Path.Homotopic.Quotient.eq]
      exact hpq.hcomp (Path.Homotopic.refl _)
    simp only [h]
  · have h : fromPath (Path.Homotopic.Quotient.mk ((γ.trans p).trans (η a).symm)) =
        fromPath (Path.Homotopic.Quotient.mk (p.trans (η a).symm)) *
          fromPath (Path.Homotopic.Quotient.mk γ) := by
      show _ = fromPath (Path.Homotopic.Quotient.mk (γ.trans (p.trans (η a).symm)))
      congr 1
      rw [Path.Homotopic.Quotient.eq]
      exact ⟨Path.Homotopy.transAssoc γ p (η a).symm⟩
    simp only [h, map_mul, mul_inv_rev, mul_smul]

/-- **Surfaces dual to an equivariant map to the tree are associated**, for the equivariance of
the left action of the fundamental group on the universal cover.  Let `S` be a properly
embedded surface in a 3-manifold whose fundamental group acts on a tree `T` by automorphisms
without inversions, let two homotopies `hL` and `hR` push `S` off itself, to its two sides, and
let every path `p` from the base point be given a vertex `f p` so that `f` is dual to `S` and
equivariant for the left action (`IsEquivariantDualVertexMap`).  Then `S` is associated to the
action.  No condition on the group is needed here. -/
theorem hasFixedVerticesAndEdges_of_equivariant_dual
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) {T : SimpleGraph V} (hT : T.IsTree) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Γ} (hρ : ActsWithoutInversions T ρ)
    {hL hR : C(S × unitInterval, M)}
    (hLS : IsPushOff S hL) (hRS : IsPushOff S hR) {f : ∀ a : M, Path x₀ a → V}
    (hfd : IsEquivariantDualVertexMap T ρ S hL hR f) : HasFixedVerticesAndEdges T x₀ ρ S := by
  obtain ⟨hL0, hL1⟩ := hLS
  obtain ⟨hR0, hR1⟩ := hRS
  obtain ⟨hf, hρf, hconst, hadj⟩ := hfd
  -- the inverse of a loop at the end of a path moves the value at the path to the value at the
  -- path followed by the loop
  have key : ∀ (a : M) (p : Path x₀ a) (ℓ : Path a a),
      (ρ (conjLoop p ℓ))⁻¹ • f a p = f a (p.trans ℓ) := by
    intro a p ℓ
    rw [conjLoop, ← hρf]
    refine hf a _ _ ?_
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  -- the value at a path pushed off `S` is fixed by the loops inside `S`
  have side : ∀ (h : C(S × unitInterval, M)), (∀ s : S, h (s, 0) = s) →
      (∀ s : S, h (s, 1) ∉ S) →
      ∀ (a : M) (ha : a ∈ S) (p : Path x₀ a) (c : Path a (h (⟨a, ha⟩, 1))),
        (∀ t, c t = h (⟨a, ha⟩, t)) → ∀ ℓ : Path a a, (∀ t, ℓ t ∈ S) →
          ρ (conjLoop p ℓ) • f _ (p.trans c) = f _ (p.trans c) := by
    intro h h0 h1 a ha p c hc ℓ hℓ
    let ℓ' : Path (h (⟨a, ha⟩, 1)) (h (⟨a, ha⟩, 1)) :=
      { toFun := fun t => h (⟨ℓ t, hℓ t⟩, 1)
        continuous_toFun := h.continuous.comp
          ((ℓ.continuous.subtype_mk hℓ).prodMk continuous_const)
        source' := by
          congr 2
          exact Subtype.ext ℓ.source
        target' := by
          congr 2
          exact Subtype.ext ℓ.target }
    have h2 : (ℓ.trans c).Homotopic (c.trans ℓ') :=
      Path.Homotopic.trans_track h h0 ha ℓ hℓ c hc ℓ' fun t => rfl
    rw [eq_comm, ← inv_smul_eq_iff, conjLoop, ← hρf,
      ← hconst _ _ (p.trans c) ℓ' fun t => h1 _]
    refine hf _ _ _ ?_
    rw [← Path.Homotopic.Quotient.eq] at h2 ⊢
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at h2 ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans, h2]
  refine ⟨hM, hS, hT, hρ.1, hρ.2, fun a p ha => ⟨f a p, fun ℓ hℓ => ?_⟩, fun a p ha => ?_⟩
  · rw [eq_comm, ← inv_smul_eq_iff, key, hconst a a p ℓ hℓ]
  · obtain ⟨cL, hcL⟩ : ∃ c : Path a (hL (⟨a, ha⟩, 1)), ∀ t, c t = hL (⟨a, ha⟩, t) :=
      ⟨⟨⟨fun t => hL (⟨a, ha⟩, t), hL.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        hL0 ⟨a, ha⟩, rfl⟩, fun t => rfl⟩
    obtain ⟨cR, hcR⟩ : ∃ c : Path a (hR (⟨a, ha⟩, 1)), ∀ t, c t = hR (⟨a, ha⟩, t) :=
      ⟨⟨⟨fun t => hR (⟨a, ha⟩, t), hR.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        hR0 ⟨a, ha⟩, rfl⟩, fun t => rfl⟩
    exact ⟨_, _, hadj ⟨a, ha⟩ p cL cR hcL hcR, fun ℓ hℓ =>
      ⟨side hL hL0 hL1 a ha p cL hcL ℓ hℓ, side hR hR0 hR1 a ha p cR hcR ℓ hℓ⟩⟩

/-! ### Surfaces pulled back along a map -/

/-- The two stabiliser conditions pull back along a continuous map `f`: if they hold for a subset
`A` of the target and a homomorphism `ρ`, they hold for the preimage of `A` and the composite of
`ρ` with the homomorphism that `f` induces on fundamental groups. -/
theorem stabiliserConditions_preimage (f : C(M, N)) {T : SimpleGraph V} {x₀ : M}
    {ρ : FundamentalGroup N (f x₀) →* Γ} {A : Set N} (h : StabiliserConditions T (f x₀) ρ A) :
    StabiliserConditions T x₀ (ρ.comp (FundamentalGroup.map f x₀)) (f ⁻¹' A) := by
  have key : ∀ {a : M} (p : Path x₀ a) (ℓ : Path a a),
      (ρ.comp (FundamentalGroup.map f x₀)) (conjLoop p ℓ) =
        ρ (conjLoop (p.map f.continuous) (ℓ.map f.continuous)) := fun p ℓ =>
    congrArg ρ (map_conjLoop f p ℓ)
  refine ⟨fun a p ha => ?_, fun a p ha => ?_⟩
  · obtain ⟨v, hv⟩ := h.1 (f a) (p.map f.continuous) ha
    exact ⟨v, fun ℓ hℓ => by rw [key]; exact hv _ hℓ⟩
  · obtain ⟨v, w, hvw, hv⟩ := h.2 (f a) (p.map f.continuous) ha
    exact ⟨v, w, hvw, fun ℓ hℓ => by rw [key]; exact hv _ hℓ⟩

/-- An action by automorphisms without inversions stays one when composed with a homomorphism
of fundamental groups. -/
theorem ActsWithoutInversions.comp_map (f : C(M, N)) {T : SimpleGraph V} {x₀ : M}
    {ρ : FundamentalGroup N (f x₀) →* Γ} (h : ActsWithoutInversions T ρ) :
    ActsWithoutInversions T (ρ.comp (FundamentalGroup.map f x₀)) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

/-- **Surfaces pulled back along a map.**  Let `f` be a continuous map from a 3-manifold `M` to
a space `N` whose fundamental group acts on a tree by automorphisms without inversions, and let
`A` be a subset of `N` for which the two stabiliser conditions hold.  If the preimage of `A` is
a properly embedded surface, it is associated to the action of the fundamental group of `M`
through `f`. -/
theorem hasFixedVerticesAndEdges_preimage (hM : TopManifold.IsTopologicalManifold 3 M) (f : C(M, N))
    {T : SimpleGraph V} (hT : T.IsTree) {x₀ : M} {ρ : FundamentalGroup N (f x₀) →* Γ}
    (hρ : ActsWithoutInversions T ρ) {A : Set N} (h : StabiliserConditions T (f x₀) ρ A)
    (hS : TopManifold.IsProperSubmanifold 3 2 (f ⁻¹' A)) :
    HasFixedVerticesAndEdges T x₀ (ρ.comp (FundamentalGroup.map f x₀)) (f ⁻¹' A) :=
  (hasFixedVerticesAndEdges_iff _ _ _ _).2 ⟨hM, hS, hT, hρ.comp_map f, stabiliserConditions_preimage f h⟩

end General

/-! ### The line and its automorphisms -/

section Line

open SimpleGraph

variable {M : Type*} [TopologicalSpace M]

/-- The line, the Hasse diagram of the integers, is a tree. -/
theorem isTree_line : (SimpleGraph.hasse ℤ).IsTree :=
  SimpleGraph.isTree_hasse_int

/-- The integers act on the line by translations, which preserve adjacency. -/
theorem line_adj_smul (g : Multiplicative ℤ) (m n : ℤ) (h : (SimpleGraph.hasse ℤ).Adj m n) :
    (SimpleGraph.hasse ℤ).Adj (g • m) (g • n) :=
  SimpleGraph.hasse_int_adj_add g.toAdd h

/-- A translation of the line does not exchange the two ends of an edge. -/
theorem line_not_smul_swap (g : Multiplicative ℤ) (m n : ℤ)
    (h : (SimpleGraph.hasse ℤ).Adj m n) : ¬ (g • m = n ∧ g • n = m) := by
  rintro ⟨h1, h2⟩
  have h1' : g.toAdd + m = n := h1
  have h2' : g.toAdd + n = m := h2
  rw [SimpleGraph.hasse_int_adj] at h
  omega

/-- A translation of the line other than the identity fixes no vertex. -/
theorem line_smul_ne {g : Multiplicative ℤ} (hg : g ≠ 1) (m : ℤ) : g • m ≠ m := by
  intro h
  apply hg
  have h1 : g.toAdd + m = m := h
  have h2 : g.toAdd = 0 := by omega
  exact h2

/-- Every homomorphism from the fundamental group to the integers gives an action on the line by
automorphisms without inversions. -/
theorem actsWithoutInversions_line {x₀ : M} (ρ : FundamentalGroup M x₀ →* Multiplicative ℤ) :
    ActsWithoutInversions (SimpleGraph.hasse ℤ) ρ :=
  ⟨fun γ => line_adj_smul (ρ γ), fun γ => line_not_smul_swap (ρ γ)⟩

/-- The reflection `n ↦ c - n` of the line. -/
def lineReflection (c : ℤ) : hasse ℤ ≃g hasse ℤ where
  toEquiv := Equiv.subLeft c
  map_rel_iff' := by
    intro m n
    simp only [Equiv.subLeft_apply, hasse_int_adj]
    omega

/-- The value of a reflection of the line. -/
theorem lineReflection_smul (c n : ℤ) : lineReflection c • n = c - n :=
  rfl

/-- The reflection `n ↦ 1 - n` of the line exchanges the two ends of the edge from `0` to `1`:
it is an automorphism with an inversion. -/
theorem lineReflection_one_swap :
    (hasse ℤ).Adj 0 1 ∧ lineReflection 1 • (0 : ℤ) = 1 ∧ lineReflection 1 • (1 : ℤ) = 0 :=
  ⟨hasse_int_adj.2 (Or.inl rfl), rfl, rfl⟩

/-- The automorphisms of the line that preserve the parity of the vertices: the translations by
even numbers and the reflections `n ↦ c - n` with `c` even. -/
def evenAut : Subgroup (hasse ℤ ≃g hasse ℤ) where
  carrier := {g | ∀ n : ℤ, g n % 2 = n % 2}
  mul_mem' := by
    intro a b ha hb n
    rw [RelIso.mul_apply, ha, hb]
  one_mem' := fun n => rfl
  inv_mem' := by
    intro a ha n
    have h := ha (a⁻¹ n)
    rw [RelIso.apply_inv_self] at h
    exact h.symm

/-- A reflection `n ↦ c - n` of the line with `c` even preserves the parity of the vertices. -/
theorem lineReflection_mem_evenAut {c : ℤ} (hc : c % 2 = 0) : lineReflection c ∈ evenAut := by
  intro n
  show (c - n) % 2 = n % 2
  omega

/-- The automorphisms of the line that preserve the parity of the vertices act without
inversions: the two ends of an edge have different parities. -/
theorem actsWithoutInversions_evenAut {x₀ : M} (ρ : FundamentalGroup M x₀ →* evenAut) :
    ActsWithoutInversions (hasse ℤ) ρ := by
  refine ⟨fun γ v w h => (ρ γ : hasse ℤ ≃g hasse ℤ).map_rel_iff.2 h, ?_⟩
  rintro γ v w h ⟨h1, -⟩
  have h2 : (ρ γ : hasse ℤ ≃g hasse ℤ) v % 2 = v % 2 := (ρ γ).2 v
  have h3 : (ρ γ : hasse ℤ ≃g hasse ℤ) v = w := h1
  rw [hasse_int_adj] at h
  omega

end Line

/-! ### The standard example: fibres of maps to the circle -/

section Fibre

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
variable {Γ V : Type*} [Group Γ] [MulAction Γ V]

/-- The homomorphism from the fundamental group of `M` to the integers that sends the class of
a loop to the winding number of its image under a map `f` from `M` to the circle. -/
noncomputable def windingHom (f : C(M, Circle)) (x₀ : M) :
    FundamentalGroup M x₀ →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv (f x₀)).toMonoidHom.comp (FundamentalGroup.map f x₀)

/-- The winding number of `p · ℓ · p⁻¹` is that of `ℓ`. -/
theorem windingHom_conjLoop (f : C(M, Circle)) {x₀ a : M} (p : Path x₀ a) (ℓ : Path a a) :
    windingHom f x₀ (conjLoop p ℓ) =
      windingHom f a (fromPath (Path.Homotopic.Quotient.mk ℓ)) :=
  Circle.fundamentalGroupEquiv_map_mk_trans_trans_symm f p ℓ

/-- Loops off a fibre of a map `f` to the circle, and loops inside the fibre, have winding
number zero.  So the two stabiliser conditions hold for the fibre and every action through the
winding number on a graph with an edge: the loops in question act as the identity. -/
theorem stabiliserConditions_comp_windingHom (φ : Multiplicative ℤ →* Γ) {T : SimpleGraph V}
    {v w : V} (hvw : T.Adj v w) (f : C(M, Circle)) (x₀ : M) (u : Circle) :
    StabiliserConditions T x₀ (φ.comp (windingHom f x₀)) (f ⁻¹' {u}) := by
  refine ⟨fun a p ha => ⟨v, fun ℓ hℓ => ?_⟩, fun a p ha => ⟨v, w, hvw, fun ℓ hℓ => ?_⟩⟩
  · have h1 : windingHom f x₀ (conjLoop p ℓ) = 1 := by
      rw [windingHom_conjLoop]
      exact Circle.fundamentalGroupEquiv_map_eq_one_of_forall_ne f u ℓ hℓ
    rw [MonoidHom.comp_apply, h1, map_one, one_smul]
  · have h1 : windingHom f x₀ (conjLoop p ℓ) = 1 := by
      rw [windingHom_conjLoop]
      exact Circle.fundamentalGroupEquiv_map_eq_one_of_forall_eq f u ℓ hℓ
    rw [MonoidHom.comp_apply, h1, map_one, one_smul, one_smul]
    exact ⟨rfl, rfl⟩

/-- **The standard example.**  Let `f` be a map from a 3-manifold `M` to the circle with a fibre
that is a properly embedded surface.  The fibre is associated to the action of the fundamental
group of `M` on the line by translation by the winding numbers: loops off the fibre and loops
inside the fibre have winding number zero. -/
theorem hasFixedVerticesAndEdges_preimage_singleton (hM : TopManifold.IsTopologicalManifold 3 M)
    (f : C(M, Circle)) (x₀ : M) {u : Circle}
    (hS : TopManifold.IsProperSubmanifold 3 2 (f ⁻¹' {u})) :
    HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) x₀ (windingHom f x₀) (f ⁻¹' {u}) :=
  (hasFixedVerticesAndEdges_iff _ _ _ _).2 ⟨hM, hS, isTree_line, actsWithoutInversions_line _,
    stabiliserConditions_comp_windingHom (MonoidHom.id _)
      (SimpleGraph.hasse_int_adj.2 (Or.inl rfl) : (SimpleGraph.hasse ℤ).Adj 0 1) f x₀ u⟩

/-- On a product `X × S¹` the winding number around the circle factor takes every value. -/
theorem windingHom_snd_surjective (x : X) (z : Circle) :
    Function.Surjective (windingHom (ContinuousMap.snd : C(X × Circle, Circle)) (x, z)) := by
  intro k
  refine ⟨FundamentalGroup.map (sliceRight x) z ((Circle.fundamentalGroupEquiv z).symm k), ?_⟩
  have h1 : FundamentalGroup.map ((ContinuousMap.snd : C(X × Circle, Circle)).comp (sliceRight x))
      z ((Circle.fundamentalGroupEquiv z).symm k) = (Circle.fundamentalGroupEquiv z).symm k :=
    map_id_apply z _
  have h2 := map_comp_apply (ContinuousMap.snd : C(X × Circle, Circle)) (sliceRight x) z
    ((Circle.fundamentalGroupEquiv z).symm k)
  exact (congrArg (Circle.fundamentalGroupEquiv z) (h2.symm.trans h1)).trans
    (MulEquiv.apply_symm_apply _ k)

/-- The action of the fundamental group of `X × S¹` on the line by the winding number around
the circle factor has no fixed vertex. -/
theorem not_exists_forall_windingHom_snd_smul_eq (x : X) (z : Circle) :
    ¬ ∃ v : ℤ, ∀ g, windingHom (ContinuousMap.snd : C(X × Circle, Circle)) (x, z) g • v = v := by
  rintro ⟨v, hv⟩
  obtain ⟨g, hg⟩ := windingHom_snd_surjective x z (Multiplicative.ofAdd 1)
  have h1 := hv g
  rw [hg] at h1
  exact line_smul_ne (by decide) v h1

/-- **Non-example.**  The empty set is not associated to the action on the line by the winding
number around the circle factor, which has no fixed vertex. -/
theorem not_hasFixedVerticesAndEdges_empty_windingHom_snd (x : X) (z : Circle) :
    ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      (windingHom (ContinuousMap.snd : C(X × Circle, Circle)) (x, z)) (∅ : Set (X × Circle)) :=
  fun h => not_exists_forall_windingHom_snd_smul_eq x z
    (exists_forall_smul_eq_of_hasFixedVerticesAndEdges_empty h)

/-- **Example.**  For a surface `X` without boundary, a second countable Hausdorff space with
charts into the plane, the slice `X × {u}` of the 3-manifold `X × S¹` is associated to the
action on the line by the winding number around the circle factor. -/
theorem hasFixedVerticesAndEdges_univ_prod_singleton [SecondCountableTopology X] [T2Space X]
    (hX : ∀ x : X, ∃ ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x ∈ ψ.source)
    (x : X) (z u : Circle) :
    HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      (windingHom (ContinuousMap.snd : C(X × Circle, Circle)) (x, z))
      ((univ : Set X) ×ˢ ({u} : Set Circle)) := by
  have h1 : (univ : Set X) ×ˢ ({u} : Set Circle) =
      (ContinuousMap.snd : C(X × Circle, Circle)) ⁻¹' {u} := by
    ext ⟨a, b⟩
    simp
  have h2 := isProperSubmanifold_slice hX u
  rw [h1] at h2 ⊢
  exact hasFixedVerticesAndEdges_preimage_singleton (TopManifold.isTopologicalManifold_prod_circle hX) _ _ h2

/-- **Non-example.**  A subset `A × S¹` of `X × S¹` that misses the base point is not associated
to the action on the line by the winding number around the circle factor: the circle through
the base point avoids it and winds once. -/
theorem not_hasFixedVerticesAndEdges_prod_univ {A : Set X} {x : X} (hx : x ∉ A) (z : Circle) :
    ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      (windingHom (ContinuousMap.snd : C(X × Circle, Circle)) (x, z))
      (A ×ˢ (univ : Set Circle)) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  rintro ⟨-, -, -, -, -, h, -⟩
  obtain ⟨v, hv⟩ := h (x, Circle.exp s) (Path.refl _) fun h' => hx h'.1
  let ℓ : Path (x, Circle.exp s) (x, Circle.exp s) :=
    (Path.refl x).prod (Circle.loop s 1)
  have h1 := hv ℓ fun t h' => hx h'.1
  rw [conjLoop_refl] at h1
  have h2 : windingHom (ContinuousMap.snd : C(X × Circle, Circle)) (x, Circle.exp s)
      (fromPath (Path.Homotopic.Quotient.mk ℓ)) = Multiplicative.ofAdd 1 := by
    show Circle.fundamentalGroupEquiv (Circle.exp s)
      (fromPath (Path.Homotopic.Quotient.mk (ℓ.map continuous_snd))) = _
    have h3 : ℓ.map continuous_snd = Circle.loop s 1 := by
      ext t
      rfl
    rw [h3, Circle.fundamentalGroupEquiv_loop]
  rw [h2] at h1
  exact line_smul_ne (by decide) v h1

/-- **Example in a closed 3-manifold.**  In the 3-torus, the torus `(S¹ × S¹) × {u}` is
associated to the action of the fundamental group on the line by the winding number around the
last factor. -/
theorem hasFixedVerticesAndEdges_torusSlice (x : Circle × Circle) (z u : Circle) :
    HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      (windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z))
      (torusSlice u) :=
  hasFixedVerticesAndEdges_univ_prod_singleton exists_chart_torus_plane x z u

/-- **Example of the kind of the sources.**  The fundamental group of the 3-torus acts on the
line, a tree, by the winding number around the last factor; no vertex is fixed by the whole
group, and the 3-torus contains a nonempty essential surface associated to this action. -/
theorem exists_isEssentialSystem_hasFixedVerticesAndEdges_threeTorus (x : Circle × Circle) (z : Circle) :
    (SimpleGraph.hasse ℤ).IsTree ∧
      (¬ ∃ v : ℤ, ∀ g,
        windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z) g • v = v) ∧
      ∃ S : Set ((Circle × Circle) × Circle), S.Nonempty ∧ IsEssentialSystem S ∧
        HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
          (windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z)) S :=
  ⟨isTree_line, not_exists_forall_windingHom_snd_smul_eq x z,
    torusSlice 1, ⟨((1, 1), 1), mem_univ _, rfl⟩, isEssentialSystem_torusSlice 1,
    hasFixedVerticesAndEdges_torusSlice x z 1⟩

/-- **Example with boundary.**  In the solid torus `D² × S¹` the meridian disc `D² × {1}` is
associated to the action of the fundamental group on the line by the winding number around the
circle factor. -/
theorem hasFixedVerticesAndEdges_meridianDisc (x : Metric.closedBall (0 : ℂ) 1) (z : Circle) :
    HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      (windingHom (ContinuousMap.snd : C(Metric.closedBall (0 : ℂ) 1 × Circle, Circle)) (x, z))
      meridianDisc :=
  hasFixedVerticesAndEdges_preimage_singleton TopManifold.isTopologicalManifold_solidTorus _ _
    (isProperSubmanifold_meridianDisc 1)

/-- **Example of the kind of the sources, with boundary.**  The fundamental group of the solid
torus `D² × S¹` acts on the line by the winding number around the circle factor, without a fixed
vertex, and the meridian disc is a nonempty essential surface associated to this action; it
meets the boundary torus. -/
theorem exists_isEssentialSystem_hasFixedVerticesAndEdges_solidTorus (x : Metric.closedBall (0 : ℂ) 1)
    (z : Circle) :
    (¬ ∃ v : ℤ, ∀ g,
        windingHom (ContinuousMap.snd : C(Metric.closedBall (0 : ℂ) 1 × Circle, Circle)) (x, z)
          g • v = v) ∧
      ∃ S : Set (Metric.closedBall (0 : ℂ) 1 × Circle),
        IsEssentialSystem S ∧
        HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
          (windingHom (ContinuousMap.snd : C(Metric.closedBall (0 : ℂ) 1 × Circle, Circle))
            (x, z)) S ∧
        (S ∩ TopManifold.boundary 3 (Metric.closedBall (0 : ℂ) 1 × Circle)).Nonempty := by
  refine ⟨not_exists_forall_windingHom_snd_smul_eq x z, meridianDisc,
    isEssentialSystem_meridianDisc, hasFixedVerticesAndEdges_meridianDisc x z, ?_⟩
  rw [TopManifold.boundary_solidTorus]
  exact ⟨(⟨1, by simp⟩, 1), rfl, by simp⟩

/-- **Non-example in a 3-manifold.**  In the 3-torus, the torus `(S¹ × {w}) × S¹` is not
associated to the action on the line by the winding number around the last factor. -/
theorem not_hasFixedVerticesAndEdges_torus_fst {x : Circle × Circle} {w : Circle} (hx : x.2 ≠ w)
    (z : Circle) :
    ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      (windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z))
      (((univ : Set Circle) ×ˢ ({w} : Set Circle)) ×ˢ (univ : Set Circle)) :=
  not_hasFixedVerticesAndEdges_prod_univ (fun h => hx h.2) z

/-! ### What the definition asks of the action: automorphisms, no inversions -/

/-- In the 3-torus the two stabiliser conditions hold for the torus `(S¹ × S¹) × {u}` and every
action through the winding number around the last factor, by automorphisms or not, on a graph
with an edge. -/
theorem stabiliserConditions_torusSlice (φ : Multiplicative ℤ →* Γ) {T : SimpleGraph V}
    {v w : V} (hvw : T.Adj v w) (x : Circle × Circle) (z u : Circle) :
    StabiliserConditions T (x, z)
      (φ.comp (windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z)))
      (torusSlice u) := by
  have h1 : torusSlice u = (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) ⁻¹' {u} := by
    ext ⟨a, b⟩
    simp [torusSlice]
  rw [h1]
  exact stabiliserConditions_comp_windingHom φ hvw _ _ u

/-- **Non-example: the action has to be by automorphisms of the tree.**  Let a loop in the
3-torus act on the vertices of the line by the power, given by its winding number around the
last factor, of the permutation that exchanges `0` and `2`.  No loop exchanges the ends of an
edge, and the two stabiliser conditions hold for the torus `(S¹ × S¹) × {u}`, but the loops
that wind once do not preserve adjacency: the torus is not associated to this action. -/
theorem not_hasFixedVerticesAndEdges_torusSlice_swap (x : Circle × Circle) (z u : Circle) :
    ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      ((zpowersHom (Equiv.Perm ℤ) (Equiv.swap 0 2)).comp
        (windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z)))
      (torusSlice u) := by
  rintro ⟨-, -, -, hΓ, -⟩
  obtain ⟨γ, hγ⟩ := windingHom_snd_surjective x z (Multiplicative.ofAdd 1)
  have h1 := hΓ γ (-1) 0 (SimpleGraph.hasse_int_adj.2 (Or.inl rfl))
  rw [MonoidHom.comp_apply, hγ, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  have h2 : Equiv.swap (0 : ℤ) 2 • (-1 : ℤ) = -1 :=
    Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  have h3 : Equiv.swap (0 : ℤ) 2 • (0 : ℤ) = 2 := Equiv.swap_apply_left 0 2
  rw [h2, h3, SimpleGraph.hasse_int_adj] at h1
  omega

/-- **Non-example: the action has to be without inversions.**  Let a loop in the 3-torus act on
the line by the power, given by its winding number around the last factor, of the reflection
`n ↦ 1 - n`.  This is an action by automorphisms, and the two stabiliser conditions hold for the
torus `(S¹ × S¹) × {u}`, but the loops that wind once exchange the ends of the edge from `0` to
`1`: the torus is not associated to this action. -/
theorem not_hasFixedVerticesAndEdges_torusSlice_reflection (x : Circle × Circle) (z u : Circle) :
    ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
      ((zpowersHom (SimpleGraph.hasse ℤ ≃g SimpleGraph.hasse ℤ) (lineReflection 1)).comp
        (windingHom (ContinuousMap.snd : C((Circle × Circle) × Circle, Circle)) (x, z)))
      (torusSlice u) := by
  rintro ⟨-, -, -, -, hinv, -⟩
  obtain ⟨γ, hγ⟩ := windingHom_snd_surjective x z (Multiplicative.ofAdd 1)
  have h1 := hinv γ 0 1 lineReflection_one_swap.1
  rw [MonoidHom.comp_apply, hγ, zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  exact h1 lineReflection_one_swap.2

/-! ### The surface fixes an edge, not only a vertex -/

/-- The first coordinate of the 3-torus `(S¹ × S¹) × S¹`. -/
def firstCoordinate : C((Circle × Circle) × Circle, Circle) := ⟨fun p => p.1.1, by fun_prop⟩

/-- A power of the reflection `n ↦ -n` of the line sends a vertex `n` to `n` or to `-n`. -/
theorem lineReflection_zero_zpow_smul (k n : ℤ) :
    lineReflection 0 ^ k • n = n ∨ lineReflection 0 ^ k • n = -n := by
  have hr2 : lineReflection 0 * lineReflection 0 = 1 := by
    ext m
    show (0 : ℤ) - (0 - m) = m
    ring
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · left
    rw [zpow_mul, zpow_two, hr2, one_zpow, one_smul]
  · right
    rw [zpow_add, zpow_mul, zpow_two, hr2, one_zpow, one_mul, zpow_one, lineReflection_smul]
    ring

/-- The action of the fundamental group of the 3-torus on the line through the winding number
around the first factor and the reflection `n ↦ -n` is by automorphisms without inversions, and
every loop fixes the vertex `0`. -/
theorem actsWithoutInversions_reflection_firstCoordinate (x : Circle × Circle) (u : Circle) :
    ActsWithoutInversions (SimpleGraph.hasse ℤ)
        ((zpowersHom (SimpleGraph.hasse ℤ ≃g SimpleGraph.hasse ℤ) (lineReflection 0)).comp
          (windingHom firstCoordinate (x, u))) ∧
      ∀ γ, ((zpowersHom (SimpleGraph.hasse ℤ ≃g SimpleGraph.hasse ℤ) (lineReflection 0)).comp
        (windingHom firstCoordinate (x, u))) γ • (0 : ℤ) = 0 := by
  refine ⟨⟨fun γ v w h => (RelIso.map_rel_iff _).2 h, fun γ v w h => ?_⟩, fun γ => ?_⟩
  · rw [MonoidHom.comp_apply, zpowersHom_apply]
    rintro ⟨h1, h2⟩
    rw [SimpleGraph.hasse_int_adj] at h
    rcases lineReflection_zero_zpow_smul (windingHom firstCoordinate (x, u) γ).toAdd v with
      h3 | h3 <;>
    rcases lineReflection_zero_zpow_smul (windingHom firstCoordinate (x, u) γ).toAdd w with
      h4 | h4 <;>
    · rw [h3] at h1
      rw [h4] at h2
      omega
  · rw [MonoidHom.comp_apply, zpowersHom_apply]
    rcases lineReflection_zero_zpow_smul (windingHom firstCoordinate (x, u) γ).toAdd 0 with
      h1 | h1
    · exact h1
    · rw [h1, neg_zero]

/-- **Non-example: the surface has to fix an edge, not only a vertex.**  Let a loop in the
3-torus act on the line by the power, given by its winding number around the first factor, of
the reflection `n ↦ -n`.  This is an action by automorphisms without inversions, and every loop
fixes the vertex `0`, so the fundamental groups of the torus `(S¹ × S¹) × {u}` and of its
complement fix a vertex.  But the torus contains a loop that winds once around the first
factor, and the reflection fixes no edge: the torus is not associated to this action. -/
theorem not_hasFixedVerticesAndEdges_torusSlice_fixedVertex (x : Circle × Circle) (u : Circle) :
    ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, u)
      ((zpowersHom (SimpleGraph.hasse ℤ ≃g SimpleGraph.hasse ℤ) (lineReflection 0)).comp
        (windingHom firstCoordinate (x, u)))
      (torusSlice u) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp s = x1 := ⟨_, Circle.exp_arg x1⟩
  rintro ⟨-, -, -, -, -, -, h⟩
  obtain ⟨v, w, hvw, hℓ⟩ := h ((Circle.exp s, x2), u) (Path.refl _) ⟨mem_univ _, rfl⟩
  let ℓ : Path ((Circle.exp s, x2), u) ((Circle.exp s, x2), u) :=
    ((Circle.loop s 1).prod (Path.refl x2)).prod (Path.refl u)
  have h1 := hℓ ℓ fun t => ⟨mem_univ _, rfl⟩
  rw [conjLoop_refl] at h1
  have h2 : windingHom firstCoordinate ((Circle.exp s, x2), u)
      (fromPath (Path.Homotopic.Quotient.mk ℓ)) = Multiplicative.ofAdd 1 := by
    show Circle.fundamentalGroupEquiv (Circle.exp s)
      (fromPath (Path.Homotopic.Quotient.mk (ℓ.map firstCoordinate.continuous))) = _
    have h3 : ℓ.map firstCoordinate.continuous = Circle.loop s 1 := by
      ext t
      rfl
    rw [h3, Circle.fundamentalGroupEquiv_loop]
  rw [MonoidHom.comp_apply, h2, zpowersHom_apply, toAdd_ofAdd, zpow_one, lineReflection_smul,
    lineReflection_smul] at h1
  rw [SimpleGraph.hasse_int_adj] at hvw
  omega

/-! ### What the definition asks of the space and of the surface -/

/-- **Non-example: the ambient space has to be a 3-manifold.**  In the torus `S¹ × S¹`, a
surface, the two stabiliser conditions hold for the circle `S¹ × {u}` and the action on the line
by the winding number around the second factor, but the circle is not associated to this
action. -/
theorem not_hasFixedVerticesAndEdges_circle_in_torus (x z u : Circle) :
    StabiliserConditions (SimpleGraph.hasse ℤ) (x, z)
        (windingHom (ContinuousMap.snd : C(Circle × Circle, Circle)) (x, z))
        ((ContinuousMap.snd : C(Circle × Circle, Circle)) ⁻¹' {u}) ∧
      ¬ HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) (x, z)
        (windingHom (ContinuousMap.snd : C(Circle × Circle, Circle)) (x, z))
        ((ContinuousMap.snd : C(Circle × Circle, Circle)) ⁻¹' {u}) :=
  ⟨stabiliserConditions_comp_windingHom (MonoidHom.id _)
      (SimpleGraph.hasse_int_adj.2 (Or.inl rfl) : (SimpleGraph.hasse ℤ).Adj 0 1) _ _ u,
    not_hasFixedVerticesAndEdges_of_isTopologicalManifold TopManifold.isTopologicalManifold_torus
      (by norm_num) _ _ _ _⟩

/-- **Non-example: the ambient space has to be a 3-manifold at every point.**  The disjoint
union of the 3-torus and a point is not a 3-manifold, and nothing in it is associated to an
action: not even a torus `(S¹ × S¹) × {u}` of the 3-torus, a properly embedded surface, to the
trivial action on the line. -/
theorem not_hasFixedVerticesAndEdges_threeTorus_sum_point (T : SimpleGraph V)
    (x₀ : ((Circle × Circle) × Circle) ⊕ Unit) (ρ : FundamentalGroup _ x₀ →* Γ)
    (S : Set (((Circle × Circle) × Circle) ⊕ Unit)) : ¬ HasFixedVerticesAndEdges T x₀ ρ S :=
  fun h => TopManifold.not_isTopologicalManifold_of_discreteTopology
    (h.1.of_isOpenEmbedding
      (Topology.IsOpenEmbedding.inr :
        Topology.IsOpenEmbedding (Sum.inr : Unit → ((Circle × Circle) × Circle) ⊕ Unit)))

/-- **Example in `ℝ³`.**  The coordinate plane of `ℝ³` is associated to the trivial action on
the line, which fixes every edge. -/
theorem hasFixedVerticesAndEdges_coordPlane (x₀ : EuclideanSpace ℝ (Fin 3)) :
    HasFixedVerticesAndEdges (SimpleGraph.hasse ℤ) x₀
      (1 : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) x₀ →* Multiplicative ℤ)
      (TopManifold.coordPlane 3 2) :=
  hasFixedVerticesAndEdges_of_forall_smul_eq TopManifold.isTopologicalManifold_euclideanSpace
    (TopManifold.isProperSubmanifold_coordPlane (by norm_num)) isTree_line
    (actsWithoutInversions_line _)
    (SimpleGraph.hasse_int_adj.2 (Or.inl rfl) : (SimpleGraph.hasse ℤ).Adj 0 1)
    fun _ => ⟨rfl, rfl⟩

/-- **Non-example: the surface has to be properly embedded.**  A closed half of the coordinate
plane of `ℝ³` is a surface whose boundary line lies in the interior of `ℝ³`; it is not
associated to any action, not even to the trivial action on the line. -/
theorem not_hasFixedVerticesAndEdges_halfPlane (T : SimpleGraph V) (x₀ : EuclideanSpace ℝ (Fin 3))
    (ρ : FundamentalGroup (EuclideanSpace ℝ (Fin 3)) x₀ →* Γ) :
    ¬ HasFixedVerticesAndEdges T x₀ ρ
      {y : EuclideanSpace ℝ (Fin 3) | y ∈ TopManifold.coordPlane 3 2 ∧ 0 ≤ y 0} :=
  fun h => TopManifold.not_isProperSubmanifold_halfPlane (by norm_num) h.2.1

end Fibre

section Reflections

/-! ### An action with vertex stabilisers that are not trivial -/

open SimpleGraph unitInterval

/-- The plane with the two punctures `-1` and `1`. -/
def twicePuncturedPlane : Set ℂ := {z | z ≠ -1 ∧ z ≠ 1}

/-- The origin of the plane with two punctures. -/
def origin : twicePuncturedPlane := ⟨0, by norm_num [twicePuncturedPlane]⟩

/-- The imaginary axis of the plane with the two punctures `-1` and `1`. -/
def imaginaryAxis : Set twicePuncturedPlane := {z | (z : ℂ).re = 0}

/-- The part of the plane with two punctures on the left of the line `re z = 1 / 2`: of the two
punctures it surrounds `-1` only. -/
def leftPart : Set twicePuncturedPlane := {z | (z : ℂ).re < 1 / 2}

/-- The part of the plane with two punctures on the right of the line `re z = -1 / 2`: of the
two punctures it surrounds `1` only. -/
def rightPart : Set twicePuncturedPlane := {z | -1 / 2 < (z : ℂ).re}

/-- The left part and the right part are open and cover the plane with two punctures. -/
theorem isOpen_leftPart_rightPart :
    IsOpen leftPart ∧ IsOpen rightPart ∧ leftPart ∪ rightPart = univ := by
  refine ⟨isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const,
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val), ?_⟩
  ext z
  simp only [leftPart, rightPart, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  by_cases h : (z : ℂ).re < 1 / 2
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- The left part, a half-plane with one puncture, is path-connected. -/
theorem isPathConnected_leftPart : IsPathConnected leftPart := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  convert Complex.isPathConnected_re_lt_diff_singleton (c := 1 / 2) (w := -1) (by norm_num) using 1
  ext z
  simp only [leftPart, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.2.1⟩
  · rintro ⟨hz, hne⟩
    exact ⟨⟨z, hne, fun e => by rw [e] at hz; norm_num at hz⟩, hz, rfl⟩

/-- The right part, a half-plane with one puncture, is path-connected. -/
theorem isPathConnected_rightPart : IsPathConnected rightPart := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  convert Complex.isPathConnected_lt_re_diff_singleton (c := -1 / 2) (w := 1) (by norm_num) using 1
  ext z
  simp only [rightPart, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, x.2.2⟩
  · rintro ⟨hz, hne⟩
    exact ⟨⟨z, fun e => by rw [e] at hz; norm_num at hz, hne⟩, hz, rfl⟩

/-- The left part and the right part meet in a strip without punctures, which is
path-connected. -/
theorem isPathConnected_leftPart_inter_rightPart : IsPathConnected (leftPart ∩ rightPart) := by
  rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
  have h : IsPathConnected ({z : ℂ | -1 / 2 < z.re} ∩ {z : ℂ | z.re < 1 / 2}) :=
    ((convex_halfSpace_re_gt (-1 / 2)).inter (convex_halfSpace_re_lt (1 / 2))).isPathConnected
      ⟨0, by norm_num, by norm_num⟩
  convert h using 1
  ext z
  simp only [leftPart, rightPart, mem_image, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx', hx⟩
  · rintro ⟨hz, hz'⟩
    exact ⟨⟨z, fun e => by rw [e] at hz; norm_num at hz,
      fun e => by rw [e] at hz'; norm_num at hz'⟩, ⟨hz', hz⟩, rfl⟩

/-- The direction `(z - w) / ‖z - w‖` in which a point `z` of the plane with two punctures is
seen from one of the punctures `w`. -/
noncomputable def direction (w : ℂ) (hw : w ∉ twicePuncturedPlane) :
    C(twicePuncturedPlane, Circle) where
  toFun z := ⟨((z : ℂ) - w) / ‖(z : ℂ) - w‖, by
    have h : (z : ℂ) - w ≠ 0 := sub_ne_zero.2 fun e => hw (e ▸ z.2)
    simp [Submonoid.unitSphere, h]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const).norm)
      fun z => by
        have h : (z : ℂ) - w ≠ 0 := sub_ne_zero.2 fun e => hw (e ▸ z.2)
        simpa using h

/-- Seen from the puncture `-1`, the points of the right part lie in directions other than
`-1`. -/
theorem direction_neg_one_ne {z : twicePuncturedPlane} (hz : z ∈ rightPart) :
    direction (-1) (fun h => h.1 rfl) z ≠ -1 := by
  intro h
  have h1 : (((z : ℂ) - -1) / ‖(z : ℂ) - -1‖).re = (-1 : ℂ).re :=
    congrArg (fun c : Circle => (c : ℂ).re) h
  simp only [Complex.div_ofReal_re, Complex.neg_re, Complex.one_re, Complex.sub_re] at h1
  have h2 : (0 : ℝ) < (z : ℂ).re - -1 := by
    have : -1 / 2 < (z : ℂ).re := hz
    linarith
  have h3 : (0 : ℝ) < ‖(z : ℂ) - -1‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.2 z.2.1
  have h4 := div_pos h2 h3
  linarith

/-- Seen from the puncture `1`, the points of the left part lie in directions other than
`1`. -/
theorem direction_one_ne {z : twicePuncturedPlane} (hz : z ∈ leftPart) :
    direction 1 (fun h => h.2 rfl) z ≠ 1 := by
  intro h
  have h1 : (((z : ℂ) - 1) / ‖(z : ℂ) - 1‖).re = (1 : ℂ).re :=
    congrArg (fun c : Circle => (c : ℂ).re) h
  simp only [Complex.div_ofReal_re, Complex.one_re, Complex.sub_re] at h1
  have h2 : (z : ℂ).re - 1 < 0 := by
    have : (z : ℂ).re < 1 / 2 := hz
    linarith
  have h3 : (0 : ℝ) < ‖(z : ℂ) - 1‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.2 z.2.2
  have h4 := div_neg_of_neg_of_pos h2 h3
  linarith

/-- A loop that runs once counterclockwise around the puncture `w` on a circle centred at `w`
has winding number one around `w`. -/
theorem windingHom_direction_eq (w : ℂ) (hw : w ∉ twicePuncturedPlane) {a : twicePuncturedPlane}
    (ℓ : Path a a) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (h : ∀ t : I, (ℓ t : ℂ) = w + r * (Circle.exp (θ + 2 * Real.pi * t) : ℂ)) :
    windingHom (direction w hw) a (fromPath (Path.Homotopic.Quotient.mk ℓ)) =
      Multiplicative.ofAdd 1 := by
  refine Circle.fundamentalGroupEquiv_map_eq_ofAdd_one (direction w hw) ℓ θ fun t => ?_
  apply Circle.ext
  show ((ℓ t : ℂ) - w) / ‖(ℓ t : ℂ) - w‖ = _
  rw [h t, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  field_simp

/-- On the left of the imaginary axis there is a loop that winds once around the puncture
`-1`. -/
theorem exists_loop_left :
    ∃ (a : twicePuncturedPlane) (ℓ : Path a a), (∀ t, (ℓ t : ℂ).re < 0) ∧
      windingHom (direction (-1) fun h => h.1 rfl) a (fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        Multiplicative.ofAdd 1 := by
  have hre : ∀ t : I,
      ((-1 : ℂ) + (1 / 2 : ℝ) * (Circle.exp (0 + 2 * Real.pi * t) : ℂ)).re < 0 := by
    intro t
    have := Real.cos_le_one (0 + 2 * Real.pi * t)
    simp only [Circle.coe_exp, Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    linarith
  have hmem : ∀ t : I,
      (-1 : ℂ) + (1 / 2 : ℝ) * (Circle.exp (0 + 2 * Real.pi * t) : ℂ) ∈ twicePuncturedPlane := by
    intro t
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h0 : ((1 / 2 : ℝ) : ℂ) * (Circle.exp (0 + 2 * Real.pi * t) : ℂ) = 0 := by
        linear_combination e
      simp at h0
    · have := hre t
      rw [e] at this
      norm_num at this
  refine ⟨⟨_, hmem 0⟩, ⟨⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩, rfl, ?_⟩, hre,
    windingHom_direction_eq _ _ _ (r := 1 / 2) (by norm_num) 0 fun t => rfl⟩
  exact Subtype.ext (by simp)

/-- On the right of the imaginary axis there is a loop that winds once around the puncture
`1`. -/
theorem exists_loop_right :
    ∃ (a : twicePuncturedPlane) (ℓ : Path a a), (∀ t, 0 < (ℓ t : ℂ).re) ∧
      windingHom (direction 1 fun h => h.2 rfl) a (fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        Multiplicative.ofAdd 1 := by
  have hre : ∀ t : I,
      0 < ((1 : ℂ) + (1 / 2 : ℝ) * (Circle.exp (Real.pi + 2 * Real.pi * t) : ℂ)).re := by
    intro t
    have := Real.neg_one_le_cos (Real.pi + 2 * Real.pi * t)
    simp only [Circle.coe_exp, Complex.add_re, Complex.one_re,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    linarith
  have hmem : ∀ t : I,
      (1 : ℂ) + (1 / 2 : ℝ) * (Circle.exp (Real.pi + 2 * Real.pi * t) : ℂ) ∈
        twicePuncturedPlane := by
    intro t
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := hre t
      rw [e] at this
      norm_num at this
    · have h0 : ((1 / 2 : ℝ) : ℂ) * (Circle.exp (Real.pi + 2 * Real.pi * t) : ℂ) = 0 := by
        linear_combination e
      simp at h0
  refine ⟨⟨_, hmem 0⟩, ⟨⟨fun t => ⟨_, hmem t⟩, by fun_prop⟩, rfl, ?_⟩, hre,
    windingHom_direction_eq _ _ _ (r := 1 / 2) (by norm_num) Real.pi fun t => rfl⟩
  exact Subtype.ext (by simp)

/-- **An action on the line through reflections.**  The fundamental group of the plane with
the two punctures `-1` and `1` acts on the line through automorphisms that preserve the parity
of the vertices, so that the two stabiliser conditions hold for the imaginary axis, although no
vertex is fixed by the loops on both sides of the axis.

In the proof a loop on the left of the axis that winds once around `-1` acts as `n ↦ -n`, and a
loop on the right that winds once around `1` as `n ↦ 2 - n`.  The loops on the left fix the
vertex `0`, those on the right the vertex `1`, and those inside the axis the edge between the
two. -/
theorem exists_stabiliserConditions_imaginaryAxis :
    ∃ ρ : FundamentalGroup twicePuncturedPlane origin →* evenAut,
      StabiliserConditions (hasse ℤ) origin ρ imaginaryAxis ∧
      ¬ ∃ v : ℤ, ∀ (a : twicePuncturedPlane) (p : Path origin a), a ∉ imaginaryAxis →
        ∀ ℓ : Path a a, (∀ t, ℓ t ∉ imaginaryAxis) → ρ (conjLoop p ℓ) • v = v := by
  have hoL : origin ∈ leftPart := show (0 : ℂ).re < 1 / 2 by norm_num
  have hoR : origin ∈ rightPart := show -1 / 2 < (0 : ℂ).re by norm_num
  obtain ⟨ρ, hL, hR⟩ := Circle.exists_monoidHom_zpow_of_isOpen_union isOpen_leftPart_rightPart.1
    isOpen_leftPart_rightPart.2.1 isOpen_leftPart_rightPart.2.2 isPathConnected_leftPart
    isPathConnected_rightPart isPathConnected_leftPart_inter_rightPart hoL hoR
    (direction (-1) fun h => h.1 rfl) (direction 1 fun h => h.2 rfl)
    (fun z hz => direction_neg_one_ne hz) (fun z hz => direction_one_ne hz)
    (⟨lineReflection 0, lineReflection_mem_evenAut rfl⟩ : evenAut)
    (⟨lineReflection 2, lineReflection_mem_evenAut rfl⟩ : evenAut)
  have hre : Continuous fun z : twicePuncturedPlane => (z : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  -- the loops on the left fix the vertex `0`, the loops on the right the vertex `1`
  have h0 : ∀ ℓ : Path origin origin, (∀ t, ℓ t ∈ leftPart) →
      ρ (fromPath (Path.Homotopic.Quotient.mk ℓ)) • (0 : ℤ) = 0 := by
    intro ℓ hℓ
    rw [hL ℓ hℓ]
    exact (MulAction.stabilizer evenAut (0 : ℤ)).zpow_mem
      (show (⟨lineReflection 0, lineReflection_mem_evenAut rfl⟩ : evenAut) • (0 : ℤ) = 0
        from rfl) _
  have h1 : ∀ ℓ : Path origin origin, (∀ t, ℓ t ∈ rightPart) →
      ρ (fromPath (Path.Homotopic.Quotient.mk ℓ)) • (1 : ℤ) = 1 := by
    intro ℓ hℓ
    rw [hR ℓ hℓ]
    exact (MulAction.stabilizer evenAut (1 : ℤ)).zpow_mem
      (show (⟨lineReflection 2, lineReflection_mem_evenAut rfl⟩ : evenAut) • (1 : ℤ) = 1
        from rfl) _
  refine ⟨ρ, ⟨fun a p ha => ?_, fun a p ha => ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne (show (a : ℂ).re ≠ 0 from ha) with h | h
    · obtain ⟨g, hg⟩ := exists_smul_fixed_of_isPathConnected (V := ℤ) ρ isPathConnected_leftPart
        hoL (show (a : ℂ).re < 1 / 2 by linarith) p
      exact ⟨g • (0 : ℤ), fun ℓ hℓ => hg 0 h0 ℓ fun t =>
        show (ℓ t : ℂ).re < 1 / 2 by linarith [ℓ.lt_of_forall_ne hre hℓ h t]⟩
    · obtain ⟨g, hg⟩ := exists_smul_fixed_of_isPathConnected (V := ℤ) ρ isPathConnected_rightPart
        hoR (show -1 / 2 < (a : ℂ).re by linarith) p
      exact ⟨g • (1 : ℤ), fun ℓ hℓ => hg 1 h1 ℓ fun t =>
        show -1 / 2 < (ℓ t : ℂ).re by linarith [ℓ.gt_of_forall_ne hre hℓ h t]⟩
  · have hmem : ∀ z : twicePuncturedPlane, z ∈ imaginaryAxis → z ∈ leftPart ∩ rightPart :=
      fun z (hz : (z : ℂ).re = 0) =>
        ⟨show (z : ℂ).re < 1 / 2 by linarith, show -1 / 2 < (z : ℂ).re by linarith⟩
    obtain ⟨g, hg⟩ := exists_smul_fixed_of_isPathConnected (V := ℤ) ρ
      isPathConnected_leftPart_inter_rightPart ⟨hoL, hoR⟩ (hmem a ha) p
    exact ⟨g • (0 : ℤ), g • (1 : ℤ),
      (g : hasse ℤ ≃g hasse ℤ).map_rel_iff.2 (hasse_int_adj.2 (Or.inl rfl)), fun ℓ hℓ =>
      ⟨hg 0 (fun ℓ' hℓ' => h0 ℓ' fun t => (hℓ' t).1) ℓ fun t => hmem _ (hℓ t),
        hg 1 (fun ℓ' hℓ' => h1 ℓ' fun t => (hℓ' t).2) ℓ fun t => hmem _ (hℓ t)⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨a₁, ℓ₁, hℓ₁, hw₁⟩ := exists_loop_left
    obtain ⟨a₂, ℓ₂, hℓ₂, hw₂⟩ := exists_loop_right
    have ha₁ : (a₁ : ℂ).re < 0 := by simpa using hℓ₁ 0
    have ha₂ : 0 < (a₂ : ℂ).re := by simpa using hℓ₂ 0
    have hj₁ := isPathConnected_leftPart.joinedIn origin hoL a₁
      (show (a₁ : ℂ).re < 1 / 2 by linarith)
    have hj₂ := isPathConnected_rightPart.joinedIn origin hoR a₂
      (show -1 / 2 < (a₂ : ℂ).re by linarith)
    have e₁ := hv a₁ hj₁.somePath (fun h : (a₁ : ℂ).re = 0 => by linarith) ℓ₁
      fun t (h : (ℓ₁ t : ℂ).re = 0) => by linarith [hℓ₁ t]
    have e₂ := hv a₂ hj₂.somePath (fun h : (a₂ : ℂ).re = 0 => by linarith) ℓ₂
      fun t (h : (ℓ₂ t : ℂ).re = 0) => by linarith [hℓ₂ t]
    rw [conjLoop, hL _ (trans_trans_symm_mem hj₁.somePath_mem
      fun t => show (ℓ₁ t : ℂ).re < 1 / 2 by linarith [hℓ₁ t]),
      Circle.fundamentalGroupEquiv_map_mk_trans_trans_symm] at e₁
    rw [conjLoop, hR _ (trans_trans_symm_mem hj₂.somePath_mem
      fun t => show -1 / 2 < (ℓ₂ t : ℂ).re by linarith [hℓ₂ t]),
      Circle.fundamentalGroupEquiv_map_mk_trans_trans_symm] at e₂
    have hw₁' : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        (direction (-1) fun h => h.1 rfl) a₁ (fromPath (Path.Homotopic.Quotient.mk ℓ₁))) =
        Multiplicative.ofAdd 1 := hw₁
    have hw₂' : Circle.fundamentalGroupEquiv _ (FundamentalGroup.map
        (direction 1 fun h => h.2 rfl) a₂ (fromPath (Path.Homotopic.Quotient.mk ℓ₂))) =
        Multiplicative.ofAdd 1 := hw₂
    rw [hw₁', toAdd_ofAdd, zpow_one] at e₁
    rw [hw₂', toAdd_ofAdd, zpow_one] at e₂
    have e₁' : (0 : ℤ) - v = v := e₁
    have e₂' : (2 : ℤ) - v = v := e₂
    omega

/-- The plane `re z = 0` in the complement `(ℂ ∖ {-1, 1}) × ℝ` of the two parallel lines
`{-1} × ℝ` and `{1} × ℝ` in 3-space: it separates the two lines. -/
def separatingPlane : Set (twicePuncturedPlane × ℝ) :=
  (ContinuousMap.fst : C(twicePuncturedPlane × ℝ, twicePuncturedPlane)) ⁻¹' imaginaryAxis

/-- The homeomorphism from `ℂ × ℝ` to `ℝ³` with coordinates `(im z, t, re z)`. -/
noncomputable def planeChart : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[p.1.im, p.2, p.1.re]
  invFun y := ((y 2 : ℂ) + (y 0 : ℂ) * Complex.I, y 1)
  left_inv p := Prod.ext (Complex.re_add_im p.1) rfl
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_im.comp continuous_fst
    · exact continuous_snd
    · exact Complex.continuous_re.comp continuous_fst
  continuous_invFun := by fun_prop

/-- The chart `(z, t) ↦ (im z, t, re z)` takes the points with `re z = 0`, and no others, into
the coordinate plane of `ℝ³`. -/
theorem planeChart_mem_coordPlane (p : ℂ × ℝ) :
    planeChart p ∈ TopManifold.coordPlane 3 2 ↔ p.1.re = 0 := by
  constructor
  · intro h
    exact h 2 le_rfl
  · intro h i hi
    obtain rfl : i = 2 := Fin.ext (by have := i.2; show (i : ℕ) = 2; omega)
    exact h

/-- The complement of the two lines in 3-space embeds as an open subset of `ℝ³`, by the chart
`(z, t) ↦ (im z, t, re z)`. -/
theorem isOpenEmbedding_planeChart :
    Topology.IsOpenEmbedding fun p : twicePuncturedPlane × ℝ => planeChart ((p.1 : ℂ), p.2) := by
  have h1 : IsOpen twicePuncturedPlane := isOpen_ne.and isOpen_ne
  exact planeChart.isOpenEmbedding.comp
    (h1.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id)

/-- The complement of the two lines `{-1} × ℝ` and `{1} × ℝ` in 3-space is a 3-manifold. -/
theorem isTopologicalManifold_twicePuncturedPlane_prod :
    TopManifold.IsTopologicalManifold 3 (twicePuncturedPlane × ℝ) :=
  TopManifold.isTopologicalManifold_euclideanSpace.of_isOpenEmbedding isOpenEmbedding_planeChart

/-- The plane that separates the two lines is a properly embedded surface in their complement:
the chart `(z, t) ↦ (im z, t, re z)` carries it onto the coordinate plane of `ℝ³`. -/
theorem isProperSubmanifold_separatingPlane :
    TopManifold.IsProperSubmanifold 3 2 separatingPlane := by
  refine TopManifold.IsProperSubmanifold.of_image_of_isOpenEmbedding ?_ isOpenEmbedding_planeChart
  have h1 : (fun p : twicePuncturedPlane × ℝ => planeChart ((p.1 : ℂ), p.2)) '' separatingPlane =
      TopManifold.coordPlane 3 2 := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (planeChart_mem_coordPlane _).2 hp
    · intro hy
      obtain ⟨q, rfl⟩ := planeChart.surjective y
      have hq : q.1.re = 0 := (planeChart_mem_coordPlane q).1 hy
      have hq' : q.1 ∈ twicePuncturedPlane :=
        ⟨fun e => by rw [e] at hq; norm_num at hq, fun e => by rw [e] at hq; norm_num at hq⟩
      exact ⟨(⟨q.1, hq'⟩, q.2), hq, rfl⟩
  rw [h1]
  exact TopManifold.isProperSubmanifold_coordPlane (by norm_num)

/-- **An action with vertex stabilisers that are not trivial.**  The fundamental group of the
complement of two parallel lines in 3-space has an action on the line, by automorphisms without
inversions, to which the plane that separates the two lines is associated, although no vertex is
fixed by the loops on both sides of the plane: the vertex in the first condition depends on the
piece of the complement.  In particular the empty surface is not associated to this action.

The action is that of the plane with two punctures, through the projection: a loop on one side
of the plane that winds once around the line on that side acts as `n ↦ -n`, and a loop on the
other side that winds once around the other line as `n ↦ 2 - n`. -/
theorem exists_hasFixedVerticesAndEdges_separatingPlane :
    ∃ ρ : FundamentalGroup (twicePuncturedPlane × ℝ) (origin, 0) →* evenAut,
      HasFixedVerticesAndEdges (hasse ℤ) (origin, 0) ρ separatingPlane ∧
      (¬ ∃ v : ℤ, ∀ (a : twicePuncturedPlane × ℝ) (p : Path (origin, (0 : ℝ)) a),
        a ∉ separatingPlane →
          ∀ ℓ : Path a a, (∀ t, ℓ t ∉ separatingPlane) → ρ (conjLoop p ℓ) • v = v) ∧
      ¬ HasFixedVerticesAndEdges (hasse ℤ) (origin, 0) ρ (∅ : Set (twicePuncturedPlane × ℝ)) := by
  obtain ⟨ρ, hρ, hno⟩ := exists_stabiliserConditions_imaginaryAxis
  let f : C(twicePuncturedPlane × ℝ, twicePuncturedPlane) := ContinuousMap.fst
  have hno' : ¬ ∃ v : ℤ, ∀ (a : twicePuncturedPlane × ℝ) (p : Path (origin, (0 : ℝ)) a),
      a ∉ separatingPlane → ∀ ℓ : Path a a, (∀ t, ℓ t ∉ separatingPlane) →
        (ρ.comp (FundamentalGroup.map f (origin, 0))) (conjLoop p ℓ) • v = v := by
    rintro ⟨v, hv⟩
    refine hno ⟨v, fun a p ha ℓ hℓ => ?_⟩
    have h1 := hv (a, 0) (p.prod (Path.refl (0 : ℝ))) ha (ℓ.prod (Path.refl (0 : ℝ))) hℓ
    have h2 : (ρ.comp (FundamentalGroup.map f (origin, 0)))
        (conjLoop (p.prod (Path.refl (0 : ℝ))) (ℓ.prod (Path.refl (0 : ℝ)))) =
          ρ (conjLoop p ℓ) := by
      show ρ (FundamentalGroup.map f (origin, 0) _) = _
      rw [map_conjLoop]
      rfl
    rwa [h2] at h1
  have hass : HasFixedVerticesAndEdges (hasse ℤ) (origin, (0 : ℝ))
      (ρ.comp (FundamentalGroup.map f (origin, 0))) separatingPlane :=
    hasFixedVerticesAndEdges_preimage isTopologicalManifold_twicePuncturedPlane_prod f isTree_line
      (actsWithoutInversions_evenAut ρ) hρ isProperSubmanifold_separatingPlane
  refine ⟨ρ.comp (FundamentalGroup.map f (origin, 0)), hass, hno', fun h => hno' ?_⟩
  obtain ⟨v, hv⟩ := exists_forall_smul_eq_of_hasFixedVerticesAndEdges_empty h
  exact ⟨v, fun a p _ ℓ _ => hv _⟩

end Reflections

end Manifold3.TreeActionSanity
