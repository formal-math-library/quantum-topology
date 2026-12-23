/-
A face crossing a glued edge has a crossing face not adjacent to it.
-/
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Manifold3.Pattern.Step.Model

/-!
# Partners of crossing faces

If all other faces crossing an edge were adjacent to one of them, the edge group would commute
with the reflection of that face, as the colouring shows. The attracting points of the stabiliser
of the disc of the edge would then lie on the circle of the face, and they are dense on the
boundary of the disc; but a disc bounded by points of that circle and invariant under the
reflection is dense in the sphere, and a Jordan disc is not.

## Main results

* `Manifold3.Pattern.TreeOfPieces.edgeGroup_le_centralizer`: the edge group commutes with the
  reflection.
* `Manifold3.Pattern.TreeOfPieces.Representatives.exists_partner`: the partner.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Set Filter Topology Hyperbolic Kleinian.Gluing
open scoped MatrixGroups

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- If all faces crossing an edge other than one of them are adjacent to it, the group of the
edge commutes with its reflection. -/
theorem edgeGroup_le_centralizer {e : V × V} {u : F} (h₁ : u ∈ 𝒯.parentFaces e.1)
    (h₂ : u ∈ 𝒯.parentFaces e.2)
    (hadj : ∀ v ∈ 𝒯.parentFaces e.1, v ∈ 𝒯.parentFaces e.2 → v ≠ u → D.Adj u v) :
    𝒯.edgeGroup hD e ≤ Subgroup.centralizer {gen hD u} := by
  refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨g, ⟨hg₁, hg₂⟩, rfl⟩
    obtain ⟨n, c, hne, hc⟩ := 𝒯.exists_colouring_old
    have hfix : g • u = u := by
      by_contra hgu
      refine hne _ _ (hadj (g • u) ?_ ?_ hgu) (hc g u).symm
      · rw [← MulAction.mem_stabilizer_iff.1 hg₁]; exact 𝒯.smul_mem_parentFaces g h₁
      · rw [← MulAction.mem_stabilizer_iff.1 hg₂]; exact 𝒯.smul_mem_parentFaces g h₂
    rw [Subgroup.mem_centralizer_singleton_iff]
    have h := incl_mul_gen_mul_inv hD g u
    rw [hfix, mul_inv_eq_iff_eq_mul] at h
    exact h
  · rintro _ ⟨v, ⟨k, k', hk, hk', hv, hv'⟩, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    rcases eq_or_ne v u with rfl | hne
    · rfl
    · exact (commute_gen hD (hadj v ⟨k, hk, hv⟩ ⟨k', hk', hv'⟩ hne)).eq.symm

namespace Representatives

variable (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
  {I J : Type} {𝒯} (r : 𝒯.Representatives I J)
  (U : J → Set (OnePoint ℂ)) (f : J → OnePoint ℂ → OnePoint ℂ)
  (hU : ∀ j k (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j)))),
    r.piece k = r.piece j →
      (𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge k).2) =
          Development.cell 1 (r.edge j).2 ↔
        sphereMap (𝒯.keptHom R _ z) '' U k = U j))
include hU

/-- **A crossing face has a partner**: a face crossing the edge of a representative disc has
another crossing face which is not adjacent to it. -/
theorem exists_partner (hv : (r.gluingData R U f).IsValid) (j : J) {u : F}
    (h₁ : u ∈ 𝒯.parentFaces (r.edge j).1) (h₂ : u ∈ 𝒯.parentFaces (r.edge j).2) :
    ∃ v, v ∈ 𝒯.parentFaces (r.edge j).1 ∧ v ∈ 𝒯.parentFaces (r.edge j).2 ∧ v ≠ u ∧
      ¬ D.Adj u v := by
  by_contra! hcon
  have hcen := 𝒯.edgeGroup_le_centralizer hD h₁ h₂ hcon
  set x := r.vert (r.piece j)
  obtain ⟨k, hk, hku⟩ := h₁
  obtain ⟨k', hk', hku'⟩ := h₂
  let a : Ext (𝒯.isInvariant_keptGraph x) :=
    gen (𝒯.isInvariant_keptGraph x) ⟨k, hk.trans (r.edge_fst j)⟩
  have ha : 𝒯.keptToParent hD x a = gen hD u := by simp [a, hku]
  have hedge : gen hD u ∈ 𝒯.edgeGroup hD (r.edge j) :=
    Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, ⟨k, k', hk, hk', hku, hku'⟩, rfl⟩)
  set w := (R x).wall (𝒯.keptFace x ⟨k, hk.trans (r.edge_fst j)⟩)
  have hw : 𝒯.keptHom R x a = w.refl := by simp [keptHom, a, w]
  have hinv : sphereMap w.refl '' U j = U j := by
    rw [← hw]
    refine (hU j j a rfl).1 ?_
    rw [ha]
    exact ((𝒯.mem_edgeGroup_iff_treeHom hD).1 hedge).2
  have hcomm : ∀ g ∈ (r.gluingData R U f).stab j, Commute w.refl g := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    have hz' : 𝒯.keptToParent hD x z ∈ 𝒯.edgeGroup hD (r.edge j) := by
      refine (𝒯.mem_edgeGroup_iff_treeHom hD).2 ⟨?_, (hU j j z rfl).2 hz⟩
      rw [r.edge_fst, ← 𝒯.mem_vertexGroup_iff_treeHom hD, ← 𝒯.range_keptToParent hD]
      exact ⟨z, rfl⟩
    have h := Subgroup.mem_centralizer_singleton_iff.1 (hcen hz')
    rw [← ha, ← map_mul, ← map_mul] at h
    rw [← hw]
    exact ((show Commute a z from (𝒯.keptToParent_injective hD x h).symm).map
      (𝒯.keptHom R x))
  have hfr : ∀ p ∈ frontier (U j), sphereMap w.refl p = p := by
    refine fun p hp => closure_minimal ?_ (isClosed_eq (continuous_sphereMap _) continuous_id)
      (hv.frontier_subset_closure_attracting j hp)
    rintro p ⟨g, hg, S, hS, hlim⟩
    have hS' : (S ∪ sphereMap w.refl '' S).Finite := hS.union (hS.image _)
    obtain ⟨y, hy⟩ := hS'.infinite_compl.nonempty
    simp only [mem_compl_iff, mem_union, not_or] at hy
    have hy' : sphereMap w.refl y ∉ S := fun h =>
      hy.2 ⟨_, h, Wall.sphereMap_refl_refl w y⟩
    refine tendsto_nhds_unique (((continuous_sphereMap _).tendsto p).comp (hlim y hy.1))
      ((hlim _ hy').congr fun n => ?_)
    rw [Function.comp_apply, ← sphereMap_mul, ← sphereMap_mul, ((hcomm g hg).pow_right n).eq]
  have hV := hv.isJordanDisc j
  have h := Wall.closure_eq_univ_of_frontier hV.isOpen hV.isConnected.nonempty
    (fun p hp => hinv.subset (mem_image_of_mem _ hp)) hfr
  obtain ⟨p, hp⟩ := hV.exterior_nonempty
  exact hp (h ▸ mem_univ p)

end Representatives

end Manifold3.Pattern.TreeOfPieces

end
