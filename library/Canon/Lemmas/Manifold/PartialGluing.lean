/-
Gluing open parts of two spaces along a partial homeomorphism.
-/
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Gluing along partial homeomorphisms

Open parts of two Hausdorff spaces are glued along a partial homeomorphism.

## Main result

* `Topology.exists_glued`: the glued space.
-/

open Set Topology TopologicalSpace

namespace Topology

/-- **Open parts of two spaces are glued** along a partial homeomorphism.  The glued space is
Hausdorff if the points which are not glued are separated. -/
theorem exists_glued {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
    {U : Set M} {W : Set N} (hU : IsOpen U) (hW : IsOpen W) (hU' : U.Nonempty) (hW' : W.Nonempty)
    {e : OpenPartialHomeomorph M N} (he : e.source ⊆ U) (he' : e.target ⊆ W)
    (h : ∀ x ∈ U, x ∉ e.source → ∀ y ∈ W, y ∉ e.target →
      ∃ A ∈ 𝓝 x, ∃ B ∈ 𝓝 y, ∀ z ∈ A, z ∈ e.source → e z ∉ B) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (a : OpenPartialHomeomorph M Z)
      (b : OpenPartialHomeomorph N Z), a.source = U ∧ b.source = W ∧ a.target ∪ b.target = univ ∧
      ∀ x ∈ U, ∀ y ∈ W, a x = b y ↔ x ∈ e.source ∧ e x = y := by
  let O : Opens M := ⟨U, hU⟩
  let P : Opens N := ⟨W, hW⟩
  let i := O.openPartialHomeomorphSubtypeCoe hU'.to_subtype
  let j := P.openPartialHomeomorphSubtypeCoe hW'.to_subtype
  let d := (i.trans e).trans j.symm
  have hj (y : N) (hy : y ∈ W) : (j.symm y : N) = y := j.right_inv ⟨⟨y, hy⟩, mem_univ _, rfl⟩
  have hi (x : M) (hx : x ∈ U) : (i.symm x : M) = x := i.right_inv ⟨⟨x, hx⟩, mem_univ _, rfl⟩
  have hds (x : O) : x ∈ d.source ↔ (x : M) ∈ e.source :=
    ⟨fun hx => hx.1.2, fun hx => ⟨⟨mem_univ _, hx⟩, ⟨_, he' (e.map_source hx)⟩, mem_univ _, rfl⟩⟩
  have hd (x : O) (hx : (x : M) ∈ e.source) : (d x : N) = e x := hj _ (he' (e.map_source hx))
  let D : Manifold.OpenGluing O P := ⟨⟨_, d.open_source⟩, ⟨_, d.open_target⟩, d, d.symm,
    fun _ hx => d.map_source hx, fun _ hy => d.map_target hy, fun _ hx => d.left_inv hx,
    fun _ hy => d.right_inv hy, d.continuousOn, d.continuousOn_symm⟩
  have hdt (y : P) (hy : (y : N) ∈ e.target) : y ∈ d.target := by
    have h1 := e.map_target hy
    have h2 : d ⟨_, he h1⟩ = y := Subtype.ext ((hd ⟨_, he h1⟩ h1).trans (e.right_inv hy))
    exact h2 ▸ d.map_source ((hds ⟨_, he h1⟩).2 h1)
  have hZ : T2Space D.Space := D.t2Space fun x y hx hy => by
    obtain ⟨A, hA, B, hB, h1⟩ := h x x.2 (fun h1 => hx ((hds x).2 h1)) y y.2 fun h1 => hy (hdt y h1)
    obtain ⟨A', hA', hAo, hxA⟩ := mem_nhds_iff.1 hA
    obtain ⟨B', hB', hBo, hyB⟩ := mem_nhds_iff.1 hB
    refine ⟨_, _, hAo.preimage continuous_subtype_val, hBo.preimage continuous_subtype_val, hxA,
      hyB, fun z hz hzU hzB => ?_⟩
    have h2 := (hds z).1 hzU
    exact h1 z (hA' hz) h2 (hd z h2 ▸ hB' hzB)
  have : Nonempty O := hU'.to_subtype
  have : Nonempty P := hW'.to_subtype
  let a := i.symm.trans (D.isOpenEmbedding_inl.toOpenPartialHomeomorph _)
  let b := j.symm.trans (D.isOpenEmbedding_inr.toOpenPartialHomeomorph _)
  have ha (x : O) : (x : M) ∈ a.source ∧ a x = D.inl x :=
    ⟨⟨⟨x, mem_univ _, rfl⟩, mem_univ _⟩, congrArg D.inl (Subtype.ext (hi x x.2))⟩
  have hb (y : P) : (y : N) ∈ b.source ∧ b y = D.inr y :=
    ⟨⟨⟨y, mem_univ _, rfl⟩, mem_univ _⟩, congrArg D.inr (Subtype.ext (hj y y.2))⟩
  refine ⟨D.Space, inferInstance, hZ, a, b, ?_, ?_, eq_univ_of_forall fun z => ?_,
    fun x hx y hy => ?_⟩
  · refine subset_antisymm ?_ fun x hx => (ha ⟨x, hx⟩).1
    rintro _ ⟨⟨x, -, rfl⟩, -⟩
    exact x.2
  · refine subset_antisymm ?_ fun x hx => (hb ⟨x, hx⟩).1
    rintro _ ⟨⟨x, -, rfl⟩, -⟩
    exact x.2
  · obtain ⟨x | y, rfl⟩ := D.surjective_proj z
    · exact .inl (((ha x).2 ▸ a.map_source (ha x).1 : D.inl x ∈ a.target))
    · exact .inr (((hb y).2 ▸ b.map_source (hb y).1 : D.inr y ∈ b.target))
  · rw [(ha ⟨x, hx⟩).2, (hb ⟨y, hy⟩).2, D.inl_eq_inr_iff]
    refine ⟨fun h1 => ?_, fun h1 => ⟨(hds _).2 h1.1, Subtype.ext ((hd _ h1.1).trans h1.2)⟩⟩
    have h2 := (hds _).1 h1.1
    exact ⟨h2, (hd _ h2).symm.trans (congrArg Subtype.val h1.2)⟩

end Topology
