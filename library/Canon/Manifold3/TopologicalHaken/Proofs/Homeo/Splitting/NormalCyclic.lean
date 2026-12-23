/-
Rigid splittings with an edge have no normal cyclic subgroup.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic

/-!
# Rigid splittings and normal cyclic subgroups

In a rigid splitting with an edge the subgroup fixes no vertex: what fixes the vertex beside a
rigid vertex would fix an edge there.  An element of infinite order that the subgroup keeps or
inverts would make the subgroup itself rigid, so that it fixed a vertex.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.exists_smul_ne`: no vertex is fixed.
* `LowDimensionalTopology.Splitting.IsRigidSplitting.eq_one_of_normalized`: no normal cyclic subgroup.
-/

open MulAction

namespace LowDimensionalTopology.Splitting.IsRigidSplitting

universe u

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V}
  {P : Subgroup O} {small : Set V} {fibre : V → O} (h : IsRigidSplitting P T small fibre)
include h

/-- A rigid vertex with a neighbour has an element of the subgroup that moves that neighbour. -/
theorem exists_smul_ne_of_adj {v c : V} (hv : v ∉ small) (hvc : T.Adj v c) :
    ∃ g ∈ P, g • v = v ∧ g • c ≠ c := by
  obtain ⟨⟨a, b, hab⟩, -⟩ := h.rigid v hv
  by_contra! hall
  have h1 := mem_stabilizer_iff.1 a.2.1
  have h2 := mem_stabilizer_iff.1 b.2.1
  have e := h.commute hvc (a : O) a.2.2 (b : O) b.2.2 h1 (hall _ a.2.2 h1) h2 (hall _ b.2.2 h2)
  exact hab (Subtype.ext ((e.mul_left e).mul_right (e.mul_left e)).eq)

/-- **With an edge the subgroup fixes no vertex.** -/
theorem exists_smul_ne {a b : V} (hab : T.Adj a b) (v : V) : ∃ g ∈ P, g • v ≠ v := by
  by_contra! hall
  have : Nontrivial V := ⟨a, b, hab.ne⟩
  obtain ⟨c, hvc⟩ := h.isTree.connected.preconnected.exists_adj_of_nontrivial v
  by_cases hc : c ∈ small
  · obtain ⟨x, y, hx, hy, hne, hiff, -⟩ := h.small_nbrs c hc
    obtain ⟨w, hw, hcw, hwv⟩ : ∃ w, w ∉ small ∧ T.Adj c w ∧ w ≠ v := by
      by_cases hxv : x = v
      · exact ⟨y, hy, (hiff y).2 (Or.inr rfl), fun e => hne (hxv.trans e.symm)⟩
      · exact ⟨x, hx, (hiff x).2 (Or.inl rfl), hxv⟩
    obtain ⟨g, hg, hgw, hgc⟩ := h.exists_smul_ne_of_adj hw hcw.symm
    refine hgc (h.smul_eq_of_between (x := w) (y := v) ?_ hgw (hall g hg))
    obtain ⟨W, hW⟩ := h.isTree.connected.exists_walk_length_eq_dist w v
    have hp : (SimpleGraph.Walk.cons hcw.symm (SimpleGraph.Walk.cons hvc.symm
        SimpleGraph.Walk.nil)).IsPath := by simp [hcw.ne', hvc.ne', hwv]
    have e := (h.isTree.existsUnique_path w v).unique (W.isPath_of_length_eq_dist hW) hp
    rw [e] at hW
    rw [Between, SimpleGraph.dist_eq_one_iff_adj.2 hcw.symm,
      SimpleGraph.dist_eq_one_iff_adj.2 hvc.symm, ← hW]
    rfl
  · obtain ⟨g, hg, -, hgv⟩ := h.exists_smul_ne_of_adj hc hvc.symm
    exact hgv (hall g hg)

/-- **No element of the subgroup but the identity is kept or inverted by all of it.** -/
theorem eq_one_of_normalized {a b : V} (hab : T.Adj a b) {t : O} (ht : t ∈ P)
    (hn : ∀ g ∈ P, g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹) : t = 1 := by
  by_contra hne
  have hinf : ∀ m : ℤ, (⟨t, ht⟩ : P) ^ m = 1 → m = 0 := fun m hm => by
    by_contra hm0
    have e : t ^ m = 1 := congrArg Subtype.val hm
    have e' : t ^ m.natAbs = 1 := by
      rcases Int.natAbs_eq m with hk | hk <;> rw [hk] at e <;> simpa using e
    exact hne (h.torsionFree t ht _ (by omega) e')
  obtain ⟨v, hv⟩ : ∃ v, v ∉ small := by
    by_cases ha : a ∈ small
    · exact ⟨b, h.notMem_of_adj ha hab⟩
    · exact ⟨a, ha⟩
  obtain ⟨⟨x, y, hxy⟩, -⟩ := h.rigid v hv
  have hP : IsRigid P := isRigid_of_normal_cyclic ⟨t, ht⟩ hinf
    (fun g => (hn g g.2).imp (fun e => Subtype.ext e) fun e => Subtype.ext e)
    ⟨⟨x, x.2.2⟩, ⟨y, y.2.2⟩, fun hc =>
      hxy (Subtype.ext (by simpa using congrArg Subtype.val hc.eq))⟩
  obtain ⟨w, hw⟩ := hP.2 V T h.isAcylindrical
  obtain ⟨g, hg, hgw⟩ := h.exists_smul_ne hab w
  exact hgw (hw ⟨g, hg⟩)

end LowDimensionalTopology.Splitting.IsRigidSplitting
