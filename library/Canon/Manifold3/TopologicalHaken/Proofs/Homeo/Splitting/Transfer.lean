/-
An isomorphism of the groups of two rigid graphs comes from an isomorphism of the graphs.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.OwnTree
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.TreeIso
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Correspondence
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.OfGraph

/-!
# Transfer of an isomorphism to the graphs

When two graphs of groups are rigid relative to normal subgroups that an isomorphism of their
groups matches, the trees correspond, so the graphs of groups are isomorphic by a map that keeps
the small vertices and the subgroups.  The isomorphism of the groups that this map gives differs
from the given one by a conjugation, so the two have the same values on conjugacy classes and on
homomorphisms to commutative groups.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidGraph.exists_iso_of_mulEquiv`.
-/

noncomputable section

open SimpleGraph Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting.IsRigidGraph

variable {K K' V V' D D' : Type} [Group K] [Group K'] {Γ : GraphGroup K V D}
  {Γ' : GraphGroup K' V' D'} {P : Subgroup Γ.Group} {P' : Subgroup Γ'.Group} {small : Set V}
  {small' : Set V'} {t : V → K} {t' : V' → K'} [hP : P.Normal] [hP' : P'.Normal]

/-- **An isomorphism of the groups is an isomorphism of the graphs followed by a conjugation.** -/
theorem exists_iso_of_mulEquiv (h : IsRigidGraph Γ P small t)
    (h' : IsRigidGraph Γ' P' small' t') (e : Γ.Group ≃* Γ'.Group)
    (he : ∀ g, g ∈ P ↔ e g ∈ P') :
    ∃ (I : GraphGroup.Iso Γ Γ') (x : V → Γ'.Group) (Φ : Γ.Group ≃* Γ'.Group) (p : V → Γ'.Group),
      (∀ v, v ∈ small ↔ I.vertexEquiv v ∈ small') ∧
      (∀ v a, Γ.vert v a ∈ P ↔ Γ'.vert _ (I.grpEquiv v a) ∈ P') ∧
      (∀ v a, e (Γ.vert v a) = x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹) ∧
      (∀ d, e (Γ.dart d) = x (Γ.src d) * I.dartValue d * (x (Γ.tgt d))⁻¹) ∧
      p Γ.root = 1 ∧
      (∀ v a, Φ (Γ.vert v a) = p v * Γ'.vert _ (I.grpEquiv v a) * (p v)⁻¹) ∧
      (∀ d, Φ (Γ.dart d) = p (Γ.src d) * I.dartValue d * (p (Γ.tgt d))⁻¹) ∧
      ∀ g, Φ g = (x Γ.root)⁻¹ * e g * x Γ.root := by
  obtain ⟨σ, hσ, hσadj, hσsmall⟩ :=
    h.isRigidSplitting.exists_equivariant_equiv h'.isRigidSplitting e he
  obtain ⟨I, x, hpos, hv, hd⟩ := Γ.treeRealisation.exists_iso Γ'.treeRealisation
    (fun g _ _ hab => Γ'.tree_adj_smul g hab) e σ hσ fun a b => (hσadj a b).symm
  have hev : ∀ v a, e (Γ.vert v a) = x v * Γ'.vert _ (I.grpEquiv v a) * (x v)⁻¹ := fun v a => by
    rw [show Γ'.vert _ (I.grpEquiv v a) = (x v)⁻¹ * e (Γ.vert v a) * x v from hv v a]
    group
  have hed : ∀ d, e (Γ.dart d) = x (Γ.src d) * I.dartValue d * (x (Γ.tgt d))⁻¹ := fun d => by
    rw [show I.dartValue d = (x (Γ.src d))⁻¹ * e (Γ.dart d) * x (Γ.tgt d) from (hd d).symm]
    group
  obtain ⟨Φ, p, hp, hΦv, hΦd⟩ := I.exists_mulEquiv
  refine ⟨I, x, Φ, p, fun v => ?_, fun v a => ?_, hev, hed, hp, hΦv, hΦd, fun g => ?_⟩
  · have := hσsmall (Γ.treeRealisation.pos v)
    rw [hpos v] at this
    exact this
  · rw [he, hev]
    exact ⟨fun ha => by simpa [mul_assoc] using hP'.conj_mem _ ha (x v)⁻¹,
      fun ha => hP'.conj_mem _ ha (x v)⟩
  · have hχ : (e.symm.toMonoidHom.comp Φ.toMonoidHom) =
        (MulAut.conj (e.symm (p Γ.root * (x Γ.root)⁻¹))).toMonoidHom :=
      Γ.eq_conj_of_conj _ (fun v => e.symm (p v * (x v)⁻¹)) (fun v a => by
        apply e.injective
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
          MulEquiv.apply_symm_apply, hΦv, hev]
        group) fun d => by
        apply e.injective
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_mul, map_inv,
          MulEquiv.apply_symm_apply, hΦd, hed]
        group
    have := congrArg e (DFunLike.congr_fun hχ g)
    simpa [hp, mul_assoc] using this

end LowDimensionalTopology.Splitting.IsRigidGraph
