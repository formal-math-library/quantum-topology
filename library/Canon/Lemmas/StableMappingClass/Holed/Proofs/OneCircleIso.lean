/-
Embedding a surface with one boundary circle in another is an isomorphism on homology in a range.
-/
import Canon.Lemmas.StableMappingClass.Assembly.Proofs.Torus
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.ModEquiv
import Canon.Lemmas.StableMappingClass.Holed.Proofs.OneCircle
import Canon.Lemmas.StableMappingClass.Tower.Exactness

/-!
# Embeddings of surfaces with one boundary circle

The homomorphism of mapping class groups induced by an embedding of a surface of type
`(g, 1, 0)` off the boundary of one of type `(h, 1, 0)` is a bijection on integral homology in
degree `i` when `3 i + 3 ≤ g`.

Route: the embedding is a gluing, so in adapted markings the homomorphism is the extension of
automorphisms along the first handles, an iterate of adding a handle at the back.

## Main results

* `StableMappingClass.Assembly.bijective_stabExt_castLE_of_exact`: adding handles.
* `StableMappingClass.bijective_trivialMap_of_one_circle`: the embeddings.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface Surface.Johnson Boundaries GroupStability FundamentalGroup

/-- **Adding handles at the back** is a bijection on `H_i` for `3 i + 3 ≤ g`. -/
theorem Assembly.bijective_stabExt_castLE_of_exact (H : Assembly.IsExactInRange) {g i : ℕ}
    (hi : 3 * i + 3 ≤ g) {n : ℕ} (hn : g ≤ n) :
    Bijective (trivialMap (Handles.stabExt (Fin.castLEOrderEmb hn)) i) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : Handles.stabExt (Fin.castLEOrderEmb (le_refl g)) =
        (MulEquiv.refl (wordStabilizer g)).toMonoidHom := by
      refine MonoidHom.ext fun θ => Subtype.ext ?_
      rw [Handles.coe_stabExt]
      exact Tower.ext_castLE_refl θ.1
    rw [h]
    exact bijective_trivialMap_mulEquiv _ i
  | succ n hn ih =>
    have hT : Fin.castLEOrderEmb (Nat.le_succ_of_le hn) =
        (Fin.castLEOrderEmb hn).trans (backEmb n) := RelEmbedding.ext fun j => Fin.ext rfl
    have h : Handles.stabExt (Fin.castLEOrderEmb (Nat.le_succ_of_le hn)) =
        (Handles.stabExt (backEmb n)).comp (Handles.stabExt (Fin.castLEOrderEmb hn)) := by
      refine MonoidHom.ext fun θ => Subtype.ext ?_
      rw [MonoidHom.comp_apply, Handles.coe_stabExt, Handles.coe_stabExt, Handles.coe_stabExt, hT]
      exact (Handles.ext_ext _ _ θ.1).symm
    rw [h, trivialMap_comp]
    exact (Assembly.bijective_stabExt_back_of_exact H (g := n) (i := i) (by omega)).comp ih

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {o' : Manifold.Orientation (𝓡∂ 2) X} {e : S → X}

/-- **Embeddings with one circle** do not lower the genus and induce bijections in the range. -/
theorem bijective_trivialMap_of_one_circle {g h : ℕ} (hS : IsOfType S g 1 0)
    (hX : IsOfType X h 1 0) (hcl : Topology.IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) ((𝓡∂ 2).boundary X))
    (φ : Mod o (∅ : Set S) →* Mod o' (∅ : Set X)) (hφ : IsExtensionHom o o' e φ) :
    g ≤ h ∧ ∀ i, 3 * i + 3 ≤ g → Bijective (trivialMap φ i) := by
  have := hS.compactSpace
  have := hX.compactSpace
  have := hX.t2Space
  obtain ⟨c, hci, hc⟩ := Assembly.exists_boundaryCircle_of_isOfType o hS
  obtain ⟨c', hci', hc'⟩ := Assembly.exists_boundaryCircle_of_isOfType o' hX
  obtain ⟨k, rfl, hg⟩ := exists_isGluingOn_of_one_circle hS hX hcl hes heo hd c hci hc
  refine ⟨Nat.le_add_right g k, fun i hi => ?_⟩
  obtain ⟨μ, μ', ε, hμ, hμ', hcomm⟩ := exists_markedAction_extension hS hX hg c hci hc c' hci' hc'
  obtain ⟨E, hE⟩ := exists_modEquiv (o := o) hS (by omega) (hc.subset (mem_range_self 1)) μ c rfl
    hci hc hμ
  obtain ⟨E', hE'⟩ := exists_modEquiv (o := o') hX (by omega) (hc'.subset (mem_range_self 1)) μ' c'
    rfl hci' hc' (ε := 1) (by rw [Units.val_one, zpow_one]; exact hμ')
  have h := Assembly.isIso_map_of_intertwine φ _ E E'
    (fun x => Subtype.ext ((hE' _).trans ((hcomm φ hφ x).trans
      (congrArg (Handles.ext _) (hE x).symm)))) i
    (Assembly.bijective_stabExt_castLE_of_exact Tower.isExactInRange hi (Nat.le_add_right g k))
  rw [show trivialMap φ i = groupHomology.map (A := Rep.trivial ℤ (Mod o (∅ : Set S)) ℤ)
      (B := Rep.trivial ℤ (Mod o' (∅ : Set X)) ℤ) φ (CategoryTheory.CategoryStruct.id _) i from
    groupHomology.map_congr rfl rfl i]
  exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).1 h

end StableMappingClass
