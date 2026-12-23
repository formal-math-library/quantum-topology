/-
Closed connected open parts of a manifold and of one of its open submanifolds.
-/
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Components of an open submanifold

A closed connected open subset of a manifold inside an open submanifold `V` is diffeomorphic to one
of `V`, and conversely when `V` is closed.

* `Manifold.exists_diffeomorph_opens_preimage`, `Manifold.exists_diffeomorph_opens_image`.
-/

open Set TopologicalSpace Topology
open scoped Manifold

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (n : WithTop ℕ∞)

/-- A closed connected open part of a manifold inside the open part `V` is diffeomorphic to a
closed connected open part of `V`. -/
theorem exists_diffeomorph_opens_preimage {V W : Opens M} (hWV : W ≤ V)
    (hW : IsClosed (W : Set M)) (hW' : IsConnected (W : Set M)) :
    ∃ W' : Opens V, IsClosed (W' : Set V) ∧ IsConnected (W' : Set V) ∧
      Nonempty (W' ≃ₘ^n⟮I, I⟯ W) := by
  let W' : Opens V := ⟨Subtype.val ⁻¹' (W : Set M), W.2.preimage continuous_subtype_val⟩
  have himg : Subtype.val '' (W' : Set V) = (W : Set M) :=
    Subtype.image_preimage_coe _ _ |>.trans (inter_eq_self_of_subset_right hWV)
  refine ⟨W', hW.preimage continuous_subtype_val, ?_, ?_⟩
  · refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hW'.2)⟩
    obtain ⟨x, hx⟩ := hW'.1
    exact ⟨⟨x, hWV hx⟩, hx⟩
  · obtain ⟨Φ, -⟩ := exists_diffeomorph_opens (n := n) (I := I) (J := I)
      (fun x _ => isLocalDiffeomorph_subtype_val V x) Subtype.val_injective.injOn himg
    exact ⟨Φ⟩

/-- A closed connected open part of a closed and open part `V` of a manifold is diffeomorphic to a
closed connected open part of the manifold inside `V`. -/
theorem exists_diffeomorph_opens_image {V : Opens M} (hV : IsClosed (V : Set M)) (W : Opens V)
    (hW : IsClosed (W : Set V)) (hW' : IsConnected (W : Set V)) :
    ∃ W' : Opens M, W' ≤ V ∧ IsClosed (W' : Set M) ∧ IsConnected (W' : Set M) ∧
      Nonempty (W ≃ₘ^n⟮I, I⟯ W') := by
  let W' : Opens M := ⟨Subtype.val '' (W : Set V), V.2.isOpenMap_subtype_val _ W.2⟩
  refine ⟨W', fun x ⟨v, _, h⟩ => h ▸ v.2, hV.isClosedMap_subtype_val _ hW,
    hW'.image _ continuous_subtype_val.continuousOn, ?_⟩
  obtain ⟨Φ, -⟩ := exists_diffeomorph_opens (n := n) (I := I) (J := I) (U := W')
    (fun x _ => isLocalDiffeomorph_subtype_val V x) Subtype.val_injective.injOn rfl
  exact ⟨Φ⟩

end Manifold
