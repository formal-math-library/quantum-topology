/-
When the group of an edge of a tree of pieces is not virtually commutative.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.NonElementary
import Canon.Lemmas.Manifold3.Pattern.TreeDecomposition

/-!
# Hyperbolic surfaces of a tree of pieces

The reflection group of the faces crossing an edge has no commutative subgroup of finite index as
soon as this holds for the stabiliser of the edge, or one crossing face is adjacent to neither of
two others.  These are the two ways in which a surface of a hierarchy is hyperbolic: its group is,
or it is a disc crossed by at least five faces.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_mul_ne_edgeGroup_of_stabilizer`
* `Manifold3.Pattern.TreeOfPieces.exists_mul_ne_edgeGroup_of_not_adj`
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open CoxeterExtension

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {s : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D s V K N) (hD : IsInvariant G D) {e : V × V}
  {A : Subgroup (Ext hD)}

/-- Two elements fixing the edge without commuting powers. -/
theorem exists_mul_ne_edgeGroup_of_stabilizer (hA : A.relIndex (𝒯.edgeGroup hD e) ≠ 0) {a b : G}
    (ha : a • e.1 = e.1 ∧ a • e.2 = e.2) (hb : b • e.1 = e.1 ∧ b • e.2 = e.2)
    (hab : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 → ¬ Commute (a ^ m) (b ^ n)) :
    ∃ x ∈ A, ∃ y ∈ A, x * y ≠ y * x := by
  have hmem : ∀ g : G, g • e.1 = e.1 ∧ g • e.2 = e.2 → incl hD g ∈ 𝒯.edgeGroup hD e := fun g hg =>
    le_sup_left (a := (MulAction.stabilizer G e.1 ⊓ MulAction.stabilizer G e.2).map (incl hD))
      ⟨g, hg, rfl⟩
  refine Subgroup.exists_mul_ne_of_relIndex_ne_zero hA (hmem a ha) (hmem b hb) fun m n hm hn h => ?_
  refine hab m n hm hn (incl_injective hD ?_)
  simpa using h.eq

/-- A crossing face adjacent to neither of two others. -/
theorem exists_mul_ne_edgeGroup_of_not_adj (hA : A.relIndex (𝒯.edgeGroup hD e) ≠ 0) {u v w : F}
    (hu : u ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2)
    (hv : v ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2)
    (hw : w ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hDv : ¬ D.Adj u v) (hDw : ¬ D.Adj u w) : ∃ x ∈ A, ∃ y ∈ A, x * y ≠ y * x := by
  have hmem : ∀ x ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2, gen hD x ∈ 𝒯.edgeGroup hD e := by
    rintro x ⟨⟨k, hk, hkx⟩, k', hk', hk'x⟩
    exact le_sup_right (b := Subgroup.closure (gen hD '' _))
      (Subgroup.subset_closure ⟨x, ⟨k, k', hk, hk', hkx, hk'x⟩, rfl⟩)
  exact Subgroup.exists_mul_ne_of_relIndex_ne_zero hA (mul_mem (hmem u hu) (hmem v hv))
    (mul_mem (hmem u hu) (hmem w hw)) fun m n hm hn =>
      not_commute_gen_mul_gen_pow hD huv huw hvw hDv hDw hm hn

end Manifold3.Pattern.TreeOfPieces

end
