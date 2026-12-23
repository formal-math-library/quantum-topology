/-
The vector of a labelled combinatorial 3-manifold with one cut edge.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Labels

/-!
# Labelled combinatorial 3-manifolds with one cut edge

When an edge in the interior of a labelled combinatorial 3-manifold is cut in two, the pairings of
the vector of the manifold are those in which the edge is not cut and its label is the tensor
product of the labels of the two halves.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.exists_bundles`: the bundles of strands.
* `StringNet.Bundle.exists_merge_hom_eq`: single strands are merged by an equality.
* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.dualDistrib_labelledInvariant_cut`: the
  pairings.
-/

universe w v u

open CategoryTheory MonoidalCategory Autonomous TensorCat

/-- A word of single strands is merged by an equality. -/
theorem StringNet.Bundle.exists_merge_hom_eq {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : C} {L : List (Bundle C)} (hL : ∀ β ∈ L, ∃ b X, β = single b X)
    (hA : A = listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands))
    (hB : listObj (fun p : Bool × C => signed p.1 p.2) (L.map strand) = B) :
    ∃ e, (merge L hA hB).hom = eqToHom e := by
  obtain ⟨e, he⟩ := exists_blockMap_eq_eqToHom (A := fun p : Bool × C => signed p.1 p.2)
    (B := fun β : Bundle C => signed β.strand.1 β.strand.2) strands (fun β => β.iso.hom) L
    fun β hβ => by
      obtain ⟨b, X, rfl⟩ := hL β hβ
      exact ⟨(b, X), rfl, rfl, .rfl⟩
  have key : ∀ {A B A' B' : C} (_ : A = A') (_ : B = B') {f : A ⟶ B} (e : A' = B'),
      HEq f (eqToHom e) → ∃ e, f = eqToHom e := by
    rintro A B _ _ rfl rfl f e h
    exact ⟨e, eq_of_heq h⟩
  exact key hA (hB.symm.trans (listObj_map _ strand L)) e
    ((heq_merge_hom L hA hB).trans (heq_of_eq he))

namespace TuraevViro.CombinatorialThreeManifold.IsSubdivision

open StringNet Bundle
open scoped TensorProduct

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι) {o : M.EdgeOrientation}
  {o' : M'.EdgeOrientation} {b : M.FirstSides} {b' : M'.FirstSides}
  (ho : ∀ x, o.1 (Sigma.map σ ι x) = o'.1 x)
  (hb : ∀ i, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i))) =
    Sigma.map σ ι (M'.firstSide b' i))

include h hb in
/-- The vectors of the two manifolds when one strand crosses every edge on the boundary. -/
theorem dualDistrib_labelledInvariant_of_single (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C] {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C}
    {β : (Σ p, M'.Dart p) → Bundle C}
    (hβ : ∀ x, (β x).strands =
      (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.toCellGluing.edgeOf x)))
    (hs : ∀ x, ¬ M'.toCellGluing.IsInterior x → ∃ b A, β x = single b A)
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hψ : ∀ (t : M.BoundaryFace) (t' : M'.BoundaryFace), h.faceEquiv b' t'.1 = t.1 →
      HEq (ψ' t') (ψ t)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  refine h.dualDistrib_labelledInvariant hb k hβ hβ' fun t t' ht hA hB => ?_
  have hL : ∀ β' ∈ ((M'.sides b' t'.1).map β).reverse.map opposite, ∃ b A, β' = single b A := by
    intro β' hβ'
    obtain ⟨β'', hβ'', rfl⟩ := List.mem_map.1 hβ'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hβ'')
    obtain ⟨c, A, hcA⟩ := hs x (M'.not_isInterior_of_mem_sides b' t' hx)
    exact ⟨!c, A, congrArg opposite hcA⟩
  have key : ∀ {A B Z : C} (e : A = B) (f : Z ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A _ Z rfl f
    simp
  obtain ⟨e, he⟩ := exists_merge_hom_eq hL hA hB
  rw [he]
  exact eq_of_heq ((hψ t t' ht).trans (key e _).symm)

variable {e₀ : M'.toCellGluing.MEdge}
  (hc : ∀ x, M.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
    M'.toCellGluing.edgeOf x = e₀)
include h ho hc

/-- The bundles of strands across the sides of the 2-cells when one edge is cut: two strands across
this edge, labelled by `Y true` and `Y false`, and one strand across every other edge. -/
theorem exists_bundles {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C} (Y : Bool → C)
    (hX : ∀ x, M'.toCellGluing.edgeOf x ≠ e₀ →
      X (M.toCellGluing.edgeOf (Sigma.map σ ι x)) = X' (M'.toCellGluing.edgeOf x))
    (hY : ∀ x, M'.toCellGluing.edgeOf x = e₀ →
      X (M.toCellGluing.edgeOf (Sigma.map σ ι x)) = Y (o'.1 x))
    (hX' : X' e₀ = Y true ⊗ Y false) :
    ∃ β : (Σ p, M'.Dart p) → Bundle C,
      (∀ x, (β x).strands =
        (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d))) ∧
      (∀ x, (β x).strand = (o'.1 x, X' (M'.toCellGluing.edgeOf x))) ∧
      ∀ x, M'.toCellGluing.edgeOf x ≠ e₀ → ∃ b A, β x = single b A := by
  classical
  refine ⟨fun x => if M'.toCellGluing.edgeOf x = e₀ then double (o'.1 x) (Y true) (Y false)
    else single (o'.1 x) (X' (M'.toCellGluing.edgeOf x)), fun x => ?_, fun x => ?_,
      fun x hx => ⟨_, _, if_neg hx⟩⟩
  · by_cases hx : M'.toCellGluing.edgeOf x = e₀
    · rw [h.cutSides_of_notMem ((hc x).2 hx)]
      have h₁ := hY x hx
      have h₂ := hY (M'.toCellGluing.flip x) ((M'.edgeOf_flip x).trans hx)
      rw [o'.2.1] at h₂
      simp only [hx, if_true, List.map_cons, List.map_nil, M.edgeOf_flip, o.2.1, ho, o'.2.1,
        Bool.not_not, h₁, h₂]
      cases o'.1 x <;> rfl
    · rw [cutSides_of_mem (not_not.1 (mt (hc x).1 hx))]
      simp only [hx, if_false, List.map_cons, List.map_nil, ho, hX x hx]
      rfl
  · by_cases hx : M'.toCellGluing.edgeOf x = e₀
    · simp only [hx, if_true, hX']
      rfl
    · simp only [hx, if_false]
      rfl

include hb

/-- **The vector of a labelled manifold with one cut edge in the interior**: the edge may be taken
as not cut, labelled by the tensor product of the labels `Y true` of its first half and `Y false` of
its second half. -/
theorem dualDistrib_labelledInvariant_cut (he₀ : ¬ M'.toCellGluing.IsBoundaryEdge e₀) (k : Type w)
    [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C} (Y : Bool → C)
    (hX : ∀ x, M'.toCellGluing.edgeOf x ≠ e₀ →
      X (M.toCellGluing.edgeOf (Sigma.map σ ι x)) = X' (M'.toCellGluing.edgeOf x))
    (hY : ∀ x, M'.toCellGluing.edgeOf x = e₀ →
      X (M.toCellGluing.edgeOf (Sigma.map σ ι x)) = Y (o'.1 x))
    (hX' : X' e₀ = Y true ⊗ Y false)
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hψ : ∀ (t : M.BoundaryFace) (t' : M'.BoundaryFace), h.faceEquiv b' t'.1 = t.1 →
      HEq (ψ' t') (ψ t)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  obtain ⟨β, hβ, hβ', hs⟩ := h.exists_bundles ho hc (X := X) (X' := X') Y hX hY hX'
  exact h.dualDistrib_labelledInvariant_of_single hb k hβ hβ'
    (fun x hx => hs x fun h' => he₀ ⟨x, hx, h'⟩) hψ

end TuraevViro.CombinatorialThreeManifold.IsSubdivision
