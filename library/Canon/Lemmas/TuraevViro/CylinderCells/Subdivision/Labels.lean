import Canon.Lemmas.StringNet.BundleWord
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Faces
import Canon.Lemmas.TuraevViro.CylinderCells.Transfer

/-!
# Labelled combinatorial 3-manifolds with cut edges

When edges of a labelled combinatorial 3-manifold are cut in two, the vector of the manifold is the
one in which the two halves of every cut edge are taken as one edge, labelled by the tensor product
of their labels.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.dualDistrib_labelledInvariant`: the pairings
  of the vectors of the two manifolds.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet Bundle
open scoped TensorProduct

/-- The letters of a 2-cell are the signs and labels of its sides. -/
theorem faceLetters_eq {C : Type u} (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) (X : M.toCellGluing.MEdge → C) (i : Σ p, M.Face p) :
    faceLetters (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1).1 i.2 =
      (M.sides b i).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d)) := by
  rw [M.sides_eq_map_walk, List.map_map]
  rfl

namespace IsSubdivision

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι) {o : M.EdgeOrientation}
  {o' : M'.EdgeOrientation} {b : M.FirstSides} {b' : M'.FirstSides}
  (hb : ∀ i, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i))) =
    Sigma.map σ ι (M'.firstSide b' i))

section Letters

variable {C : Type u} {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C}
  {β : (Σ p, M'.Dart p) → Bundle C}

include h hb in
/-- The letters of a 2-cell when edges are cut. -/
theorem faceLetters_faceEquiv (hβ : ∀ x, (β x).strands =
      (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d))) (i : Σ p, M.Face p) :
    faceLetters (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1).1 i.2 =
      ((M'.sides b' ((h.faceEquiv b').symm i)).map β).flatMap strands := by
  obtain ⟨i, rfl⟩ := (h.faceEquiv b').surjective i
  rw [Equiv.symm_apply_apply, M.faceLetters_eq, h.sides_faceEquiv hb, List.map_flatMap,
    List.flatMap_map]
  exact congrArg (fun s => List.flatMap s _) (funext fun x => (hβ x).symm)

include h in
/-- Glued sides are crossed by opposite bundles. -/
theorem bundle_glue (hβ : ∀ x, (β x).strands =
      (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d))) {x : Σ p, M'.Dart p}
    (hx : M'.toCellGluing.IsInterior x) : β (M'.glue x) = (β x).opposite := by
  have hi : ∀ d ∈ M.cutSides σ ι x, M.toCellGluing.IsInterior d := by
    intro d hd
    by_cases hc : M.toCellGluing.flip (Sigma.map σ ι x) ∈ Set.range (Sigma.map σ ι)
    · rw [cutSides_of_mem hc, List.mem_singleton] at hd
      rw [hd, h.isInterior_iff]
      exact hx
    · rw [h.cutSides_of_notMem hc, List.mem_pair] at hd
      rcases hd with rfl | rfl
      · exact (h.isInterior_iff x).2 hx
      · rw [← h.step_symm_apply_step, M.isInterior_step_symm, h.isInterior_iff, M'.isInterior_step]
        exact hx
  refine strands_injective ?_
  rw [strands_opposite, hβ, hβ, h.cutSides_glue hx, List.map_map, ← List.map_reverse, List.map_map]
  refine List.map_congr_left fun d hd => ?_
  have hd' := hi d (List.mem_reverse.1 hd)
  exact Prod.ext (o.2.2 d hd') (congrArg X (M.edgeOf_glue hd'))

include h in
/-- The bundles of the two sides of an interior 2-cell. -/
theorem map_sides_partner (hβ : ∀ x, (β x).strands =
      (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d))) {i : Σ p, M'.Face p}
    (hi : M'.partner b' i ≠ i) : (M'.sides b' (M'.partner b' i)).map β =
      ((M'.sides b' i).map β).reverse.map opposite := by
  rw [M'.sides_partner b' hi, List.map_map, ← List.map_reverse, List.map_map]
  exact List.map_congr_left fun d hd => h.bundle_glue hβ
    (M'.isInterior_of_mem_sides b' hi (List.mem_reverse.1 hd))

end Letters

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {X : M.toCellGluing.MEdge → C} {X' : M'.toCellGluing.MEdge → C} {β : (Σ p, M'.Dart p) → Bundle C}

include h hb in
/-- **The vector of a labelled manifold with cut edges**: the two halves of every cut edge may be
taken as one edge, labelled by the tensor product of their labels. -/
theorem dualDistrib_labelledInvariant
    (hβ : ∀ x, (β x).strands =
      (M.cutSides σ ι x).map fun d => (o.1 d, X (M.toCellGluing.edgeOf d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.toCellGluing.edgeOf x)))
    {ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hψ : ∀ (t : M.BoundaryFace) (t' : M'.BoundaryFace), h.faceEquiv b' t'.1 = t.1 → ∀ hA hB,
      ψ' t' = ψ t ≫ (merge (((M'.sides b' t'.1).map β).reverse.map opposite) hA hB).hom) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) := by
  have := Fintype.ofFinite M.Cell
  have := Fintype.ofFinite M'.Cell
  let φ := h.faceEquiv b'
  let L : (Σ p, M'.Face p) → List (Bundle C) := fun i => (M'.sides b' i).map β
  have hL : ∀ i, faceLetters (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1).1 i.2 =
      (L (φ.symm i)).flatMap strands := h.faceLetters_faceEquiv hb hβ
  have hL' : ∀ i, faceLetters (M'.sphere i.1) (o'.onCell i.1) (M'.cellLabel X' i.1) (b'.1 i.1).1
      i.2 = (L i).map strand := fun i => by
    rw [M'.faceLetters_eq, List.map_map]
    exact List.map_congr_left fun x _ => (hβ' x).symm
  have hA : ∀ i, boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2 =
      listObj (fun p : Bool × C => signed p.1 p.2) ((L (φ.symm i)).flatMap strands) := fun i => by
    rw [boundaryWord_eq_letters, hL]
  have hB : ∀ i, listObj (fun p : Bool × C => signed p.1 p.2) ((L i).map strand) =
      boundaryWord (M'.sphere i.1) (o'.onCell i.1) (b'.1 i.1).1 (M'.cellLabel X' i.1) i.2 :=
    fun i => by rw [boundaryWord_eq_letters, hL']
  have hA' : ∀ i, boundaryWord (M.sphere i.1).mirror (mirrorOrientation _ (o.onCell i.1))
      (mirrorBase _ (b.1 i.1)).1 (M.cellLabel X i.1) i.2 = listObj (fun p : Bool × C =>
        signed p.1 p.2) (((L (φ.symm i)).reverse.map opposite).flatMap strands) := fun i => by
    rw [boundaryWord_mirror_eq_letters, hL, flatMap_strands_opposite, listObj_map]
  have hB' : ∀ i, listObj (fun p : Bool × C => signed p.1 p.2)
      (((L i).reverse.map opposite).map strand) = boundaryWord (M'.sphere i.1).mirror
        (mirrorOrientation _ (o'.onCell i.1)) (mirrorBase _ (b'.1 i.1)).1 (M'.cellLabel X' i.1)
          i.2 := fun i => by
    rw [boundaryWord_mirror_eq_letters, hL', map_strand_opposite, listObj_map]
  have hσ : ∀ i, M'.partner b' (φ.symm i) = φ.symm (M.partner b i) := fun i => by
    rw [Equiv.eq_symm_apply, ← h.partner_faceEquiv b b']
    exact congrArg _ (φ.apply_symm_apply i)
  refine dualDistrib_labelledInvariant_transfer (σ := φ.symm) hσ k
    (fun i => Linear.rightComp k (𝟙_ C) (merge _ (hA i) (hB (φ.symm i))).hom) ?_
    (fun i x => x ≫ (merge _ (hA' i) (hB' (φ.symm i))).inv) (fun i x u => ?_) (fun χ => ?_)
    fun t => ?_
  · intro u u' hu i hi hi'
    have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
      rintro A A' rfl f
      simp
    have hu' : HEq (u' (M'.partner b' (φ.symm i)))
        (u (M.partner b i) ≫ (merge _ (hA (M.partner b i)) (hB (φ.symm (M.partner b i)))).hom) :=
      (congr_arg_heq u' (hσ i)).trans (heq_of_eq (hu _))
    have hp := faceDuality_merge k (L (φ.symm i)) (hL i) (hL' (φ.symm i)) (hA i) (hB _) (hA' i)
      (hB' _) (u (M.partner b i) ≫ eqToHom (M.partnerWord_eq o b X hi)) (u i)
    refine Eq.trans (congrArg₂ (fun y z => M'.coFaceColours k o' b' X' (φ.symm i).1
      (φ.symm i).2 y z) ?_ (hu i)) hp
    refine eq_of_heq ((key _ _).trans (hu'.trans (heq_comp_merge ?_ _ _ _ _ (key _ _).symm)))
    rw [← hσ]
    exact h.map_sides_partner hβ hi'
  · have hp := faceDuality_merge k (L (φ.symm i)) (hL i) (hL' (φ.symm i)) (hA i) (hB _) (hA' i)
      (hB' _) (x ≫ (merge _ (hA' i) (hB' (φ.symm i))).inv) u
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hp
    exact hp.symm
  · refine Fintype.prod_equiv σ _ _ fun p => ?_
    have hbp : ∀ f, (b.1 (σ p)).1 ((M.sphere (σ p)).face (ι p ((b'.1 p).1 f))) =
        ι p ((b'.1 p).1 f) := fun f => eq_of_heq (Sigma.mk.inj (hb ⟨p, f⟩)).2
    have hface : ∀ f, (M.sphere (σ p)).mirror.face (ι p ((mirrorBase _ (b'.1 p)).1 f)) =
        (M.sphere (σ p)).face (ι p ((b'.1 p).1 f)) := fun f => by
      change (M.sphere (σ p)).face ((M.sphere (σ p)).flip (ι p ((M'.sphere p).rot _))) = _
      rw [(h.sphere p).rot_apply, CombinatorialMapB.face_flip_eq, Equiv.symm_apply_apply]
    have hw : ∀ f, (walk (M'.sphere p).mirror ((mirrorBase _ (b'.1 p)).1 f)).map
        (fun y => (β ⟨p, (M'.sphere p).flip y⟩).opposite) = (L ⟨p, f⟩).reverse.map opposite :=
      fun f => by
        change (walk (M'.sphere p).mirror ((M'.sphere p).rot _)).map _ =
          ((M'.sides b' ⟨p, f⟩).map β).reverse.map opposite
        rw [walk_mirror_rot (M'.sphere p) (M' := (M'.sphere p).mirror) rfl rfl,
          M'.sides_eq_map_walk, List.map_map, List.map_map, ← List.map_reverse, List.map_map]
        exact List.map_congr_left fun d _ => by
          rw [Function.comp_apply, (M'.sphere p).flip_flip]
          rfl
    have hφ : ∀ f, φ.symm ⟨σ p, (M.sphere (σ p)).mirror.face (ι p ((mirrorBase _ (b'.1 p)).1 f))⟩ =
        ⟨p, f⟩ := fun f => by
      rw [Equiv.symm_apply_eq, hface]
      rfl
    have hm := graphEvaluation_merge k (M.hasGenus_sphere (σ p)).mirror
      (M'.hasGenus_sphere p).mirror (h.sphere p).mirror
      (o := mirrorOrientation _ (o.onCell (σ p))) (o' := mirrorOrientation _ (o'.onCell p))
      (base := mirrorBase _ (b.1 (σ p))) (base' := mirrorBase _ (b'.1 p)) (fun f => ?_)
      (X := M.cellLabel X (σ p)) (X' := M'.cellLabel X' p)
      (fun y => (β ⟨p, (M'.sphere p).flip y⟩).opposite) (fun y => ?_) (fun y => ?_) ?_ ?_
      (fun f => χ (φ.symm ⟨σ p, f⟩) ≫ (merge _ (hA' ⟨σ p, f⟩) (hB' (φ.symm ⟨σ p, f⟩))).inv)
    · refine Eq.trans (congrArg _ (funext fun f => eq_of_heq ?_)) hm
      refine HEq.trans ?_ (heq_inv_comp_merge ?_ _ _ _ _ _).symm
      · rw [hφ]
      · rw [hφ, hw]
    · change (M.sphere (σ p)).rot ((b.1 (σ p)).1 _) = ι p ((M'.sphere p).rot _)
      rw [hface, hbp, (h.sphere p).rot_apply]
    · have hs := sides_mirror (h.sphere p) ((M'.sphere p).flip y)
      rw [(M'.sphere p).flip_flip] at hs
      rw [hs, strands_opposite, hβ, cutSides, List.map_map, List.map_map, ← List.map_reverse,
        List.map_map]
      exact List.map_congr_left fun d _ => Prod.ext (o.2.1 ⟨σ p, d⟩).symm
        (congrArg X (M.edgeOf_flip ⟨σ p, d⟩).symm)
    · rw [strand_opposite, hβ']
      refine Prod.ext ?_ (congrArg X' (M'.edgeOf_flip ⟨p, y⟩))
      change (!o'.1 (M'.toCellGluing.flip ⟨p, y⟩)) = _
      rw [o'.2.1, Bool.not_not]
      rfl
    · intro f
      have h' := hA' ⟨σ p, (M.sphere (σ p)).mirror.face (ι p ((mirrorBase _ (b'.1 p)).1 f))⟩
      rw [hφ, ← hw] at h'
      exact h'
    · intro f
      rw [hw]
      exact hB' ⟨p, f⟩
  · have ht : φ (boundaryFaceEquiv hσ t).1 = t.1 := φ.apply_symm_apply t.1
    have key : ∀ {A B : C} (f : A ≅ B) (x : 𝟙_ C ⟶ A), x = (x ≫ f.hom) ≫ f.inv := fun f x => by
      simp
    exact (key _ _).trans (congrArg (· ≫ _)
      (hψ t (boundaryFaceEquiv hσ t) ht (hA' t.1) (hB' _)).symm)

end IsSubdivision

end TuraevViro.CombinatorialThreeManifold
