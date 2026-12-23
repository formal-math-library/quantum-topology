/-
The invariant of a labelled combinatorial 3-manifold after an edge is removed.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeErasure.Choices
import Canon.Lemmas.TuraevViro.CylinderCells.Letters

/-!
# The labelled invariant after the removal of an edge

The removal of an edge at which two 2-cells meet does not change the vector of a labelled
combinatorial 3-manifold when the sum over the labels of the edge is taken: the graphs on the
boundaries of the 3-cells are joined along the strand of the edge.

## Main results

* `TuraevViro.CombinatorialThreeManifold.exists_copairing_of_isJoined`: dual bases of a 2-cell that
  is made of two.
* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.prod_cellValue`: the values of the graphs on
  the boundaries of the 3-cells.
* `TuraevViro.CombinatorialThreeManifold.IsEdgeErasure.sum_dualDistrib_labelledInvariant`: the
  pairings of the two vectors agree.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

section Joined

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [Fintype (SimpleClass C)] {M M' : CombinatorialThreeManifold}
  {o : M.EdgeOrientation} {b : M.FirstSides} {X : SimpleClass C → M.toCellGluing.MEdge → C}
  {o' : M'.EdgeOrientation} {b' : M'.FirstSides} {X' : M'.toCellGluing.MEdge → C}

/-- **Dual bases of a 2-cell that is made of two 2-cells**, by dual bases of these. -/
theorem exists_copairing_of_isJoined {A B : List (Bool × C)} {i₁ i₂ : Σ p, M.Face p}
    (hl₁ : ∀ s, M.letters o b (X s) i₁ = (false, s.out) :: B)
    (hl₂ : ∀ s, M.letters o b (X s) i₂ = A ++ [(true, s.out)]) {m : Σ p, M'.Face p}
    (hl : M'.letters o' b' X' m = A ++ B) (hm : M'.partner b' m ≠ m)
    {J₁ J₂ : SimpleClass C → Type*} [∀ s, Fintype (J₁ s)] [∀ s, Fintype (J₂ s)]
    {x₁ : ∀ s, J₁ s → M.outerColours o b (X s) i₁} {z₁ : ∀ s, J₁ s → M.faceColours o b (X s) i₁}
    (hz₁ : ∀ s ζ, ∑ a, M.coFaceColours k o b (X s) i₁.1 i₁.2 ζ (z₁ s a) • x₁ s a = ζ)
    {x₂ : ∀ s, J₂ s → M.outerColours o b (X s) i₂} {z₂ : ∀ s, J₂ s → M.faceColours o b (X s) i₂}
    (hz₂ : ∀ s ζ, ∑ a, M.coFaceColours k o b (X s) i₂.1 i₂.2 ζ (z₂ s a) • x₂ s a = ζ) :
    ∃ (x : (Σ s, J₁ s × J₂ s) → M'.outerColours o' b' X' m)
      (y : (Σ s, J₁ s × J₂ s) → M'.outerColours o' b' X' (M'.partner b' m)),
      (∀ j, IsJoined ((M.letters o b (X j.1) i₁).reverse.map fun p => (!p.1, p.2))
        ((M.letters o b (X j.1) i₂).reverse.map fun p => (!p.1, p.2)) (x₁ _ j.2.1) (x₂ _ j.2.2)
        (x j)) ∧
      (∀ j, IsJoined (M.letters o b (X j.1) i₂) (M.letters o b (X j.1) i₁) (z₂ _ j.2.2)
        (z₁ _ j.2.1) (y j)) ∧
      ∀ u v, M'.sidePairing o' b' X' k m hm u v = ∑ j, PivotalCategoryB.scalarDim k j.1.out *
        (M'.coFaceColours k o' b' X' m.1 m.2 (x j) u *
          M'.coFaceColours k o' b' X' _ _ (y j) v) := by
  have hin {M : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
      {X : M.toCellGluing.MEdge → C} {i : Σ p, M.Face p} {w : List (Bool × C)}
      (h : M.letters o b X i = w) : boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1
        (M.cellLabel X i.1) i.2 = listObj (fun p : Bool × C => signed p.1 p.2) w :=
    (boundaryWord_eq_letters _ _ _ _ _).trans (congrArg (listObj _) h)
  have hout {M : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
      {X : M.toCellGluing.MEdge → C} {i : Σ p, M.Face p} {w : List (Bool × C)}
      (h : M.letters o b X i = w) : boundaryWord (M.sphere i.1).mirror
        (mirrorOrientation (M.sphere i.1) (o.onCell i.1)) (mirrorBase (M.sphere i.1) (b.1 i.1)).1
        (M.cellLabel X i.1) i.2 = listObj (fun p : Bool × C => signed (!p.1) p.2) w.reverse :=
    (boundaryWord_mirror_eq_letters _ _ _ _ _).trans (congrArg (fun w => listObj _ w.reverse) h)
  choose x hx using fun j : Σ s, J₁ s × J₂ s => exists_isJoined_of_letters
    (w₁ := (M.letters o b (X j.1) i₁).reverse.map fun p => (!p.1, p.2))
    (w₂ := (M.letters o b (X j.1) i₂).reverse.map fun p => (!p.1, p.2)) (s := true) (Z := j.1.out)
    (A := B.reverse.map fun p => (!p.1, p.2)) (B := A.reverse.map fun p => (!p.1, p.2))
    (by simp [hl₁]) (by simp [hl₂]) (M.outerWord_eq o b (X j.1) i₁) (M.outerWord_eq o b (X j.1) i₂)
    ((M'.outerWord_eq o' b' X' m).trans (by rw [hl, List.reverse_append, List.map_append]))
    (x₁ _ j.2.1) (x₂ _ j.2.2)
  choose y hy using fun j : Σ s, J₁ s × J₂ s => exists_isJoined_of_letters
    (w₁ := M.letters o b (X j.1) i₂) (w₂ := M.letters o b (X j.1) i₁) (hl₂ _) (hl₁ _) (hin rfl)
    (hin rfl) ((M'.outerWord_partner o' b' X' hm).trans (hin hl)) (z₂ _ j.2.2) (z₁ _ j.2.1)
  refine ⟨x, y, hx, hy, fun u v => ?_⟩
  have key := isDualFamily_isJoined k A B
    (x₁ := fun s a => x₁ s a ≫ eqToHom (hout (hl₁ s)))
    (z₁ := fun s a => z₁ s a ≫ eqToHom (hin (hl₁ s)))
    (x₂ := fun s a => x₂ s a ≫ eqToHom (hout (hl₂ s)))
    (z₂ := fun s a => z₂ s a ≫ eqToHom (hin (hl₂ s)))
    (fun s => (isDualFamily_letterEval_iff k (hl₁ s) (fun a => comp_eqToHom_heq _ _)
      fun a => comp_eqToHom_heq _ _).2 (hz₁ s))
    (fun s => (isDualFamily_letterEval_iff k (hl₂ s) (fun a => comp_eqToHom_heq _ _)
      fun a => comp_eqToHom_heq _ _).2 (hz₂ s))
    (x := fun s a c => x ⟨s, a, c⟩ ≫ eqToHom (hout hl))
    (z := fun s a c => y ⟨s, a, c⟩ ≫ eqToHom ((M'.outerWord_partner o' b' X' hm).trans (hin hl)))
    (fun s a c => (hx ⟨s, a, c⟩).congr (by rw [hl₁]) (by rw [hl₂]) (comp_eqToHom_heq _ _)
      (comp_eqToHom_heq _ _) (comp_eqToHom_heq _ _))
    (fun s a c => (hy ⟨s, a, c⟩).congr (hl₂ s).symm (hl₁ s).symm (comp_eqToHom_heq _ _)
      (comp_eqToHom_heq _ _) (comp_eqToHom_heq _ _))
  have hz := (isDualFamily_letterEval_iff k hl
    (x := fun j => PivotalCategoryB.scalarDim k j.1.out • x j)
    (z := fun j => y j ≫ eqToHom (M'.outerWord_partner o' b' X' hm)) (fun j => ?_) fun j =>
      (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm).1 key
  · refine (M'.sidePairing_eq_sum k o' b' X' hm _ y _ (fun j => (comp_eqToHom_heq _ _).symm) hz
      u v).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
  · exact (heq_of_eq (Linear.smul_comp _ _ _ _ _ _).symm).trans (comp_eqToHom_heq _ _)

end Joined

namespace IsEdgeErasure

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} {d : Σ p, M.Dart p} (h : M.IsEdgeErasure M' σ ι d)
  {C : Type u} {o : M.EdgeOrientation} {b : M.FirstSides} {o' : M'.EdgeOrientation}
  {b' : M'.FirstSides} {π : (Σ p, M'.Face p) → Σ p, M.Face p}
  (ho : ∀ x, o'.1 x = o.1 (Sigma.map σ ι x))
  (hπ : ∀ i, M.firstSide b (π i) = Sigma.map σ ι (M'.firstSide b' i))
  {X' : M'.toCellGluing.MEdge → C}
include h ho hπ

/-- The letters of a 2-cell that is not next to the removed edge. -/
theorem letters_face {X : M.toCellGluing.MEdge → C}
    (hX : ∀ x, X' (M'.toCellGluing.edgeOf x) = X (M.toCellGluing.edgeOf (Sigma.map σ ι x)))
    {i : Σ p, M'.Face p} (hi : ∀ y ∉ Set.range (Sigma.map σ ι), M.toCellGluing.faceOf y ≠ π i) :
    M'.letters o' b' X' i = M.letters o b X (π i) := by
  have hf := faceOf_apply_firstSide hπ i
  obtain ⟨p, f⟩ := i
  rw [← hf]
  refine faceLetters_coarsening (M := M.sphere (σ p)) (ι := ι p) (o := o.onCell _)
    (o' := o'.onCell _) (fun x => ho ⟨p, x⟩) (fun x => hX ⟨p, x⟩) (h.sphere p) ?_ ?_
  · have h' := hπ ⟨p, f⟩
    rw [← hf] at h'
    exact sigma_mk_injective h'
  · intro y hy e
    refine hi ⟨_, y⟩ (mt IsSubdivision.mem_range_iff.1 hy) ?_
    rw [← hf]
    exact congrArg (Sigma.mk _) e

/-- The letters of the 2-cell made of the two 2-cells at the removed edge. -/
theorem exists_letters_append (hd : M.IsJoint b d) {m : Σ p, M'.Face p}
    (hm : π m = M.toCellGluing.faceOf d) : ∃ A B : List (Bool × C), M'.letters o' b' X' m = A ++ B ∧
      ∀ X : M.toCellGluing.MEdge → C,
        (∀ x, X' (M'.toCellGluing.edgeOf x) = X (M.toCellGluing.edgeOf (Sigma.map σ ι x))) →
        M.letters o b X (M.toCellGluing.faceOf d) =
          A ++ [(o.1 d, X (M.toCellGluing.edgeOf d))] ∧
        M.letters o b X (M.toCellGluing.faceOf (M.toCellGluing.flip d)) =
          (!o.1 d, X (M.toCellGluing.edgeOf d)) :: B := by
  have hf := hπ m
  rw [hm, hd.1] at hf
  have hr := (h.notMem_range_iff d).2 (.inl rfl)
  obtain ⟨p, f⟩ := m
  obtain ⟨q, y⟩ := d
  obtain rfl : q = σ p := congrArg Sigma.fst hf
  obtain ⟨A, B, hAB, hX⟩ := exists_faceLetters_append (M := M.sphere (σ p)) (ι := ι p)
    (o := o.onCell _) (o' := o'.onCell _) (X' := M'.cellLabel X' p) (fun x => ho ⟨p, x⟩)
    (h.sphere p) (mt IsSubdivision.mem_range_iff.2 hr) (isJoint_mk_iff.1 hd)
    (sigma_mk_injective hf).symm
  exact ⟨A, B, hAB, fun X hX' => hX _ fun x => hX' ⟨p, x⟩⟩

section Value

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The graphs on the boundaries of the 3-cells have the same values when the colours of the new
2-cell join those of the two 2-cells it is made of. -/
theorem prod_cellValue [Fintype M.Cell] [Fintype M'.Cell] (hd : M.IsJoint b d)
    {X : M.toCellGluing.MEdge → C}
    (hX : ∀ x, X' (M'.toCellGluing.edgeOf x) = X (M.toCellGluing.edgeOf (Sigma.map σ ι x)))
    {m : Σ p, M'.Face p} {i₁ i₂ : Σ p, M.Face p} (hm : π m = M.toCellGluing.faceOf d)
    (hi₁ : i₁ = M.toCellGluing.faceOf (M.toCellGluing.flip d)) (hi₂ : i₂ = π m)
    {χ : ∀ i, M.outerColours o b X i} {χ' : ∀ i, M'.outerColours o' b' X' i}
    (h₁ : IsJoined ((M.letters o b X i₁).reverse.map fun p => (!p.1, p.2))
      ((M.letters o b X i₂).reverse.map fun p => (!p.1, p.2)) (χ i₁) (χ i₂) (χ' m))
    (h₂ : IsJoined (M.letters o b X i₂) (M.letters o b X i₁) (χ (M.partner b i₂))
      (χ (M.partner b i₁)) (χ' (M'.partner b' m)))
    (h₃ : ∀ i, i ≠ m → M'.partner b' i ≠ m → HEq (χ' i) (χ (π i))) :
    ∏ p, cellValue k χ' p = ∏ p, cellValue k χ p := by
  have hd₀ := (h.notMem_range_iff d).2 (.inl rfl)
  have hg : M.toCellGluing.faceOf (M.toCellGluing.flip (M.glue d)) = M.partner b i₁ := by
    rw [hi₁, M.partner_faceOf, h.glue_flip]
  have hp : π (M'.partner b' m) = M.partner b i₁ := hi₁ ▸ h.face_partner_of_eq hd hπ hm
  have key₁ (y) (hy : y ∉ Set.range (Sigma.map σ ι)) (i) (hi : π i = M.toCellGluing.faceOf y) :
      IsJoined ((M.letters o b X (M.toCellGluing.faceOf (M.toCellGluing.flip y))).reverse.map
          fun p => (!p.1, p.2))
        ((M.letters o b X (M.toCellGluing.faceOf y)).reverse.map fun p => (!p.1, p.2))
        (χ (M.toCellGluing.faceOf (M.toCellGluing.flip y))) (χ (M.toCellGluing.faceOf y))
        (χ' i) := by
    obtain rfl | rfl | rfl | rfl := (h.notMem_range_iff y).1 hy
    · obtain rfl := h.injective_face hπ (hi.trans hm.symm)
      rwa [← hi₁, ← hm, ← hi₂]
    · exact absurd ⟨i, hi⟩ ((h.notMem_range_face_iff hd hπ _).2 (.inl rfl))
    · exact absurd ⟨i, hi⟩ ((h.notMem_range_face_iff hd hπ _).2 (.inr rfl))
    · obtain rfl := h.injective_face hπ ((hi.trans hg).trans hp.symm)
      have e : M.toCellGluing.faceOf (M.glue d) = M.partner b i₂ := by
        rw [hi₂, hm, M.partner_faceOf]
      rw [M.flip_flip', hg, e, M.map_faceLetters_partner o b X, M.map_faceLetters_partner o b X]
      · exact h₂
      · rw [hi₁, M.partner_faceOf]
        exact M.faceOf_glue_ne _ h.isInterior_flip
      · rw [hi₂, hm, M.partner_faceOf]
        exact M.faceOf_glue_ne _ h.isInterior
  have key₂ (i) (hi : ∀ y ∉ Set.range (Sigma.map σ ι), M.toCellGluing.faceOf y ≠ π i) :
      HEq (χ' i) (χ (π i)) := by
    refine h₃ i (fun e => hi d hd₀ (e ▸ hm.symm)) fun e => hi (M.toCellGluing.flip (M.glue d))
      (mt h.flip_mem_range_iff.1 (mt h.glue_mem_range_iff.1 hd₀)) ?_
    rw [hg, ← hp, ← e, M'.involutive_partner b' i]
  refine Fintype.prod_equiv σ _ _ fun p => ?_
  have hr {y : M.Dart (σ p)} : (⟨σ p, y⟩ : Σ p, M.Dart p) ∈ Set.range (Sigma.map σ ι) ↔
    y ∈ Set.range (ι p) := IsSubdivision.mem_range_iff
  have hf (f) : M.toCellGluing.faceOf ⟨σ p, ι p ((b'.1 p).1 f)⟩ = π ⟨p, f⟩ :=
    faceOf_apply_firstSide hπ ⟨p, f⟩
  refine graphEvaluation_mirror_coarsening k (M.hasGenus_sphere _) (M'.hasGenus_sphere _)
    (h.sphere p) (o := o.onCell _) (o' := o'.onCell _) (base := b.1 _) (base' := b'.1 _)
    (fun x => ho ⟨p, x⟩) (fun y hy => ?_) (fun f => ?_)
    (fun x => hX ⟨p, x⟩) (fun y hy _ f hf' => ?_) fun f hf' => ?_
  · exact (h.isJoint_or hd (mt hr.1 hy)).imp isJoint_mk_iff.1 isJoint_mk_iff.1
  · have h' := hπ ⟨p, f⟩
    rw [← hf] at h'
    exact sigma_mk_injective h'
  · exact key₁ ⟨σ p, y⟩ (mt hr.1 hy) ⟨p, f⟩ ((hf f).symm.trans (congrArg (Sigma.mk _) hf'))
  · have h' := key₂ ⟨p, f⟩ fun y hy e => ?_
    · rw [← hf] at h'
      exact h'
    · rw [← hf] at e
      obtain ⟨q, y⟩ := y
      obtain rfl : q = σ p := congrArg Sigma.fst e
      exact hf' y (mt hr.2 hy) (M.faceOf_mk_eq_iff.1 e)

/-- **The removal of an edge does not change the vector of a labelled manifold**, when the sum over
the labels of the edge is taken. -/
theorem sum_dualDistrib_labelledInvariant [Fintype (SimpleClass C)] (hd : M.IsJoint b d)
    (hod : o.1 d = true) {X : SimpleClass C → M.toCellGluing.MEdge → C}
    (hXd : ∀ s, X s (M.toCellGluing.edgeOf d) = s.out)
    (hX : ∀ s x, X' (M'.toCellGluing.edgeOf x) = X s (M.toCellGluing.edgeOf (Sigma.map σ ι x)))
    {ψ : ∀ s, ∀ t : M.BoundaryFace, M.outerColours o b (X s) t.1}
    {ψ' : ∀ t : M'.BoundaryFace, M'.outerColours o' b' X' t.1}
    (hψ : ∀ s (t : M.BoundaryFace) (t' : M'.BoundaryFace), π t'.1 = t.1 → HEq (ψ' t') (ψ s t)) :
    ∑ s, PivotalCategoryB.scalarDim k s.out * PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b (X s) t.1.1 t.1.2 (ψ s t))
        (M.labelledInvariant k o b (X s)) =
      PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M'.BoundaryFace, M'.coFaceColours k o' b' X' t.1.1 t.1.2 (ψ' t))
        (M'.labelledInvariant k o' b' X') := by
  classical
  have := Fintype.ofFinite M.Cell
  have := Fintype.ofFinite M'.Cell
  obtain ⟨m, hm⟩ := h.exists_face_eq hd hπ
  obtain ⟨S, S', R, _, e', e, rfl, he₁, he⟩ := h.exists_sideChoices hd hπ hm
  have := Fintype.ofFinite R
  obtain ⟨A, B, hAB, hX₀⟩ := h.exists_letters_append ho hπ (X' := X') hd hm
  have hne (r : R) : (e' (some r)).1 ≠ (e' none).1 := fun h =>
    Option.some_ne_none r (e'.injective (Subtype.ext h))
  have hne' (r : R) : M'.partner b' (e' (some r)).1 ≠ (e' none).1 := fun h =>
    (S'.mem_iff _ (S'.partner_ne _ (e' (some r)).2)).1 (e' (some r)).2 (h ▸ (e' none).2)
  have hl₁ (s) : M.letters o b (X s) (e none).1 = (false, s.out) :: B := by
    rw [he₁, (hX₀ (X s) (hX s)).2, hod, hXd]
    rfl
  have hl₂ (s) : M.letters o b (X s) (e (some none)).1 = A ++ [(true, s.out)] := by
    rw [he, hm, (hX₀ (X s) (hX s)).1, hod, hXd]
  have hl₃ (s) (r : R) : M'.letters o' b' X' (e' (some r)).1 =
      M.letters o b (X s) (e (some (some r))).1 := by
    rw [he]
    refine h.letters_face ho hπ (hX s) fun y => h.faceOf_ne_face hd hπ hm (hne r) (hne' r)
  -- dual bases
  choose n₁ x₁ y₁ z₁ hyz₁ hz₁ hxy₁ using fun s =>
    M.exists_dualBasis k o b (X s) (S.partner_ne _ (e none).2)
  choose n₂ x₂ y₂ z₂ hyz₂ hz₂ hxy₂ using fun s =>
    M.exists_dualBasis k o b (X s) (S.partner_ne _ (e (some none)).2)
  choose n₃ x₃' y₃' hxy₃' using fun r : R =>
    M'.exists_copairing o' b' X' k (S'.partner_ne _ (e' (some r)).2)
  choose x₃ y₃ hx₃ hy₃ hxy₃ using fun (s : SimpleClass C) (r : R) =>
    exists_copairing_of_letters_eq k (S.partner_ne _ (e (some (some r))).2)
      (S'.partner_ne _ (e' (some r)).2) (hl₃ s r) (hxy₃' r)
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_copairing_of_isJoined k hl₁ hl₂ hAB
    (S'.partner_ne _ (e' none).2) hz₁ hz₂
  -- the colours of all 2-cells
  let N (s : SimpleClass C) (t : Option (Option R)) : ℕ := t.elim (n₁ s) fun t => t.elim (n₂ s) n₃
  let ε := (Fintype.equivFin (Σ s, Fin (n₁ s) × Fin (n₂ s))).symm
  let N' (t : Option R) : ℕ := t.elim (Fintype.card (Σ s, Fin (n₁ s) × Fin (n₂ s))) n₃
  choose χ hχ₀ hχ₁ hχ₂ using fun s => exists_colours_of_equiv S e (J := fun t => Fin (N s t))
    (fun | none => x₁ s | some none => x₂ s | some (some r) => x₃ s r)
    (fun | none => y₁ s | some none => y₂ s | some (some r) => y₃ s r) (ψ s)
  obtain ⟨χ', hχ₀', hχ₁', hχ₂'⟩ := exists_colours_of_equiv S' e' (J := fun t => Fin (N' t))
    (fun | none => fun j => x (ε j) | some r => x₃' r)
    (fun | none => fun j => y (ε j) | some r => y₃' r) ψ'
  have hpi {T : Type} [Fintype T] [DecidableEq T] (n : Option T → ℕ) (F : (∀ t, Fin (n t)) → k) :
      ∑ a, F a = ∑ c : ∀ t, Fin (n (some t)), ∑ j, F (Equiv.piOptionEquivProd.symm (j, c)) := by
    rw [← Equiv.piOptionEquivProd.symm.sum_comp, Fintype.sum_prod_type_right]
  have hM (s) : PiTensorProduct.dualDistrib
      (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b (X s) t.1.1 t.1.2 (ψ s t))
      (M.labelledInvariant k o b (X s)) = ∑ c : ∀ r, Fin (n₃ r), ∑ a₂ : Fin (n₂ s),
        ∑ a₁ : Fin (n₁ s), ∏ p, cellValue k (χ s (Equiv.piOptionEquivProd.symm
          (a₁, Equiv.piOptionEquivProd.symm (a₂, c)))) p := by
    rw [M.dualDistrib_labelledInvariant_of_equiv k o b (X s) S e (fun _ _ => 1) _ _ ?_ (ψ s) (χ s)
      (hχ₀ s) (hχ₁ s) (hχ₂ s), hpi, hpi]
    · simp only [Finset.prod_const_one, one_mul]
      rfl
    · rintro (_ | _ | r) u v <;> simp only [one_mul]
      exacts [hxy₁ s u v, hxy₂ s u v, hxy₃ s r u v]
  rw [M'.dualDistrib_labelledInvariant_of_equiv k o' b' X' S' e'
    (fun | none => fun j => PivotalCategoryB.scalarDim k (ε j).1.out | some r => fun _ => 1) _ _ ?_
    ψ' χ' hχ₀' hχ₁' hχ₂', hpi]
  · simp only [hM, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Eq.trans ?_ (Fintype.sum_equiv ε _ (fun q => PivotalCategoryB.scalarDim k q.1.out *
      ∏ p, cellValue k (χ q.1 (Equiv.piOptionEquivProd.symm (q.2.1,
        Equiv.piOptionEquivProd.symm (q.2.2, c)))) p) fun j => ?_).symm
    · simp only [Fintype.sum_sigma, Fintype.sum_prod_type_right]
    · rw [Fintype.prod_option]
      refine congrArg₂ _ ((congrArg _ Finset.prod_const_one).trans (mul_one _)) ?_
      refine h.prod_cellValue ho hπ k hd (hX _) hm he₁ (he none) ?_ ?_ fun i hi hi' => ?_
      · exact (hx (ε j)).congr rfl rfl (heq_of_eq (hχ₁ _ _ none))
          (heq_of_eq (hχ₁ _ _ (some none))) (heq_of_eq (hχ₁' _ none))
      · exact (hy (ε j)).congr rfl rfl ((heq_of_eq (hχ₂ _ _ (some none))).trans (hyz₂ _ _))
          ((heq_of_eq (hχ₂ _ _ none)).trans (hyz₁ _ _)) (heq_of_eq (hχ₂' _ none))
      · have hpi := h.face_partner_of_ne hd hπ hm hi hi'
        by_cases hif : M'.partner b' i = i
        · refine (heq_of_eq (hχ₀' _ ⟨i, (M'.partner_eq_self_iff b' i).1 hif⟩)).trans
            ((hψ _ ⟨π i, (M.partner_eq_self_iff b _).1 ?_⟩ _ rfl).trans
              (heq_of_eq (hχ₀ _ _ _)).symm)
          rw [← hpi, hif]
        have hS {i} (hi : i ≠ (e' none).1) (hS : i ∈ S'.chosen) : ∃ r, (e' (some r)).1 = i := by
          obtain ⟨_ | r, hr⟩ := e'.surjective ⟨i, hS⟩
          exacts [absurd (congrArg Subtype.val hr).symm hi, ⟨r, congrArg Subtype.val hr⟩]
        by_cases hiS : i ∈ S'.chosen
        · obtain ⟨r, rfl⟩ := hS hi hiS
          rw [← he]
          refine HEq.trans ?_ (heq_of_eq (hχ₁ _ _ (some (some r)))).symm
          exact (heq_of_eq (hχ₁' _ (some r))).trans (hx₃ _ r _)
        · obtain ⟨r, hr⟩ := hS hi' (not_not.1 (mt (S'.mem_iff _ hif).2 hiS))
          obtain rfl : M'.partner b' (e' (some r)).1 = i := by rw [hr, M'.involutive_partner b' i]
          rw [h.face_partner_of_ne hd hπ hm (hne r) (hne' r), ← he]
          refine HEq.trans ?_ (heq_of_eq (hχ₂ _ _ (some (some r)))).symm
          exact (heq_of_eq (hχ₂' _ (some r))).trans (hy₃ _ r _)
  · rintro (_ | r) u v
    · exact (hxy u v).trans (ε.sum_comp _).symm
    · simp only [one_mul]
      exact hxy₃' r u v

end Value

end IsEdgeErasure

end TuraevViro.CombinatorialThreeManifold
