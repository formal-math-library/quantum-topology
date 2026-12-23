/-
The renormalised invariant of coloured graphs on the sphere.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SphereInvariance

/-!
# The renormalised invariant of coloured graphs

For a pairwise ambidextrous family, the renormalised value of a stable closed drawing is the
number `d(V)⟨T⟩` of its cut at any end of a colour `V` in the family
(`IsPairwiseAmbidextrous.renormalizedValue_eq_partialTrace`), and it is the same for all drawings
of one graph on the sphere (`IsPairwiseAmbidextrous.renormalizedValue_eq_of_sphereMoves`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w' w t v u

namespace ModifiedTrace

open PivotalCategoryB TensorCat

variable {k : Type w'} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

variable (h : IsPairwiseAmbidextrous k A d)

variable {L : Type t} {obj : L → C} {X : Type w} {K : X → SignedCoupon obj}

/-- A stable closed drawing opened at one end `e` of a coloured strand in the row `p ++ e :: q`:
`d` times the scalar left by the partial traces over the strands on the left and on the right. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq_partialTrace {p q : List (L × Bool)}
    {e : L × Bool} (he : A (obj e.1)) (pre : drawingRow K [] ⟶ drawingRow K (p ++ e :: q))
    (post : drawingRow K (p ++ e :: q) ⟶ drawingRow K [])
    (i : (denote K).obj (drawingRow K (p ++ e :: q)) ≅
      rowObj (endRow obj p) ⊗ (signedEnd obj e ⊗ rowObj (endRow obj q)))
    (hs : ¬HasColoredRow (IsUnstable A d) (pre ≫ post)) :
    h.renormalizedValue (pre ≫ post) = d (obj e.1) * endScalar k
      (Pivotal.rightPartialTrace (rowObj (endRow obj q)) (rowObj (endRow obj q))ᘁ
        (Pivotal.leftPartialTrace (rowObj (endRow obj p)) (rowObj (endRow obj p))ᘁ
          (i.inv ≫ ((denote K).map post ≫ (denote K).map pre) ≫ i.hom))) := by
  have he' : A (signedEnd obj e) ∧ d (signedEnd obj e) = d (obj e.1) := by
    obtain ⟨x, _ | _⟩ := e
    · exact ⟨h.dual_mem he, h.apply_dual he⟩
    · exact ⟨he, rfl⟩
  have hr : IsColoredRow obj A (p ++ e :: q) :=
    isColoredRow_append.2 (.inr ⟨e, List.mem_cons_self, he⟩)
  obtain ⟨h₁, htr₁⟩ := h.presentedTrace_tensorRight ⟨RightPresentation.single he'.1⟩
    (rowObj (endRow obj q))
  have hp : ¬IsColoredRow obj (IsUnstable A d) p := fun hu =>
    hs ⟨_, pre, post, rfl, isColoredRow_append.2 (.inl hu)⟩
  obtain ⟨h₂, htr₂⟩ := h.presentedTrace_tensorLeft (h.isLeftStable_rowObj hp) h₁
  have hP := h.isPresented_of_eq_comp hr hs rfl
  rw [h.renormalizedValue_eq hr hP pre post rfl, IsPairwiseAmbidextrous.cutTrace,
    ← he'.2, ← h.presentedTrace_of_mem he'.1 ⟨RightPresentation.single he'.1⟩, ← htr₁, ← htr₂]
  exact (h.presentedTrace_conj hP h₂ i.symm _).symm

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Drawings connected by moves on the sphere have coloured rows together. -/
theorem hasColoredRow_iff_of_sphereMoves {D D' : drawingRow K [] ⟶ drawingRow K []}
    (hm : Relation.EqvGen (SphereMove K) D D') : HasColoredRow A D ↔ HasColoredRow A D' := by
  induction hm with
  | rel _ _ hr => exact hasColoredRow_iff_of_sphereMove hr
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

include h in
/-- Stable drawings connected by moves on the sphere have the same renormalised invariant. -/
theorem IsPairwiseAmbidextrous.renormalizedValue_eq_of_sphereMoves
    {D D' : drawingRow K [] ⟶ drawingRow K []} (hm : Relation.EqvGen (SphereMove K) D D')
    (hs : ¬HasColoredRow (IsUnstable A d) D) :
    h.renormalizedValue D = h.renormalizedValue D' := by
  induction hm with
  | rel _ _ hr => exact h.renormalizedValue_eq_of_sphereMove hr hs
  | refl _ => rfl
  | symm _ _ hr ih => exact (ih (mt (hasColoredRow_iff_of_sphereMoves hr).1 hs)).symm
  | trans _ _ _ hr _ ih₁ ih₂ =>
    exact (ih₁ hs).trans (ih₂ (mt (hasColoredRow_iff_of_sphereMoves hr).2 hs))

end ModifiedTrace
