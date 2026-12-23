/-
The parts of composite fields on two complementary unions of components.
-/
import Canon.FieldTheoryResults.BVBFV.StateProduct
import Canon.Lemmas.FieldTheory.BVBFV.VectorField
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CollapseField
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# The parts of fields on a union of components

For a clopen set `s` a composite field is the sum of its parts on `s` and on the complement.  A
formal functional supported on `s` only sees the part on `s`.

## Main definitions

* `QuantisationTheory.BVBFV.Union.formPart`: the part of a form.
* `QuantisationTheory.BVBFV.Union.fieldPart`: the part of a composite field.

## Main results

* `QuantisationTheory.BVBFV.Union.map_fieldPart_eq`: supported functionals see the part only.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

open scoped Classical in
/-- The indicator of a clopen set times a smooth form is smooth. -/
theorem isSmoothForm_indicator {s : Set N} (hs : IsClopen s) {q : ℕ}
    {α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    Manifold.IsSmoothForm (𝓡 n) (fun y => if y ∈ s then α y else 0) := by
  intro x₀ z hz
  have hc : ContinuousWithinAt (extChartAt (𝓡 n) x₀).symm (extChartAt (𝓡 n) x₀).target z :=
    continuousOn_extChartAt_symm x₀ z hz
  by_cases h : (extChartAt (𝓡 n) x₀).symm z ∈ s
  · refine (hα x₀ z hz).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hc.preimage_mem_nhdsWithin (hs.isOpen.mem_nhds h)] with w hw
      simp only [Manifold.formInChartB]
      rw [if_pos (show (extChartAt (𝓡 n) x₀).symm w ∈ s from hw)]
    · simp only [Manifold.formInChartB]
      rw [if_pos h]
  · refine (contDiffWithinAt_const (c := (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ))
      ).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hc.preimage_mem_nhdsWithin (hs.compl.isOpen.mem_nhds h)] with w hw
      simp only [Manifold.formInChartB]
      rw [if_neg (show (extChartAt (𝓡 n) x₀).symm w ∉ s from hw)]
      rfl
    · simp only [Manifold.formInChartB]
      rw [if_neg h]
      rfl

open scoped Classical in
/-- The part on a clopen set of a form on a side. -/
def formPart (s : TopologicalSpace.Clopens N) (u : Set N) (q : ℕ) :
    sideForms n N u q →ₗ[ℝ] sideForms n N u q where
  toFun α := ⟨fun y => if y ∈ (s : Set N) then α.1 y else 0,
    isSmoothForm_indicator s.isClopen α.2.1, fun y hy => by simp [α.2.2 y hy]⟩
  map_add' α β := Subtype.ext (funext fun y => by
    by_cases h : y ∈ (s : Set N) <;> simp_all [SetLike.mem_coe])
  map_smul' c α := Subtype.ext (funext fun y => by
    by_cases h : y ∈ (s : Set N) <;> simp_all [SetLike.mem_coe])

/-- The parts on a set and on its complement add up to the form. -/
theorem formPart_add_compl (s : TopologicalSpace.Clopens N) (u : Set N) (q : ℕ)
    (α : sideForms n N u q) : formPart s u q α + formPart sᶜ u q α = α := by
  refine Subtype.ext (funext fun y => ?_)
  by_cases h : y ∈ (s : Set N) <;> simp [formPart, h]

/-- A part vanishes off its set. -/
theorem formPart_apply_of_notMem (s : TopologicalSpace.Clopens N) (u : Set N) (q : ℕ)
    (α : sideForms n N u q) {y : N} (hy : y ∉ (s : Set N)) : (formPart s u q α).1 y = 0 :=
  if_neg hy

/-- A part is the form on its set. -/
theorem formPart_apply_of_mem (s : TopologicalSpace.Clopens N) (u : Set N) (q : ℕ)
    (α : sideForms n N u q) {y : N} (hy : y ∈ (s : Set N)) :
    (formPart s u q α).1 y = α.1 y :=
  if_pos hy

variable {ι : Type} {aPart : Set N} (s : TopologicalSpace.Clopens N)

/-- The part of the composite fields, as a map of graded spaces. -/
def partMap : GradedMap (boundarySpace n N ι aPart) (boundarySpace n N ι aPart) 0 where
  components
    | Sum.inl r => r.2.2.elim
    | Sum.inr c => [⟨Sum.inr c, formPart s (bif c.1 then aPart else aPartᶜ) c.2.2⟩]
  degree_eq
    | Sum.inl r, _, _ => r.2.2.elim
    | Sum.inr c, _, hd => by
      obtain rfl := List.mem_singleton.1 hd
      exact (add_zero _).symm

/-- The part of a composite field. -/
def fieldPart : (boundarySpace n N ι aPart).Point → (boundarySpace n N ι aPart).Point
  | ⟨Sum.inl r, _⟩ => r.2.2.elim
  | ⟨Sum.inr c, α⟩ => ⟨Sum.inr c, formPart s (bif c.1 then aPart else aPartᶜ) c.2.2 α⟩

/-- Taking a part keeps the kind. -/
theorem fieldPart_fst (x : (boundarySpace n N ι aPart).Point) : (fieldPart s x).1 = x.1 := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · rfl

/-- The one image of a field under the part map. -/
theorem partMap_apply (x : (boundarySpace n N ι aPart).Point) :
    (partMap s).apply x = [fieldPart s x] := by
  obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
  · exact r.elim
  · rfl

/-- Substituting the part map is taking the parts of all fields. -/
theorem comap_partMap {R : Type*} [CommRing R]
    (F : List (boundarySpace n N ι aPart).Point → R) (l : List (boundarySpace n N ι aPart).Point) :
    comap (partMap s) F l = F (l.map (fieldPart s)) := by
  induction l generalizing F with
  | nil => simp
  | cons x l ih => simp [comap_cons, partMap_apply, ih, insertion]

/-- Parts keep the degree of a list. -/
theorem listDegree_map_fieldPart (l : List (boundarySpace n N ι aPart).Point) :
    (boundarySpace n N ι aPart).listDegree (l.map (fieldPart s)) =
      (boundarySpace n N ι aPart).listDegree l :=
  listDegree_map _ (fun x => by rw [fieldPart_fst]) l

variable {R : Type} [CommRing R] [Algebra ℝ R]

/-- The functionals that vanish as soon as a field vanishes on a set. -/
def IsSeenOn (F : List (boundarySpace n N ι aPart).Point → R) (u : Set N) : Prop :=
  ∀ (pre post : List (boundarySpace n N ι aPart).Point) (inA : Bool)
    (I : {I : List ι // I ≠ []}) (q : ℕ)
    (α : sideForms n N (bif inA then aPart else aPartᶜ) q), (∀ y ∈ u, α.1 y = 0) →
      F (pre ++ ⟨Sum.inr (inA, I, q), α⟩ :: post) = 0

/-- Fields agreeing on the set give equal values. -/
theorem IsSeenOn.congr_entry {F : List (boundarySpace n N ι aPart).Point → R} {u : Set N}
    (hs : IsSeenOn F u) (hF : F ∈ formalFunctionals (boundarySpace n N ι aPart) R)
    (pre post : List (boundarySpace n N ι aPart).Point) (c : Bool × {I : List ι // I ≠ []} × ℕ)
    {α β : sideForms n N (bif c.1 then aPart else aPartᶜ) c.2.2}
    (h : ∀ y ∈ u, α.1 y = β.1 y) :
    F (pre ++ ⟨Sum.inr c, α⟩ :: post) = F (pre ++ ⟨Sum.inr c, β⟩ :: post) := by
  have h0 : F (pre ++ ⟨Sum.inr c, α - β⟩ :: post) = 0 :=
    hs pre post c.1 c.2.1 c.2.2 (α - β) fun y hy => sub_eq_zero.2 (h y hy)
  have e := hF.1 pre post (Sum.inr c) (α - β : sideForms n N _ c.2.2) β
  rw [h0, zero_add] at e
  refine Eq.trans ?_ e
  exact congrArg (fun z => F (pre ++ ⟨Sum.inr c, z⟩ :: post)) (sub_add_cancel α β).symm

/-- **A supported functional sees only the parts.** -/
theorem map_fieldPart_eq {F : List (boundarySpace n N ι aPart).Point → R}
    (hs : IsSeenOn F (s : Set N)) (hF : F ∈ formalFunctionals (boundarySpace n N ι aPart) R)
    (pre post : List (boundarySpace n N ι aPart).Point) :
    F (pre ++ post.map (fieldPart s)) = F (pre ++ post) := by
  induction post generalizing pre with
  | nil => rfl
  | cons x post ih =>
    have h := ih (pre ++ [fieldPart s x])
    simp only [List.append_assoc, List.singleton_append] at h
    rw [List.map_cons, h]
    obtain ⟨⟨_, _, r⟩ | c, α⟩ := x
    · exact r.elim
    · exact hs.congr_entry hF pre post c fun y hy => formPart_apply_of_mem s _ _ α hy

/-- The functional of the parts is seen on the set. -/
theorem isSeenOn_comap_partMap {F : List (boundarySpace n N ι aPart).Point → R}
    (hF : F ∈ formalFunctionals (boundarySpace n N ι aPart) R) :
    IsSeenOn (comap (partMap s) F) (s : Set N) := by
  intro pre post inA I q α hα
  have h0 : formPart s (bif inA then aPart else aPartᶜ) q α =
      (0 : ℝ) • formPart s (bif inA then aPart else aPartᶜ) q α := by
    rw [zero_smul]
    refine Subtype.ext (funext fun y => ?_)
    by_cases h : y ∈ (s : Set N)
    · exact (formPart_apply_of_mem s _ _ α h).trans (hα y h)
    · exact formPart_apply_of_notMem s _ _ α h
  rw [comap_partMap, List.map_append, List.map_cons]
  show F (_ ++ ⟨Sum.inr (inA, I, q), formPart s (bif inA then aPart else aPartᶜ) q α⟩ :: _) = 0
  rw [h0]
  exact (hF.2.1 _ _ (Sum.inr (inA, I, q)) 0 _).trans (zero_smul ℝ _)

/-- The signed differential of a form that vanishes near a point vanishes there. -/
theorem signedDerivative_eq_zero_nhds (r : ℤ) (u : Set N) (q : ℕ) (α : sideForms n N u q)
    {y : N} (hα : ∀ᶠ z in 𝓝 y, α.1 z = 0) : (signedDerivative u r q α).1 y = 0 := by
  unfold signedDerivative
  split_ifs with h
  · have e : Manifold.extDeriv (𝓡 n) α.1 y =
        Manifold.extDeriv (𝓡 n)
          (fun z => (0 : TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ)) y :=
      Manifold.extDeriv_congr_of_eventuallyEq hα
    simp only [Submodule.coe_smul, Pi.smul_apply]
    rw [e, show (fun z => (0 : TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ)) =
        (0 : ℝ) • (0 : (z : N) → TangentSpace (𝓡 n) z [⋀^Fin q]→L[ℝ] ℝ) from (zero_smul ℝ _).symm,
      Manifold.extDeriv_smul]
    simp
  · rfl

end QuantisationTheory.BVBFV.Union
