/-
The non-commutative grading of the algebra of a pointed matched circle.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.Lemmas.Supplements.BorderedFloer.GradingGroup
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of the bordered algebra

The algebra `A(Z)` of a pointed matched circle with `4k` points is graded by the group `G'(4k)`:
it is the direct sum of its homogeneous parts, products multiply degrees, and the differential
divides them by the distinguished central element.

## Main definition

* `Supplements.BorderedGrading.homogeneousPart`: the elements of one degree.

## Main results

* `Supplements.BorderedGrading.gradedAlgebra`: the algebra is graded.
* `Supplements.BorderedGrading.differential_mem_homogeneousPart`: the differential lowers degrees.
* `Supplements.BorderedGrading.chordElement_mem_homogeneousPart`: the element of a set of chords
  is homogeneous.
-/

open Finset BorderedFloer BorderedFloer.Strand BorderedFloer.MatchedAlgebra

noncomputable section

namespace Supplements.BorderedGrading

variable {k : ℕ}

/-- The elements of `A(Z)` of the degree `g`: the combinations of strand diagrams of that
degree. -/
def homogeneousPart (Z : PointedMatchedCircle k) (g : Additive (GradingGroup (4 * k))) :
    Submodule (ZMod 2) (MatchedAlgebra Z) where
  carrier := {a | ∀ f, a.toStrands f ≠ 0 → degree f = g.toMul}
  zero_mem' f hf := absurd rfl hf
  add_mem' {a b} ha hb f hf := by
    by_cases h : a.toStrands f = 0
    · refine hb f fun h' => hf ?_
      change a.toStrands f + b.toStrands f = 0
      rw [h, h', add_zero]
    · exact ha f h
  smul_mem' c a ha f hf := ha f (right_ne_zero_of_mul (a := c) hf)

variable {Z : PointedMatchedCircle k}

theorem mem_homogeneousPart {g : Additive (GradingGroup (4 * k))} {a : MatchedAlgebra Z} :
    a ∈ homogeneousPart Z g ↔ ∀ f, a.toStrands f ≠ 0 → degree f = g.toMul :=
  Iff.rfl

/-- The terms of one degree. -/
def component (a : MatchedAlgebra Z) (g : GradingGroup (4 * k)) : MatchedAlgebra Z :=
  mk (fun f => if degree f = g then a.toStrands f else 0) (by
    refine ⟨fun f hf => (isMatched a).1 f fun h => hf ((if_congr Iff.rfl h rfl).trans (ite_self _)),
      fun f q hf hq => ?_⟩
    have h : degree (f.exchange q (Z.partner q)) = degree f := by
      rw [degree_eq_chordDegree, moving_exchange hf hq, ← degree_eq_chordDegree]
    exact if_congr (by rw [h]) ((isMatched a).2 f q hf hq) rfl)

/-- The element of a set of chords is homogeneous. -/
theorem chordElement_mem_homogeneousPart (Z : PointedMatchedCircle k)
    (ρ : Finset (Fin (4 * k) × Fin (4 * k))) :
    chordElement Z ρ ∈ homogeneousPart Z (.ofMul (chordDegree ρ)) := fun f hf => by
  classical
  have h : Z.IsSection f ∧ f.moving = ρ := by
    by_contra h
    exact hf (if_neg h)
  rw [degree_eq_chordDegree, h.2]
  rfl

/-- The idempotents have degree one. -/
theorem idempotent_mem_homogeneousPart (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k))) :
    idempotent Z s ∈ homogeneousPart Z 0 := fun f hf => by
  classical
  rw [idempotent_apply] at hf
  have h : f.IsHorizontal := by
    by_contra h
    exact hf (if_neg fun h' => h h'.2.1)
  rw [degree_eq_chordDegree, (moving_eq_empty f).2 h]
  rfl

/-- The homogeneous parts are a direct decomposition. -/
theorem isInternal_homogeneousPart (Z : PointedMatchedCircle k) :
    DirectSum.IsInternal (homogeneousPart Z) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun g => ?_)
    (eq_top_iff.2 fun a _ => ?_)
  · let S : Submodule (ZMod 2) (MatchedAlgebra Z) :=
      { carrier := {a | ∀ f, degree f = g.toMul → a.toStrands f = 0}
        zero_mem' := fun f _ => rfl
        add_mem' := fun {a b} ha hb f hf => by
          change a.toStrands f + b.toStrands f = 0
          rw [ha f hf, hb f hf, add_zero]
        smul_mem' := fun c a ha f hf => by
          change c * a.toStrands f = 0
          rw [ha f hf, mul_zero] }
    have hS : ⨆ h, ⨆ (_ : h ≠ g), homogeneousPart Z h ≤ S := iSup₂_le fun h hh a ha f hf => by
      by_contra hne
      exact hh (Additive.toMul.injective ((ha f hne).symm.trans hf))
    refine Submodule.disjoint_def.2 fun a ha ha' =>
      toStrands_injective (StrandsAlgebra.ext fun f => ?_)
    by_contra hne
    exact hne (hS ha' f (ha f hne))
  · have hsum : a = ∑ g ∈ univ.image degree, component a g := toStrands_injective <| by
      let ev (f : Strand (4 * k)) : MatchedAlgebra Z →+ ZMod 2 :=
        { toFun := fun a => a.toStrands f, map_zero' := rfl, map_add' := fun _ _ => rfl }
      ext f
      change ev f a = ev f (∑ g ∈ univ.image degree, component a g)
      rw [map_sum]
      change a.toStrands f = ∑ g ∈ univ.image degree, if degree f = g then a.toStrands f else 0
      simp
    rw [hsum]
    exact Submodule.sum_mem _ fun g _ => Submodule.mem_iSup_of_mem (.ofMul g) fun f hf => by
      by_contra h
      exact hf (if_neg h)

/-- **The algebra of a pointed matched circle is graded by a non-commutative group.** -/
instance gradedAlgebra (Z : PointedMatchedCircle k) : GradedAlgebra (homogeneousPart Z) :=
  { (isInternal_homogeneousPart Z).chooseDecomposition with
    one_mem := chordElement_mem_homogeneousPart Z ∅
    mul_mem := fun {g h a b} ha hb f hf => by
      obtain ⟨f₁, -, h₁⟩ := exists_ne_zero_of_sum_ne_zero
        (show (a.toStrands * b.toStrands) f ≠ 0 from hf)
      obtain ⟨f₂, -, h₂⟩ := exists_ne_zero_of_sum_ne_zero h₁
      rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at h₂
      obtain ⟨⟨hc, rfl⟩, hne⟩ := h₂
      rw [degree_comp hc, ha f₁ (left_ne_zero_of_mul hne), hb f₂ (right_ne_zero_of_mul hne)]
      rfl }

/-- **The differential divides degrees by the distinguished central element.** -/
theorem differential_mem_homogeneousPart {g : Additive (GradingGroup (4 * k))}
    {a : MatchedAlgebra Z} (ha : a ∈ homogeneousPart Z g) :
    (borderedDGA Z).d a ∈ homogeneousPart Z (.ofMul GradingGroup.lambda⁻¹ + g) := fun h hh => by
  change StrandsAlgebra.differential a.toStrands h ≠ 0 at hh
  rw [StrandsAlgebra.differential_apply] at hh
  obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨σ, hσ, hne⟩ := exists_ne_zero_of_sum_ne_zero hf
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hne
  obtain ⟨hs, ht⟩ := smooth_source_target f hσ
  have he : f.smooth σ hσ = h := Subtype.ext hne.1.1
  rw [he] at hs ht
  rw [degree_smooth hs ht hne.1.2, ha f hne.2]
  rfl

end Supplements.BorderedGrading

end
