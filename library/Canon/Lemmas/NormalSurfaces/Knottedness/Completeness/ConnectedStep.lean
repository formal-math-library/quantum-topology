/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedPurge
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Double

/-!
# The points of a least surface and of its double reach the lakes

A least surface is connected and meets the lakes. A double has two copies of each point, and a
move along the surface lifts to a move between copies, so both copies of every point reach a lake.
These are the hypotheses under which a step keeps the boundary connected.

## Main results

* `PatternedComplex.Pattern.IsLeastSurface.exists_lake_eqvGen`.
* `PatternedComplex.Pattern.IsDouble.exists_lake_eqvGen`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Relation

variable {C : PatternedComplex} {P Q : C.Pattern}

/-- **Every point of a least surface is joined to a lake.** -/
theorem IsLeastSurface.exists_lake_eqvGen (h : P.IsLeastSurface) (hG : C.IsGoodStage)
    (p : Point P.count) : ∃ q, C.kind q.1 = .lake ∧
      EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q :=
  let ⟨q, hq⟩ := h.exists_lake_point hG
  ⟨q, hq, h.isConnected p q⟩

/-- **Every point of a double is joined to a lake** when the surface is connected and meets the
lakes. -/
theorem IsDouble.exists_lake_eqvGen (h : Q.IsDouble P) (hc : P.IsConnected)
    {p₀ : Point P.count} (hp₀ : C.kind p₀.1 = .lake) (x : Point Q.count) :
    ∃ q, C.kind q.1 = .lake ∧
      EqvGen (fun x y => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x) x q := by
  let R : Point Q.count → Prop := fun x => ∃ q, C.kind q.1 = .lake ∧
    EqvGen (fun x y => y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x) x q
  have move : ∀ {x y}, y = Q.arc x ∨ y = Q.flipPoint x ∨ y = Q.gluePoint x → (R x ↔ R y) :=
    fun hxy => ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, .trans _ _ _ (.symm _ _ (.rel _ _ hxy)) e⟩,
      fun ⟨q, hq, e⟩ => ⟨q, hq, .trans _ _ _ (.rel _ _ hxy) e⟩⟩
  have lift : ∀ a b, EqvGen (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) a b →
      ((R (h.lower a) ∧ R (h.upper a)) ↔ (R (h.lower b) ∧ R (h.upper b))) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl | rfl
      · rw [move (.inl (h.arc_lower a).symm), move (.inl (h.arc_upper a).symm), and_comm]
      · rw [move (.inr (.inl (h.flipPoint_lower a).symm)),
          move (.inr (.inl (h.flipPoint_upper a).symm)), and_comm]
      · by_cases hk : C.kind a.1 = .glued
        · have hl : Q.gluePoint (h.lower a) = h.upper (P.gluePoint a) := by
            have := h.gluePoint_upper (p := P.gluePoint a) (by rw [fst_gluePoint, C.kind_glue, hk])
            rw [P.gluePoint_gluePoint] at this
            rw [← this, Q.gluePoint_gluePoint]
          rw [move (.inr (.inr hl.symm)), move (.inr (.inr (h.gluePoint_upper hk).symm)), and_comm]
        · rw [P.gluePoint_eq_self hk]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have base : R (h.lower p₀) ∧ R (h.upper p₀) :=
    ⟨⟨_, hp₀, .refl _⟩, ⟨_, hp₀, .refl _⟩⟩
  obtain ⟨a, rfl | rfl⟩ := h.eq_lower_or_upper x
  exacts [((lift a p₀ (hc a p₀)).2 base).1, ((lift a p₀ (hc a p₀)).2 base).2]

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
