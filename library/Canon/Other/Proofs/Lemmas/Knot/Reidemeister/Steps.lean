import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle

/-!
# Steps between times of a moving link

What happens to the crossings between two times at which a moving link is in general position,
read on lists of the crossings: all are carried along, or there is one more whose two visits
follow each other, or two more that bound a bigon, or the visits change places round a triangle.
The lists record on which component each visit lies, so every conclusion on codes that may be
drawn from a step can keep track of components, signs and marks.
-/

noncomputable section

open Set

namespace Canon.CurveFamily

variable {F : CurveFamily} {K : Type*}

/-- The listed crossings `P` of the time `τ` are carried to the crossings `Q` of the time `σ` by
`ι`, the visits by `φ`: components, signs, marks of lower branches and whole parts of the
differences of parameters are kept. -/
structure Carries (F : CurveFamily) (μ : Fin F.numComponents × ℝ → K) {C C' : Type}
    (τ σ : ℝ) (P : C × Bool → Fin F.numComponents × ℝ)
    (Q : C' × Bool → Fin F.numComponents × ℝ) (ι : C → C') (φ : C × Bool → C' × Bool) : Prop where
  comp : ∀ x, (Q (φ x)).1 = (P x).1
  sign : ∀ c, 0 < F.cross τ (P (c, true)) (P (c, false)) ↔
    0 < F.cross σ (Q (ι c, true)) (Q (ι c, false))
  mark : ∀ c, μ (Q (ι c, false)) = μ (P (c, false))
  floor : ∀ x y, (P x).1 = (P y).1 → x ≠ y →
    ⌊(P y).2 - (P x).2⌋ = ⌊(Q (φ y)).2 - (Q (φ x)).2⌋

/-- On the circle through `Q x` the visit `y` is the next one after `x`. -/
def IsNextVisit {n : ℕ} {C : Type} (Q : C → Fin n × ℝ) (x y : C) : Prop :=
  (Q y).1 = (Q x).1 ∧ ∀ z, (Q z).1 = (Q x).1 → z ≠ y →
    circleGap (Q x).2 (Q y).2 < circleGap (Q x).2 (Q z).2

variable (F) (μ : Fin F.numComponents × ℝ → K) (free : K) {τ σ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
  (hσ : σ ∈ Icc (0 : ℝ) 1)

/-- The crossings of the two times are the same. -/
def IsSameStep : Prop :=
  ∃ (C : Type) (P Q : C × Bool → Fin F.numComponents × ℝ), (F.link hτ).IsCrossingList P ∧
    (F.link hσ).IsCrossingList Q ∧ F.Carries μ τ σ P Q id id

/-- The time `τ` has one crossing more than `σ`, with the free mark, whose two visits follow each
other. -/
def IsLoopStep : Prop :=
  ∃ (C : Type) (Q : Option C × Bool → Fin F.numComponents × ℝ)
    (P : C × Bool → Fin F.numComponents × ℝ) (b : Bool),
    (F.link hτ).IsCrossingList Q ∧ (F.link hσ).IsCrossingList P ∧
    F.Carries μ σ τ P Q some (Prod.map some id) ∧ μ (Q (none, false)) = free ∧
    (Q (none, !b)).1 = (Q (none, b)).1 ∧
    ∀ y, (Q (Prod.map some id y)).1 = (Q (none, b)).1 →
      circleGap (Q (none, b)).2 (Q (none, !b)).2 <
        circleGap (Q (none, b)).2 (Q (Prod.map some id y)).2

/-- The time `τ` has two crossings more than `σ`, with the free mark and of opposite signs, whose
visits follow each other on both strands, each strand keeping its height. -/
def IsBigonStep : Prop :=
  ∃ (C : Type) (Q : (C ⊕ Bool) × Bool → Fin F.numComponents × ℝ)
    (P : C × Bool → Fin F.numComponents × ℝ) (β k : Bool),
    (F.link hτ).IsCrossingList Q ∧ (F.link hσ).IsCrossingList P ∧
    F.Carries μ σ τ P Q Sum.inl (Prod.map Sum.inl id) ∧
    ¬ (0 < F.cross τ (Q (.inr false, true)) (Q (.inr false, false)) ↔
        0 < F.cross τ (Q (.inr true, true)) (Q (.inr true, false))) ∧
    (∀ j, μ (Q (.inr j, false)) = free) ∧
    IsNextVisit Q (.inr false, β) (.inr true, β) ∧
    IsNextVisit Q (.inr k, !β) (.inr (!k), !β)

/-- At the crossings `c₁`, `c₂` and `c₃`, whose lower branches have the free mark, three strands
bound a triangle, and from `τ` to `σ` the two visits on each of them change places. -/
def IsTriangleStep : Prop :=
  ∃ (C : Type) (_ : DecidableEq C) (P P' : C × Bool → Fin F.numComponents × ℝ) (c₁ c₂ c₃ : C),
    (F.link hτ).IsCrossingList P ∧ (F.link hσ).IsCrossingList P' ∧
    F.Carries μ τ σ P P' id (LinkDiagram.triangleVisits c₁ c₂ c₃) ∧
    (c₁ ≠ c₂ ∧ c₂ ≠ c₃ ∧ c₁ ≠ c₃) ∧ (∀ x, (P' x).1 = (P x).1) ∧
    (∀ x, LinkDiagram.triangleVisits c₁ c₂ c₃ x ≠ x →
      (P x).2 < (P (LinkDiagram.triangleVisits c₁ c₂ c₃ x)).2 →
        IsNextVisit P x (LinkDiagram.triangleVisits c₁ c₂ c₃ x)) ∧
    decide ((P (c₁, false)).2 < (P (c₃, true)).2) =
      ((decide ((P (c₁, true)).2 < (P (c₂, true)).2) ==
        decide (0 < F.cross τ (P (c₂, true)) (P (c₂, false)))) ==
          decide (0 < F.cross τ (P (c₃, true)) (P (c₃, false)))) ∧
    decide ((P (c₂, false)).2 < (P (c₃, false)).2) =
      (decide ((P (c₁, true)).2 < (P (c₂, true)).2) ==
        (decide (0 < F.cross τ (P (c₁, true)) (P (c₁, false))) ==
          decide (0 < F.cross τ (P (c₃, true)) (P (c₃, false))))) ∧
    μ (P (c₁, false)) = free ∧ μ (P (c₂, false)) = free ∧ μ (P (c₃, false)) = free

/-- A step from the time `τ` to the time `σ`, both in general position. -/
def Step (τ σ : ℝ) : Prop :=
  ∃ (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1), (F.link hτ).IsGeneric ∧
    (F.link hσ).IsGeneric ∧ (F.IsSameStep μ hτ hσ ∨ F.IsLoopStep μ free hτ hσ ∨
      F.IsBigonStep μ free hτ hσ ∨ F.IsTriangleStep μ free hτ hσ)

/-- Near `τ₀` the links at all other times are in general position, and any two such times are
joined by steps. -/
def IsJoinedAt (τ₀ : ℝ) : Prop :=
  ∃ U ∈ nhds τ₀, (∀ τ ∈ U, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, τ ≠ τ₀ → (F.link hτ).IsGeneric) ∧
    ∀ τ ∈ U, ∀ σ ∈ U, ∀ (hτ : τ ∈ Icc (0 : ℝ) 1) (hσ : σ ∈ Icc (0 : ℝ) 1),
      (F.link hτ).IsGeneric → (F.link hσ).IsGeneric → Relation.EqvGen (F.Step μ free) τ σ

variable {F μ free}

/-- Two different times joined by steps are times of general position. -/
theorem eq_or_isGeneric_of_eqvGen (h : Relation.EqvGen (F.Step μ free) τ σ) :
    τ = σ ∨ (∃ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric) ∧
      ∃ hσ : σ ∈ Icc (0 : ℝ) 1, (F.link hσ).IsGeneric := by
  induction h with
  | rel _ _ h => exact Or.inr ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2.1⟩
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ _ _ _ i j =>
    rcases i with rfl | i
    · exact j
    · exact Or.inr ⟨i.1, j.elim (fun e => e ▸ i.2) And.right⟩

end Canon.CurveFamily
