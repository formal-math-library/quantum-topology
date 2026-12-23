/-
A band of a framed link of Euclidean space brought under the other bands by crossing changes.
-/
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Skein.Kauffman.Code

/-!
# Bringing a band under the other bands by crossing changes

In a diagram of a link, a component passes under all the other components after the change of
the finitely many crossings at which it passes over another component.  So a quantity of the
families of bands of `ℝ³` which does not change when a crossing of the band `i₀` over another
band is changed has, on every family of bands, the value that it has on a family whose band `i₀`
passes under all the other bands in some diagram.

## Main definitions and results

* `Diagram.PlaneDiagram.overOtherCrossings`: the crossings of a diagram at which a given component
  passes over another component.
* `Diagram.PlaneDiagram.overOtherCrossings_switch_singleton`: the change of one of these crossings
  removes it from the set.
* `Skein.KauffmanSphere.exists_isDiagramOf_under_of_crossingChange`: the induction on the number
  of these crossings.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Diagram

variable {n : ℕ}

/-- Parameters of two different circles are not the same point. -/
theorem not_sameParam_of_ne {i j : Fin n} (h : i ≠ j) (s t : ℝ) : ¬ SameParam i j s t :=
  fun hs => h hs.1

namespace PlaneDiagram

/-- The crossings of the diagram `D` at which the component `i₀` passes over another
component. -/
def overOtherCrossings (D : PlaneDiagram n) (i₀ : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ (j : Fin n) (θ θ' : ℝ), j ≠ i₀ ∧ D i₀ θ = p ∧ D j θ' = p ∧ D.IsOver i₀ θ}

/-- A crossing at which a component passes over another one is a crossing. -/
theorem overOtherCrossings_subset_crossings (D : PlaneDiagram n) (i₀ : Fin n) :
    D.overOtherCrossings i₀ ⊆ D.crossings := by
  rintro p ⟨j, θ, θ', hj, h1, h2, -⟩
  exact ⟨i₀, j, θ, θ', h1, h2, not_sameParam_of_ne hj.symm θ θ'⟩

/-- A component passes over other components at finitely many crossings only. -/
theorem finite_overOtherCrossings (D : PlaneDiagram n) (i₀ : Fin n) :
    (D.overOtherCrossings i₀).Finite :=
  D.finite_crossings.subset (D.overOtherCrossings_subset_crossings i₀)

/-- A component passes over another component at no crossing exactly when each of its branches
through a crossing with another component is the lower one. -/
theorem overOtherCrossings_eq_empty_iff (D : PlaneDiagram n) (i₀ : Fin n) :
    D.overOtherCrossings i₀ = ∅ ↔
      ∀ (j : Fin n) (θ θ' : ℝ), j ≠ i₀ → D i₀ θ = D j θ' → ¬ D.IsOver i₀ θ := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · intro h j θ θ' hj hx ho
    exact h (D i₀ θ) ⟨j, θ, θ', hj, rfl, hx.symm, ho⟩
  · rintro h p ⟨j, θ, θ', hj, h1, h2, ho⟩
    exact h j θ θ' hj (h1.trans h2.symm) ho

/-- At a crossing with another component, a component passes over at every one of its
parameters over the crossing, or at none. -/
theorem isOver_iff_of_apply_eq (D : PlaneDiagram n) {i₀ j : Fin n} (hj : j ≠ i₀) {θ θ' θ₁ : ℝ}
    (h : D i₀ θ = D j θ') (h₁ : D i₀ θ₁ = D i₀ θ) : D.IsOver i₀ θ₁ ↔ D.IsOver i₀ θ := by
  rcases D.sameParam_or_sameParam h h₁ (not_sameParam_of_ne hj.symm θ θ') with h2 | h2
  · exact D.over_iff_of_sameParam h2
  · exact absurd h2.1 hj.symm

/-- The change of a crossing at which the component `i₀` passes over another component removes
this crossing from the set of these crossings, and nothing else. -/
theorem overOtherCrossings_switch_singleton (D : PlaneDiagram n) {i₀ : Fin n}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.overOtherCrossings i₀) :
    (D.switch {p}).overOtherCrossings i₀ = D.overOtherCrossings i₀ \ {p} := by
  obtain ⟨j₁, θ₁, θ₁', hj₁, h1, h1', ho₁⟩ := hp
  ext q
  constructor
  · rintro ⟨j, θ, θ', hj, h2, h2', ho⟩
    rw [switch_apply] at h2 h2'
    have hqp : q ≠ p := by
      rintro rfl
      have hx : D i₀ θ = D j θ' := h2.trans h2'.symm
      have hm : D i₀ θ ∈ ({q} : Set (EuclideanSpace ℝ (Fin 2))) := h2
      have hu := (D.switch_isOver_of_mem hx (not_sameParam_of_ne hj.symm θ θ') hm).1 ho
      exact hu ((D.isOver_iff_of_apply_eq hj₁ (h1.trans h1'.symm) (h2.trans h1.symm)).2 ho₁)
    have hm : D i₀ θ ∉ ({p} : Set (EuclideanSpace ℝ (Fin 2))) := fun h => hqp (h2.symm.trans h)
    exact ⟨⟨j, θ, θ', hj, h2, h2', (D.switch_isOver_of_notMem hm).1 ho⟩, hqp⟩
  · rintro ⟨⟨j, θ, θ', hj, h2, h2', ho⟩, hqp⟩
    have hm : D i₀ θ ∉ ({p} : Set (EuclideanSpace ℝ (Fin 2))) := fun h => hqp (h2.symm.trans h)
    exact ⟨j, θ, θ', hj, h2, h2', (D.switch_isOver_of_notMem hm).2 ho⟩

/-- The overcrossings of the diagram with the crossing at `D i₁ θ₁` changed, when this point is
a crossing of `D`: the branches through this point are exchanged, the others are kept. -/
theorem switch_singleton_isOver_iff (D : PlaneDiagram n) {i₁ i₂ : Fin n} {θ₁ θ₂ : ℝ}
    (hx : D i₁ θ₁ = D i₂ θ₂) (hne : ¬ SameParam i₁ i₂ θ₁ θ₂) (i : Fin n) (t : ℝ) :
    (D.switch {D i₁ θ₁}).IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D i₁ θ₁) := by
  rw [switch_isOver_iff]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    by_cases ho : D.IsOver i t
    · exact D.apply_mem_crossings_iff.2 (D.isOver_crossing ho)
    · have hp : D i t = D i₁ θ₁ := not_not.1 fun hq => ho (h.2 hq)
      rw [hp]
      exact D.mem_crossings hx hne

end PlaneDiagram

end Diagram

namespace Skein

namespace KauffmanSphere

open Diagram

/-- **A band brought under the other bands.**  Let `T` be a quantity of the families of `n` bands
of `ℝ³` which does not change when a crossing of the band `i₀` over another band is changed: for
a diagram `D` of the cores of the bands `b` and the diagram `D'` with the same curves and one
crossing of the component `i₀` over another component changed, some family of bands whose cores
have the diagram `D'` has the same value of `T` as `b`.  Then every family of bands has the same
value of `T` as a family of bands whose cores have a diagram in which the component `i₀` passes
under all the other components. -/
theorem exists_isDiagramOf_under_of_crossingChange {X : Type*} {n : ℕ} (i₀ : Fin n)
    (T : (Fin n → ℝ × ℝ → E3) → X)
    (hT : ∀ (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b) (D D' : PlaneDiagram n),
      D.IsDiagramOf (coreLink b hb) → ∀ (i₂ : Fin n) (θ₁ θ₂ : ℝ), i₀ ≠ i₂ →
      D i₀ θ₁ = D i₂ θ₂ → D.IsOver i₀ θ₁ → (∀ i t, D' i t = D i t) →
      (∀ i t, D'.IsOver i t ↔ (D.IsOver i t ↔ D i t ≠ D i₀ θ₁)) →
      ∃ (bm : Fin n → ℝ × ℝ → E3) (hbm : IsBandFamily 𝓘(ℝ, E3) bm),
        D'.IsDiagramOf (coreLink bm hbm) ∧ T b = T bm)
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b) :
    ∃ (bm : Fin n → ℝ × ℝ → E3) (hbm : IsBandFamily 𝓘(ℝ, E3) bm) (D : PlaneDiagram n),
      D.IsDiagramOf (coreLink bm hbm) ∧
      (∀ (j : Fin n) (θ θ' : ℝ), j ≠ i₀ → D i₀ θ = D j θ' → ¬ D.IsOver i₀ θ) ∧ T b = T bm := by
  obtain ⟨D₀, hD₀⟩ := (coreLink b hb).exists_isDiagramOf
  -- induction on the number of crossings at which the component `i₀` passes over another one
  have key : ∀ (k : ℕ) (b : Fin n → ℝ × ℝ → E3) (hb : IsBandFamily 𝓘(ℝ, E3) b)
      (D : PlaneDiagram n), D.IsDiagramOf (coreLink b hb) → (D.overOtherCrossings i₀).ncard = k →
      ∃ (bm : Fin n → ℝ × ℝ → E3) (hbm : IsBandFamily 𝓘(ℝ, E3) bm) (D : PlaneDiagram n),
        D.IsDiagramOf (coreLink bm hbm) ∧
        (∀ (j : Fin n) (θ θ' : ℝ), j ≠ i₀ → D i₀ θ = D j θ' → ¬ D.IsOver i₀ θ) ∧
        T b = T bm := by
    intro k
    induction k with
    | zero =>
      intro b hb D hD hk
      exact ⟨b, hb, D, hD, (D.overOtherCrossings_eq_empty_iff i₀).1
        ((ncard_eq_zero (D.finite_overOtherCrossings i₀)).1 hk), rfl⟩
    | succ k ih =>
      intro b hb D hD hk
      have hne : (D.overOtherCrossings i₀).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        rw [h, ncard_empty] at hk
        exact absurd hk (Nat.succ_ne_zero k).symm
      obtain ⟨p, hp⟩ := hne
      obtain ⟨i₂, θ₁, θ₂, hi₂, h1, h2, ho⟩ := id hp
      subst h1
      have hx : D i₀ θ₁ = D i₂ θ₂ := h2.symm
      obtain ⟨bm, hbm, hDm, hTm⟩ := hT b hb D (D.switch {D i₀ θ₁}) hD i₂ θ₁ θ₂ hi₂.symm hx ho
        (fun _ _ => rfl)
        (D.switch_singleton_isOver_iff hx (not_sameParam_of_ne hi₂.symm θ₁ θ₂))
      have hcard : ((D.switch {D i₀ θ₁}).overOtherCrossings i₀).ncard = k := by
        rw [D.overOtherCrossings_switch_singleton hp, ncard_sdiff_singleton_of_mem hp, hk,
          Nat.add_sub_cancel]
      obtain ⟨b', hb', D', hD', hun, hT'⟩ := ih bm hbm _ hDm hcard
      exact ⟨b', hb', D', hD', hun, hTm.trans hT'⟩
  exact key _ b hb D₀ hD₀ rfl

end KauffmanSphere

end Skein
