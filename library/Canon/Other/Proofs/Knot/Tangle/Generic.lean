import Canon.Other.Proofs.Knot.Tangle.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Plane diagrams of tangles

The plane diagram of a tangle is its projection to the `xz`-plane, when this projection is
generic. We look along the `y`-axis with `x` to the right and `z` upwards, so that the branch
with the smaller `y` is nearer to the eye and passes over. Two diagrams are isotopic when a
continuous family of generic projections joins them.
-/

noncomputable section

namespace Canon

namespace Tangle

variable {n m : ℕ} (T : Tangle n m)

/-- The projection of a component to the `xz`-plane. -/
def shadow (c : T.Component) (t : ℝ) : ℝ × ℝ := (T.curve c t 0, T.curve c t 2)

/-- The parameters of two branches that meet in the projection. -/
def Meets (p q : T.Component × ℝ) : Prop := T.shadow p.1 p.2 = T.shadow q.1 q.2

/-- The branch at `p` lies over the branch at `q`. -/
def IsOver (p q : T.Component × ℝ) : Prop := T.curve p.1 p.2 1 < T.curve q.1 q.2 1

/-- A generic projection: the projected tangle has no cusp, no tangency and no triple point.

-/
structure IsGeneric : Prop where
  immersed : ∀ c, ∀ t ∈ T.domain c, deriv (T.shadow c) t ≠ 0
  double : ∀ p q r : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 →
    r.2 ∈ T.domain r.1 → T.Meets p q → T.Meets p r → p = q ∨ p = r ∨ q = r
  transverse : ∀ p q : T.Component × ℝ, p.2 ∈ T.domain p.1 → q.2 ∈ T.domain q.1 → p ≠ q →
    T.Meets p q →
    (deriv (T.shadow p.1) p.2).1 * (deriv (T.shadow q.1) q.2).2 -
      (deriv (T.shadow p.1) p.2).2 * (deriv (T.shadow q.1) q.2).1 ≠ 0

/-- Isotopy of plane diagrams: the unoriented tangles are the first and the last member of a
continuous one-parameter family of tangles with generic projections.

-/
def IsDiagramIsotopic (T T' : Tangle n m) : Prop :=
  ∃ (F : ℝ → Tangle n m) (a c : ℕ) (ea : ∀ s, Fin a ≃ Fin (F s).numArcs)
    (ec : ∀ s, Fin c ≃ Fin (F s).numCircles),
    (∀ i, ContinuousOn
        (fun p : ℝ × ℝ =>
          ((F p.1).arc (ea p.1 i) p.2, deriv ((F p.1).arc (ea p.1 i)) p.2))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
    (∀ i, ContinuousOn
        (fun p : ℝ × ℝ =>
          ((F p.1).circle (ec p.1 i) p.2, deriv ((F p.1).circle (ec p.1 i)) p.2))
        (Set.Icc 0 1 ×ˢ Set.univ)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (F s).IsGeneric) ∧
    (F 0).image = T.image ∧ (F 1).image = T'.image

lemma isDiagramIsotopic_refl (hT : T.IsGeneric) : T.IsDiagramIsotopic T := by
  refine ⟨fun _ => T, T.numArcs, T.numCircles, fun _ => Equiv.refl _, fun _ => Equiv.refl _,
    fun i => ?_, fun i => ?_, fun _ _ => hT, rfl, rfl⟩
  · exact (((T.contDiff_arc i).continuous.comp continuous_snd).prodMk
      (((T.contDiff_arc i).continuous_deriv (by simp)).comp continuous_snd)).continuousOn
  · exact (((T.contDiff_circle i).continuous.comp continuous_snd).prodMk
      (((T.contDiff_circle i).continuous_deriv (by simp)).comp continuous_snd)).continuousOn

end Tangle

end Canon
