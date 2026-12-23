/-
The solid torus as a smaller solid torus with a collar.
-/
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar

/-!
# A collar of the boundary of the solid torus

The solid torus `D² × S¹` is the union of the solid torus of radius `4/5` and of the collar of
radii between `4/5` and `1`.  So a closed embedding of the solid torus and one of a collar that
agree on the boundary torus make a closed embedding of the solid torus.

## Main results

* `Published3.exists_solidTorus_union`: the embedding made of the two.
-/

open Metric Set Topology unitInterval
open FurtherProofs.GraphManifold Manifold3

noncomputable section

namespace Published3

/-- The points of the solid torus at distance at most `4/5` from the core. -/
def innerTorus (p : closedBall (0 : ℂ) 1 × Circle) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨((4 / 5 : ℝ) : ℂ) * p.1, by
    have := mem_closedBall_zero_iff.1 p.1.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith⟩, p.2)

/-- The points of the solid torus at distance `(4 + t) / 5` from the core, `t` between `0` and
`1`. -/
def outerTorus (q : (Circle × Circle) × I) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨(((4 + q.2) / 5 : ℝ) : ℂ) * q.1.1, by
    have := q.2.2.1
    have := q.2.2.2
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith⟩, q.1.2)

/-- The solid torus is a smaller solid torus with a collar. -/
theorem isGluedAlong_innerTorus_outerTorus :
    IsGluedAlong innerTorus outerTorus torusToSolidTorus fun x => (x, 0) := by
  have hpos : ∀ t : I, (0 : ℝ) < (4 + t) / 5 := fun t => by linarith [t.2.1]
  refine ⟨Continuous.isClosedEmbedding (by unfold innerTorus; fun_prop) fun p q h => ?_,
    Continuous.isClosedEmbedding (by unfold outerTorus; fun_prop) fun p q h => ?_,
    eq_univ_of_forall fun p => ?_, fun p q => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val h1))) h2
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨h3, h4⟩ := eq_of_mul_circle_eq (hpos _) (hpos _).le (congrArg Subtype.val h1)
    exact Prod.ext (Prod.ext h4 h2) (Subtype.ext (by linarith))
  · obtain ⟨u, hu⟩ := exists_circle_mul (p.1 : ℂ)
    have h1 := mem_closedBall_zero_iff.1 p.1.2
    rcases le_total ‖(p.1 : ℂ)‖ (4 / 5) with h | h
    · refine Or.inl ⟨(⟨((5 / 4 : ℝ) : ℂ) * p.1, ?_⟩, p.2), Prod.ext (Subtype.ext ?_) rfl⟩
      · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
        linarith
      · simp only [innerTorus]
        push_cast
        ring
    · refine Or.inr ⟨((u, p.2), ⟨5 * ‖(p.1 : ℂ)‖ - 4, by linarith, by linarith⟩),
        Prod.ext (Subtype.ext ?_) rfl⟩
      conv_rhs => rw [hu]
      simp only [outerTorus]
      push_cast
      ring
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨u, hu⟩ := exists_circle_mul (p.1 : ℂ)
    have h3 : (((4 + q.2) / 5 : ℝ) : ℂ) * q.1.1 = ((4 / 5 * ‖(p.1 : ℂ)‖ : ℝ) : ℂ) * u := by
      refine (congrArg Subtype.val h1).symm.trans ?_
      simp only [innerTorus]
      conv_lhs => rw [hu]
      push_cast
      ring
    obtain ⟨h4, h5⟩ := eq_of_mul_circle_eq (hpos _) (by positivity) h3
    have h6 := mem_closedBall_zero_iff.1 p.1.2
    have h7 := q.2.2.1
    have h8 : ‖(p.1 : ℂ)‖ = 1 := by linarith
    refine ⟨q.1, Prod.ext (Subtype.ext ?_) h2, Prod.ext rfl (Subtype.ext ?_)⟩
    · rw [hu, h8, ← h5, Complex.ofReal_one, one_mul]
      rfl
    · show (q.2 : ℝ) = 0
      linarith
  · rintro ⟨x, rfl, rfl⟩
    exact Prod.ext (Subtype.ext (by simp [innerTorus, outerTorus, torusToSolidTorus,
      SolidTorusExtension.circleToDisc])) rfl

/-- A closed embedding of the solid torus and one of a collar of a torus, which meet in the
boundary torus, make a closed embedding of the solid torus. -/
theorem exists_solidTorus_union {M : Type*} [TopologicalSpace M]
    {f : closedBall (0 : ℂ) 1 × Circle → M} {g : (Circle × Circle) × I → M}
    (hf : IsClosedEmbedding f) (hg : IsClosedEmbedding g)
    (h : ∀ x z, f x = g z ↔ ∃ y, x = torusToSolidTorus y ∧ z = (y, 0)) :
    ∃ e : closedBall (0 : ℂ) 1 × Circle → M, IsClosedEmbedding e ∧
      (∀ x, e (innerTorus x) = f x) ∧ ∀ z, e (outerTorus z) = g z :=
  isGluedAlong_innerTorus_outerTorus.exists_isClosedEmbedding hf hg h

end Published3
