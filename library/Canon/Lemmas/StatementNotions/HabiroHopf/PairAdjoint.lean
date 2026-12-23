/-
The adjoint action of the pairs over a group.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.Hopf

/-!
# The adjoint action of the pairs over a group

In the Hopf algebra of pairs over a group a pair `(h, g)` acts on the pairs of degree `h`, through
conjugation by `g`.

* `StatementNotions.pairAdjoint_rel`.
-/

open CategoryTheory MonoidalCategory CategoryTheory.CrossedSetRel

namespace StatementNotions

variable {G : Type} [Group G]

/-- The adjoint action of `(h, g)` conjugates by `g` the pairs of degree `h`. -/
theorem pairAdjoint_rel (p : (pairs G ⊗ pairs G).carrier) (q : (pairs G).carrier) :
    (pairComul ▷ pairs G ≫ (α_ (pairs G) (pairs G) (pairs G)).hom ≫
        pairs G ◁ (β_ (pairs G) (pairs G)).hom ≫ (α_ (pairs G) (pairs G) (pairs G)).inv ≫
        (pairMul ⊗ₘ pairAntipode) ≫ pairMul).rel p q ↔
      p.1.1 = p.2.2 * p.2.1 * p.2.2⁻¹ * p.2.1⁻¹ ∧
        q.1 = p.1.2 * p.2.1 * p.1.2⁻¹ ∧ q.2 = p.1.2 * p.2.2 * p.1.2⁻¹ := by
  obtain ⟨⟨a, b⟩, c, d⟩ := p
  obtain ⟨e, f⟩ := q
  simp [smul_pairs, CrossedSetRel.commutator]
  constructor
  · rintro ⟨x, h₁, h₂, rfl, rfl⟩
    obtain rfl : c = x⁻¹ := by
      have := congrArg (fun z => (b * x * b⁻¹ * x⁻¹)⁻¹ * z * (b * x * b⁻¹ * x⁻¹)) h₂
      group at this
      exact this.trans (by group)
    have := congrArg (fun z => (b * x * b⁻¹ * x⁻¹)⁻¹ * z * (b * x * b⁻¹ * x⁻¹) * x) h₁
    group at this
    refine ⟨?_, ?_, ?_⟩
    · rw [← this]; group
    · group
    · group
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨c⁻¹, ?_, ?_, ?_, ?_⟩ <;> group

end StatementNotions
