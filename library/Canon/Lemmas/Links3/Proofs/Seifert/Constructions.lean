import Canon.Published3.Seifert.Constructions

/-!
# Constructions with Seifert fibrations

The proofs build Seifert fibrations from local models, and restrict them to complements, by
conditions on the relation "lying on one fibre".  The official constructions speak of the fibres as
sets.  The conditions are the same, and so are the fibrations.

## Main results

* `Published3.Links.SeifertConstructions.ofLocalModels_eq`
* `Published3.Links.SeifertConstructions.restrictCompl_eq`
-/

open Manifold3
open scoped Topology

namespace Published3.Links.SeifertConstructions

variable {M : Type*} [TopologicalSpace M]

/-- Local models around every point are local models around every class. -/
theorem hasLocalModels_iff {r : Setoid M} :
    (∀ x : M, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r.r y x} ∧ (∀ a ∈ N, ∀ b, r.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b)) ↔
      Seifert.HasLocalModels r := by
  constructor
  · rintro h c ⟨x, rfl⟩
    obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := h x
    exact ⟨N, p, q, e, hN, saturated_iff.2 hsat, hpq, hq, Setoid.ext he⟩
  · intro h x
    obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := h _ (r.mem_classes x)
    exact ⟨N, p, q, e, hN, saturated_iff.1 hsat, hpq, hq, Setoid.ext_iff.1 he⟩

/-- **The Seifert fibration with given local models.** -/
theorem ofLocalModels_eq (hM : IsOrientableManifold M) (r : Setoid M)
    (h : ∀ x : M, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r.r y x} ∧ (∀ a ∈ N, ∀ b, r.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (e a) (e b)) :
    SeifertFibration.ofLocalModels hM r h =
      Seifert.ofLocalModels hM r (hasLocalModels_iff.1 h) :=
  rfl

/-- **The restriction of a Seifert fibration to the complement of fibres.**  The condition of the
proofs on the set that is removed says that it is vertical, a union of fibres. -/
theorem restrictCompl_eq (S : SeifertFibration M) (A : Set M) (hA : IsClosed A)
    (hS : ∀ a ∈ A, ∀ b, S.fibres.r a b → b ∈ A) :
    S.restrictCompl A hA hS = Seifert.restrictCompl S A hA hS :=
  rfl

end Published3.Links.SeifertConstructions
