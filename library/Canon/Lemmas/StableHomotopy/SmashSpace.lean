import Canon.AlgebraicTopology.StableHomotopy.Smash

/-!
# Points of the smash product of a spectrum with a space

Two points of `X_n × Z` have the same class in `X_n ∧ (Z/A)` exactly when they are equal or both
lie in the collapsed subspace `{base} × Z ∪ X_n × A`.
-/

universe u v

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u}) (Z : Type v) [TopologicalSpace Z] (A : Set Z)

omit [TopologicalSpace Z] in
/-- Two points of `X_n × Z` have the same class in `X_n ∧ (Z/A)` exactly when they are equal or
both are collapsed. -/
theorem smashSpace_mk_eq_mk_iff (n : ℕ) (p q : X.space n × Z) :
    (Quot.mk _ p : X.SmashSpace Z A n) = Quot.mk _ q ↔
      p = q ∨ (X.IsCollapsed Z A n p ∧ X.IsCollapsed Z A n q) := by
  constructor
  · intro h
    have hf : ∀ a b : X.space n × Z, (X.IsCollapsed Z A n a ∧ X.IsCollapsed Z A n b) →
        (p = a ∨ (X.IsCollapsed Z A n p ∧ X.IsCollapsed Z A n a)) =
          (p = b ∨ (X.IsCollapsed Z A n p ∧ X.IsCollapsed Z A n b)) := by
      intro a b hab
      refine propext ⟨?_, ?_⟩
      · rintro (rfl | ⟨hp, -⟩)
        · exact Or.inr ⟨hab.1, hab.2⟩
        · exact Or.inr ⟨hp, hab.2⟩
      · rintro (rfl | ⟨hp, -⟩)
        · exact Or.inr ⟨hab.2, hab.1⟩
        · exact Or.inr ⟨hp, hab.1⟩
    have key := congrArg (Quot.lift (fun a : X.space n × Z =>
      p = a ∨ (X.IsCollapsed Z A n p ∧ X.IsCollapsed Z A n a)) hf) h
    exact key.mp (Or.inl rfl)
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact Quot.sound ⟨hp, hq⟩

omit [TopologicalSpace Z] in
/-- The class in `X_n ∧ (Z/A)` of a point that is not collapsed determines the point. -/
theorem smashSpace_mk_injective_of_not_isCollapsed (n : ℕ) {p q : X.space n × Z}
    (hp : ¬ X.IsCollapsed Z A n p) (h : (Quot.mk _ p : X.SmashSpace Z A n) = Quot.mk _ q) :
    p = q :=
  ((X.smashSpace_mk_eq_mk_iff Z A n p q).1 h).resolve_right fun hpq => hp hpq.1

end SequentialSpectrum
