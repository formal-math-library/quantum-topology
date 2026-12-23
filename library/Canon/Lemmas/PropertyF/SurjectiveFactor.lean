import Canon.Lemmas.BraidRep.Basic

/-!
# Homomorphisms with finite image factor through a finite quotient

A homomorphism from a group to a monoid has finite image exactly when it is the composite of a
surjective homomorphism onto a finite group with a homomorphism out of that group.
-/

universe v u

/-- A homomorphism `f` from a group to a monoid has finite range if and only if `f = q ∘ p` for
a surjective homomorphism `p` onto a finite group and a homomorphism `q` out of that group. -/
theorem MonoidHom.finite_range_iff_exists_surjective_factor {G : Type u} {M : Type v} [Group G]
    [Monoid M] (f : G →* M) :
    (Set.range f).Finite ↔ ∃ (K : Type u) (_ : Group K) (_ : Finite K) (p : G →* K)
      (q : K →* M), Function.Surjective p ∧ f = q.comp p := by
  constructor
  · intro h
    obtain ⟨K, hK, hfin, p, q, hf⟩ := (MonoidHom.finite_range_iff_exists_factor f).1 h
    refine ⟨p.range, inferInstance, inferInstance, p.rangeRestrict, q.comp p.range.subtype,
      p.rangeRestrict_surjective, ?_⟩
    rw [hf]
    rfl
  · rintro ⟨K, hK, hfin, p, q, -, hf⟩
    exact (MonoidHom.finite_range_iff_exists_factor f).2 ⟨K, hK, hfin, p, q, hf⟩
