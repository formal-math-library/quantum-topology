import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# Composing restrictions of families with fields

Restricting twice is restricting along the composite, and reindexing is a restriction, for families
of bordisms with fields.
-/

open CategoryTheory Set

namespace Canon.Bordism.StructuredFamily

variable {n m : ℕ} {D : FieldType n} {k k' k'' : Fin n → ℕ} {a b c : SimplexCategory}

/-- Restrictions along equal maps to equal grids are equal. -/
theorem restrict_congr (σ : StructuredFamily (fieldStructure D) m k b)
    {d d' : C(TopologicalSimplex a.len, TopologicalSimplex b.len)} {J J' : IntervalGrid k' a.len}
    (hd : d = d') (hJ : J = J') (h : J.Refines σ.family.intervals d)
    (h' : J'.Refines σ.family.intervals d') : σ.restrict d J h = σ.restrict d' J' h' := by
  subst hd hJ
  rfl

/-- Restricting twice is restricting along the composite. -/
theorem restrict_restrict (σ : StructuredFamily (fieldStructure D) m k c)
    {d : C(TopologicalSimplex b.len, TopologicalSimplex c.len)} {J : IntervalGrid k' b.len}
    (h : J.Refines σ.family.intervals d)
    {e : C(TopologicalSimplex a.len, TopologicalSimplex b.len)} {K : IntervalGrid k'' a.len}
    (h' : K.Refines J e) :
    (σ.restrict d J h).restrict e K h' = σ.restrict (d.comp e) K (h'.trans h) :=
  eq_of_value_eq (BordismFamily.restrict_restrict h h') fun _ _ _ ↦ rfl

/-- Reindexing the intervals and the parameter is a restriction. -/
theorem reindex_eq_restrict (σ : StructuredFamily (fieldStructure D) m k b)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    σ.reindex some g f = σ.restrict (TopologicalSimplex.map f) (σ.family.intervals.reindex g f)
      (σ.family.intervals.refines_reindex g f) :=
  eq_of_value_eq (BordismFamily.reindex_eq_restrict σ.family g f) fun _ _ _ ↦ rfl

/-- Reindexing a restriction is a restriction. -/
theorem restrict_reindex (σ : StructuredFamily (fieldStructure D) m k c)
    (d : C(TopologicalSimplex b.len, TopologicalSimplex c.len)) (J : IntervalGrid k' b.len)
    (h : J.Refines σ.family.intervals d) (g : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) (f : a ⟶ b) :
    (σ.restrict d J h).reindex some g f = σ.restrict (d.comp (TopologicalSimplex.map f))
      (J.reindex g f) ((J.refines_reindex g f).trans h) :=
  (reindex_eq_restrict _ g f).trans (σ.restrict_restrict h (J.refines_reindex g f))

end Canon.Bordism.StructuredFamily
