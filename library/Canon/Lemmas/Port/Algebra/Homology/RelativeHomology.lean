import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-!
# Homology of pairs of subcomplexes

For a sequence of modules with maps lowering the degree by one and two families of submodules `T`
and `S`, the homology of `T` modulo `S`: the elements of `T` with boundary in `S`, modulo the
boundaries of `T` and the elements of `S`. Maps induced by chain maps, the connecting map of a
triple `S ≤ U ≤ T` and its long exact sequence, element by element.
-/

noncomputable section

namespace Port

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {C : ℕ → Type*} [∀ k, AddCommGroup (C k)] [∀ k, Module R (C k)]
  {C' : ℕ → Type*} [∀ k, AddCommGroup (C' k)] [∀ k, Module R' (C' k)]
  (d : ∀ k, C (k + 1) →ₗ[R] C k) (d' : ∀ k, C' (k + 1) →ₗ[R'] C' k)

/-- The elements of `T` whose boundary lies in `S`; in degree zero, all of `T`. -/
def relCycles (T S : ∀ k, Submodule R (C k)) : ∀ k, Submodule R (C k)
  | 0 => T 0
  | k + 1 => T (k + 1) ⊓ (S k).comap (d k)

/-- The boundaries of `T` together with the elements of `S`. -/
def relBoundaries (T S : ∀ k, Submodule R (C k)) (k : ℕ) : Submodule R (C k) :=
  (T (k + 1)).map (d k) ⊔ S k

/-- The homology of `T` modulo `S`. -/
abbrev RelHomology (T S : ∀ k, Submodule R (C k)) (k : ℕ) : Type _ :=
  relCycles d T S k ⧸ (relBoundaries d T S k).submoduleOf (relCycles d T S k)

/-- The class of a cycle of `T` modulo `S`. -/
def relClass (T S : ∀ k, Submodule R (C k)) (k : ℕ) :
    relCycles d T S k →ₗ[R] RelHomology d T S k :=
  Submodule.mkQ _

variable {d d'} {T U S T₂ S₂ : ∀ k, Submodule R (C k)} {k : ℕ}

/-- Every class is that of a cycle. -/
lemma relClass_surjective : Function.Surjective (relClass d T S k) :=
  Submodule.mkQ_surjective _

/-- The class of a cycle vanishes when the cycle is a boundary up to an element of `S`. -/
lemma relClass_eq_zero {z : relCycles d T S k} :
    relClass d T S k z = 0 ↔ ∃ w ∈ T (k + 1), (z : C k) - d k w ∈ S k := by
  rw [relClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.submoduleOf, Submodule.mem_comap, relBoundaries, Submodule.mem_sup,
    Submodule.mem_map, Submodule.subtype_apply]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, s, hs, h⟩
    exact ⟨w, hw, by rw [← h, add_sub_cancel_left]; exact hs⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, hw, rfl⟩, _, h, add_sub_cancel _ _⟩

/-- Two cycles differing by a boundary up to `S` have the same class. -/
lemma relClass_eq {z z' : relCycles d T S k}
    (h : ∃ w ∈ T (k + 1), (z : C k) - z' - d k w ∈ S k) :
    relClass d T S k z = relClass d T S k z' := by
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero]
  simpa using h

end Port
