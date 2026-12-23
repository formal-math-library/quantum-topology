import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Maps that are constant on a non-empty open set

A map from an integral scheme to any scheme is constant with value a rational point if it is so on
a non-empty open set.

## Main results

* `StatementNotions.eq_comp_of_constant_on_open`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace StatementNotions

/-- A map from an integral scheme over a field is constant with value a rational point if its
restriction to a non-empty open set is. -/
theorem eq_comp_of_constant_on_open {k : Type u} [Field k] {S N U : Scheme.{u}} [IsIntegral S]
    (s : S ⟶ Spec (CommRingCat.of k)) (r : S ⟶ N) (c : Spec (CommRingCat.of k) ⟶ N) (j : U ⟶ S)
    [IsOpenImmersion j] [Nonempty U] (h : j ≫ r = j ≫ s ≫ c) : r = s ≫ c := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := N) (x := r x)
    (U := ⊤) trivial
  refine ⟨r ⁻¹ᵁ V, hx, ?_⟩
  have hd : Dense (Set.range j) := j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)
  obtain ⟨-, hy, y, rfl⟩ := hd.inter_open_nonempty _ (r ⁻¹ᵁ V).isOpen ⟨x, hx⟩
  have hc : ∀ p, c p ∈ V := fun p => by
    have e : r (j y) = c (s (j y)) := by
      simpa using congr(($h) y)
    rw [Subsingleton.elim p (s (j y)), ← e]
    exact hy
  have : IsAffine V := hV
  let W := r ⁻¹ᵁ V
  have h₁ : Set.range (W.ι ≫ r) ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact p.2
  have h₂ : Set.range (W.ι ≫ s ≫ c) ⊆ Set.range V.ι := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hc _
  have : Nonempty (j ⁻¹ᵁ W) := ⟨⟨y, hy⟩⟩
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have : IsIntegral W := isIntegral_of_isOpenImmersion W.ι
  have : IsDominant (j ∣_ W) :=
    ⟨(j ∣_ W).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have e : IsOpenImmersion.lift V.ι (W.ι ≫ r) h₁ = IsOpenImmersion.lift V.ι (W.ι ≫ s ≫ c) h₂ := by
    refine ext_of_isDominant (j ∣_ W) ?_
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, morphismRestrict_ι_assoc, morphismRestrict_ι_assoc, h]
  rw [← IsOpenImmersion.lift_fac V.ι (W.ι ≫ r) h₁, e, IsOpenImmersion.lift_fac]

end StatementNotions
