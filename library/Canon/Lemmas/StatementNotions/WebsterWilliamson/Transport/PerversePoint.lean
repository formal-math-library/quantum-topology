import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerverseStrata
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.TorusPoint

/-!
# The constant sheaf at a point of a torus is perverse

The torus is one stratum, of dimension one. The constant sheaf at a point is not constructible along
this stratum, but its shift satisfies the conditions on the degrees.

## Main result

* `WebsterWilliamson.Weil.isPerverseAlongStrata_pointComplex`
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The constant sheaf at a point of a torus of dimension one is perverse after the shift by one. -/
theorem isPerverseAlongStrata_pointComplex :
    IsPerverseAlongStrata ((pointComplex k F E)⟦(1 : ℤ)⟧) := fun J d hd ↦ by
  have hJ : J.card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun a ↦ a.elim0)
  obtain rfl : d = 1 := by simpa [hJ] using Nat.cast_inj.1 (hd.symm.trans (stratumDim_eq J))
  obtain ⟨i⟩ := nonempty_pointComplex_iso (k := k) (F := F) (E := E)
  let t := Plus.TStructure.t (C := WeilSystem (strand k) F (IntegerRing E))
  have h₁ := t.isLE_of_iso i.symm 0
  have h₂ := t.isGE_of_iso i.symm 0
  exact ⟨t.isLE_shift (pointComplex _ _ _) 0 1 _ (by lia),
    t.isGE_shift (pointComplex _ _ _) 0 1 _ (by lia)⟩

end WebsterWilliamson.Weil
