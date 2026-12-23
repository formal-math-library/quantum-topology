import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PureSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneHypercohomology

/-!
# The hypercohomology of a point

The stack of the closed braid without strands is a point. A constant sheaf of rank one on it has
hypercohomology in degree zero only.

## Main results

* `WebsterWilliamson.braidStack.isPoint_nil`
* `WebsterWilliamson.Weil.isZero_hypercohomology_point_iff`
-/

open CategoryTheory Limits

namespace WebsterWilliamson

/-- The stack of the closed braid without strands is a point. -/
theorem braidStack.isPoint_nil (k : Type) [Field k] :
    (braidStack ([] : List (Fin (0 - 1) × Bool)) k).IsPoint := fun A _ _ ↦ by
  let w : List (Fin (0 - 1) × Bool) := []
  have : Subsingleton ((braidStack w k).Points A) :=
    inferInstanceAs (Subsingleton (LevelMatrices w A))
  have : Subsingleton ((braidStack w k).Group A) :=
    inferInstanceAs (Subsingleton (Fin 1 × Fin 0 → Aˣ))
  exact ⟨⟨(1 : LevelMatrices w A)⟩, fun x y ↦
    ⟨1, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

namespace Weil

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E]

/-- A constant sheaf of rank one on a point has hypercohomology in degree zero only. -/
theorem isZero_hypercohomology_point_iff (u : (IntegerRing E)ˣ) (j : ℤ) :
    IsZero ((hypercohomology _ F E j).obj
      (stratumSheaf (w := ([] : List (Fin (0 - 1) × Bool))) k F ∅ u)) ↔ j ≠ 0 := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  have hp := braidStack.isPoint_nil k
  obtain ⟨e, -⟩ := exists_hypercohomology_rankOneSheaf_equiv (F := F) (S := braidStack _ k) u j
  refine (Rep.isZero_iff _ _ _).trans (e.toEquiv.subsingleton_congr.trans ⟨?_, fun hj ↦
    hp.subsingleton_maps F ℓ 0 (AlgebraicClosure ℚ_[ℓ]) hj⟩)
  rintro h rfl
  obtain ⟨e⟩ := hp.nonempty_maps_equiv F ℓ 0 (AlgebraicClosure ℚ_[ℓ])
  exact not_subsingleton _ (@Equiv.subsingleton _ _ e.symm.toEquiv h)

end Weil

end WebsterWilliamson
