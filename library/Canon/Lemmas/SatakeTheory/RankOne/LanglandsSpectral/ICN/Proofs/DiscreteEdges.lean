import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteFibres
import Canon.Lemmas.DerivedGeometry.Postnikov.DiscreteModels
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.Postnikov.DiscreteClasses

/-!
# Discrete dg algebras and ordinary algebras

The animated algebra of a dg algebra in degree zero is joined by an invertible edge to the
discrete animated algebra of an ordinary algebra.

## Main results

* `LanglandsSpectral.exists_invertible_discreteEdge`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat CommDGAlgCat DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The animated algebra of a dg algebra in degree zero is that of an ordinary algebra. -/
theorem exists_invertible_discreteEdge {B : CommDGAlgCat.{u} k}
    (hB : ∀ i ≠ 0, B.obj.deg i = ⊥) :
    ∃ (R : CommAlgCat.{u} k) (j : SSet.Edge (discretePoint R) (resolvedPoint B)),
      InfinityCat.IsInvertibleEdge j := by
  have hmem : ∀ x : B.obj.carrier, x ∈ zeroCycles B := by
    intro x
    have hx : x ∈ B.obj.deg 0 := by
      classical
      rw [← DirectSum.sum_support_decompose B.obj.deg x]
      refine sum_mem fun i _ => ?_
      by_cases hi : i = 0
      · subst hi
        exact Submodule.coe_mem _
      · rw [(Submodule.eq_bot_iff _).1 (hB i hi) _ (Submodule.coe_mem _)]
        exact zero_mem _
    exact ⟨hx, (Submodule.eq_bot_iff _).1 (hB (0 - 1) (by decide)) _ (B.obj.d_mem hx)⟩
  obtain ⟨ψ, -, hψ⟩ := exists_discreteModels k
  obtain ⟨j, hj, -⟩ := hψ (CommAlgCat.of k (zeroCycles B))
    (ofZeroCyclesHom (AlgHom.id k (zeroCycles B))) (fun i hi => hB i hi.ne)
    ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, hmem x⟩, rfl⟩⟩
  exact ⟨_, j, hj⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
