import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellIntersectionCohomology

/-!
# Strata for the exactness of convolution

Every point of a bounded loop lies in the Schubert cell of one dominant `ν` among finitely many,
of dimension at most `⟨2ρ, ν⟩`; over it the pairs `(g, g h)` with `g` in `Gr^l` and `h` in `Gr^m`
have first components in a locally closed piece of dimension `d` with
`⟨2ρ, ν⟩ + 2 d ≤ ⟨2ρ, l + m⟩`.

## Main results

* `LanglandsSatake.exists_stratum`: the stratum of a point.
* `LanglandsSatake.finite_strata`: there are finitely many.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

open LanglandsStatement (MatrixRealisation)

universe u

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  (hG : HopfAlgebra.IsReductive k H) (ρ : MatrixRealisation k H) {M : ℕ}

include hG

/-- A dominant cocharacter pairs with `2ρ` to a natural number. -/
theorem exists_nat_twoRho {ν : X →+ ℤ} (hν : P.IsDominant ν) : ∃ δ : ℕ, (δ : ℤ) = ν P.twoRho := by
  obtain ⟨d, hd, -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hG ν hν).2
    (subset_closure ⟨1, by simp [HopfAlgebra.BorelTorus.grassmannianPoint]⟩)
  exact ⟨d, by rw [AddMonoidHom.add_apply] at hd; omega⟩

/-- **The stratum of a point.** The point of a bounded loop lies in the cell of a dominant `ν` of
that level, whose closure has dimension at most `⟨2ρ, ν⟩`. -/
theorem exists_stratum {γ : LoopGroup k H k} (hγ : ρ.IsBounded M γ) :
    ∃ (ν : X →+ ℤ) (δ : ℕ), P.IsDominant ν ∧ ρ.IsBounded M (P.loopPoint ν) ∧
      (δ : ℤ) = ν P.twoRho ∧ loopQuotientPoint k H (CommAlgCat.of k k) γ ∈ P.arcOrbit ν ∧
      ρ.loopClosedPoint M γ ∈ ρ.schubertCell P M ν ∧
      topologicalKrullDim ↥(closure (ρ.schubertCell P M ν)) ≤ δ := by
  obtain ⟨ν, ⟨hν, hmem⟩, -⟩ :=
    P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) γ)
  obtain ⟨δ, hδ⟩ := exists_nat_twoRho P hG hν
  have hne : (ρ.schubertPoints P M ν).Nonempty := ⟨_, γ, ⟨hγ, hmem⟩, rfl⟩
  exact ⟨ν, δ, hν, (ρ.schubertPoints_nonempty_iff P).1 hne, hδ, hmem,
    ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨γ, ⟨hγ, hmem⟩, rfl⟩).1,
    topologicalKrullDim_closure_schubertCell_le P hG ρ hν hne hδ⟩

/-- Only finitely many strata have a point of a given level. -/
theorem finite_strata :
    {ν : X →+ ℤ | P.IsDominant ν ∧ ρ.IsBounded M (P.loopPoint ν)}.Finite :=
  (ρ.finite_setOf_isBounded_loopPoint hG P (N := M)).subset fun _ h => h.2

end SatakePackage.LanglandsSatake

end
