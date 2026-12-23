import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInvariant

/-!
# The objects `IC_l` of the Satake category exist

From a level of `t^l` on there is an `IC_l` in every level, each an object of the Satake category,
and the direct image of one is isomorphic to the next, so they form an object of the category.

## Main results

* `MatrixRealisation.exists_isIntersectionCohomologySystem`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {l : X →+ ℤ}

include hG

/-- When `t^l` has level `N` there is an object `IC_l` stable from level `N` on. -/
theorem exists_isIntersectionCohomology_stableFrom (hl : P.IsDominant l) {N : ℕ}
    (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ A : ρ.SatakeCategory P, StableSystem.start A.obj ≤ N ∧
      ∀ n, N ≤ n → ρ.IsIntersectionCohomology P n l (StableSystem.obj A.obj n) := by
  choose M hM using fun n => show ∃ M : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient n k)),
      N ≤ n → ρ.IsIntersectionCohomology P n l M from by
    by_cases h : N ≤ n
    · obtain ⟨M, hM⟩ := ρ.exists_isIntersectionCohomology hG P hl (hb.mono h)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨structureModule _, fun h' => absurd h' h⟩
  let A : StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k) :=
    { obj := M
      start := N
      iso := fun n hn => Classical.choice
        (IsIntersectionCohomology.nonempty_iso hG P ρ hl
          (IsIntersectionCohomology.pushforwardDModule hG P ρ (hM n hn))
          (hM (n + 1) (by omega))) }
  exact ⟨⟨A, N, fun n hn => IsIntersectionCohomology.isSatakeModule hG P ρ hl (hM n hn)⟩,
    le_rfl, hM⟩

/-- **For `l` dominant there is an object `IC_l` of the Satake category.** -/
theorem exists_isIntersectionCohomologySystem (hl : P.IsDominant l) :
    ∃ A : ρ.SatakeCategory P, ρ.IsIntersectionCohomologySystem P l A := by
  obtain ⟨N, hN⟩ := ρ.exists_isBounded (P.loopPoint l)
  obtain ⟨A, -, hA⟩ := ρ.exists_isIntersectionCohomology_stableFrom hG P hl hN
  exact ⟨A, N, hA⟩

end SatakePackage.LanglandsStatement.MatrixRealisation

end
