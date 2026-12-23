/-
Change of coefficients commutes with gluing and closing chord diagrams on strands.
-/
import Canon.Lemmas.ChordDiagram.CoeffChange
import Canon.Lemmas.StrandChord.BaseChange
import Canon.Lemmas.StrandChord.Closures
import Canon.Lemmas.StrandChord.GlueLinear

/-!
# Change of coefficients and closures

Gluing strands and closing them to circles are given on the classes of diagrams by formulas with
integer coefficients, so they commute with every change of coefficients.

## Main statements

* `StrandChord.ChordAlgebra.baseChange_glue`, `StrandChord.CompletedChordAlgebra.baseChange_glue`.
* `StrandChord.ChordAlgebra.mapCoeff_closures`.
-/

namespace StrandChord

open ChordDiagram

variable {R S : Type*} [CommRing R] [CommRing S] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The change of coefficients commutes with gluing. -/
theorem ChordAlgebra.baseChange_glue (f : R →+* S) (p : ι → κ × ℕ) (r : ι → Bool)
    (x : ChordAlgebra R ι) :
    baseChange f (ChordAlgebra.glue R p r x) = ChordAlgebra.glue S p r (baseChange f x) := by
  by_cases hp : Function.Injective p
  · induction x using induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_of c D =>
      rw [map_smul, baseChange_smul, glue_of R hp, map_zsmul, baseChange_of, baseChange_smul_of,
        map_smul, glue_of S hp]
  · unfold ChordAlgebra.glue
    rw [dif_neg hp, dif_neg hp, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- The change of coefficients of the completed algebras commutes with gluing. -/
theorem CompletedChordAlgebra.baseChange_glue (f : R →+* S) (p : ι → κ × ℕ) (r : ι → Bool)
    (x : CompletedChordAlgebra R ι) :
    baseChange f (CompletedChordAlgebra.glue R p r x) =
      CompletedChordAlgebra.glue S p r (baseChange f x) := by
  apply GradedCompletion.ext
  intro d
  rw [component_baseChange, component_glue, component_glue, component_baseChange,
    ChordAlgebra.baseChange_glue]

/-- The change of coefficients commutes with closing strands to circles. -/
theorem ChordAlgebra.mapCoeff_closures {k : ℕ} (f : R →+* S) (comp : ι → Fin k)
    (o : Fin k → List ι) (x : ChordAlgebra R ι) :
    Space.mapCoeff f (ChordAlgebra.closures R comp o x) =
      ChordAlgebra.closures S comp o (baseChange f x) := by
  by_cases ho : ∀ s, s ∈ o (comp s)
  · induction x using induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul_of c D =>
      rw [map_smul, Space.mapCoeff_smul, closures_of R ho, baseChange_smul_of, map_smul,
        closures_of S ho]
      congr 1
      exact Space.mapCoeff_ofWords f _
  · unfold ChordAlgebra.closures
    rw [dif_neg ho, dif_neg ho, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end StrandChord
