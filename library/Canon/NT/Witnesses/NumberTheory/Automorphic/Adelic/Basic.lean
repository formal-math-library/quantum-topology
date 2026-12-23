import Canon.NumberTheory.Automorphic.Adelic.Basic
import Mathlib.NumberTheory.Padics.ProperSpace

open scoped RestrictedProduct Topology

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.Adelic.Basic

/-- The places of `ℚ`: `none` is the archimedean place, `some p` the `p`-adic one. -/
abbrev RatPlace : Type := Option Nat.Primes

/-- The completion of `ℚ` at a place: `ℝ` or `ℚ_[p]`. -/
abbrev RatCompletion : RatPlace → Type
  | none => ℝ
  | some p => @Padic p ⟨p.2⟩

instance ratCompletionField : ∀ v, Field (RatCompletion v)
  | none => inferInstanceAs (Field ℝ)
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; inferInstanceAs (Field ℚ_[p])

instance ratCompletionTop : ∀ v, TopologicalSpace (RatCompletion v)
  | none => inferInstanceAs (TopologicalSpace ℝ)
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; inferInstanceAs (TopologicalSpace ℚ_[p])

instance ratCompletionDiv : ∀ v, IsTopologicalDivisionRing (RatCompletion v)
  | none => inferInstanceAs (IsTopologicalDivisionRing ℝ)
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩
    inferInstanceAs (IsTopologicalDivisionRing ℚ_[p])

instance ratCompletionLC : ∀ v, LocallyCompactSpace (RatCompletion v)
  | none => inferInstanceAs (LocallyCompactSpace ℝ)
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; inferInstanceAs (LocallyCompactSpace ℚ_[p])

instance ratCompletionT2 : ∀ v, T2Space (RatCompletion v)
  | none => inferInstanceAs (T2Space ℝ)
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; inferInstanceAs (T2Space ℚ_[p])

instance ratCompletionNeBot : ∀ v, (𝓝[≠] (0 : RatCompletion v)).NeBot
  | none => inferInstanceAs (𝓝[≠] (0 : ℝ)).NeBot
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; inferInstanceAs (𝓝[≠] (0 : ℚ_[p])).NeBot

instance ratCompletionMeas (v : RatPlace) : MeasurableSpace (RatCompletion v) := borel _

instance ratCompletionBorel (v : RatPlace) : BorelSpace (RatCompletion v) := ⟨rfl⟩

/-- `O_v`: all of `ℝ` at the archimedean place, `ℤ_[p]` at `p`. -/
def ratIntegers : ∀ v, Subring (RatCompletion v)
  | none => ⊤
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; PadicInt.subring p

/-- The embedding `ι_v : ℚ → ℚ_v`. -/
def ratι : ∀ v, ℚ →+* RatCompletion v
  | none => Rat.castHom ℝ
  | some p => haveI : Fact p.1.Prime := ⟨p.2⟩; Rat.castHom ℚ_[p]

instance ratGL2Meas (v : RatPlace) : MeasurableSpace (GL (Fin 2) (RatCompletion v)) := borel _

instance ratGL2Borel (v : RatPlace) : BorelSpace (GL (Fin 2) (RatCompletion v)) := ⟨rfl⟩

instance ratAdeleGL2Meas :
    MeasurableSpace (GL (Fin 2) (Πʳ v, [RatCompletion v, ratIntegers v])) :=
  borel _

instance ratAdeleGL2Borel : BorelSpace (GL (Fin 2) (Πʳ v, [RatCompletion v, ratIntegers v])) :=
  ⟨rfl⟩

end NT.Witnesses.NumberTheory.Automorphic.Adelic.Basic
