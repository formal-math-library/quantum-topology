/-
The braid representation of an associator and the iterated twist on two strands.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Published3.LieAlgebra.IteratedTwist

/-!
# Braids on two strands

* `Published3.braidRep_two_σ`: on two strands an associator sends the generator of the braid group
  to the exponential of half a chord times the transposition.
* `Published3.iteratedTwist_two`: on two factors the iterated twist is the twist.
-/

namespace Published3

open Braid BraidGroup StrandChord SemidirectProduct UniversalEnvelopingAlgebra
open scoped TensorProduct

/-- On two strands an associator sends the generator of the braid group to the exponential of half a
chord times the transposition of the strands. -/
theorem braidRep_two_σ {K : Type*} [CommRing K] [Algebra ℚ K] {Φ : CompletedChordAlgebra K (Fin 3)}
    (h : IsAssociator K Φ) : braidRep h 2 (σ 0) =
      inl (CompletedChordAlgebra.rMatrix K 0 1) * inr (Equiv.swap 0 1) := by
  have h0 : BraidRep.cab 2 0 = fun a => (BraidRep.pair 2 0 a).bind fun b =>
      some ((0 : Fin 3).succAbove b) := by decide
  have h1 : pullU K (fun b => some ((0 : Fin 3).succAbove b)) h.unit = 1 := Units.ext h.delete_zero
  have h2 : pullU K (BraidRep.cab 2 0) h.unit = 1 := by rw [h0, ← pullU_pullU, h1, map_one]
  have h3 : BraidRep.pair 2 0 = (some : Fin 2 → Option (Fin 2)) := by decide
  rw [braidRep, braidRepOfPair_σ, BraidRep.gen, Fin.val_zero, h2, map_one, inv_one, one_mul,
    mul_one, h3, pullU_some]
  rfl

/-- On two factors the iterated twist is the twist, if the counit sends the first factor to `1`. -/
theorem iteratedTwist_two {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {F : (PowerSeries (⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K L))ˣ}
    (h : PowerSeries.map (counitAt K L 0).toRingHom F.val = 1) : iteratedTwist F 2 = F := by
  have h1 : (Fin.snoc (fun _ : Fin 0 => some 0) (some 1) : Fin 1 → Option (Fin 2)) =
      fun a => some ((0 : Fin 2).succAbove a) := funext (by decide)
  have h2 : (Fin.snoc (fun _ : Fin 1 => some 0) (some 1) : Fin 2 → Option (Fin 2)) = some :=
    funext (by decide)
  have h3 : seriesPullU K L (fun a => some ((0 : Fin 2).succAbove a)) F = 1 := Units.ext h
  rw [iteratedTwist, iteratedTwist, iteratedTwist, map_one, one_mul, h1, h3, map_one, one_mul, h2]
  exact Units.ext (map_pull_some K L F.val)

end Published3
