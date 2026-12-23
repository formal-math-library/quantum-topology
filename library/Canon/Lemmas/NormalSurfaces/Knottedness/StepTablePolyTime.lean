/-
One step of the certificate, in polynomial time.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierVectorPolyTime
import Canon.Lemmas.NormalSurfaces.Knottedness.PurgeTablePolyTime
import Canon.Lemmas.NormalSurfaces.Knottedness.StepTable

/-!
# The step in polynomial time

Decoding a vector, reading the data of a purge after it and the purge itself all take polynomial
time, so the step on tables does.

## Main results

* `Knottedness.polyTime_stepTable`.
-/

namespace NormalSurfaces.Knottedness

open OrbitCount Complexity Complexity.PCode

/-- **The step on tables takes polynomial time.** -/
theorem polyTime_stepTable {γ : Type} [PCode γ] {t : γ → DartTable} {v : γ → List ℕ}
    (ht : PolyTime t) (hv : PolyTime v) : PolyTime fun c => stepTable (t c) (v c) := by
  have hplace := CarrierVector.polyTime_entryPlace ht hv
    (d := fun c => (t c).length) (i := fun _ => 0) ht.natLength (polyTime_const 0)
  have hrest : PolyTime fun c =>
      (v c).drop (CarrierVector.entryPlace (t c) (v c) (t c).length 0) :=
    (PolyTime.drop (hplace.unaryMin hv.length) hv).congr fun c => by
      rcases le_total (CarrierVector.entryPlace (t c) (v c) (t c).length 0) (v c).length with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]
  refine (polyTime_optionElim
    (g := fun c m => m.purgeTable (readPurgeData ((v c).drop
      (CarrierVector.entryPlace (t c) (v c) (t c).length 0))))
    (CompressedPattern.polyTime_purgeTable PolyTime.snd'
      ((polyTime_readPurgeData hrest).comp PolyTime.fst'))
    (CarrierVector.polyTime_decode ht hv) (polyTime_const none)).congr fun c => ?_
  rw [stepTable]
  cases CarrierVector.decode (t c) (v c) <;> rfl

end NormalSurfaces.Knottedness
