/-
Theta symbols and colours of the Turaev–Viro state sums.
-/
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.QuantumRep.Colour
import Canon.TuraevViro.Coefficient

/-!
# Theta symbols and face symbols

The theta symbol of three colours is the symbol that weighs a face of a triangulation, and the
colours of the `SO(3)` sums at an odd level are the even colours.

## Main results

* `SharedLemmasB.FaceSymbols.thetaSymbol_eq`: theta symbols are face symbols.
* `SharedLemmasB.FaceSymbols.turaevViroColors_eq`: the even colours at an odd level.
-/

namespace SharedLemmasB.FaceSymbols

/-- The theta symbol at `A ^ 2` is the face symbol at `A`. -/
theorem thetaSymbol_eq (A : ℂˣ) (i j k : ℕ) :
    QuantumGroup.thetaSymbol (A ^ 2) i j k = TuraevViro.faceSymbol A i j k := by
  simp only [QuantumGroup.thetaSymbol, TuraevViro.faceSymbol,
    QuantumGroup.balancedFactorial_eq_qFactorial, mul_assoc]

/-- At an odd level the colours of the `SO(3)` sums are the even colours. -/
theorem turaevViroColors_eq {r : ℕ} (hr : Odd r) :
    QuantumGroup.turaevViroColors r = (QuantumRep.colours r).filter Even := by
  obtain ⟨m, rfl⟩ := hr
  ext a
  simp only [QuantumGroup.turaevViroColors, QuantumRep.colours, Finset.mem_filter,
    Finset.mem_range]
  refine ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  obtain ⟨b, rfl⟩ := h.2
  omega

end SharedLemmasB.FaceSymbols
