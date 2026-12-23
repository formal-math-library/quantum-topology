/-
The homotopy groups of a shifted spectrum.
-/
import Canon.CobordismProgram.InfiniteLoop
import Canon.Lemmas.StableHomotopy.StageShift

/-!
# The homotopy groups of a shifted spectrum

The shift `Σ^k E` of a spectrum `E` has the homotopy groups of `E`, moved up by `k`, in all degrees
and for all integers `k`.

## Main results

* `CobordismProgram.nonempty_spectrumShift_homotopyGroup`: `π_{m+k} (Σ^k E) ≃ π_m E`.
-/

open SequentialSpectrum

noncomputable section

namespace CobordismProgram

variable (E : SequentialSpectrum.{0})

/-- The homotopy groups of a shift up. -/
private theorem nonempty_shift_natCast (k : ℕ) (m : ℤ) :
    Nonempty ((spectrumShift E k).homotopyGroup (m + k) ≃* E.homotopyGroup m) :=
  ⟨stageShift (m + k) m ((m + k).toNat - m.toNat)
    (fun j => E.castLevel (k := k + ((-(m + k)).toNat + 2 + j)) (m := (m + k).toNat + 2 + j)
      (k' := (-m).toNat + 2 + ((m + k).toNat - m.toNat + j))
      (m' := m.toNat + 2 + ((m + k).toNat - m.toNat + j)) (by omega) (by omega))
    fun j _ => (E.suspensionHom_castLevel (m := (m + k).toNat + 2 + j)
      (m' := m.toNat + 2 + ((m + k).toNat - m.toNat + j)) _ _ _).symm⟩

/-- The homotopy groups of the shift down by `1`. -/
private theorem nonempty_desuspend (m : ℤ) :
    Nonempty ((desuspend E).homotopyGroup (m - 1) ≃* E.homotopyGroup m) :=
  ⟨(stageShift m (m - 1) (m.toNat - (m - 1).toNat)
    (fun j => (desuspend E).castLevel (k := (-m).toNat + 2 + j + 1) (m := m.toNat + 2 + j)
      (k' := (-(m - 1)).toNat + 2 + (m.toNat - (m - 1).toNat + j))
      (m' := (m - 1).toNat + 2 + (m.toNat - (m - 1).toNat + j)) (by omega) (by omega))
    fun j _ => ((desuspend E).suspensionHom_castLevel (m := m.toNat + 2 + j)
      (m' := (m - 1).toNat + 2 + (m.toNat - (m - 1).toNat + j)) _ _ _).symm).symm⟩

/-- **The homotopy groups of a shift** by `k` are those of the spectrum, moved up by `k`. -/
theorem nonempty_spectrumShift_homotopyGroup (k m : ℤ) :
    Nonempty ((spectrumShift E k).homotopyGroup (m + k) ≃* E.homotopyGroup m) := by
  obtain k | j := k
  · exact nonempty_shift_natCast E k m
  · change Nonempty ((desuspend^[j + 1] E).homotopyGroup _ ≃* _)
    induction j generalizing m with
    | zero => exact nonempty_desuspend E m
    | succ j ih =>
      rw [Function.iterate_succ_apply', show m + Int.negSucc (j + 1) = m + Int.negSucc j - 1 by
        omega]
      exact (nonempty_desuspend _ _).elim fun e => (ih m).map e.trans

end CobordismProgram
