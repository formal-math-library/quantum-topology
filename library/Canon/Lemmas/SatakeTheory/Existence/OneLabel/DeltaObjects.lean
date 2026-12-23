import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Fibre.UnitLine

/-!
# The delta module at the base point

The objects `IC_0` of the Satake category are the delta modules at the base point.

## Main results

* `SatakeTheory.isDeltaAtBasePoint_of_isIntersectionCohomologySystem`
-/

universe u

open CategoryTheory LanglandsStatement LanglandsSatake

namespace SatakeTheory

/-- **`IC_0` is the delta module at the base point.** -/
theorem isDeltaAtBasePoint_of_isIntersectionCohomologySystem {k H X : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H} {A : ρ.SatakeCategory P}
    (hA : ρ.IsIntersectionCohomologySystem P 0 A) : IsDeltaAtBasePoint ρ P A := by
  obtain ⟨B, -, -, hB⟩ := exists_delta_satakeLevel_zero ρ P hG
  obtain ⟨m, hm⟩ := isIntersectionCohomologySystem_of_isDeltaAtBasePoint hG P ρ hB
  obtain ⟨n, hn⟩ := hB
  obtain ⟨l, hl⟩ := hA
  refine ⟨max l (max m n), fun N hN => ?_⟩
  obtain ⟨e⟩ := (hl N ((le_max_left _ _).trans hN)).nonempty_iso hG P ρ (fun _ _ => le_rfl)
    (hm N ((le_max_left _ _).trans ((le_max_right _ _).trans hN)))
  exact ⟨e ≪≫ (hn N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))).some⟩

end SatakeTheory
