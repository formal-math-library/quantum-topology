import Canon.NumberTheory.PAdicHodge.Thickening
import Mathlib.NumberTheory.Padics.RingHoms

open IsLocalRing

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.Thickening

/-- The `ℤ`-thickening `(ℤ_2, θ)` of `𝔽_2`, `θ = PadicInt.toZMod` the reduction mod `2`: the
Witt vectors `W(𝔽_2) = ℤ_2` over the perfect ring `𝔽_2`, Fontaine's `A_inf(𝔽_2/ℤ)`.
Catalogue: nt-def-pro-infinitesimal-thickening-and-its-universal-object. -/
def zp2 : Algebra.Thickening.{0, 0, 0} ℤ (ZMod 2) :=
  { carrier := ℤ_[2], θ := (PadicInt.toZMod (p := 2)).toIntAlgHom }

/-- `(ℤ_2, θ)` is a `ℤ`-pro-infinitesimal thickening of `𝔽_2`: `θ` is onto, `ker θ = (2)` is the
maximal ideal and `ℤ_2` is separated and complete for it. -/
theorem zp2_isProInfinitesimalThickening :
    zp2.θ.IsProInfinitesimalThickening := by
  refine ⟨ZMod.ringHom_surjective PadicInt.toZMod, ?_⟩
  have h : RingHom.ker zp2.θ = maximalIdeal ℤ_[2] := PadicInt.ker_toZMod
  rw [h]
  exact (inferInstance : IsAdicComplete (maximalIdeal ℤ_[2]) ℤ_[2])

end NT.Witnesses.NumberTheory.PAdicHodge.Thickening
