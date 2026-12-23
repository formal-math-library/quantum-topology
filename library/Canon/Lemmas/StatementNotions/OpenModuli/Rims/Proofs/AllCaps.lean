/-
Caps of all boundary types in the cellular category of surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.SeveralCircles
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.CellCaps

/-!
# Caps in the cellular category

Strips and one annulus for each circle are caps in the cellular category of surfaces.

## Main results

* `StatementNotions.OpenModuli.isCellCap_of_isCaps`
* `StatementNotions.OpenModuli.isCellCap_tensorHom`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open DGSymmetricMonoidalCategory FurtherNotions.CircleCap

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {β β' : OpenBoundary L}
  {e e' : OpenClosed K d L} {b : L} {J : Set (Fin β.1.numOpen)} {J' : Set (Fin β'.1.numOpen)}
  {m n : ℕ} {ε : e ⟶ (openInclusion K d L).obj (openObj K d β)}
  {ε' : e' ⟶ (openInclusion K d L).obj (openObj K d β')}

/-- Strips and annuli are caps. -/
theorem isCellCap_of_isCaps (h : IsCaps b J n ε) : IsCellCap J (n * d) ε :=
  isCellCap_of_isHomologyIso h.mem h.boundaryChain_eq_zero
    (let ⟨X, hX, h⟩ := h; IsRimCap.of_isRenumbering h (isRimCap_stripsCaps X b n hX))

/-- Unions of strips and annuli are caps. -/
theorem isCellCap_tensorHom (h : IsCaps b J m ε) (h' : IsCaps b J' n ε') :
    IsCellCap (e := tensorObj e e') (β := β.union β') (unionRims J J') (m * d + n * d)
      (tensorHom ε ε' ≫ (openInclusion K d L).μ (openObj K d β) (openObj K d β')) := by
  have h'' := isCellCap_of_isCaps (e := tensorObj e e') (β := β.union β') (h.union h')
  rw [Nat.cast_add, add_mul] at h''
  exact (Category.comp_id (tensorHom ε ε')).symm ▸ h''

end StatementNotions.OpenModuli
