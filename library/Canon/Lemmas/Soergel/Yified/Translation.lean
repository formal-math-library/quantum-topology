import Canon.Soergel.TwistedAction
import Canon.Lemmas.Soergel.Monoidal

/-!
# Translations in one variable on complexes with a twisted action

For a twisted action twisted by `σ` and a strand `i`, a translation is an operator whose
commutator with the right action of `x l` is `δ` and with the left action is `δ` up to a null
homotopy, the `δ` being those of `σ i` and `i`, together with the homotopies that this needs for
each `ξ`. It shows that the exterior generators of the two strands agree on y-ified homology.

## Main definitions

* `Soergel.TwistedAction.Translation T i`.
-/

noncomputable section

namespace Soergel

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- Operators `Δ`, `Δξ m` and `η l` with `[Δ, x' l] = δ (σ i, l)`, with
`[Δ, x l] = δ (i, l) + [d, η l]`, `[Δξ m, x' l] = 0` and `[Δξ m, x l] = [ξ m, η l]`, such
that the `η l` commute with the right action and `[x m, η l]` is symmetric in `m` and `l`. -/
structure Translation (T : TwistedAction M σ) (i : Fin n) where
  /-- The translation. -/
  Δ : Module.End k M.carrier
  /-- Its correction for each of the `ξ`. -/
  Δξ : Fin n → Module.End k M.carrier
  /-- The homotopies for the commutators with the right action. -/
  η : Fin n → Module.End k M.carrier
  hasBidegree_Δ : M.HasBidegree Δ (-2) 0
  hasBidegree_Δξ : ∀ m, M.HasBidegree (Δξ m) 0 (-2)
  hasBidegree_η : ∀ l, M.HasBidegree (η l) 0 (-1)
  commute_xr_η : ∀ m l, Commute (M.xr m) (η l)
  xl_η_symm : ∀ m l, M.xl m * η l - η l * M.xl m = M.xl l * η m - η m * M.xl l
  Δ_xl : ∀ l, Δ * M.xl l - M.xl l * Δ =
    (if i = l then 1 else 0) + ((M.d : Module.End k M.carrier) * η l + η l * M.d)
  Δ_xr : ∀ l, Δ * M.xr l - M.xr l * Δ = if σ i = l then 1 else 0
  Δξ_xl : ∀ m l, Δξ m * M.xl l - M.xl l * Δξ m = T.ξ m * η l + η l * T.ξ m
  Δξ_xr : ∀ m l, Commute (Δξ m) (M.xr l)

end TwistedAction

end Soergel
