import Canon.Lemmas.Soergel.Yified.Translation

/-!
# Translations that are exact on the left

The mirror image of `Soergel.TwistedAction.Translation`, which is what the last letter of a word
must carry when the translations of a word are built by appending letters.

## Main definitions

* `Soergel.TwistedAction.CoTranslation T i`.
-/

noncomputable section

namespace Soergel

namespace TwistedAction

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- Operators `Δ`, `Δξ m` and `η l` with `[Δ, x l] = δ (i, l)`, with
`[Δ, x' l] = δ (σ i, l) + [d, η l]`, `[Δξ m, x l] = 0` and `[Δξ m, x' l] = [ξ m, η l]`, such
that the `η l` commute with the left action and `[x' m, η l]` is symmetric in `m` and `l`. -/
structure CoTranslation (T : TwistedAction M σ) (i : Fin n) where
  /-- The translation. -/
  Δ : Module.End k M.carrier
  /-- Its correction for each of the `ξ`. -/
  Δξ : Fin n → Module.End k M.carrier
  /-- The homotopies for the commutators with the right action. -/
  η : Fin n → Module.End k M.carrier
  hasBidegree_Δ : M.HasBidegree Δ (-2) 0
  hasBidegree_Δξ : ∀ m, M.HasBidegree (Δξ m) 0 (-2)
  hasBidegree_η : ∀ l, M.HasBidegree (η l) 0 (-1)
  commute_xl_η : ∀ m l, Commute (M.xl m) (η l)
  xr_η_symm : ∀ m l, M.xr m * η l - η l * M.xr m = M.xr l * η m - η m * M.xr l
  Δ_xl : ∀ l, Δ * M.xl l - M.xl l * Δ = if i = l then 1 else 0
  Δ_xr : ∀ l, Δ * M.xr l - M.xr l * Δ =
    (if σ i = l then 1 else 0) + ((M.d : Module.End k M.carrier) * η l + η l * M.d)
  Δξ_xl : ∀ m l, Commute (Δξ m) (M.xl l)
  Δξ_xr : ∀ m l, Δξ m * M.xr l - M.xr l * Δξ m = T.ξ m * η l + η l * T.ξ m

end TwistedAction

end Soergel
