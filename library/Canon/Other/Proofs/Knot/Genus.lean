import Canon.Other.Proofs.Knot.SeifertSurface
import Canon.Other.Proofs.Manifold.FirstHomology

/-!
# The genus of Seifert surfaces and the Seifert genus of a link
-/

noncomputable section

namespace Canon

/-- A Seifert surface with `n` boundary circles has genus `g` when its first homology is free of
rank `2g + n - 1`.

-/
def SeifertSurface.HasGenus {L : Link} (F : SeifertSurface L) (g : ℕ) : Prop :=
  ∀ x : F.carrier,
    Nonempty (AbelianizedFundamentalGroup F.carrier x ≃+ (Fin (2 * g + (L.numComponents - 1)) → ℤ))

/-- The Seifert genus: `g` is the least genus of a Seifert surface of the link.

-/
def Link.HasSeifertGenus (L : Link) (g : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ F : SeifertSurface L, F.HasGenus k} g

end Canon
