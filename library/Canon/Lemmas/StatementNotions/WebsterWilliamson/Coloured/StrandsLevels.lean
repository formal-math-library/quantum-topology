import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.StrandsTerms

/-!
# Modules for all levels and the complex extended to all strands

Let modules for all levels of a coloured braid word be isomorphic to the rings of the open webs with
split outer edges. If the maps of the letters correspond up to units, then the total complex of the
modules is the complex of the word that is extended to all strands.

## Main results

* `WebsterWilliamson.IsStrandsTerms.exists_equiv`: the isomorphism to this complex.
-/

open Soergel Soergel.Singular

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] [IsDomain k] {n N : ℕ} {μ : Fin n → ℕ}
  {w : List (Fin (n - 1) × Bool)} {X : Levels μ w → Type*} [∀ I, AddCommGroup (X I)]
  [∀ I, Module k (X I)]

/-- **The complex of a word that is extended to all strands** is the total complex of modules for
all levels, if these are the rings of the webs and the maps of the letters correspond up to
units. -/
theorem IsStrandsTerms.exists_equiv {hN : ∑ a, μ a = N}
    {e : (strandsComplex hN (sum_endColours μ hN w) (braidComplex k μ w)).carrier ≃ₗ[k]
      ∀ I : Levels μ w, (strandsWeb N μ w I).ring k} (he : IsStrandsTerms hN e)
    (g : ∀ I, (strandsWeb N μ w I).ring k ≃ₗ[k] X I) {f : Fin w.length → ∀ I J, X I →ₗ[k] X J}
    (c : Fin w.length → ℕ → kˣ) (hf : ∀ t I J, I.IsStep t J → IsStrandsMap t (.id k _) (.id k _)
      ((if w[t].2 then c t (J t) else 1) • (g J).symm.toLinearMap ∘ₗ f t I J ∘ₗ (g I).toLinearMap))
    (hf' : ∀ t I J, ¬ I.IsStep t J → f t I J = 0) :
    ∃ e' : (strandsComplex hN (sum_endColours μ hN w) (braidComplex k μ w)).carrier ≃ₗ[k]
      ∀ I, X I, (∀ I, ∃ r : kˣ, ∀ m, e' m I = r • g I (e m I)) ∧
        ∀ m, levelDiff f (e' m) = e' ((strandsComplex _ _ (braidComplex k μ w)).d m) :=
  exists_levelEquiv e g c hf' fun m ↦ funext fun J ↦
    he.levelDiff_apply (φ := fun I ↦ .id k _) hf (fun t I J h ↦ by simp [hf' t I J h]) m J

end WebsterWilliamson
