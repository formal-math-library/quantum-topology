import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Steps
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ConstantValues
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Continuity
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionFactor
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Invariance.Links

/-!
# Invariance of the Kontsevich integral

Deformations through Morse curves keep the preliminary integral. Hence the final integral of
knots is a function of the knot type and the renormalised integral of links does not change
under isotopy.

## Main results

* `Canon.Kontsevich.MorseDeformation.hasIntegral`: invariance among Morse curves.
* `Canon.Kontsevich.exists_finalIntegral`: the final integral as a function of the knot type.
* `Canon.Kontsevich.exists_equiv_renormalized_of_isIsotopic`: invariance for links.
-/

noncomputable section

open Set

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ} {γ γ' : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Deformations through Morse curves keep the integral. -/
theorem MorseDeformation.hasIntegral (h : MorseDeformation γ γ')
    {Z : ∀ m, ChordSpace ℂ (Skeleton.circles n) m} (hZ : HasIntegral γ Z) : HasIntegral γ' Z :=
  hasIntegral_of_morseDeformation_of_steps (fun _ => IsMorseCurves.exists_hasIntegral)
    hasIntegral_of_criticalPoints_const
    (fun _ hs hM hq _ hZ m φ => continuousOn_hasIntegral hs hM hq hZ m φ) h hZ

/-- The final integral of knots is a function of the knot type. -/
theorem exists_finalIntegral : ∃ Φ : KnotType → UnframedCircleSeries ℂ,
    ∀ K : Knot, K.1.IsMorse → K.IsFinalKontsevichIntegral (Φ K.type) :=
  exists_finalIntegral_invariant (fun _ => IsMorseCurves.exists_hasIntegral)
    (fun _ _ h _ hZ => h.hasIntegral hZ)
    (exists_zigzag_factor (fun _ _ h _ hZ => h.hasIntegral hZ) fun _ _ h _ hZ => h.hasIntegral hZ)

/-- The renormalised integrals of isotopic Morse links agree up to the names of the components. -/
theorem exists_equiv_renormalized_of_isIsotopic {L L' : Link} (hL : L.IsMorse) (hL' : L'.IsMorse)
    (hiso : L.IsIsotopic L') :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents, ∀ Zt,
      L.IsRenormalizedKontsevichIntegral Zt →
        L'.IsRenormalizedKontsevichIntegral fun m => ChordSpace.mapCircles e (Zt m) :=
  exists_equiv_isRenormalizedKontsevichIntegral hL hL' hiso
    (fun _ => IsMorseCurves.exists_hasIntegral) (fun _ _ h _ hZ => h.hasIntegral hZ)
    (exists_zigzag_factor (fun _ _ h _ hZ => h.hasIntegral hZ) fun _ _ h _ hZ => h.hasIntegral hZ)

end Canon.Kontsevich
