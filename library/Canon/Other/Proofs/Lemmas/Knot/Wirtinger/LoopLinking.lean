import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianCharacter
import Canon.Other.Proofs.Skein.LoopClass

/-!
# Linking numbers of represented classes

The abelianisation by linking numbers takes a class that a closed curve represents to the
linking numbers of the curve with the components, whatever the path to the base point; so an
abelian character takes there the product of powers with these exponents plus its inverse.

## Main results

* `Canon.Link.angleHom_of_loopRepresents`
* `Canon.Link.abelianCharacter_of_loopRepresents`
-/

noncomputable section

namespace Canon.Link

variable {L : Link} {x : ↥L.complement} {γ : ℝ → ↥L.complement}
  {g : FundamentalGroup ↥L.complement x}

/-- A class that a curve represents goes to the linking numbers of the curve. -/
theorem angleHom_of_loopRepresents (hg : LoopRepresents γ g)
    (hγ : ∀ i, AreDisjointLoops (fun t => (γ t : EuclideanSpace ℝ (Fin 3))) (L.curve i))
    (i : Fin L.numComponents) :
    (L.angleHom (L.complementMap x) (FundamentalGroup.map L.complementMap x g)).toAdd i =
      Canon.linkingNumber (hγ i) := by
  obtain ⟨ℓ, p, hℓ, rfl⟩ := hg
  have e : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
    show _ = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (p.symm.symm.trans (ℓ.trans p.symm)))
    rw [Path.symm_symm]
    exact congrArg FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.transAssoc p ℓ p.symm⟩)
  rw [e, map_complementMap_conj, angleHom_conj]
  exact L.isLinkingHom_angleHom _ _ hγ ℓ (fun t => congrArg Subtype.val (hℓ t)) i

/-- An abelian character at a class that a curve represents. -/
theorem abelianCharacter_of_loopRepresents (t : Fin L.numComponents → ℂˣ)
    (hg : LoopRepresents γ g)
    (hγ : ∀ i, AreDisjointLoops (fun t => (γ t : EuclideanSpace ℝ (Fin 3))) (L.curve i)) :
    L.abelianCharacter t x g =
      ((∏ i, t i ^ Canon.linkingNumber (hγ i) : ℂˣ) : ℂ) +
        ((∏ i, t i ^ Canon.linkingNumber (hγ i) : ℂˣ) : ℂ)⁻¹ := by
  simp only [abelianCharacter, angleHom_of_loopRepresents hg hγ]

end Canon.Link

end
