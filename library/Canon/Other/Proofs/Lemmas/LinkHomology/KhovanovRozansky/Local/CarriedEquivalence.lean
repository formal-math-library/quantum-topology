import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CollapsePurity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.NonNull

/-!
# Equivalences are carried along collapses

Where chain maps are carried both ways, so are equivalences: the composites with the carried
inverse are carried from the composites with the inverse, up to homotopy.

## Main results

* `DiagramMatching.IsCarriage.isHomotopyEquivalence`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsCarriage

variable {D D' : LinkDiagram} {L₀ L : DiagramMatching D D'} {n : ℕ} {p : ZMod 2}
  {a : LinkMarking.Carrier L₀.marking L.marking} {b : LinkMarking.Carrier L₀.marking' L.marking'}

/-- **A carried equivalence is an equivalence.** -/
theorem isHomotopyEquivalence (h : IsCarriage n a b)
    (h' : IsCarriage (L₀ := L₀.symm) (L := L.symm) n b a)
    {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} (hf : L.IsHomotopyEquivalence n p f) :
    L₀.IsHomotopyEquivalence n p (a.carry b f) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  have e : ∀ x : ZMod 2, x + x = 0 := by decide
  have key : ∀ {E E' : LinkDiagram} {M₀ M : DiagramMatching E E'}
      {c : LinkMarking.Carrier M₀.marking M.marking}
      {d : LinkMarking.Carrier M₀.marking' M.marking'}, IsCarriage n c d →
        ∀ {u : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}
          {v : M.marking'.Chain →ₗ[ℚ] M.marking.Chain}, M.IsChainMap n p 0 u →
            M.symm.IsChainMap n p 0 v →
              M.source.IsNullHomotopic n 0 0 (v ∘ₗ u - LinearMap.id) →
                M₀.source.IsNullHomotopic n 0 0 (d.carry c v ∘ₗ c.carry d u - LinearMap.id) := by
    intro E E' M₀ M c d hc u v hu hv hnull
    have h₁ : LinkMarking.scale M.marking 1 = LinearMap.id := LinearMap.ext fun w => one_smul _ w
    have h₂ : LinkMarking.scale M₀.marking 1 = LinearMap.id := LinearMap.ext fun w => one_smul _ w
    have t := hc.comp_sub_scale hu hv (Q := 1) (by rw [e, h₁, add_zero]; exact hnull)
    rwa [e, add_zero, map_one, h₂] at t
  exact ⟨h.isChainMap hf, b.carry a g, h'.isChainMap hg, key h hf hg hgf, key h' hg hf hfg⟩

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.IsCarriage

end
