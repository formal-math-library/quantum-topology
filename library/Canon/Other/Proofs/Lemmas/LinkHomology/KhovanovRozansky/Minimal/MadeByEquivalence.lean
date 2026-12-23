import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.RenamedEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Minimal.Unique

/-!
# A map of a step does not depend on its replacement

Two replacements made by one step come from least ones that differ by renaming marks. So an
equivalence of one gives an equivalence of the other that induces the same map in homology.

## Main results

* `DiagramMatching.exists_isHomotopyEquivalence_of_isMadeBy`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram} {n : ℕ} {p : ZMod 2}

/-- An equivalence of a replacement made by a step gives one of every other replacement made by
it that induces the same map. -/
theorem exists_isHomotopyEquivalence_of_isMadeBy {step : MovieStep D D'}
    {L M : DiagramMatching D D'} (hL : L.IsMadeBy step) (hM : M.IsMadeBy step)
    {f : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} (hf : M.IsHomotopyEquivalence n p f)
    (hp : resolutionParity D + p = resolutionParity D') {φ : GradedMap n D D'}
    (hφ : M.Induces n 0 f φ) :
    ∃ g, L.IsHomotopyEquivalence n p g ∧ L.Induces n 0 g φ := by
  obtain ⟨M₀, hM₀, hmade, f₀, hf₀, hφ₀⟩ := exists_isLeast (L := M)
    (fun N => N.IsMadeBy step ∧ ∃ g, N.IsHomotopyEquivalence n p g ∧ N.Induces n 0 g φ)
    (fun N N' R ⟨h, g, hg, hgφ⟩ => ⟨R.isMadeBy h, _, R.isHomotopyEquivalence_down hg,
      R.induces_down hg.1.1 hgφ⟩)
    (fun N N' R ⟨h, g, hg, hgφ⟩ => by
      obtain ⟨g', hg', hind⟩ := R.exists_push_equivalence hg hp
      exact ⟨R.isMadeBy h, g', hg', hind φ hgφ⟩)
    ⟨hM, f, hf, hφ⟩
  obtain ⟨L₀, hL₀, hmade', hup⟩ := exists_isLeast (L := L)
    (fun N => N.IsMadeBy step ∧ ∀ g, N.IsHomotopyEquivalence n p g → N.Induces n 0 g φ →
      ∃ g', L.IsHomotopyEquivalence n p g' ∧ L.Induces n 0 g' φ)
    (fun N N' R ⟨h, hN⟩ => ⟨R.isMadeBy h, fun g hg hgφ => by
      obtain ⟨g', hg', he⟩ := R.exists_isChainMap_extends hg.1
      exact hN g' (he.isHomotopyEquivalence hg'.1 hg) ((he.induces_iff hg' hg.1 hp).2 hgφ)⟩)
    (fun N N' R ⟨h, hN⟩ => ⟨R.isMadeBy h, fun g hg hgφ => by
      obtain ⟨g', hg', hind⟩ := R.inverse.exists_push_equivalence hg hp
      exact hN g' hg' (hind φ hgφ)⟩)
    ⟨hL, fun g hg hgφ => ⟨g, hg, hgφ⟩⟩
  obtain ⟨R⟩ := hM₀.nonempty_renamed hL₀ hmade hmade'
  obtain ⟨g, hg, hind⟩ := R.exists_push_equivalence hf₀ hp
  exact hup g hg (hind φ hφ₀)

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
