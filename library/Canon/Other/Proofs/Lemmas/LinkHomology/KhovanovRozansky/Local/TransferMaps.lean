import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferChain
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferInduces
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Homogeneous

/-!
# Chain maps transfer along marks added outside

Where marks are added outside the disc, every chain map extends to exactly one chain map, which
is null-homotopic exactly when the map extended is and induces the same maps in homology. So the
choice of marks outside does not matter.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} {R : L.Refinement M} {n : ℕ}
  {p : ZMod 2} {q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- An extension has the degrees of the map extended. -/
theorem Extends.isHomogeneous {h : ZMod 2} {h' : ℤ} (hg : M.IsOutsideLinear p h g)
    (hf : L.IsOutsideLinear p h f) (hfq : L.IsHomogeneous n p h' q f) (he : R.Extends g f) :
    M.IsHomogeneous n p h' q g :=
  hg.isHomogeneous_of_outerFree fun _ _ _ _ hvp hv => he.mem_part hg hf hfq hv hvp

variable (R)

/-- A chain map extends to a chain map. -/
theorem exists_isChainMap_extends (hf : L.IsChainMap n p q f) :
    ∃ g, M.IsChainMap n p q g ∧ R.Extends g f := by
  obtain ⟨h₁, h₂, h₃, K, k₁, k₂, k₃⟩ := hf
  obtain ⟨g, hg, he⟩ := R.exists_extends h₁
  obtain ⟨K', hK', heK⟩ := R.exists_extends k₁
  exact ⟨g, ⟨hg, he.isHomogeneous hg h₁ h₂, he.totalDifferential_comp hg h₁ h₃, K', hK',
    heK.isHomogeneous hK' k₁ k₂, he.edgeDifferential_comp hg hK' h₁ k₁ heK k₃⟩, he⟩

variable {R}

/-- An extension of a chain map is a chain map. -/
theorem Extends.isChainMap (hg : M.IsOutsideLinear p 0 g) (hf : L.IsChainMap n p q f)
    (he : R.Extends g f) : M.IsChainMap n p q g := by
  obtain ⟨g', hg', he'⟩ := R.exists_isChainMap_extends hf
  exact he.unique hg hg'.1 he' ▸ hg'

/-- An extension is null-homotopic exactly when the map extended is. -/
theorem Extends.isNullHomotopic_iff (hg : M.IsOutsideLinear p 0 g)
    (hf : L.IsOutsideLinear p 0 f) (he : R.Extends g f) :
    M.IsNullHomotopic n p q g ↔ L.IsNullHomotopic n p q f := by
  refine ⟨fun hN => he.down_eq hg hf ▸ R.isNullHomotopic_down hN, ?_⟩
  rintro ⟨H, K, h₁, h₂, h₃, k₁, k₂, hE⟩
  obtain ⟨H', hH', heH⟩ := R.exists_extends h₁
  obtain ⟨K', hK', heK⟩ := R.exists_extends k₁
  exact ⟨H', K', hH', heH.isHomogeneous hH' h₁ h₂, heH.totalDifferential_comp hH' h₁ h₃, hK',
    heK.isHomogeneous hK' k₁ k₂, he.nullHomotopy hg hH' hK' hf h₁ k₁ heH heK hE⟩

variable (R)

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

end
