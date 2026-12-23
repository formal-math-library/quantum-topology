import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SmallDecomposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Absorption

/-!
# The normalised theory is lawful

Where values multiply at changes of drawing, the normalised classes of the formal maps of
relabellings compose along changes of drawing. The other laws are those of formal complexes up to
sign, so fine surfaces have normalised values by small columns.

## Main results

* `LinkCobordism.isLawful_normalisedTheory`;
* `LinkCobordism.IsFine.hasSmallValues_normalisedTheory`.
-/

noncomputable section

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable {col : DrawnColouring}

/-- The identity has the identity as normalised class. -/
theorem normalised_id (X : DrawnDiagram) :
    normalised (col X) (col X) (𝟙 (drawnBracket X)) = 𝟙 ((normalisedTheory col).obj X) := by
  rw [normalised, colourPairing_id, Ring.inverse_one, one_smul, gaussianClass, changeRingHom_id]
  exact (HomotopyCategory.quotient _ _).map_id _

/-- **The normalised theory is lawful** where values multiply at changes of drawing. -/
theorem isLawful_normalisedTheory (hcol : MultipliesAtColumns col) :
    (normalisedTheory col).IsLawful where
  exists_relabel {X Y} M :=
    let ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram M
    ⟨_, ψ, hψ, rfl⟩
  relabel_unique := by
    rintro X Y M φ φ' ⟨ψ, hψ, rfl⟩ ⟨ψ', hψ', rfl⟩
    congr 1
    ext r : 1
    exact Mat_.hom_ext _ _ fun B B' => (hψ r B B').trans (hψ' r B B').symm
  relabel_refl := by
    rintro X M φ hc hk ⟨ψ, hψ, rfl⟩
    rw [eq_id_of_isFormalStepMap_relabel M hc hk hψ]
    exact normalised_id X
  relabel_comp := by
    rintro X Y Z M N P φ φ' - hN hc hk ⟨ψ, hψ, rfl⟩ ⟨ψ', hψ', rfl⟩
    exact ⟨_, isFormalStepMap_relabel_comp ℤ _ _ _ hc hk hψ hψ',
      (normalised_comp ψ ψ' ((hcol.redraw hN hψ').1 X ψ)).symm⟩
  withMotion := fun _ _ _ _ ⟨g, hg, e⟩ => ⟨g, hg, e⟩
  exists_missed hcolumn hX hY hout hgen K :=
    let ⟨_, g, hg, _⟩ := isLawful_formalKhTheory.exists_missed hcolumn hX hY hout hgen K
    ⟨_, g, hg, rfl⟩

/-- A fine surface has normalised values by arbitrarily small columns. -/
theorem IsFine.hasSmallValues_normalisedTheory {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
    (hT : T.IsFine) (hcol : MultipliesAtColumns col) : (normalisedTheory col).HasSmallValues T :=
  ColumnTheory.hasSmallValues_of_isFine (isLawful_normalisedTheory hcol) hT fun _ ht h _ hδ =>
    let ⟨x, r, a, b, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hT.exists_generatorColumn ht h hδ
    ⟨x, r, a, b, d, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun hX hY K =>
      let ⟨g, hg⟩ := h₈ hX hY K
      ⟨_, g, hg, rfl⟩⟩

end Canon.LinkCobordism

end
