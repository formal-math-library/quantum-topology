import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Crossingless
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarStep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.MovieStack

/-!
# Formal Khovanov complexes form a lawful theory of values

The formal maps of relabellings are unique and compose, the map of a column does not see the
motion that carries its cuts, and over a disc that the surface misses the maps of degree zero
have a generator.

## Main results

* `LinkCobordism.isLawful_formalKhTheory`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology

/-- Over a disc missed at both times the maps of degree zero have a generator. -/
theorem ColumnCut.exists_generator_of_missed {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}
    {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hout : ∀ p ∈ T.carrier, p.2 ∈ ({a, b} : Set ℝ) → shadowPoint p ∉ roundDisc c r) :
    ∃ g : K.discBracket ⟶ K.discBracket', IsDegreeGenerator (0 + K.signShift) g := by
  have hfill := K.isFilling K.discHole
  have hfill' := K.isFilling' K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, discHole, Fin.append_left,
      PictureHole.map] at hfill hfill'
  obtain ⟨hc, hf⟩ :=
    isEmpty_crossings_of_missed hX (fun p hp hpt => hout p hp (.inl hpt)) hfill
  obtain ⟨hc', hf'⟩ :=
    isEmpty_crossings_of_missed hY (fun p hp hpt => hout p hp (.inr hpt)) hfill'
  have : IsEmpty (Fin (K.numEnds K.discHole)) := ⟨fun j => by
    have he := hfill.isPiece.isRimList
    obtain ⟨i, s, hs, -⟩ := he.1 j
    refine hout _ (hX.1.ge (mem_iUnion.2 ⟨i, s, rfl⟩) : ((X.link.curve i s, a) : SpaceTime) ∈ _)
      (.inl rfl) ?_
    show _ ≤ r ^ 2
    rw [hs]
    exact (he.sq_add_sq j).le⟩
  have h := VirtualTangleDiagram.hasGenerator_of_matching_eq (K.isPlanar K.discHole)
    (K.isPlanar' K.discHole) (PlanarMatching.ext (funext isEmptyElim))
  rw [hf, hf'] at h
  obtain ⟨_, _, g, hg⟩ := h
  exact ⟨g, by simpa using hg⟩

/-- Formal Khovanov complexes form a lawful theory of values. -/
theorem isLawful_formalKhTheory : formalKhTheory.IsLawful where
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
    exact (toKobUpToSign ℤ).map_id _
  relabel_comp := by
    rintro X Y Z M N P φ φ' - - hc hk ⟨ψ, hψ, rfl⟩ ⟨ψ', hψ', rfl⟩
    exact ⟨_, isFormalStepMap_relabel_comp ℤ _ _ _ hc hk hψ hψ',
      ((toKobUpToSign ℤ).map_comp _ _).symm⟩
  withMotion := fun _ _ _ _ ⟨g, hg, e⟩ => ⟨g, hg, e⟩
  exists_missed hcol hX hY hout _ K :=
    let ⟨g, hg⟩ := K.exists_generator_of_missed hX hY fun p hp hpt => hout p hp <| by
      rcases hpt with e | e <;> simp [show p.2 = _ from e, hcol.lt.le]
    ⟨_, g, hg, rfl⟩

end Canon.LinkCobordism

end
