import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerColumns
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.DiscMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatValue

/-!
# Values over a column of a flat window

Between sections of a column inside a flat window the maps in homology to be composed are induced
by pure maps over the disc of the flat kind of a side, of degree `(1 - n) d` where the Euler
characteristic below changes by `d`. Changes of drawing and missed columns give such maps, so every
value over the column is such a map, where small columns inside give such maps.

## Main definitions

* `LinkHomology.KhovanovRozansky.IsInducedByFlatMap`.

## Main results

* `LinkCobordism.ColumnCut.exists_isInducedByFlatMap_of_inner`;
* `LinkHomology.KhovanovRozansky.hasFlatKindValues_of_steps`.
-/

noncomputable section

open Set

namespace Canon

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

open LinkCobordism LinkCobordism.ColumnCut LinkHomology LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b u v : ℝ} {X Y : DrawnDiagram}
  {K : T.ColumnCut c r u v X.drawing Y.drawing} {n : ℕ} {hn : 1 ≤ n} {side : Bool} {s t : ℝ}
  {W W' W'' : DrawnDiagram}

/-- A map in homology between the diagrams of two sections induced by a pure map over the disc of
the flat kind of a side and of degree `(1 - n) d`, where the Euler characteristic below changes by
`d` between the two times. -/
def LinkHomology.KhovanovRozansky.IsInducedByFlatMap (hn : 1 ≤ n) (side : Bool)
    (S : K.Section s W) (S' : K.Section t W') (φ : GradedMap n W.diagram W'.diagram) : Prop :=
  ∃ d g, DiscCut.IsFlatMap hn side ((1 - n) * d) (S.sharesPieces S') g ∧
    (∀ χ, HasEulerChar (T.below s) χ → HasEulerChar (T.below t) (χ + d)) ∧
    (S.replacement S').Induces n ((1 - n) * d) g φ

variable {S : K.Section s W} {S' : K.Section t W'}

/-- Such maps compose. -/
theorem LinkHomology.KhovanovRozansky.IsInducedByFlatMap.comp {w : ℝ} {S'' : K.Section w W''}
    {φ : GradedMap n W.diagram W'.diagram} {ψ : GradedMap n W'.diagram W''.diagram}
    (hφ : IsInducedByFlatMap hn side S S' φ) (hψ : IsInducedByFlatMap hn side S' S'' ψ) :
    IsInducedByFlatMap hn side S S'' (GradedMap.comp φ ψ) := by
  obtain ⟨d, f, hf, hd, hfi⟩ := hφ
  obtain ⟨e, g, hg, he, hgi⟩ := hψ
  refine ⟨d + e, g ∘ₗ f, ?_, fun χ hχ => add_assoc χ d e ▸ he _ (hd χ hχ), ?_⟩ <;> rw [mul_add]
  · exact hg.comp hf
  · exact hg.1.induces_comp hf.1 hfi hgi

/-- A renumbering over a time without critical points of a column in a flat window gives such a
map. -/
theorem LinkHomology.KhovanovRozansky.IsInducedByFlatMap.of_isRenumberingMap
    (h : T.IsFlatWindow c r a b) (huv : Icc u v ⊆ Icc a b) (hends : K.numEnds K.discHole = 2)
    {φ : GradedMap n W.diagram W'.diagram}
    (hφ : DiscCut.IsRenumberingMap (S.sharesPieces S') φ)
    (hχ : ∀ χ, HasEulerChar (T.below s) χ → HasEulerChar (T.below t) χ) :
    IsInducedByFlatMap hn side S S' φ := by
  have : IsEmpty (Fin S.discCut.disc.numCrossings) := h.isEmpty_section huv S
  have : IsEmpty (Fin S'.discCut.disc.numCrossings) := h.isEmpty_section huv S'
  obtain ⟨f, hf, hfi⟩ := hφ.exists_isFlatMap hn side (numArcs_eq_one_of_two hends)
  exact ⟨0, f, by rwa [mul_zero], fun χ h' => (add_zero χ).symm ▸ hχ χ h', by rwa [mul_zero]⟩

/-- Values of columns inside the disc of a column in a flat window, where those give classes of
flat maps, are classes of flat maps. -/
theorem LinkCobordism.ColumnCut.exists_isInducedByFlatMap_of_inner
    (K : T.ColumnCut c r u v X.drawing Y.drawing) (hn : 1 ≤ n) (h : T.IsFlatWindow c r a b)
    (huv : Icc u v ⊆ Icc a b) (hends : K.numEnds K.discHole = 2) (hcol : T.IsColumn c r u v)
    (hX : T.IsSliceAt u X.link) (hY : T.IsSliceAt v Y.link)
    {P : ℝ × ℝ → ℝ → ℝ → ℝ → Prop}
    (allowed : ∀ {c' : ℝ × ℝ} {r' s t : ℝ}, P c' r' s t → 0 < r' → u ≤ s → t ≤ v →
      roundDisc c' r' ⊆ openRoundDisc c r ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r')
    (step : ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
      (S : K.Section s W) (S' : K.Section t W'), P c' r' s t →
      T.IsElementaryColumn c' r' s t d' → roundDisc c' r' ⊆ openRoundDisc c r →
      ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
        IsInducedByFlatMap hn side S S' φ)
    {g : UpToFactor.of n X.diagram ⟶ UpToFactor.of n Y.diagram}
    (hg : (ColumnRule.theory (columnRule n)).HasValueWithin T P u X v Y g) :
    ∃ φ, IsInducedByFlatMap hn side (K.start hcol hX) (K.finish hcol hY) φ ∧ g = φ.upToFactor :=
  K.discInduction (Θ := ColumnRule.theory (columnRule n))
    (isLawful_columnRule hn) hcol hX hY
    (fun S S' f => ∃ ψ, IsInducedByFlatMap hn side S S' ψ ∧ f = ψ.upToFactor)
    (fun _ _ _ _ _ _ _ ⟨_, hψ, hf⟩ ⟨_, hχ, hf'⟩ => ⟨_, hψ.comp hχ,
      by rw [hf, hf', GradedMap.upToFactor_comp]⟩)
    (fun S S' _ hM _ ⟨ψ, hψ, hf⟩ => ⟨ψ, .of_isRenumberingMap h huv hends
      (S.isRenumberingMap_redraw S' hM hψ) fun _ h' => h', hf⟩)
    (fun S S' hcol' hgen K' hout _ ⟨ψ, hψ, hf⟩ => ⟨ψ, .of_isRenumberingMap h huv hends
      (S.isRenumberingMap_of_missed S' hcol hX hgen hcol' K' (fun p hp hpt => hout p hp (by
        rcases hpt with e | e <;> simp [show p.2 = _ from e, hcol'.lt.le])) hψ)
      (fun _ hχ => hasEulerChar_below_of_regular hcol'.lt.le hcol'.subset
        (fun p hp hpt => ((hgen _ hpt).1 p ⟨hp, rfl, mem_univ _⟩).1) hχ), hf⟩)
    (fun S S' hP hel' hin K' _ ⟨ψ, hψ, hf⟩ => ⟨ψ, step S S' hP hel' hin K' hψ, hf⟩)
    allowed hg

/-- **Values over columns in flat windows are of the flat kinds**, for every pair of cuts with two
ends over the disc, where small columns inside give maps of the flat kind. -/
theorem LinkHomology.KhovanovRozansky.hasFlatKindValues_of_steps (hn : 1 ≤ n) (hT : T.IsFine)
    (hE : (ColumnRule.theory (columnRule n)).HasSmallValues T)
    (hL : (ColumnRule.theory (columnRule n)).ColumnsAbsorb T)
    (hstep : ∀ (c : ℝ × ℝ) (r a b : ℝ) (side : Bool), T.IsFlatWindow c r a b →
      T.HasSide side c r a b → ∀ u v, a ≤ u → v ≤ b → ∀ {X Y : DrawnDiagram}
      (K : T.ColumnCut c r u v X.drawing Y.drawing), T.IsColumn c r u v → T.IsSliceAt u X.link →
      K.numEnds K.discHole = 2 → ∃ δ > 0,
        ∀ {s t : ℝ} {c' : ℝ × ℝ} {r' : ℝ} {d' : ℤ} {W W' : DrawnDiagram}
        (S : K.Section s W) (S' : K.Section t W'), T.IsSmallColumn δ 0 c' r' s t →
        T.IsElementaryColumn c' r' s t d' → roundDisc c' r' ⊆ openRoundDisc c r →
        ∀ (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) {φ}, columnRule n K' d' φ →
          IsInducedByFlatMap hn side S S' φ) :
    HasFlatKindValues hn T := by
  intro c r a b side h hside u v hau hvb hcol X Y hX hY ψ hψ K hends
  obtain ⟨δ₁, hδ₁, hinner⟩ := hcol.exists_small_inner hT
  obtain ⟨δ₂, hδ₂, hsmall⟩ := hstep c r a b side h hside u v hau hvb K hcol hX hends
  obtain ⟨φ, hφ⟩ := hE (min δ₁ δ₂) 0 (lt_min hδ₁ hδ₂) u v X Y hcol.lt.le
    (fun _ => hcol.subset) hX hY
  obtain rfl : φ = ψ := hφ.unique (isLawful_columnRule hn) hE hL hψ
  obtain ⟨χ, ⟨d, g, hg, hd, hgi⟩, rfl⟩ := K.exists_isInducedByFlatMap_of_inner hn h
    (Icc_subset_Icc hau hvb) hends hcol hX hY
    (fun hP hr has htb => hinner (hP.mono (min_le_left _ _) le_rfl) hr has htb)
    (fun S S' hP => hsmall S S' (hP.mono (min_le_right _ _) le_rfl)) hφ
  exact ⟨d, g, χ, hg, hd, hgi, rfl⟩

end Canon

end
