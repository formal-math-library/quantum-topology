import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SmallDecomposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.DiscsValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Multiplies

/-!
# Columns of a fine surface have values other than zero

The map of a regular column is invertible, and its value is multiplicative next to the inverse. A
small column about a critical point is given by discs between crossingless pieces. During an
elementary column of a fine surface values multiply, and it is made of such columns.

## Main results

* `LinkCobordism.IsRedrawing.colourPairing_ne_zero`;
* `LinkCobordism.IsFine.colourPairing_ne_zero`.

## Main definitions

* `LinkCobordism.colouringCycles`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram

variable {κ : ∀ X : DrawnDiagram, PointColouring X.diagram}
  {B : ∀ X : DrawnDiagram, (ofLinkDiagram X.diagram).Layer 0}

/-- The colour cycles of canonical colourings of the drawn diagrams. -/
abbrev colouringCycles (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) : DrawnColouring :=
  fun X => (hκ X).colourCycle X.drawing.isPlanar_ofLinkDiagram

/-- The map of a change of drawing has a value other than zero. -/
theorem IsRedrawing.colourPairing_ne_zero {X Y : DrawnDiagram}
    {M : X.diagram.Relabelling Y.diagram} (hM : IsRedrawing X Y M) (hre : IsKeptByRedrawing κ)
    (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X))
    {ψ : drawnBracket X ⟶ drawnBracket Y}
    (hψ : (MovieStep.relabel M).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram ψ) :
    colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) ψ ≠ 0 := by
  rw [colouringCycles, IsCanonicalColour.colourPairing_eq, hψ 0 (B X) (B Y)]
  exact (MovieStep.isUnit_colourEntry_relabelEntry M (hκ X) (hκ Y) (hre hM)).ne_zero

variable (hκ : ∀ X, IsCanonicalColour X.diagram (B X).1 (κ X)) (hout : IsKeptOutside κ)
  (hre : IsKeptByRedrawing κ) {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {d : ℤ} {X Y : DrawnDiagram}

include hout hre in
/-- A simple elementary column has a value other than zero. -/
theorem ColumnCut.colourPairing_ne_zero_of_simple (K : T.ColumnCut c r a b X.drawing Y.drawing)
    (hT : T.IsFine) (hel : T.IsElementaryColumn c r a b d) (hsimple : T.IsSimpleColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) {g : K.discBracket ⟶ K.discBracket'}
    (hg : IsDegreeGenerator (d + K.signShift) g) :
    colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) (K.cut.map K.cut'
      X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram
      (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)) ≠ 0 := by
  by_cases hcrit : ∃ p ∈ T.carrier, p.2 ∈ Icc a b ∧ T.IsCriticalPoint p
  · obtain ⟨p, hp, hpt, hc⟩ := hcrit
    obtain ⟨h₀, h₁, F, hF, rfl⟩ := hsimple.resolve_left (fun h => h p hp hpt hc) hel hX hY K
    have h0 : K.signShift = 0 := sub_eq_zero.2 (by simp [VirtualTangleDiagram.signSum,
      VirtualTangleDiagram.numPositive, VirtualTangleDiagram.numNegative,
      Finset.eq_empty_of_isEmpty])
    rw [h0, add_zero] at hg
    rw [IsCanonicalColour.colourPairing_eq]
    exact K.cut.colourEntry_map_discs_ne_zero K.cut' (fun _ => K.tangle_eq_of_ne) (hκ X) (hκ Y)
      (hout K hel.toIsColumn hX hY) F hF hg
  · simp only [not_exists, not_and] at hcrit
    rw [hel.degree_eq_zero hcrit, zero_add] at hg
    obtain ⟨h, -, ⟨hfh⟩, ⟨hhf⟩⟩ := (K.cut.isInvertibleMap_map_slot K.cut'
      X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
      (fun _ => K.tangle_eq_of_ne)
      (K.isInvertibleMap_of_regular hT hel.toIsColumn hX hY hcrit hg)).exists_inverse
    have hI : T.IsIsotopyWindow c r a b := by
      rcases hel.kind with ⟨-, hI⟩ | ⟨hM, -⟩
      · exact hI
      · obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
        exact absurd hnd.1 (hcrit p hp.1 hp.2.2)
    obtain ⟨hfree, hrim⟩ :=
      K.exists_rim_of_descending_start hel.toIsColumn hX hI.descending_start
    intro h0
    have := (multipliesAtColumns_colourCycle hκ hout hre).right K hel.toIsColumn hX hY hfree hrim g
      Y h
    rw [colourPairing_eq_of_homotopy _ _ hhf, colourPairing_id, h0, mul_zero] at this
    exact one_ne_zero this

include hout hre in
/-- Where values multiply, a stretch of simple columns has a value other than zero. -/
private theorem exists_value_ne_zero
    (F : ∀ X Y : DrawnDiagram, (drawnBracket X ⟶ drawnBracket Y) → Prop)
    (hid : ∀ X, F X X (𝟙 _))
    (hcomp : ∀ {X Y Z f g}, F X Y f → F Y Z g → F X Z (f ≫ g) ∧
      colourPairing (colouringCycles hκ X) (colouringCycles hκ Z) (f ≫ g) =
        colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f * colourPairing
          (colouringCycles hκ Y) (colouringCycles hκ Z) g)
    (hredraw : ∀ {X Y} {M : X.diagram.Relabelling Y.diagram}, IsRedrawing X Y M →
      ∀ {ψ}, (MovieStep.relabel M).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
        Y.drawing.isPlanar_ofLinkDiagram ψ → F X Y ψ)
    (hcol : ∀ {c : ℝ × ℝ} {r s t : ℝ} {d : ℤ}, T.IsElementaryColumn c r s t d →
      Icc s t ⊆ Icc a b → ∀ {X Y : DrawnDiagram}, T.IsSliceAt s X.link → T.IsSliceAt t Y.link →
        ∀ (K : T.ColumnCut c r s t X.drawing Y.drawing) g, F X Y (K.cut.map K.cut'
          X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
          (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)))
    (hT : T.IsFine) {φ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}
    (h : T.HasValueWithin (T.IsSimpleColumn) a X b Y φ) :
    ∃ f : drawnBracket X ⟶ drawnBracket Y, (toKobUpToSign ℤ).map f = φ ∧
      colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0 := by
  let Q := fun X Y (f : drawnBracket X ⟶ drawnBracket Y) =>
    F X Y f ∧ colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0
  obtain ⟨_, -, rfl, f, ⟨-, hf⟩, e⟩ := h.exists_related (Θ := formalKhTheory)
    (Rel := fun {X Y} φ φ' => φ = φ' ∧ ∃ f, Q X Y f ∧ (toKobUpToSign ℤ).map f = φ')
    (fun X => ⟨rfl, 𝟙 _, ⟨hid X, by rw [colourPairing_id]; exact one_ne_zero⟩,
      (toKobUpToSign ℤ).map_id _⟩)
    (by
      rintro X Y Z _ _ _ _ ⟨rfl, f, hf, rfl⟩ ⟨rfl, g, hg, rfl⟩
      exact ⟨rfl, f ≫ g, ⟨(hcomp hf.1 hg.1).1,
        (hcomp hf.1 hg.1).2 ▸ mul_ne_zero hf.2 hg.2⟩, Functor.map_comp _ _ _⟩)
    (fun hM g' hg' => ⟨g', hg', rfl, by
      obtain ⟨ψ, hψ, rfl⟩ := hg'
      exact ⟨ψ, ⟨hredraw hM hψ, hM.colourPairing_ne_zero hre hκ hψ⟩, rfl⟩⟩)
    fun hel hsimple hsub _ _ hs ht K g' hg' => ⟨g', hg', rfl, by
      obtain ⟨g, hg, rfl⟩ := hg'
      exact ⟨_, ⟨hcol hel hsub hs ht K g,
        K.colourPairing_ne_zero_of_simple hκ hout hre hT hel hsimple hs ht hg⟩, rfl⟩⟩
  exact ⟨f, e, hf⟩

include hout hre in
/-- **Maps by generators over the discs of elementary columns of a fine surface have values other
than zero.** -/
theorem IsFine.colourPairing_ne_zero (hT : T.IsFine)
    (K : T.ColumnCut c r a b X.drawing Y.drawing) (hel : T.IsElementaryColumn c r a b d)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) {g : K.discBracket ⟶ K.discBracket'}
    (hg : IsDegreeGenerator (d + K.signShift) g) :
    colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) (K.cut.map K.cut'
      X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram
      (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)) ≠ 0 := by
  obtain ⟨δ, hδ, R, habsorb⟩ := hT.columnsAbsorb hel hX hY K ⟨g, hg, rfl⟩
  obtain ⟨δ₀, hδ₀, hsimp⟩ := hT.exists_small_simple
  obtain ⟨φ, hφ⟩ := hT.hasSmallValues (min δ δ₀) R (lt_min hδ hδ₀) a b X Y hel.lt.le
    (fun _ => hel.subset) hX hY
  obtain rfl := habsorb φ (hφ.mono fun _ _ _ _ h => h.mono (min_le_left _ _) le_rfl)
  have hφ' := hφ.mono fun _ _ _ _ h => hsimp (h.mono (min_le_right _ _) le_rfl)
  have hcol := multipliesAtColumns_colourCycle hκ hout hre
  obtain ⟨f, hf, hne⟩ : ∃ f, (toKobUpToSign ℤ).map f = K.map g ∧
      colourPairing (colouringCycles hκ X) (colouringCycles hκ Y) f ≠ 0 := by
    rcases hel.descending_start_or_end with hstart | hend
    · refine exists_value_ne_zero hκ hout hre (IsRightFactor (colouringCycles hκ)) isRightFactor_id
        (fun {X Y Z f g} hf hg => ⟨hf.comp hg, hg X f⟩) (fun hM _ hψ => (hcol.redraw hM hψ).1)
        (fun {c r s t d} hel' hsub {X Y} hs ht K' g' => ?_) hT hφ'
      obtain ⟨hfree, hrim⟩ := K'.exists_rim_of_descending_start hel'.toIsColumn hs
        (hstart _ _ _ _ _ hel' hsub)
      exact hcol.right K' hel'.toIsColumn hs ht hfree hrim g'
    · refine exists_value_ne_zero hκ hout hre (IsLeftFactor (colouringCycles hκ)) isLeftFactor_id
        (fun {X Y Z f g} hf hg => ⟨hf.comp hg, hf Z g⟩) (fun hM _ hψ => (hcol.redraw hM hψ).2)
        (fun {c r s t d} hel' hsub {X Y} hs ht K' g' => ?_) hT hφ'
      obtain ⟨hfree, hrim⟩ := K'.exists_rim_of_descending_end hel'.toIsColumn ht
        (hend _ _ _ _ _ hel' hsub)
      exact hcol.left K' hel'.toIsColumn hs ht hfree hrim g'
  intro h0
  rcases homotopic_of_toKobUpToSign_map_eq hf with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ <;>
    rw [colourPairing_eq_of_homotopy _ _ h] at hne <;> simp [h0] at hne

end Canon.LinkCobordism

end
