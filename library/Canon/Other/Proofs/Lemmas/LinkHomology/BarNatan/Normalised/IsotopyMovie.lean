import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.StableValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DottedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.CircleFreeEnds
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Lawful
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.StepHomotopy

/-!
# Normalised maps of movies of isotopies

The map of a move or of a relabelling swept out in a movie is that of a column that begins with
arcs alone over its disc, so values multiply where it follows. Hence along a movie with no Morse
step the composite of the normalised classes of the steps is the normalised class of any formal
map of the movie, and movies with formal maps equal up to homotopy and sign have one composite.

## Main definitions

* `LinkHomology.Movie.HasNoMorseStep`.

## Main results

* `LinkHomology.MovieStep.IsSweptOut.isRightFactor`;
* `LinkHomology.Movie.isMovieValue_eq_normalised`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan LinkHomology VirtualTangleDiagram LinkCobordism

variable {col : DrawnColouring} {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

namespace LinkCobordism

variable {X Y : DrawnDiagram} {a b : ℝ}

/-- Factors on the right may be replaced by homotopic ones and by their negatives. -/
theorem IsRightFactor.congr {f g : drawnBracket X ⟶ drawnBracket Y} (hf : IsRightFactor col X Y f)
    (h : Nonempty (Homotopy g f) ∨ Nonempty (Homotopy g (-f))) : IsRightFactor col X Y g := by
  intro W e
  rcases h with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩
  · rw [colourPairing_eq_of_homotopy _ _ h, colourPairing_eq_of_homotopy _ _ (h.compLeft e), hf W e]
  · rw [colourPairing_eq_of_homotopy _ _ h, colourPairing_eq_of_homotopy _ _ (h.compLeft e),
      Preadditive.comp_neg, map_neg, map_neg, hf W e, mul_neg]

/-- Values multiply where the map of an equivalence over an isotopy window follows. -/
theorem IsWindowMap.isRightFactor (hcol : MultipliesAtColumns col)
    {χ : drawnBracket X ⟶ drawnBracket Y} (h : T.IsWindowMap a X b Y ((toKobUpToSign ℤ).map χ))
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link) : IsRightFactor col X Y χ := by
  obtain ⟨c, r, K, E, hK, hwin, -, -, -, hmap⟩ := h
  obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hK hX hwin.descending_start
  exact (hcol.right K hK hX hY hfree hrim E.hom).congr (homotopic_of_toKobUpToSign_map_eq hmap)

/-- Values multiply where the map of a relabelling swept out by an isotopy of the plane follows. -/
theorem IsPlanarIsotopyPiece.isRightFactor (hcol : MultipliesAtColumns col)
    {M : X.diagram.Relabelling Y.diagram}
    (h : T.IsPlanarIsotopyPiece a b X.drawing Y.drawing M) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {χ : drawnBracket X ⟶ drawnBracket Y}
    (hχ : (MovieStep.relabel M).IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram χ) :
    IsRightFactor col X Y χ := by
  obtain ⟨c, r, hK, hout⟩ := h.exists_column hab hsub
  obtain ⟨K⟩ := hK.exists_columnCut hX hY X.drawing Y.drawing
  have hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ := fun _ hτ => h.isGenericOver hτ
  obtain ⟨f, -, hmap⟩ := K.exists_renumberingMap hK hX hY hgen
    (h.crossingPoint_eq K.motion hX hgen) (h.circleSet_eq K.motion hX hY hgen) hχ
  obtain ⟨hfree, hrim⟩ := K.exists_rim_of_descending_start hK hX
    (isSteadilyDescendingOver_of_missed fun p hp _ => hout p hp)
  exact (hcol.right K hK hX hY hfree hrim f).congr (homotopic_of_toKobUpToSign_map_eq hmap)

end LinkCobordism

namespace LinkHomology

/-- The step is a relabelling, a move or the inverse of a move. -/
def MovieStep.IsIsotopyStep {D D' : LinkDiagram} : MovieStep D D' → Prop
  | .relabel _ | .move _ | .unmove _ => True
  | .birth _ | .death _ | .saddle _ _ => False

/-- Values multiply where the formal map of a swept out isotopy step follows. -/
theorem MovieStep.IsSweptOut.isRightFactor (hcol : MultipliesAtColumns col) {X Y : DrawnDiagram}
    {a b : ℝ} {step : MovieStep X.diagram Y.diagram}
    (h : step.IsSweptOut T a b X.drawing Y.drawing) (hs : step.IsIsotopyStep) (hab : a < b)
    (hsub : Icc a b ⊆ Icc 0 1) (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {χ : drawnBracket X ⟶ drawnBracket Y}
    (hχ : step.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram χ) :
    IsRightFactor col X Y χ := by
  obtain ⟨L, D, V⟩ := X
  obtain ⟨L', D', V'⟩ := Y
  dsimp only at step h hX hY hs hχ ⊢
  cases step with
  | relabel M =>
    exact IsPlanarIsotopyPiece.isRightFactor (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) hcol h hab hsub
      hX hY hχ
  | move m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    refine IsWindowMap.isRightFactor hcol ?_ hX hY
    cases m with
    | one M => exact hloc.isWindowMap_one hab hsub hY hm hχ
    | two M => exact hloc.isWindowMap_two hab hsub hY hm hχ
    | three M => exact hloc.isWindowMap_three hab hsub hY hm hχ
    | mirrorThree M => exact hloc.isWindowMap_mirrorThree hab hsub hY hm hχ
  | unmove m =>
    obtain ⟨c, r, hloc, hm⟩ := h
    refine IsWindowMap.isRightFactor hcol ?_ hX hY
    cases m with
    | one M => exact hloc.isWindowMap_one_inverse hab hsub hY hm hχ
    | two M => exact hloc.isWindowMap_two_inverse hab hsub hY hm hχ
    | three M => exact hloc.isWindowMap_three_inverse hab hsub hY hm hχ
    | mirrorThree M => exact hloc.isWindowMap_mirrorThree_inverse hab hsub hY hm hχ
  | birth => exact hs.elim
  | death => exact hs.elim
  | saddle => exact hs.elim

namespace Movie

/-- All steps of the movie are relabellings, moves and inverses of moves. -/
def HasNoMorseStep : ∀ {D : LinkDiagram} {L : Link} {a : ℝ} {V : D.Drawing L} {D' : LinkDiagram}
    {L' : Link} {b : ℝ} {V' : D'.Drawing L'}, Movie T a V b V' → Prop
  | _, _, _, _, _, _, _, _, .nil _ => True
  | _, _, _, _, _, _, _, _, .cons init step _ _ _ => init.HasNoMorseStep ∧ step.IsIsotopyStep

/-- **Along a movie with no Morse step the composite of the normalised classes of the steps is the
normalised class of the formal map of the movie.** -/
theorem isMovieValue_eq_normalised (hcol : MultipliesAtColumns col) {D D' : LinkDiagram}
    {L L' : Link} {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'} (J : Movie T a V b V')
    (hJ : J.HasNoMorseStep) (hsub : Icc a b ⊆ Icc 0 1) {n : _}
    (hn : (normalisedTheory col).IsMovieValue T (IsNormalisedStep col) J n)
    {ψ : drawnBracket ⟨L, D, V⟩ ⟶ drawnBracket ⟨L', D', V'⟩}
    (hψ : J.IsFormalMovieMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram ψ) :
    n = normalised (col ⟨L, D, V⟩) (col ⟨L', D', V'⟩) ψ := by
  induction J with
  | @nil L₂ a V =>
    simp only [ColumnTheory.IsMovieValue] at hn
    simp only [IsFormalMovieMap] at hψ
    rw [hn, hψ]
    exact (normalised_id ⟨L₂, _, V⟩).symm
  | @cons E _ _ M _ _ _ _ V W V' init step lt hs hsw ih =>
    have hle := init.le
    simp only [HasNoMorseStep] at hJ
    simp only [ColumnTheory.IsMovieValue] at hn
    obtain ⟨m, χ₀, hm, ⟨ψ₀, hψ₀, rfl⟩, rfl⟩ := hn
    simp only [IsFormalMovieMap] at hψ
    obtain ⟨hE, f, g, hf, hg, rfl⟩ := hψ
    obtain rfl := ih hJ.1 (fun t ht => hsub ⟨ht.1, ht.2.trans lt.le⟩) hm hf
    have hfac := MovieStep.IsSweptOut.isRightFactor hcol (X := ⟨M, E, W⟩) (Y := ⟨_, _, V'⟩) hsw
      hJ.2 lt (fun t ht => hsub ⟨hle.trans ht.1, ht.2⟩) hsw.isSliceAt_left hs hg
    exact (congrArg (_ ≫ ·) (normalised_congr (.inl (hψ₀.nonempty_homotopy hg)))).trans
      (normalised_comp f g (hfac ⟨_, _, V⟩ f)).symm

end Movie

end LinkHomology

end Canon

end
