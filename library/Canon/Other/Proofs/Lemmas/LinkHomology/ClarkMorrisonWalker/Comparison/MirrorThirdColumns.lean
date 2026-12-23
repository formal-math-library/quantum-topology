import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ThirdMoveEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.StateReverse
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveExistence

/-!
# The columns of projections carried by a third move in the second configuration

Both projections are supported at few states. So the chain rule of the projection after the slide
has, into a state of the layer of the isotopy, one edge at each end, and, into a straight state,
one edge after the slide and one followed by the correction before it.

## Main results

* `ClarkMorrisonWalker.MirrorThird.isotopyColumn_eq`,
  `ClarkMorrisonWalker.MirrorThird.straightColumn_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.MirrorThird

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open Triangle (ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}
  {M : ReidemeisterThreeData D.mirror D'.mirror}
  {g : ∀ A J, StateHom (D := D) (D' := D) R ω A J}
  {g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J}

/-- At a straight state the bigon has `c` and the first corner. -/
theorem toggle_eq {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).IsStraight J) :
    (ofMirrorThree M).toggle J =
      insert (ofMirrorThree M).a (J.erase (ofMirrorThree M).b) := by
  have ha : (ofMirrorThree M).a ∉ J := of_decide_eq_false hJ.2.1
  have hb : (ofMirrorThree M).b ∈ J := of_decide_eq_true hJ.2.2
  ext x
  simp only [Triangle.toggle, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_erase]
  rcases eq_or_ne x (ofMirrorThree M).a with rfl | h₁
  · simp [ha]
  rcases eq_or_ne x (ofMirrorThree M).b with rfl | h₂
  · simp [hb, h₁]
  simp [h₁, h₂]

/-- At a straight state the bigon differs from the state. -/
theorem toggle_ne {J : Finset (Fin D.numCrossings)} (hJ : (ofMirrorThree M).IsStraight J) :
    (ofMirrorThree M).toggle J ≠ J := fun e => by
  rw [toggle_eq hJ] at e
  exact absurd (e ▸ Finset.mem_insert_self _ _ : (ofMirrorThree M).a ∈ J)
    (of_decide_eq_false hJ.2.1)

variable (hg : ∀ A J, (ofMirrorThree M).InSummand J →
    Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsRetractEntry R J A) (g A J))
  (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
    Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J B') (g' B' J))
  {J A : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

include hg in
/-- The projection is the identity on the diagonal. -/
theorem retractEntry_self (hJ : (ofMirrorThree M).InSummand J) : g J J = 𝟙 _ := by
  rcases hg J J hJ with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
  · simp only [Triangle.IsRetractEntry, if_true] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rw [hx, one_smul]
    exact ofSurface_reverse_crossingMate_refl D J hfu
  · exact absurd (by unfold Triangle.IsRetractEntry; rw [if_pos rfl]; exact ⟨rfl, rfl⟩)
      (hno 1 (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) J J) (samePoint D)))

include hg in
/-- Off the diagonal it leads from bigons into their straight states only. -/
theorem retractEntry_eq_zero (hJ : (ofMirrorThree M).InSummand J) (hA : A ≠ J)
    (hno : (ofMirrorThree M).IsStraight J → A ≠ (ofMirrorThree M).toggle J) : g A J = 0 := by
  rcases hg A J hJ with ⟨c, f, hf, -, -⟩ | ⟨-, hx⟩
  · rw [Triangle.IsRetractEntry, if_neg hA, if_neg fun h => hno h.1 h.2] at hf
    exact hf.elim
  · exact hx

include hg in
/-- The correction into a straight state is a multiple of a local surface upside down. -/
theorem exists_retractEntry (hJ : (ofMirrorThree M).IsStraight J) :
    ∃ (c : R) (f : DisorientedSurface (disorientedSmoothing D J)
        (disorientedSmoothing D ((ofMirrorThree M).toggle J))),
      IsMinimalSeamSurface id (ofMirrorThree M).corners (ofMirrorThree M).keepOuter J
        ((ofMirrorThree M).toggle J) f ∧
      ∃ hf : f.reverse.IsUndotted,
        g ((ofMirrorThree M).toggle J) J =
          c • UndottedDisorientedCob.ofSurface f.reverse hf := by
  rcases hg _ J (.inr hJ) with ⟨c, f, hf, hfu, hx⟩ | ⟨-, hx⟩
  · rw [Triangle.IsRetractEntry, if_neg (toggle_ne hJ), if_pos ⟨hJ, rfl⟩] at hf
    exact ⟨c, f, hf.2, hfu, hx⟩
  · have hf₀ := M.isMinimalSeamSurface_mirror_retract
      (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hJ).1
    exact ⟨0, _, hf₀, hf₀.isUndotted.2, hx.trans (zero_smul R _).symm⟩

include hg' in
/-- After the slide an image leads into its state only, or, that of a bigon, into the straight
state. -/
theorem slideEntry_eq_zero (hJ : (ofMirrorThree M).InSummand J)
    (hiso : (ofMirrorThree M).InIsotopyLayer J → B' ≠ J.image (ofMirrorThree M).position)
    (hstr : (ofMirrorThree M).IsStraight J → B' ≠ J.image (ofMirrorThree M).position ∧
      B' ≠ ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) : g' B' J = 0 := by
  rcases hg' B' J hJ with ⟨c, f, hf, -, -⟩ | ⟨-, hx⟩
  · rw [Triangle.IsSlideEntry, if_neg fun h => hiso h.1 h.2,
      if_neg fun h => h.2.elim (hstr h.1).1 (hstr h.1).2] at hf
    exact hf.elim
  · exact hx

include hg' in
/-- Off the normal states the component from an image is a multiple of a local surface upside
down. -/
theorem exists_slideEntry
    (hJB : (ofMirrorThree M).InIsotopyLayer J ∧ ¬(ofMirrorThree M).IsNormalState J ∧
        B' = J.image (ofMirrorThree M).position ∨
      (ofMirrorThree M).IsStraight J ∧
        B' = ((ofMirrorThree M).toggle J).image (ofMirrorThree M).position) :
    ∃ (c : R) (f : DisorientedSurface (disorientedSmoothing D J) (disorientedSmoothing D' B')),
      IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
        (ofMirrorThree M).slideOuter J B' f ∧
      ∃ hf : f.reverse.IsUndotted,
        g' B' J = c • UndottedDisorientedCob.ofSurface f.reverse hf := by
  obtain ⟨f₀, hf₀⟩ : ∃ f, IsMinimalSeamSurface (ofMirrorThree M).position (ofMirrorThree M).corners
      (ofMirrorThree M).slideOuter J B' f := by
    rcases hJB with ⟨hJ, -, rfl⟩ | ⟨hJ, rfl⟩
    · obtain ⟨i, hP⟩ := M.exists_isFramedPair_mirror_of_inIsotopyLayer hJ
      exact ⟨_, M.isMinimalSeamSurface_mirror_slide hP⟩
    · exact ⟨_, M.isMinimalSeamSurface_mirror_slide
        (ReidemeisterThreeData.isFramedPair_mirror_of_isStraight hJ).2.2⟩
  rcases hg' B' J (hJB.imp (·.1) (·.1)) with ⟨c, f, hf, hfu, hx⟩ | ⟨-, hx⟩
  swap
  · exact ⟨0, f₀, hf₀, hf₀.isUndotted.2, hx.trans (zero_smul R _).symm⟩
  rcases hJB with ⟨hJ, hn, hB⟩ | ⟨hJ, hB⟩
  · rw [Triangle.IsSlideEntry, if_pos ⟨hJ, hB⟩] at hf
    exact ⟨c, f, (hf.2 hn).2, hfu, hx⟩
  · have hiso : ¬(ofMirrorThree M).InIsotopyLayer J := fun h => by
      have := h.symm.trans hJ.1
      revert this
      cases (ofMirrorThree M).isotopyAt <;> decide
    rw [Triangle.IsSlideEntry, if_neg fun h => hiso h.1, if_pos ⟨hJ, .inr hB⟩] at hf
    exact ⟨c, f, hf.2, hfu, hx⟩

include hg' in
/-- The component at a normal state of a disoriented layer of the isotopy. -/
theorem slideEntry_normalState (hc : D.isPositive (ofMirrorThree M).c = false)
    (hJ : (ofMirrorThree M).IsNormalState J) :
    g' (J.image (ofMirrorThree M).position) J = -stateHom R ω
      ((ofMirrorThree M).isSeamPairing_normalMate J (J.image (ofMirrorThree M).position)).swap
      fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap := by
  rcases hg' _ J (.inl hJ.1) with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
  · rw [Triangle.IsSlideEntry, if_pos ⟨hJ.1, rfl⟩] at hf
    obtain ⟨rfl, rfl⟩ := hf.1 hJ rfl
    rw [hx, if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from hc),
      neg_one_smul]
    exact congrArg Neg.neg (ofSurface_reverse_stateSurface _ hfu)
  · refine absurd ?_ (hno (-1) (stateSurface
      ((ofMirrorThree M).isSeamPairing_normalMate J (J.image (ofMirrorThree M).position))
      (ofMirrorThree M).slideOuter))
    rw [Triangle.IsSlideEntry, if_pos ⟨hJ.1, rfl⟩,
      if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from hc)]
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => absurd hJ h⟩

variable (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D' B' C ≫ g' C J =
    ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
      g' B' J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J)

include hg hg' hcol

/-- From an image into a state of the layer of the isotopy. -/
theorem isotopyColumn_eq {X Y : Finset (Fin D.numCrossings)}
    (hX : (ofMirrorThree M).c ∉ X) (hY : (ofMirrorThree M).c ∉ Y) :
    edgeMap ω D' (X.image (ofMirrorThree M).position) (Y.image (ofMirrorThree M).position) ≫
        g' (Y.image (ofMirrorThree M).position) Y =
      g' (X.image (ofMirrorThree M).position) X ≫ edgeMap ω D X Y := by
  have hns : ∀ Z, (ofMirrorThree M).c ∉ Z → ¬(ofMirrorThree M).IsStraight Z := fun Z hZ h =>
    hZ (of_decide_eq_true h.1)
  have hYs : (ofMirrorThree M).InSummand Y := .inl (decide_eq_false hY)
  have := hcol (X.image (ofMirrorThree M).position) Y hYs
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun C _ hC => by
      rw [slideEntry_eq_zero hg' hYs (fun _ => hC) fun h => absurd h (hns Y hY),
        Limits.comp_zero],
    Finset.sum_eq_single_of_mem X
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (decide_eq_false hX)⟩)
      fun J₁ hJ₁ hne => ?_] at this
  · rwa [Finset.sum_eq_single_of_mem Y (Finset.mem_univ _) fun A _ hA => by
      rw [retractEntry_eq_zero hg hYs hA fun h => absurd h (hns Y hY), Limits.comp_zero],
      retractEntry_self hg hYs, Category.comp_id] at this
  · rw [slideEntry_eq_zero hg' (Finset.mem_filter.1 hJ₁).2
      (fun _ e => hne (Finset.image_injective (ofMirrorThree M).position.injective e.symm))
      fun hs => ?_, Limits.zero_comp]
    refine ⟨fun e => hne (Finset.image_injective (ofMirrorThree M).position.injective e.symm),
      fun e => hX ?_⟩
    rw [Finset.image_injective (ofMirrorThree M).position.injective e, toggle_eq hs]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, of_decide_eq_true hs.1⟩)
    exact M.crossing_ne.2.2.symm

/-- From the image of a state of the layer of the isotopy into a straight state, where only the
component from the image of the bigon follows an edge. -/
theorem straightColumn_eq {O S : Finset (Fin D.numCrossings)}
    (hO : (ofMirrorThree M).IsStraight O) (hS : (ofMirrorThree M).c ∉ S) (hSO : ¬IsEdge S O)
    (hSO' : ¬IsEdge (S.image (ofMirrorThree M).position)
      (O.image (ofMirrorThree M).position)) :
    edgeMap ω D' (S.image (ofMirrorThree M).position)
          (((ofMirrorThree M).toggle O).image (ofMirrorThree M).position) ≫
        g' (((ofMirrorThree M).toggle O).image (ofMirrorThree M).position) O =
      g' (S.image (ofMirrorThree M).position) S ≫
        edgeMap ω D S ((ofMirrorThree M).toggle O) ≫ g ((ofMirrorThree M).toggle O) O := by
  have hOs : (ofMirrorThree M).InSummand O := .inr hO
  have hniso : ¬(ofMirrorThree M).InIsotopyLayer O := fun h =>
    of_decide_eq_false h (of_decide_eq_true hO.1)
  have := hcol (S.image (ofMirrorThree M).position) O hOs
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun C _ hC => ?_,
    Finset.sum_eq_single_of_mem S
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (decide_eq_false hS)⟩)
      fun J₁ hJ₁ hne => ?_] at this
  · rwa [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun C _ hC => ?_] at this
    by_cases hCO : C = O
    · subst hCO
      rw [edgeMap, if_neg hSO, Limits.zero_comp]
    · rw [retractEntry_eq_zero hg hOs hCO fun _ => hC, Limits.comp_zero]
  · rw [slideEntry_eq_zero hg' (Finset.mem_filter.1 hJ₁).2
      (fun _ e => hne (Finset.image_injective (ofMirrorThree M).position.injective e.symm))
      fun hs => ?_, Limits.zero_comp]
    refine ⟨fun e => hne (Finset.image_injective (ofMirrorThree M).position.injective e.symm),
      fun e => hS ?_⟩
    rw [Finset.image_injective (ofMirrorThree M).position.injective e, toggle_eq hs]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, of_decide_eq_true hs.1⟩)
    exact M.crossing_ne.2.2.symm
  · by_cases h₁ : C = O.image (ofMirrorThree M).position
    · subst h₁
      rw [edgeMap, if_neg hSO', Limits.zero_comp]
    · rw [slideEntry_eq_zero hg' hOs (fun h => absurd h hniso) fun _ => ⟨h₁, hC⟩,
        Limits.comp_zero]

end Canon.ClarkMorrisonWalker.MirrorThird

end
