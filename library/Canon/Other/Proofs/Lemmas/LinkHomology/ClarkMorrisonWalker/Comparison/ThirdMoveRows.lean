import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.EdgeUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ThirdMoveEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SlideUnits

/-!
# The rows of a map that carries the inclusions of a third move

A map that carries the inclusions takes the chain rule from the inclusion before the slide to that
after it, and both inclusions are supported at few states. At a straight state this gives the row
from it into the layer of the isotopy, composed to the state with all three corners changed.

## Main results

* `ClarkMorrisonWalker.carried_row`;
* `ClarkMorrisonWalker.straightRow_eq`, `ClarkMorrisonWalker.isotopyRow_eq`,
  `ClarkMorrisonWalker.bigonRow_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)
open Triangle (ofThree)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram} {h : IsSquareZero R ω D}
  {h' : IsSquareZero R ω D'} {M : ReidemeisterThreeData D D'}
  {g : ∀ B A, StateHom (D := D) (D' := D) R ω B A}
  {g' : ∀ B B', StateHom (D := D) (D' := D') R ω B B'}

/-- A carried inclusion obeys the chain rule of the inclusion it comes from. -/
theorem carried_row {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hgd : ∀ B C, (ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C)
    (hrow : ∀ B B', (ofThree M).InSummand B → ∑ A, g B A ≫ mapEntry φ A B' = g' B B')
    {B : Finset (Fin D.numCrossings)} (hB : (ofThree M).InSummand B)
    (C : Finset (Fin D'.numCrossings)) :
    ∑ B', g' B B' ≫ edgeMap ω D' B' C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g' B₁ C := by
  calc ∑ B', g' B B' ≫ edgeMap ω D' B' C
      = ∑ B', ∑ A, g B A ≫ mapEntry φ A B' ≫ edgeMap ω D' B' C :=
        Finset.sum_congr rfl fun B' _ => by
          rw [← hrow B B' hB, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun A _ => Category.assoc _ _ _
    _ = ∑ A₁, (∑ A, g B A ≫ edgeMap ω D A A₁) ≫ mapEntry φ A₁ C := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun A₁ _ => Preadditive.sum_comp _ _ _]
        refine Eq.trans ?_ Finset.sum_comm
        exact Finset.sum_congr rfl fun A _ => by
          rw [← Preadditive.comp_sum, sum_mapEntry_comp_edgeMap, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun A₁ _ => (Category.assoc _ _ _).symm
    _ = _ := by
        rw [Finset.sum_congr rfl fun A₁ _ =>
          (congrArg (· ≫ _) (hgd B A₁ hB)).trans (Preadditive.sum_comp _ _ _), Finset.sum_comm]
        exact Finset.sum_congr rfl fun B₁ hB₁ => by
          rw [Finset.sum_congr rfl fun A _ => Category.assoc _ _ _, ← Preadditive.comp_sum,
            hrow B₁ C (Finset.mem_filter.1 hB₁).2]

section support

variable (hg : ∀ B A, (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsRetractEntry R B A) (g B A))
  (hg' : ∀ B B', (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsSlideEntry R B B') (g' B B'))
  {B A : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}

include hg in
/-- The inclusion is the identity on the diagonal. -/
theorem retractEntry_self (hB : (ofThree M).InSummand B) : g B B = 𝟙 _ := by
  rcases hg B B hB with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
  · simp only [Triangle.IsRetractEntry, if_true] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rw [hx, one_smul]
    exact stateHom_crossingMate_refl D B
  · exact absurd (by unfold Triangle.IsRetractEntry; rw [if_pos rfl]; exact ⟨rfl, rfl⟩)
      (hno 1 (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B B) (samePoint D)))

include hg in
/-- Off the diagonal it leads from straight states to their bigons only. -/
theorem retractEntry_eq_zero (hB : (ofThree M).InSummand B) (hA : A ≠ B)
    (hno : (ofThree M).IsStraight B → A ≠ (ofThree M).toggle B) : g B A = 0 := by
  rcases hg B A hB with ⟨c, f, hf, -, -⟩ | ⟨-, hx⟩
  · rw [Triangle.IsRetractEntry, if_neg hA, if_neg fun h => hno h.1 h.2] at hf
    exact hf.elim
  · exact hx

include hg in
/-- The correction at a straight state is a multiple of a local surface. -/
theorem exists_retractEntry (hB : (ofThree M).IsStraight B) :
    ∃ (c : R) (f : DisorientedSurface (disorientedSmoothing D B)
        (disorientedSmoothing D ((ofThree M).toggle B))),
      IsMinimalSeamSurface id (ofThree M).corners (ofThree M).keepOuter B ((ofThree M).toggle B) f ∧
      ∃ hf : f.IsUndotted,
        g B ((ofThree M).toggle B) = c • UndottedDisorientedCob.ofSurface f hf := by
  have hne : (ofThree M).toggle B ≠ B := fun e => by
    have ha : M.crossingA ∈ B := of_decide_eq_true hB.2.1
    rw [three_toggle_eq M hB] at e
    rw [← e] at ha
    simp [M.crossing_ne.1] at ha
  rcases hg B _ (.inr hB) with ⟨c, f, hf, hfu, hx⟩ | ⟨-, hx⟩
  · rw [Triangle.IsRetractEntry, if_neg hne, if_pos ⟨hB, rfl⟩] at hf
    exact ⟨c, f, hf.2, hfu, hx⟩
  · exact ⟨0, _, M.isMinimalSeamSurface_retract
        (ReidemeisterThreeData.isFramedPair_of_isStraight hB).1,
      DisorientedSurface.isUndotted_ofLinks _ _, hx.trans (zero_smul R _).symm⟩

include hg' in
/-- After the slide a state of the layer of the isotopy goes to its image only, and a straight
one to its image and that of its bigon. -/
theorem slideEntry_eq_zero (hB : (ofThree M).InSummand B)
    (hiso : (ofThree M).InIsotopyLayer B → B' ≠ B.image (ofThree M).position)
    (hstr : (ofThree M).IsStraight B → B' ≠ B.image (ofThree M).position ∧
      B' ≠ ((ofThree M).toggle B).image (ofThree M).position) : g' B B' = 0 := by
  rcases hg' B B' hB with ⟨c, f, hf, -, -⟩ | ⟨-, hx⟩
  · rw [Triangle.IsSlideEntry, if_neg fun h => hiso h.1 h.2,
      if_neg fun h => h.2.elim (hstr h.1).1 (hstr h.1).2] at hf
    exact hf.elim
  · exact hx

include hg' in
/-- Off the normal states the component to an image is a multiple of a local surface. -/
theorem exists_slideEntry
    (hBB : (ofThree M).InIsotopyLayer B ∧ ¬(ofThree M).IsNormalState B ∧
        B' = B.image (ofThree M).position ∨
      (ofThree M).IsStraight B ∧ B' = ((ofThree M).toggle B).image (ofThree M).position) :
    ∃ (c : R) (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')),
      IsMinimalSeamSurface (ofThree M).position (ofThree M).corners (ofThree M).slideOuter B B' f ∧
      ∃ hf : f.IsUndotted, g' B B' = c • UndottedDisorientedCob.ofSurface f hf := by
  obtain ⟨f₀, hf₀, hu₀⟩ : ∃ f, IsMinimalSeamSurface (ofThree M).position (ofThree M).corners
      (ofThree M).slideOuter B B' f ∧ f.IsUndotted := by
    rcases hBB with ⟨hB, -, rfl⟩ | ⟨hB, rfl⟩
    · obtain ⟨i, hP⟩ := M.exists_isFramedPair_of_inIsotopyLayer hB
      exact ⟨_, M.isMinimalSeamSurface_slide hP, DisorientedSurface.isUndotted_ofLinks _ _⟩
    · exact ⟨_, M.isMinimalSeamSurface_slide
          (ReidemeisterThreeData.isFramedPair_of_isStraight hB).2.2,
        DisorientedSurface.isUndotted_ofLinks _ _⟩
  rcases hg' B B' (hBB.imp (·.1) (·.1)) with ⟨c, f, hf, hfu, hx⟩ | ⟨-, hx⟩
  swap
  · exact ⟨0, f₀, hf₀, hu₀, hx.trans (zero_smul R _).symm⟩
  rcases hBB with ⟨hB, hn, hB'⟩ | ⟨hB, hB'⟩
  · rw [Triangle.IsSlideEntry, if_pos ⟨hB, hB'⟩] at hf
    exact ⟨c, f, (hf.2 hn).2, hfu, hx⟩
  · have hiso : ¬(ofThree M).InIsotopyLayer B := fun h => by
      have := h.symm.trans hB.1
      revert this
      cases (ofThree M).isotopyAt <;> decide
    rw [Triangle.IsSlideEntry, if_neg fun h => hiso h.1, if_pos ⟨hB, .inr hB'⟩] at hf
    exact ⟨c, f, hf.2, hfu, hx⟩

include hg' in
/-- The component at a normal state of a disoriented layer of the isotopy. -/
theorem slideEntry_normalState (hc : D.isPositive M.crossingC = true)
    (hB : (ofThree M).IsNormalState B) :
    g' B (B.image (ofThree M).position) = (-1 : R) • stateHom R ω
      ((ofThree M).isSeamPairing_normalMate B (B.image (ofThree M).position))
      (ofThree M).slideOuter := by
  have hc' : D.isPositive (ofThree M).c = (ofThree M).isotopyAt := hc
  rcases hg' B _ (.inl hB.1) with ⟨c, f, hf, hfu, hx⟩ | ⟨hno, -⟩
  · rw [Triangle.IsSlideEntry, if_pos ⟨hB.1, rfl⟩] at hf
    obtain ⟨rfl, rfl⟩ := hf.1 hB rfl
    rw [hx, if_pos hc']
    rfl
  · refine absurd ?_ (hno (-1) (stateSurface
      ((ofThree M).isSeamPairing_normalMate B (B.image (ofThree M).position))
      (ofThree M).slideOuter))
    rw [Triangle.IsSlideEntry, if_pos ⟨hB.1, rfl⟩, if_pos hc']
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => absurd hB h⟩

end support

section rows

variable (hg : ∀ B A, (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsRetractEntry R B A) (g B A))
  (hg' : ∀ B B', (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsSlideEntry R B B') (g' B B'))
  (hgd : ∀ B C, (ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
    ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
      (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C)
  (hrow' : ∀ B C, (ofThree M).InSummand B → ∑ B', g' B B' ≫ edgeMap ω D' B' C =
    ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
      (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g' B₁ C)

include hg hg' hrow'

/-- From a state of the layer of the isotopy into an image of such a state. -/
theorem isotopyRow_eq {B S : Finset (Fin D.numCrossings)}
    (hB : M.crossingC ∈ B) (hS : M.crossingC ∈ S) :
    g' B (B.image (ofThree M).position) ≫
        edgeMap ω D' (B.image (ofThree M).position) (S.image (ofThree M).position) =
      edgeMap ω D B S ≫ g' S (S.image (ofThree M).position) := by
  have hiso : ∀ X, M.crossingC ∈ X → (ofThree M).InIsotopyLayer X := fun X hX => decide_eq_true hX
  have hns : ∀ X, M.crossingC ∈ X → ¬(ofThree M).IsStraight X := fun X hX h =>
    absurd hX (of_decide_eq_false h.1)
  have hBs : (ofThree M).InSummand B := .inl (hiso B hB)
  have := hrow' B (S.image (ofThree M).position) hBs
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun B' _ hB' => by
      rw [slideEntry_eq_zero hg' hBs (fun _ => hB') fun h => absurd h (hns B hB),
        Limits.zero_comp],
    Finset.sum_eq_single_of_mem S (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (hiso S hS)⟩)
      fun B₁ hB₁ hne => ?_] at this
  · rwa [Finset.sum_eq_single_of_mem B (Finset.mem_univ _) fun A _ hA => by
      rw [retractEntry_eq_zero hg hBs hA fun h => absurd h (hns B hB), Limits.zero_comp],
      retractEntry_self hg hBs, Category.id_comp] at this
  · rw [slideEntry_eq_zero hg' (Finset.mem_filter.1 hB₁).2
      (fun _ e => hne (Finset.image_injective (ofThree M).position.injective e.symm))
      fun hs => ?_, Limits.comp_zero]
    constructor
    · exact fun e => hne (Finset.image_injective (ofThree M).position.injective e.symm)
    · intro e
      have hc := Finset.image_injective (ofThree M).position.injective e ▸ hS
      rw [three_toggle_eq M hs] at hc
      simp [M.crossing_ne.2.1.symm, M.crossing_ne.2.2.symm,
        show M.crossingC ∉ B₁ from of_decide_eq_false hs.1] at hc

/-- From a straight state into the image of a state of the layer of the isotopy, where only the
component to the image of the bigon is followed by an edge. -/
theorem straightRow_eq {O S : Finset (Fin D.numCrossings)} (hO : (ofThree M).IsStraight O)
    (hS : M.crossingC ∈ S) (hOS : ¬IsEdge O S)
    (hO' : ¬IsEdge (O.image (ofThree M).position) (S.image (ofThree M).position)) :
    g' O (((ofThree M).toggle O).image (ofThree M).position) ≫
        edgeMap ω D' (((ofThree M).toggle O).image (ofThree M).position)
          (S.image (ofThree M).position) =
      g O ((ofThree M).toggle O) ≫ edgeMap ω D ((ofThree M).toggle O) S ≫
        g' S (S.image (ofThree M).position) := by
  have hOs : (ofThree M).InSummand O := .inr hO
  have hniso : ¬(ofThree M).InIsotopyLayer O := fun h =>
    absurd (of_decide_eq_true h) (of_decide_eq_false hO.1)
  have hne : O ≠ (ofThree M).toggle O := fun e => by
    have ha : M.crossingA ∈ O := of_decide_eq_true hO.2.1
    rw [e, three_toggle_eq M hO] at ha
    simp [M.crossing_ne.1] at ha
  have := hrow' O (S.image (ofThree M).position) hOs
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun B' _ hB' => ?_,
    Finset.sum_eq_single_of_mem S
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (decide_eq_true hS)⟩)
      fun B₁ hB₁ hneS => ?_] at this
  · rwa [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun A _ hA => ?_,
      Category.assoc] at this
    by_cases hAO : A = O
    · subst hAO
      rw [edgeMap, if_neg hOS, Limits.comp_zero]
    · rw [retractEntry_eq_zero hg hOs hAO fun _ => hA, Limits.zero_comp]
  · rw [slideEntry_eq_zero hg' (Finset.mem_filter.1 hB₁).2
      (fun _ e => hneS (Finset.image_injective (ofThree M).position.injective e.symm))
      fun hs => ?_, Limits.comp_zero]
    constructor
    · exact fun e => hneS (Finset.image_injective (ofThree M).position.injective e.symm)
    · intro e
      have hc := Finset.image_injective (ofThree M).position.injective e ▸ hS
      rw [three_toggle_eq M hs] at hc
      simp [M.crossing_ne.2.1.symm, M.crossing_ne.2.2.symm,
        show M.crossingC ∉ B₁ from of_decide_eq_false hs.1] at hc
  · by_cases h₁ : B' = O.image (ofThree M).position
    · subst h₁
      rw [edgeMap, if_neg hO', Limits.comp_zero]
    · rw [slideEntry_eq_zero hg' hOs (fun h => absurd h hniso) fun _ => ⟨h₁, hB'⟩,
        Limits.zero_comp]

omit hg' hrow'
include hgd

/-- The correction at a straight state closes the square to the state with both corners one. -/
theorem bigonRow_eq {O : Finset (Fin D.numCrossings)} (hO : (ofThree M).IsStraight O) :
    edgeMap ω D O (insert M.crossingB O) + g O ((ofThree M).toggle O) ≫
      edgeMap ω D ((ofThree M).toggle O) (insert M.crossingB O) = 0 := by
  have hOs : (ofThree M).InSummand O := .inr hO
  obtain ⟨hc, ha, hb⟩ := (three_isStraight_iff M).1 hO
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hX : ¬(ofThree M).InSummand (insert M.crossingB O) := by
    rw [three_inSummand_iff]
    simp [ReidemeisterThreeData.InSummand, hc, hbc.symm, hab]
  have hne : O ≠ (ofThree M).toggle O := fun e => by
    have := e ▸ ha
    rw [three_toggle_eq M hO] at this
    simp [hab] at this
  have := hgd O (insert M.crossingB O) hOs
  rw [Finset.sum_eq_zero (s := Finset.univ.filter _) fun B₁ hB₁ => ?_,
    Finset.sum_eq_add_of_mem O ((ofThree M).toggle O) (Finset.mem_univ _) (Finset.mem_univ _) hne
      fun A _ hA => by rw [retractEntry_eq_zero hg hOs hA.1 fun _ => hA.2, Limits.zero_comp],
    retractEntry_self hg hOs, Category.id_comp] at this
  · exact this
  · have hB₁s := (Finset.mem_filter.1 hB₁).2
    rw [retractEntry_eq_zero hg hB₁s (fun e => hX (by rw [e]; exact hB₁s)) fun hs e => ?_,
      Limits.comp_zero]
    have : M.crossingA ∈ (ofThree M).toggle B₁ := e ▸ Finset.mem_insert_of_mem ha
    rw [three_toggle_eq M hs] at this
    simp [hab] at this

end rows

end Canon.ClarkMorrisonWalker

end
