import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MirrorThirdMoveUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalSeams
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveUniqueness
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveUnits

/-!
# Every map of a third move is a lift up to a unit

Suppose that a comparison reads each allowed local surface of a third move as a unit times the
formal link of its two states. Then each allowed entry is such a multiple, for one exists at every
pair of states and the prescribed surfaces at normal states are local. The chain map identities
make the units one, as only zero kills the composites there, so every map of the move is a lift
up to a unit of a formal one.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_isLiftUpToUnit_three_of_localSurfaces`,
  `ClarkMorrisonWalker.FormalComparison.exists_isLiftUpToUnit_mirrorThree_of_localSurfaces`;
* `ClarkMorrisonWalker.FormalComparison.mirrorThree_projections_of_localSurfaces`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.FormalComparison

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  [BarNatan.IsValueFaithful G] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- If some surface is allowed and each allowed one is a unit times a morphism, then so is each
allowed entry. -/
private theorem exists_unit_of_isEntryOf {X Y : UndottedDisorientedCob R ω}
    {allowed : R → DisorientedSurface X.smoothing Y.smoothing → Prop} {x y : X ⟶ Y}
    (hex : ∃ c f, allowed c f)
    (hall : ∀ c f, allowed c f → IsUnit c ∧ ∀ hf, ∃ u : Rˣ,
      UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) • y)
    (hx : Triangle.IsEntryOf R ω allowed x) : ∃ u : Rˣ, x = (u : R) • y := by
  rcases hx with ⟨c, f, hcf, hf, rfl⟩ | ⟨hno, -⟩
  · obtain ⟨⟨v, rfl⟩, hf'⟩ := hall c f hcf
    obtain ⟨u, hu⟩ := hf' hf
    exact ⟨v * u, by rw [hu, smul_smul, Units.val_mul]⟩
  · obtain ⟨c, f, hcf⟩ := hex
    exact absurd hcf (hno c f)

/-- If some surface is allowed and each allowed one upside down is a unit times a morphism, then
so is each allowed entry upside down. -/
private theorem exists_unit_of_isReverseEntryOf {X Y : UndottedDisorientedCob R ω}
    {allowed : R → DisorientedSurface X.smoothing Y.smoothing → Prop} {x y : Y ⟶ X}
    (hex : ∃ c f, allowed c f)
    (hall : ∀ c f, allowed c f → IsUnit c ∧ ∀ hf, ∃ u : Rˣ,
      UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) • y)
    (hx : Triangle.IsReverseEntryOf R ω allowed x) : ∃ u : Rˣ, x = (u : R) • y := by
  rcases hx with ⟨c, f, hcf, hf, rfl⟩ | ⟨hno, -⟩
  · obtain ⟨⟨v, rfl⟩, hf'⟩ := hall c f hcf
    obtain ⟨u, hu⟩ := hf' hf
    exact ⟨v * u, by rw [hu, smul_smul, Units.val_mul]⟩
  · obtain ⟨c, f, hcf⟩ := hex
    exact absurd hcf (hno c f)

/-- Every disoriented map of a third move in the first configuration is a lift up to a unit of a
formal one, if the comparison reads every allowed local surface as a unit times the formal
link. -/
theorem exists_isLiftUpToUnit_three_of_localSurfaces (M : ReidemeisterThreeData D D')
    (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
    (hleft : ∀ B, (Triangle.ofThree M).IsStraight B →
      ∀ (f : DisorientedSurface (disorientedSmoothing D B)
        (disorientedSmoothing D ((Triangle.ofThree M).toggle B))),
      IsMinimalSeamSurface id (Triangle.ofThree M).corners (Triangle.ofThree M).keepOuter B
        ((Triangle.ofThree M).toggle B) f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) •
        κ.entry κ (linkEntry R hD hD B ((Triangle.ofThree M).toggle B)
          (M.leftLink B ((Triangle.ofThree M).toggle B))))
    (hright : ∀ B B', (Triangle.ofThree M).InIsotopyLayer B ∧
        B' = B.image (Triangle.ofThree M).position ∨
      (Triangle.ofThree M).IsStraight B ∧ (B' = B.image (Triangle.ofThree M).position ∨
        B' = ((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position) →
      ∀ (f : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')),
      IsMinimalSeamSurface (Triangle.ofThree M).position (Triangle.ofThree M).corners
        (Triangle.ofThree M).slideOuter
        B B' f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f hf = (u : R) •
        κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')))
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.three M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.three M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ := by
  set T := Triangle.ofThree M with hT
  have hL : ∀ B, T.IsStraight B → ∀ x, Triangle.IsEntryOf R ω
      (T.IsRetractEntry R B (T.toggle B)) x →
      ∃ c : R, x = c • κ.entry κ (linkEntry R hD hD B (T.toggle B)
        (M.leftLink B (T.toggle B))) := fun B hB x hx => by
    have hne : T.toggle B ≠ B := fun e => by
      obtain ⟨-, -, hb⟩ := (three_isStraight_iff M).1 hB
      exact hb (e ▸ three_toggle_eq M hB ▸ Finset.mem_insert_self _ _)
    have hiff : ∀ c f, T.IsRetractEntry R B (T.toggle B) c f ↔ IsUnit c ∧
        IsMinimalSeamSurface id T.corners T.keepOuter B (T.toggle B) f := fun c f => by
      rw [Triangle.IsRetractEntry, if_neg hne, if_pos ⟨hB, rfl⟩]
    have hP := (ReidemeisterThreeData.isFramedPair_of_isStraight hB).1
    obtain ⟨u, hu⟩ := exists_unit_of_isEntryOf
      ⟨1, _, (hiff _ _).2 ⟨isUnit_one, M.isMinimalSeamSurface_retract hP⟩⟩
      (fun c f hcf => ⟨((hiff c f).1 hcf).1, hleft B hB f ((hiff c f).1 hcf).2⟩) hx
    exact ⟨u, hu⟩
  have hR : ∀ B B', T.InIsotopyLayer B ∧ B' = B.image T.position ∨
      T.IsStraight B ∧ (B' = B.image T.position ∨ B' = (T.toggle B).image T.position) → ∀ x,
      Triangle.IsEntryOf R ω (T.IsSlideEntry R B B') x →
      ∃ u : Rˣ, x = (u : R) • κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) := by
    intro B B' hBB x hx
    refine exists_unit_of_isEntryOf ?_ (fun c f hcf => ?_) hx
    · by_cases hi : T.InIsotopyLayer B ∧ B' = B.image T.position
      · obtain ⟨hi, rfl⟩ := hi
        by_cases hn : T.IsNormalState B
        · refine ⟨if D.isPositive T.c = T.isotopyAt then -1 else 1,
            stateSurface (T.isSeamPairing_normalMate B (B.image T.position)) T.slideOuter, ?_⟩
          rw [Triangle.IsSlideEntry, if_pos ⟨hi, rfl⟩]
          exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => absurd hn h⟩
        · obtain ⟨i, hP⟩ := ReidemeisterThreeData.exists_isFramedPair_of_inIsotopyLayer hi
          exact ⟨1, _, (iff_of_eq (if_pos ⟨hi, rfl⟩)).2
            ⟨fun h _ => absurd h hn, fun _ => ⟨isUnit_one, M.isMinimalSeamSurface_slide hP⟩⟩⟩
      · have hs := hBB.resolve_left hi
        obtain ⟨-, hP₁, hP₂⟩ := ReidemeisterThreeData.isFramedPair_of_isStraight hs.1
        obtain rfl | rfl := hs.2
        · exact ⟨1, _, (iff_of_eq ((if_neg hi).trans (if_pos hs))).2
            ⟨isUnit_one, M.isMinimalSeamSurface_slide hP₁⟩⟩
        · exact ⟨1, _, (iff_of_eq ((if_neg hi).trans (if_pos hs))).2
            ⟨isUnit_one, M.isMinimalSeamSurface_slide hP₂⟩⟩
    · rw [Triangle.IsSlideEntry] at hcf
      by_cases hi : T.InIsotopyLayer B ∧ B' = B.image T.position
      · rw [if_pos hi] at hcf
        obtain ⟨hn, hn'⟩ := hcf
        by_cases hN : T.IsNormalState B
        · obtain ⟨rfl, rfl⟩ := hn hN hi.2
          obtain ⟨-, rfl⟩ := hi
          refine ⟨?_, hright _ _ hBB _ (isMinimalSeamSurface_normal_three M hN)⟩
          by_cases hp : D.isPositive T.c = T.isotopyAt
          · rw [if_pos hp]
            exact isUnit_one.neg
          · rw [if_neg hp]
            exact isUnit_one
        · exact ⟨(hn' hN).1, hright _ _ hBB _ (hn' hN).2⟩
      · rw [if_neg hi, if_pos (hBB.resolve_left hi)] at hcf
        exact ⟨hcf.1, hright _ _ hBB _ hcf.2⟩
  refine κ.exists_isLiftUpToUnit_three κ' M
    (fun g hg hd => κ.eq_entry_leftLink M κ' hL (fun B hB c => ?_) hg hd)
    (fun g' hg' hd => κ.exists_unit_entry_rightLink M κ' hR (fun B x hB hx c hc => ?_)
      (fun B hB c => κ.eq_zero_of_smul_threeStraight κ' M hB c) hg' hd) hφ
  · exact κ.eq_zero_of_smul_edgeMap
      (Finset.covBy_insert ((three_isStraight_iff M).1 hB).2.2)
  · exact κ.eq_zero_of_smul_threeLayer κ' M (Finset.covBy_insert hx)
      (Finset.mem_insert_of_mem (of_decide_eq_true hB)) hc

/-- If the comparison reads every allowed local surface, upside down, as a unit times the formal
link, then the allowed projections that are chain maps are the formal one before the slide and one
unit times it after. -/
theorem mirrorThree_projections_of_localSurfaces
    (M : ReidemeisterThreeData D.mirror D'.mirror)
    (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
    (hleft : ∀ J, (Triangle.ofMirrorThree M).IsStraight J →
      ∀ (f : DisorientedSurface (disorientedSmoothing D J)
        (disorientedSmoothing D ((Triangle.ofMirrorThree M).toggle J))),
      IsMinimalSeamSurface id (Triangle.ofMirrorThree M).corners
        (Triangle.ofMirrorThree M).keepOuter J
        ((Triangle.ofMirrorThree M).toggle J) f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) •
        κ.entry κ (mirrorEntry R hD hD ((Triangle.ofMirrorThree M).toggle J) J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
            (((Triangle.ofMirrorThree M).toggle J)ᶜ : Finset (Fin D.numCrossings)))))
    (hright : ∀ A J, (Triangle.ofMirrorThree M).InIsotopyLayer J ∧
        A = J.image (Triangle.ofMirrorThree M).position ∨
      (Triangle.ofMirrorThree M).IsStraight J ∧
        (A = J.image (Triangle.ofMirrorThree M).position ∨
          A = ((Triangle.ofMirrorThree M).toggle J).image (Triangle.ofMirrorThree M).position) →
      ∀ (f : DisorientedSurface (disorientedSmoothing D J) (disorientedSmoothing D' A)),
      IsMinimalSeamSurface (Triangle.ofMirrorThree M).position (Triangle.ofMirrorThree M).corners
        (Triangle.ofMirrorThree M).slideOuter J A f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) •
        κ'.entry κ (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings))))) :
    (∀ g : ∀ A J, StateHom (D := D) (D' := D) R ω A J,
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        Triangle.IsReverseEntryOf R ω ((Triangle.ofMirrorThree M).IsRetractEntry R J A) (g A J)) →
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D A C ≫ g C J =
        ∑ J₁ ∈ Finset.univ.filter (Triangle.ofMirrorThree M).InSummand,
          g A J₁ ≫ ∑ C, edgeMap ω D J₁ C ≫ g C J) →
      ∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        g A J = κ.entry κ (mirrorEntry R hD hD A J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D.numCrossings))))) ∧
    ∀ g' : ∀ A J, StateHom (D := D') (D' := D) R ω A J,
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        Triangle.IsReverseEntryOf R ω ((Triangle.ofMirrorThree M).IsSlideEntry R J A) (g' A J)) →
      (∀ A J, (Triangle.ofMirrorThree M).InSummand J → ∑ C, edgeMap ω D' A C ≫ g' C J =
        ∑ J₁ ∈ Finset.univ.filter (Triangle.ofMirrorThree M).InSummand, g' A J₁ ≫
          ∑ C, edgeMap ω D J₁ C ≫ κ.entry κ (mirrorEntry R hD hD C J
            (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
              (Cᶜ : Finset (Fin D.numCrossings))))) →
      ∃ u : Rˣ, ∀ A J, (Triangle.ofMirrorThree M).InSummand J →
        g' A J = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Aᶜ : Finset (Fin D'.numCrossings)))) := by
  set T := Triangle.ofMirrorThree M with hT
  have hL : ∀ J, T.IsStraight J → ∀ x, Triangle.IsReverseEntryOf R ω
      (T.IsRetractEntry R J (T.toggle J)) x →
      ∃ c : R, x = c • κ.entry κ (mirrorEntry R hD hD (T.toggle J) J
        (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
          ((T.toggle J)ᶜ : Finset (Fin D.numCrossings)))) := fun J hJ x hx => by
    have hne : T.toggle J ≠ J := fun e => by
      have ha : T.a ∉ J := of_decide_eq_false hJ.2.1
      have : T.a ∈ T.toggle J := by
        simp [Triangle.toggle, Finset.mem_symmDiff, ha]
      exact ha (e ▸ this)
    have hiff : ∀ c f, T.IsRetractEntry R J (T.toggle J) c f ↔ IsUnit c ∧
        IsMinimalSeamSurface id T.corners T.keepOuter J (T.toggle J) f := fun c f => by
      rw [Triangle.IsRetractEntry, if_neg hne, if_pos ⟨hJ, rfl⟩]
    have hP := (M.isFramedPair_mirror_of_isStraight hJ).1
    obtain ⟨u, hu⟩ := exists_unit_of_isReverseEntryOf
      ⟨1, _, (hiff _ _).2 ⟨isUnit_one, M.isMinimalSeamSurface_mirror_retract hP⟩⟩
      (fun c f hcf => ⟨((hiff c f).1 hcf).1, hleft J hJ f ((hiff c f).1 hcf).2⟩) hx
    exact ⟨u, hu⟩
  have hR : ∀ A J, T.InIsotopyLayer J ∧ A = J.image T.position ∨
      T.IsStraight J ∧ (A = J.image T.position ∨ A = (T.toggle J).image T.position) → ∀ x,
      Triangle.IsReverseEntryOf R ω (T.IsSlideEntry R J A) x →
      ∃ u : Rˣ, x = (u : R) • κ'.entry κ (mirrorEntry R hD' hD A J
        (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings)))) := by
    intro A J hAJ x hx
    refine exists_unit_of_isReverseEntryOf ?_ (fun c f hcf => ?_) hx
    · by_cases hi : T.InIsotopyLayer J ∧ A = J.image T.position
      · obtain ⟨hi, rfl⟩ := hi
        by_cases hn : T.IsNormalState J
        · refine ⟨if D.isPositive T.c = T.isotopyAt then -1 else 1,
            stateSurface (T.isSeamPairing_normalMate J (J.image T.position)) T.slideOuter, ?_⟩
          rw [Triangle.IsSlideEntry, if_pos ⟨hi, rfl⟩]
          exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun h => absurd hn h⟩
        · obtain ⟨i, hP⟩ := M.exists_isFramedPair_mirror_of_inIsotopyLayer hi
          exact ⟨1, _, (iff_of_eq (if_pos ⟨hi, rfl⟩)).2
            ⟨fun h _ => absurd h hn, fun _ => ⟨isUnit_one, M.isMinimalSeamSurface_mirror_slide hP⟩⟩⟩
      · have hs := hAJ.resolve_left hi
        obtain ⟨-, hP₁, hP₂⟩ := M.isFramedPair_mirror_of_isStraight hs.1
        obtain rfl | rfl := hs.2
        · exact ⟨1, _, (iff_of_eq ((if_neg hi).trans (if_pos hs))).2
            ⟨isUnit_one, M.isMinimalSeamSurface_mirror_slide hP₁⟩⟩
        · exact ⟨1, _, (iff_of_eq ((if_neg hi).trans (if_pos hs))).2
            ⟨isUnit_one, M.isMinimalSeamSurface_mirror_slide hP₂⟩⟩
    · rw [Triangle.IsSlideEntry] at hcf
      by_cases hi : T.InIsotopyLayer J ∧ A = J.image T.position
      · rw [if_pos hi] at hcf
        obtain ⟨hn, hn'⟩ := hcf
        by_cases hN : T.IsNormalState J
        · obtain ⟨rfl, rfl⟩ := hn hN hi.2
          obtain ⟨-, rfl⟩ := hi
          refine ⟨?_, hright _ _ hAJ _ (isMinimalSeamSurface_normal_mirrorThree M hN)⟩
          by_cases hp : D.isPositive T.c = T.isotopyAt
          · rw [if_pos hp]
            exact isUnit_one.neg
          · rw [if_neg hp]
            exact isUnit_one
        · exact ⟨(hn' hN).1, hright _ _ hAJ _ (hn' hN).2⟩
      · rw [if_neg hi, if_pos (hAJ.resolve_left hi)] at hcf
        exact ⟨hcf.1, hright _ _ hAJ _ hcf.2⟩
  refine ⟨fun g hg hd => κ.eq_entry_mirrorLeftLink M κ' hL (fun J hJ c => ?_) hg hd,
    fun g' hg' hd => κ.exists_unit_entry_mirrorRightLink M κ' hR
      (fun J x hJ _ hx c hc => κ.eq_zero_of_smul_mirrorThreeLayer κ' M
        (Finset.covBy_insert hx) hJ hc)
      (fun J hJ c => κ.eq_zero_of_smul_mirrorThreeStraight κ' M hJ c) hg' hd⟩
  exact κ.eq_zero_of_smul_edgeMap (Finset.erase_covBy (of_decide_eq_true hJ.2.2))

/-- Every disoriented map of a third move in the second configuration is a lift up to a unit of a
formal one, if the comparison reads every allowed local surface, upside down, as a unit times the
formal link. -/
theorem exists_isLiftUpToUnit_mirrorThree_of_localSurfaces
    (M : ReidemeisterThreeData D.mirror D'.mirror)
    (κ : FormalComparison G hD) (κ' : FormalComparison G hD')
    (hleft : ∀ J, (Triangle.ofMirrorThree M).IsStraight J →
      ∀ (f : DisorientedSurface (disorientedSmoothing D J)
        (disorientedSmoothing D ((Triangle.ofMirrorThree M).toggle J))),
      IsMinimalSeamSurface id (Triangle.ofMirrorThree M).corners
        (Triangle.ofMirrorThree M).keepOuter J
        ((Triangle.ofMirrorThree M).toggle J) f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) •
        κ.entry κ (mirrorEntry R hD hD ((Triangle.ofMirrorThree M).toggle J) J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
            (((Triangle.ofMirrorThree M).toggle J)ᶜ : Finset (Fin D.numCrossings)))))
    (hright : ∀ A J, (Triangle.ofMirrorThree M).InIsotopyLayer J ∧
        A = J.image (Triangle.ofMirrorThree M).position ∨
      (Triangle.ofMirrorThree M).IsStraight J ∧
        (A = J.image (Triangle.ofMirrorThree M).position ∨
          A = ((Triangle.ofMirrorThree M).toggle J).image (Triangle.ofMirrorThree M).position) →
      ∀ (f : DisorientedSurface (disorientedSmoothing D J) (disorientedSmoothing D' A)),
      IsMinimalSeamSurface (Triangle.ofMirrorThree M).position (Triangle.ofMirrorThree M).corners
        (Triangle.ofMirrorThree M).slideOuter J A f →
      ∀ hf, ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω) f.reverse hf = (u : R) •
        κ'.entry κ (mirrorEntry R hD' hD A J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
          (Aᶜ : Finset (Fin D'.numCrossings)))))
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap φ) :
    ∃ φ₀, (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD' φ₀ ∧
      κ.IsLiftUpToUnit κ' φ₀ φ := by
  obtain ⟨hl, hr⟩ := mirrorThree_projections_of_localSurfaces M κ κ' hleft hright
  exact κ.exists_isLiftUpToUnit_mirrorThree κ' M hl hr hφ

end Canon.ClarkMorrisonWalker.FormalComparison
