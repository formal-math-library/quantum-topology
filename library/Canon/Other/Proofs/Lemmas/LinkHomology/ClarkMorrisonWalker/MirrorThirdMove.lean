import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.MirrorThirdMoveRetract
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointReverse
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMove

/-!
# The map of a third move in the second configuration from the formal one

There the formal maps carry projections onto the common retract back. Under a comparison of
disoriented complexes with formal brackets these become projections by surfaces with local seams
upside down. Once these have units as coefficients, one unit at all normalised components, the
formal homotopy equivalence, rescaled by that unit, is a map of the move, with a homotopy
inverse, both of degree zero.

## Main results

* `Canon.ClarkMorrisonWalker.exists_isDisorientedMoveMap_mirrorThree`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}
  (M : ReidemeisterThreeData D.mirror D'.mirror)

theorem mirrorThree_inIsotopyLayer_iff {J : Finset (Fin D.numCrossings)} :
    (Triangle.ofMirrorThree M).InIsotopyLayer J ↔ (Triangle.ofMirrorThree M).c ∈ Jᶜ :=
  ⟨fun h => Finset.mem_compl.2 (of_decide_eq_false h),
    fun h => decide_eq_false (Finset.mem_compl.1 h)⟩

theorem mirrorThree_isStraight_iff {J : Finset (Fin D.numCrossings)} :
    (Triangle.ofMirrorThree M).IsStraight J ↔
      (Triangle.ofMirrorThree M).c ∉ Jᶜ ∧ (Triangle.ofMirrorThree M).a ∈ Jᶜ ∧
        (Triangle.ofMirrorThree M).b ∉ Jᶜ :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨fun h => Finset.mem_compl.1 h (of_decide_eq_true h₁),
      Finset.mem_compl.2 (of_decide_eq_false h₂),
      fun h => Finset.mem_compl.1 h (of_decide_eq_true h₃)⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨decide_eq_true (by_contra fun h => h₁ (Finset.mem_compl.2 h)),
      decide_eq_false (Finset.mem_compl.1 h₂),
      decide_eq_true (by_contra fun h => h₃ (Finset.mem_compl.2 h))⟩⟩

theorem mirrorThree_inSummand_iff {J : Finset (Fin D.numCrossings)} :
    (Triangle.ofMirrorThree M).InSummand J ↔
      M.InSummand (Jᶜ : Finset (Fin D.numCrossings)) :=
  ⟨fun h => h.elim (fun h => .inl ((mirrorThree_inIsotopyLayer_iff M).1 h))
      fun h => .inr ((mirrorThree_isStraight_iff M).1 h).2,
    fun h => (em ((Triangle.ofMirrorThree M).c ∈ Jᶜ)).imp (mirrorThree_inIsotopyLayer_iff M).2
      fun hc => (mirrorThree_isStraight_iff M).2 ⟨hc, h.resolve_left hc⟩⟩

theorem mirrorThree_compl_toggle {J : Finset (Fin D.numCrossings)}
    (hJ : (Triangle.ofMirrorThree M).IsStraight J) :
    ((Triangle.ofMirrorThree M).toggle J)ᶜ =
      insert (Triangle.ofMirrorThree M).b (Jᶜ.erase (Triangle.ofMirrorThree M).a) := by
  obtain ⟨-, ha, hb⟩ := (mirrorThree_isStraight_iff M).1 hJ
  rw [Finset.mem_compl] at ha hb
  rw [not_not] at hb
  have hab : (Triangle.ofMirrorThree M).a ≠ (Triangle.ofMirrorThree M).b := fun e => ha (e ▸ hb)
  ext x
  simp only [Triangle.toggle, Finset.mem_compl, Finset.mem_symmDiff, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_erase]
  rcases eq_or_ne x (Triangle.ofMirrorThree M).a with rfl | hxa
  · simp [ha, hab]
  rcases eq_or_ne x (Triangle.ofMirrorThree M).b with rfl | hxb
  · simp [hb]
  simp [hxa, hxb]

theorem mirrorThree_compl_image (S : Finset (Fin D.numCrossings)) :
    ((S.image (Triangle.ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)) =
      (Sᶜ : Finset (Fin D.numCrossings)).image M.samePlace := by
  ext x
  obtain ⟨x, rfl⟩ := (Triangle.ofMirrorThree M).position.surjective x
  rw [Finset.mem_compl, (Triangle.ofMirrorThree M).position.injective.mem_finset_image]
  exact Finset.mem_compl.symm.trans M.samePlace_injective.mem_finset_image.symm

variable [G.Additive] (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

open scoped Classical in
/-- A map of a third move in the second configuration, with a homotopy inverse, both of degree
zero, from the formal one: given that the formal entries are units times surfaces with local
seams upside down, and one unit times allowed components at every normal state. -/
theorem exists_isDisorientedMoveMap_mirrorThree {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (hω : (ω : R) ^ 2 = -1)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R 0 X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    (hleft : ∀ J, (Triangle.ofMirrorThree M).IsStraight J →
      ∃ (c : R) (f : DisorientedSurface _ _),
      (IsUnit c ∧ IsMinimalSeamSurface id (Triangle.ofMirrorThree M).corners
        (Triangle.ofMirrorThree M).keepOuter J ((Triangle.ofMirrorThree M).toggle J) f) ∧
      ∃ hf : f.reverse.IsUndotted,
        κ.entry κ (mirrorEntry R hD hD ((Triangle.ofMirrorThree M).toggle J) J
          (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
            ((Triangle.ofMirrorThree M).toggle J)ᶜ)) =
        c • UndottedDisorientedCob.ofSurface f.reverse hf)
    (hright : ∀ J B', ((Triangle.ofMirrorThree M).IsStraight J ∧
        (B' = J.image (Triangle.ofMirrorThree M).position ∨
          B' = ((Triangle.ofMirrorThree M).toggle J).image (Triangle.ofMirrorThree M).position) ∨
      (Triangle.ofMirrorThree M).InIsotopyLayer J ∧ ¬(Triangle.ofMirrorThree M).IsNormalState J ∧
        B' = J.image (Triangle.ofMirrorThree M).position) →
      ∃ (c : R) (f : DisorientedSurface _ _),
      (IsUnit c ∧ IsMinimalSeamSurface (Triangle.ofMirrorThree M).position
        (Triangle.ofMirrorThree M).corners (Triangle.ofMirrorThree M).slideOuter J B' f) ∧
      ∃ hf : f.reverse.IsUndotted, κ'.entry κ (mirrorEntry R hD' hD B' J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (B'ᶜ : Finset (Fin D'.numCrossings)))) =
        c • UndottedDisorientedCob.ofSurface f.reverse hf)
    (hnormal : ∃ u : Rˣ, ∀ J, (Triangle.ofMirrorThree M).IsNormalState J →
      ∃ (c : R) (f : DisorientedSurface _ _),
        (Triangle.ofMirrorThree M).IsSlideEntry R J (J.image (Triangle.ofMirrorThree M).position)
          c f ∧
        ∃ hf : f.reverse.IsUndotted,
          κ'.entry κ (mirrorEntry R hD' hD (J.image (Triangle.ofMirrorThree M).position) J
            (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
              ((J.image (Triangle.ofMirrorThree M).position)ᶜ : Finset (Fin D'.numCrossings)))) =
          ((u : R) * c) • UndottedDisorientedCob.ofSurface f.reverse hf) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.mirrorThree M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      ∃ (v : Rˣ) (φ₀ : _), (ReidemeisterMove.mirrorThree M).IsFormalMoveMap R hD hD' φ₀ ∧
        φ = κ.lift (κ'.scale v) φ₀ := by
  set T := Triangle.ofMirrorThree M with hT
  obtain ⟨u, hu⟩ := hnormal
  obtain ⟨e, F, hF, hφ, he, he', hform, hcol⟩ :=
    M.exists_homotopyEquiv_carrying_projections R hD hD'
  let v : Rˣ := u
  let κv := κ'.scale v
  have hn : D'.numNegative = D.numNegative := M.numNegative_eq_mirror
  have hc : D'.numCrossings = D.numCrossings := M.numCrossings_eq.symm
  have hshift : ∀ B B', stateHeight D' B' = stateHeight D B → stateShift D' B' = stateShift D B :=
    fun B B' hh => by
      simp only [stateHeight] at hh
      rw [stateShift_eq_card, stateShift_eq_card]
      omega
  obtain ⟨ψ, hψ, H₁, H₂⟩ := κ.exists_homotopy_inverse κv (h := h) (h' := h') e
  let g : ∀ A J : Finset (Fin D.numCrossings), StateHom R ω A J := fun A J =>
    κ.entry κ (mirrorEntry R hD hD A J
      (M.leftLink (Jᶜ : Finset (Fin D.numCrossings)) (Aᶜ : Finset (Fin D.numCrossings))))
  let g' : ∀ B' (J : Finset (Fin D.numCrossings)), StateHom R ω B' J := fun B' J =>
    κv.entry κ (mirrorEntry R hD' hD B' J
      (M.rightLink (Jᶜ : Finset (Fin D.numCrossings)) (B'ᶜ : Finset (Fin D'.numCrossings))))
  have hmove : (ReidemeisterMove.mirrorThree M).IsDisorientedMoveMap
      (κ.lift κv (h := h) (h' := h') e.hom) := by
    refine ⟨hω, _, ⟨Homotopy.refl _⟩, g, g', fun A J hJ => ?_, fun B' J hJ => ?_, fun A J hJ => ?_,
        fun B' J hJ => ?_,
      fun B J hJ => ?_⟩
    · -- the projection from the complex before the slide
      by_cases hA : A = J
      · subst hA
        refine .inl ⟨1, stateSurface (isSeamPairing_crossingMate (Equiv.refl _) A A) (samePoint D),
          ?_, ?_⟩
        · rw [Triangle.IsRetractEntry, if_pos rfl]
          exact ⟨rfl, rfl⟩
        · have hund : (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) A A)
              (samePoint D)).reverse.IsUndotted := fun p hp => by
            obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
            exact DisorientedSurface.isUndotted_ofLinks _ _ q hq
          refine ⟨hund, Eq.trans ?_ ((ofSurface_reverse_crossingMate_refl D A hund).symm.trans
              (one_smul R _).symm)⟩
          exact (congrArg (κ.entry κ) (M.mirrorEntry_leftLink_self R hD A)).trans κ.entry_id
      by_cases hs : T.IsStraight J ∧ A = T.toggle J
      · obtain ⟨hsJ, rfl⟩ := hs
        obtain ⟨c, f, hcf, hf, heq⟩ := hleft J hsJ
        refine .inl ⟨c, f, ?_, hf, heq⟩
        rw [Triangle.IsRetractEntry, if_neg hA, if_pos ⟨hsJ, rfl⟩]
        exact hcf
      · refine .inr ⟨fun c f hcf => ?_, ?_⟩
        · rw [Triangle.IsRetractEntry, if_neg hA, if_neg hs] at hcf
          exact hcf
        · suffices M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
              (Aᶜ : Finset (Fin D.numCrossings)) = none by
            exact (congrArg (κ.entry κ) ((congrArg (mirrorEntry R hD hD A J) this).trans
              (smul_zero _))).trans (κ.entry_zero κ)
          refine M.leftLink_of_ne (fun e => hA (compl_injective e)) fun ⟨hcJ, e⟩ => hs ?_
          have hst : T.IsStraight J := (mirrorThree_isStraight_iff M).2
            ⟨hcJ, ((mirrorThree_inSummand_iff M).1 hJ).resolve_left hcJ⟩
          exact ⟨hst, compl_injective (e.trans (mirrorThree_compl_toggle M hst).symm)⟩
    · -- the projection from the complex after the slide
      have hv : g' B' J = ((v⁻¹ : Rˣ) : R) • κ'.entry κ (mirrorEntry R hD' hD B' J
          (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (B'ᶜ : Finset (Fin D'.numCrossings)))) :=
        κ'.entry_scale_left κ v _
      by_cases hi : T.InIsotopyLayer J ∧ B' = J.image T.position
      · obtain ⟨hiso, rfl⟩ := hi
        by_cases hN : T.IsNormalState J
        · obtain ⟨c, f, hcf, hf, heq⟩ := hu J hN
          refine .inl ⟨c, f, hcf, hf, ?_⟩
          rw [hv, heq, smul_smul]
          refine congrArg (· • _) ?_
          rw [← mul_assoc, Units.inv_mul, one_mul]
        · obtain ⟨c, f, hcf, hf, heq⟩ := hright J _ (.inr ⟨hiso, hN, rfl⟩)
          refine .inl ⟨(v⁻¹ : Rˣ) * c, f, ?_, hf, by rw [hv, heq, smul_smul]⟩
          rw [Triangle.IsSlideEntry, if_pos ⟨hiso, rfl⟩]
          exact ⟨fun hN' _ => absurd hN' hN, fun _ => ⟨v⁻¹.isUnit.mul hcf.1, hcf.2⟩⟩
      by_cases hs : T.IsStraight J ∧
          (B' = J.image T.position ∨ B' = (T.toggle J).image T.position)
      · obtain ⟨c, f, hcf, hf, heq⟩ := hright J B' (.inl hs)
        refine .inl ⟨(v⁻¹ : Rˣ) * c, f, ?_, hf, by rw [hv, heq, smul_smul]⟩
        rw [Triangle.IsSlideEntry, if_neg hi, if_pos hs]
        exact ⟨v⁻¹.isUnit.mul hcf.1, hcf.2⟩
      · refine .inr ⟨fun c f hcf => ?_, ?_⟩
        · rw [Triangle.IsSlideEntry, if_neg hi, if_neg hs] at hcf
          exact hcf
        · suffices M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
              (B'ᶜ : Finset (Fin D'.numCrossings)) = none by
            exact (congrArg (κv.entry κ) ((congrArg (mirrorEntry R hD' hD B' J) this).trans
              (smul_zero _))).trans (κv.entry_zero κ)
          simp only [ReidemeisterThreeData.rightLink]
          split_ifs with hcJ h₁ h₂ h₃
          · exact absurd ⟨(mirrorThree_inIsotopyLayer_iff M).2 hcJ,
              compl_injective (h₁.trans (mirrorThree_compl_image M J).symm)⟩ hi
          · rfl
          · have hst : T.IsStraight J := (mirrorThree_isStraight_iff M).2
              ⟨hcJ, ((mirrorThree_inSummand_iff M).1 hJ).resolve_left hcJ⟩
            refine absurd ⟨hst, .inr (compl_injective (h₂.trans ?_))⟩ hs
            refine Eq.trans ?_ (mirrorThree_compl_image M _).symm
            refine Eq.trans ?_
              (congrArg (Finset.image M.samePlace) (mirrorThree_compl_toggle M hst).symm)
            exact ((Finset.image_insert _ _ _).trans (congrArg (insert _)
              (Finset.image_erase M.samePlace_injective _ _))).symm
          · have hst : T.IsStraight J := (mirrorThree_isStraight_iff M).2
              ⟨hcJ, ((mirrorThree_inSummand_iff M).1 hJ).resolve_left hcJ⟩
            exact absurd ⟨hst, .inl (compl_injective
              (h₃.trans (mirrorThree_compl_image M J).symm))⟩ hs
          · rfl
    · -- the projection is a chain map
      have key : ∀ A C, edgeMap ω D A C ≫ g C J = κ.entry κ (edgeMatrix R hD A C ≫
          mirrorEntry R hD hD C J (M.leftLink (Jᶜ : Finset (Fin D.numCrossings))
            (Cᶜ : Finset (Fin D.numCrossings)))) := fun A C => by
        refine (congrArg (· ≫ g C J) (κ.entry_edgeMatrix A C).symm).trans ?_
        exact (κ.entry_comp κ κ _ _).symm
      refine ((Finset.sum_congr rfl fun C _ => key A C).trans
        (κ.entry_sum κ _ _).symm).trans ((congrArg (κ.entry κ)
          ((M.sum_edgeMatrix_comp_mirrorEntry R hD hD'
            ((mirrorThree_inSummand_iff M).1 hJ)).1 A)).trans ?_)
      refine (κ.entry_sum κ _ _).trans (Finset.sum_congr ?_ fun J₁ _ => ?_)
      · exact Finset.filter_congr fun x _ => (mirrorThree_inSummand_iff M).symm
      · refine (κ.entry_comp κ κ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (κ.entry_sum κ _ _).trans (Finset.sum_congr rfl fun C _ => (key J₁ C).symm)
    · -- so is the one from the complex after the slide
      have key : ∀ C, edgeMap ω D' B' C ≫ g' C J = κv.entry κ (edgeMatrix R hD' B' C ≫
          mirrorEntry R hD' hD C J (M.rightLink (Jᶜ : Finset (Fin D.numCrossings))
            (Cᶜ : Finset (Fin D'.numCrossings)))) := fun C => by
        refine (congrArg (· ≫ g' C J) (κv.entry_edgeMatrix B' C).symm).trans ?_
        exact (κv.entry_comp κv κ _ _).symm
      refine ((Finset.sum_congr rfl fun C _ => key C).trans
        (κv.entry_sum κ _ _).symm).trans ((congrArg (κv.entry κ)
          ((M.sum_edgeMatrix_comp_mirrorEntry R hD hD'
            ((mirrorThree_inSummand_iff M).1 hJ)).2 B')).trans ?_)
      refine (κv.entry_sum κ _ _).trans (Finset.sum_congr ?_ fun J₁ _ => ?_)
      · exact Finset.filter_congr fun x _ => (mirrorThree_inSummand_iff M).symm
      · refine (κv.entry_comp κ κ _ _).trans (congrArg (_ ≫ ·) ?_)
        refine (κ.entry_sum κ _ _).trans (Finset.sum_congr rfl fun C _ => ?_)
        refine (κ.entry_comp κ κ _ _).trans (congrArg (· ≫ g C J) (κ.entry_edgeMatrix J₁ C))
    · -- it is carried back from the one after the slide
      refine (Finset.sum_congr rfl fun A _ =>
        (congrArg (· ≫ g' A J) (κ.mapEntry_lift κv hF hφ B A)).trans
          (κ.entry_comp κv κ (F B A) _).symm).trans
        ((κ.entry_sum κ _ _).symm.trans
          (congrArg (κ.entry κ) (hcol B J ((mirrorThree_inSummand_iff M).1 hJ))))
  refine ⟨_, hmove, κ.isHomogeneous_lift κv hG he hshift, ⟨ψ, ⟨_, hmove, H₁, H₂⟩, ?_⟩, v, e.hom,
    hform, rfl⟩
  rw [hψ]
  exact κv.isHomogeneous_lift κ hG he' fun B B' hh => (hshift B' B hh.symm).symm

end Canon.ClarkMorrisonWalker
