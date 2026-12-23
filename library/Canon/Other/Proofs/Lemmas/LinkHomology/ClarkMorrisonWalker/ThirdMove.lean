import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMoveRetract
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.FormalComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer

/-!
# The map of a third move from the formal one

Under a comparison of disoriented complexes with formal brackets the formal inclusions of the
common retract of a third move become inclusions by surfaces with local seams. Once these have
units as coefficients, one unit at all normalised components, the formal homotopy equivalence,
rescaled by that unit, is a map of the move, with a homotopy inverse, both of degree zero.

## Main results

* `Canon.ClarkMorrisonWalker.exists_isDisorientedMoveMap_three`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ}
  {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

namespace FormalComparison

/-- A comparison rescaled by a unit. -/
def scale (κ : FormalComparison G hD) (u : Rˣ) : FormalComparison G hD where
  iso B :=
    { hom := (u : R) • (κ.iso B).hom
      inv := ((u⁻¹ : Rˣ) : R) • (κ.iso B).inv
      hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
      inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul] }
  map_edge B B' := by simp [Linear.smul_comp, Linear.comp_smul, κ.map_edge]
  hom_mem B := Submodule.smul_mem _ _ (κ.hom_mem B)
  inv_mem B := Submodule.smul_mem _ _ (κ.inv_mem B)

theorem entry_scale_left (κ : FormalComparison G hD) (κ' : FormalComparison G hD') (u : Rˣ)
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (x : LinkHomology.StateHom R hD hD' B B') :
    (κ.scale u).entry κ' x = ((u⁻¹ : Rˣ) : R) • κ.entry κ' x := by
  simp [entry, scale, Linear.smul_comp]

theorem entry_scale (κ : FormalComparison G hD) (κ' : FormalComparison G hD') (u : Rˣ)
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (x : LinkHomology.StateHom R hD hD' B B') :
    κ.entry (κ'.scale u) x = (u : R) • κ.entry κ' x := by
  simp [entry, scale, Linear.comp_smul]

/-- The entries of the map of a formal map given by a matrix. -/
theorem mapEntry_lift [G.Additive] (κ : FormalComparison G hD)
    (κ' : FormalComparison G hD') {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    {φ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    {F : allStates R hD ⟶ allStates R hD'} (hF : IsDegreeZero R hD hD' F)
    (hφ : ∀ r, φ.f r =
      Mat_.block (ofLinkDiagram D).stateDegree (ofLinkDiagram D').stateDegree F r r)
    (A : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    mapEntry (κ.lift κ' (h := h) (h' := h') φ) A B' = κ.entry κ' (F A B') := by
  unfold mapEntry
  by_cases hr : stateHeight D' B' = stateHeight D A
  · refine (dif_pos hr).trans ((κ.lift_f_apply κ' φ _ _ _).trans ?_)
    rw [hφ]
    rfl
  · refine (dif_neg hr).trans ?_
    rw [hF A B' fun e => hr (e.trans (add_zero _))]
    exact (κ.entry_zero κ').symm


end FormalComparison

/-- The shift of a state is fixed by its number of `1`-smoothings. -/
theorem stateShift_eq_card (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    stateShift D B = (D.numCrossings : ℤ) - 3 * D.numNegative + B.card := by
  have h : ∀ c : Fin D.numCrossings, (if D.isPositive c = true then (1 : ℤ) else -2) =
      1 - 3 * if D.isPositive c = false then 1 else 0 := fun c => by
    cases D.isPositive c <;> norm_num
  rw [stateShift, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_congr rfl fun c _ => h c,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [LinkDiagram.numNegative]


variable (M : ReidemeisterThreeData D D')

theorem three_toggle_eq {B : Finset (Fin D.numCrossings)}
    (hB : (Triangle.ofThree M).IsStraight B) :
    (Triangle.ofThree M).toggle B = insert M.crossingB (B.erase M.crossingA) := by
  obtain ⟨-, ha, hb⟩ := hB
  replace ha : M.crossingA ∈ B := of_decide_eq_true ha
  replace hb : M.crossingB ∉ B := of_decide_eq_false hb
  ext x
  simp only [Triangle.toggle, Triangle.ofThree, Triangle.a, Triangle.b, Finset.mem_symmDiff,
    Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_erase]
  rcases eq_or_ne x M.crossingA with rfl | hxa
  · have := M.crossing_ne.1
    simp [ha, this]
  rcases eq_or_ne x M.crossingB with rfl | hxb
  · simp [hb]
  simp [hxa, hxb]

theorem three_isStraight_iff {B : Finset (Fin D.numCrossings)} :
    (Triangle.ofThree M).IsStraight B ↔
      M.crossingC ∉ B ∧ M.crossingA ∈ B ∧ M.crossingB ∉ B := by
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨of_decide_eq_false h₁, of_decide_eq_true h₂, of_decide_eq_false h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨decide_eq_false h₁, decide_eq_true h₂, decide_eq_false h₃⟩⟩

theorem three_inSummand_iff {B : Finset (Fin D.numCrossings)} :
    (Triangle.ofThree M).InSummand B ↔ M.InSummand B := by
  have hc : (Triangle.ofThree M).InIsotopyLayer B ↔ M.crossingC ∈ B :=
    ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩
  rw [Triangle.InSummand, hc, three_isStraight_iff, ReidemeisterThreeData.InSummand]
  tauto

variable [G.Additive] (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

open scoped Classical in
/-- A map of a third move in the first configuration, with a homotopy inverse, both of degree
zero, from the formal one: given that the formal entries are units times surfaces with local
seams, and one unit times allowed components at every normal state. -/
theorem exists_isDisorientedMoveMap_three {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (hω : (ω : R) ^ 2 = -1)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R 0 X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω 0 _ _)
    (hleft : ∀ B, (Triangle.ofThree M).IsStraight B → ∃ (c : R) (f : DisorientedSurface _ _),
      (IsUnit c ∧ IsMinimalSeamSurface id (Triangle.ofThree M).corners
        (Triangle.ofThree M).keepOuter B
        ((Triangle.ofThree M).toggle B) f) ∧
      ∃ hf : f.IsUndotted, κ.entry κ (linkEntry R hD hD B ((Triangle.ofThree M).toggle B)
          (M.leftLink B ((Triangle.ofThree M).toggle B))) =
        c • UndottedDisorientedCob.ofSurface f hf)
    (hright : ∀ B B', ((Triangle.ofThree M).IsStraight B ∧
        (B' = B.image (Triangle.ofThree M).position ∨
          B' = ((Triangle.ofThree M).toggle B).image (Triangle.ofThree M).position) ∨
      (Triangle.ofThree M).InIsotopyLayer B ∧ ¬(Triangle.ofThree M).IsNormalState B ∧
        B' = B.image (Triangle.ofThree M).position) → ∃ (c : R) (f : DisorientedSurface _ _),
      (IsUnit c ∧ IsMinimalSeamSurface (Triangle.ofThree M).position
        (Triangle.ofThree M).corners (Triangle.ofThree M).slideOuter B B' f) ∧
      ∃ hf : f.IsUndotted, κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) =
        c • UndottedDisorientedCob.ofSurface f hf)
    (hnormal : ∃ u : Rˣ, ∀ B, (Triangle.ofThree M).IsNormalState B →
      ∃ (c : R) (f : DisorientedSurface _ _),
        (Triangle.ofThree M).IsSlideEntry R B (B.image (Triangle.ofThree M).position) c f ∧
        ∃ hf : f.IsUndotted,
          κ.entry κ' (linkEntry R hD hD' B (B.image (Triangle.ofThree M).position)
            (M.rightLink B (B.image (Triangle.ofThree M).position))) =
          ((u : R) * c) • UndottedDisorientedCob.ofSurface f hf) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.three M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.three M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      ∃ (v : Rˣ) (φ₀ : _), (ReidemeisterMove.three M).IsFormalMoveMap R hD hD' φ₀ ∧
        φ = κ.lift (κ'.scale v) φ₀ := by
  set T := Triangle.ofThree M with hT
  obtain ⟨u, hu⟩ := hnormal
  obtain ⟨e, F, hF, hφ, he, he', hform, hrow⟩ :=
    M.exists_homotopyEquiv_carrying_inclusions R hD hD'
  let v : Rˣ := u⁻¹
  let κv := κ'.scale v
  have hn : D'.numNegative = D.numNegative := M.numNegative_eq
  have hc : D'.numCrossings = D.numCrossings := M.numCrossings_eq.symm
  have hshift : ∀ B B', stateHeight D' B' = stateHeight D B → stateShift D' B' = stateShift D B :=
    fun B B' hh => by
      simp only [stateHeight] at hh
      rw [stateShift_eq_card, stateShift_eq_card]
      omega
  obtain ⟨ψ, hψ, H₁, H₂⟩ := κ.exists_homotopy_inverse κv (h := h) (h' := h') e
  let g : ∀ B A : Finset (Fin D.numCrossings), StateHom R ω B A := fun B A =>
    κ.entry κ (linkEntry R hD hD B A (M.leftLink B A))
  let g' : ∀ (B : Finset (Fin D.numCrossings)) B', StateHom R ω B B' := fun B B' =>
    κ.entry κv (linkEntry R hD hD' B B' (M.rightLink B B'))
  have hmove : (ReidemeisterMove.three M).IsDisorientedMoveMap
      (κ.lift κv (h := h) (h' := h') e.hom) := by
    refine ⟨hω, _, ⟨Homotopy.refl _⟩, g, g', fun B A hB => ?_, fun B B' hB => ?_, fun B C hB => ?_,
        fun B B' hB => ?_⟩
    · -- the inclusion into the complex before the slide
      by_cases hA : A = B
      · subst hA
        refine .inl ⟨1, stateSurface (isSeamPairing_crossingMate (Equiv.refl _) A A) (samePoint D),
          ?_, DisorientedSurface.isUndotted_ofLinks _ _, ?_⟩
        · rw [Triangle.IsRetractEntry, if_pos rfl]
          exact ⟨rfl, rfl⟩
        · rw [one_smul]
          refine Eq.trans ?_ (stateHom_crossingMate_refl D A).symm
          simp only [g, ReidemeisterThreeData.leftLink, if_pos, linkEntry, Option.elim_some,
            pointSurface_eq_id, FormalComparison.entry_id]
      by_cases hs : T.IsStraight B ∧ A = T.toggle B
      · obtain ⟨c, f, hcf, hf, heq⟩ := hleft B hs.1
        obtain rfl := hs.2
        refine .inl ⟨c, f, ?_, hf, heq⟩
        rw [Triangle.IsRetractEntry, if_neg hA, if_pos ⟨hs.1, rfl⟩]
        exact hcf
      · refine .inr ⟨fun c f hcf => ?_, ?_⟩
        · rw [Triangle.IsRetractEntry, if_neg hA, if_neg hs] at hcf
          exact hcf
        · show κ.entry κ _ = 0
          rw [ReidemeisterThreeData.leftLink, if_neg hA, if_neg]
          · exact κ.entry_zero κ
          rintro ⟨hcB, rfl⟩
          have hst : T.IsStraight B := (three_isStraight_iff M).2
            ⟨hcB, ((three_inSummand_iff M).1 hB).resolve_left hcB⟩
          exact hs ⟨hst, (three_toggle_eq M hst).symm⟩
    · -- the inclusion into the complex after the slide
      have himage : B.image T.position = B.image M.samePlace := rfl
      have hv : g' B B' = (v : R) • κ.entry κ' (linkEntry R hD hD' B B' (M.rightLink B B')) :=
        κ.entry_scale κ' v _
      by_cases hi : T.InIsotopyLayer B ∧ B' = B.image T.position
      · obtain ⟨hiso, rfl⟩ := hi
        by_cases hN : T.IsNormalState B
        · obtain ⟨c, f, hcf, hf, heq⟩ := hu B hN
          refine .inl ⟨c, f, hcf, hf, ?_⟩
          rw [hv, heq, smul_smul]
          refine congrArg (· • _) ?_
          rw [← mul_assoc, Units.inv_mul, one_mul]
        · obtain ⟨c, f, hcf, hf, heq⟩ := hright B _ (.inr ⟨hiso, hN, rfl⟩)
          refine .inl ⟨v * c, f, ?_, hf, by rw [hv, heq, smul_smul]⟩
          rw [Triangle.IsSlideEntry, if_pos ⟨hiso, rfl⟩]
          exact ⟨fun hN' _ => absurd hN' hN, fun _ => ⟨v.isUnit.mul hcf.1, hcf.2⟩⟩
      by_cases hs : T.IsStraight B ∧
          (B' = B.image T.position ∨ B' = (T.toggle B).image T.position)
      · obtain ⟨c, f, hcf, hf, heq⟩ := hright B B' (.inl hs)
        refine .inl ⟨v * c, f, ?_, hf, by rw [hv, heq, smul_smul]⟩
        rw [Triangle.IsSlideEntry, if_neg hi, if_pos hs]
        exact ⟨v.isUnit.mul hcf.1, hcf.2⟩
      · refine .inr ⟨fun c f hcf => ?_, ?_⟩
        · rw [Triangle.IsSlideEntry, if_neg hi, if_neg hs] at hcf
          exact hcf
        · show κ.entry κv _ = 0
          suffices M.rightLink B B' = none by rw [this]; exact κ.entry_zero κv
          simp only [ReidemeisterThreeData.rightLink]
          split_ifs with hcB h₁ h₂ h₃
          · exact absurd ⟨by exact decide_eq_true hcB,
              h₁.trans himage.symm⟩ hi
          · rfl
          · have hst : T.IsStraight B := (three_isStraight_iff M).2
              ⟨hcB, ((three_inSummand_iff M).1 hB).resolve_left hcB⟩
            refine absurd ⟨hst, .inr (h₂.trans ?_)⟩ hs
            rw [three_toggle_eq M hst, Finset.image_insert]
            exact congrArg (insert _)
              (Finset.image_erase M.samePlace_injective B M.crossingA).symm
          · have hst : T.IsStraight B := (three_isStraight_iff M).2
              ⟨hcB, ((three_inSummand_iff M).1 hB).resolve_left hcB⟩
            exact absurd ⟨hst, .inl (h₃.trans himage.symm)⟩ hs
          · rfl
    · -- the inclusion is a chain map
      have := congrArg (κ.entry κ)
        ((M.sum_linkEntry_comp_edgeMatrix R hD hD' ((three_inSummand_iff M).1 hB)).1 C)
      simp only [FormalComparison.entry_sum, FormalComparison.entry_comp κ κ κ,
        FormalComparison.entry_edgeMatrix] at this
      refine this.trans (Finset.sum_congr ?_ fun _ _ => rfl)
      exact Finset.filter_congr fun x _ => (three_inSummand_iff M).symm
    · -- it is carried to the one after the slide
      have := congrArg (κ.entry κv) (hrow B ((three_inSummand_iff M).1 hB) B')
      simp only [FormalComparison.entry_sum, FormalComparison.entry_comp κ κ κv] at this
      refine (Finset.sum_congr rfl fun A _ => ?_).trans this
      rw [κ.mapEntry_lift κv hF hφ]
  refine ⟨_, hmove, κ.isHomogeneous_lift κv hG he hshift, ⟨ψ, ⟨_, hmove, H₁, H₂⟩, ?_⟩, v, e.hom,
    hform, rfl⟩
  rw [hψ]
  exact κv.isHomogeneous_lift κ hG he' fun B B' hh => (hshift B' B hh.symm).symm

end Canon.ClarkMorrisonWalker
