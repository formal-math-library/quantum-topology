/-
The sides of a curve drawn on the boundary as parts of the boundary.
-/
import Canon.Lemmas.Links5.Proofs.DrawnVertex
import Canon.Lemmas.Links5.Proofs.FlagGraph

/-!
# The sides of a curve drawn on the boundary

The pieces of one colour, glued along the segments of edges, are a subspace of the boundary with
the curve drawn on it: no other points are glued there.

## Main definitions

* `Links5.sideInclusion`: the map of a side to the boundary.

## Main results

* `Links5.sideInclusion_injective`.
-/

open Equiv Set StateCircles FlagSurface
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.PatternedComplex.Pattern

namespace Links5

variable {C : PatternedComplex} {P : C.Pattern} {col : Place P.count → Bool}

/-- A side of a piece of one colour as a side of a piece of a lake. -/
def toLake (u : ColourSide P col) : LakeSide P :=
  ⟨u.1, by
    obtain ⟨x | p | p, h⟩ := u
    exacts [h.1, h.1, h]⟩

variable (hsep : C.HasSeparateCaps) (hcol : P.IsColouring col)

/-- The next side of a piece is the same. -/
theorem toLake_nextSide (u : ColourSide P col) : toLake (nextSide hcol u) = nextLake (toLake u) :=
  Subtype.ext ((val_nextSide hcol u).trans (val_nextLake (toLake u)).symm)

/-- The previous side of a piece is the same. -/
theorem toLake_symm_nextSide (u : ColourSide P col) :
    toLake ((nextSide hcol).symm u) = nextLake.symm (toLake u) := by
  rw [Equiv.eq_symm_apply, ← toLake_nextSide hcol, Equiv.apply_symm_apply]

/-- The flags of a side as flags of the boundary. -/
def toDrawn (φ : ColourSide P col × Bool) : LakeSide P × Bool := (toLake φ.1, φ.2)

/-- Different flags stay different. -/
theorem toDrawn_injective : Function.Injective (toDrawn (P := P) (col := col)) := fun _ _ e =>
  Prod.ext (Subtype.ext (congrArg (fun φ : LakeSide P × Bool => φ.1.1) e))
    (congrArg (fun φ : LakeSide P × Bool => φ.2) e)

/-- The changes of the end and of the side are the same. -/
theorem toDrawn_cornerChange (φ : ColourSide P col × Bool) :
    toDrawn (cornerChange (nextSide hcol) φ) = cornerChange nextLake (toDrawn φ) := by
  obtain ⟨u, _ | _⟩ := φ
  · exact Prod.ext (toLake_symm_nextSide hcol u) rfl
  · exact Prod.ext (toLake_nextSide hcol u) rfl

/-- Across a segment is the same flag. -/
theorem toDrawn_mateChange (φ : ColourSide P col × Bool) :
    mateChange _ (mateSide_mateSide hsep hcol) φ = φ ∨
      toDrawn (mateChange _ (mateSide_mateSide hsep hcol) φ) =
        mateChange _ (mateLake_mateLake hsep) (toDrawn φ) := by
  obtain ⟨⟨x | p | p, h⟩, b⟩ := φ
  · right
    rw [mateChange_mateLake, mateChange_apply, if_neg (mateSide_seg_ne hsep hcol h)]
    exact Prod.ext (Subtype.ext rfl) rfl
  · exact .inl ((mateChange_eq_self_iff _).2 rfl)
  · exact h.elim

/-- A side of the curve as a part of the boundary. -/
noncomputable def sideInclusion : SideSurface hsep hcol → DrawnSurface P hsep :=
  FlagSpace.lift (F := fun φ z => .point _ (toDrawn φ) z) fun i φ z hz => by
    fin_cases i
    · exact FlagSpace.point_step (i := 0) hz (toDrawn φ)
    · exact (congrArg (FlagSpace.point _ · z) (toDrawn_cornerChange hcol φ)).trans
        (FlagSpace.point_step (i := 1) hz (toDrawn φ))
    · rcases toDrawn_mateChange hsep hcol φ with e | e
      · exact congrArg (fun φ => FlagSpace.point _ (toDrawn φ) z) e
      · exact (congrArg (FlagSpace.point _ · z) e).trans
          (FlagSpace.point_step (i := 2) hz (toDrawn φ))

/-- The inclusion is continuous. -/
theorem continuous_sideInclusion : Continuous (sideInclusion hsep hcol) :=
  FlagSpace.continuous_iff.2 fun φ => FlagSpace.continuous_point (toDrawn φ)

/-- A flag of a piece of the colour comes from the side. -/
theorem exists_toDrawn {φ : LakeSide P × Bool} (h : InColour P col φ.1.1) :
    ∃ ψ : ColourSide P col × Bool, toDrawn ψ = φ :=
  ⟨(⟨φ.1.1, h⟩, φ.2), rfl⟩

include hcol in
/-- The two sides of an arc have different colours. -/
theorem not_inColour_arc {p : Point P.count} (h : InColour P col (.along p)) :
    ¬ InColour P col (.along (P.arc p)) := fun h' => by
  have e := hcol.arc p h.1
  rw [h.2, hcol.point _ h'.1, h'.2] at e
  cases e

/-- Flags of the side across an edge of the boundary are across an edge of the side. -/
theorem eq_mateChange {φ ψ : ColourSide P col × Bool}
    (h : toDrawn ψ = mateChange _ (mateLake_mateLake hsep) (toDrawn φ)) :
    ψ = mateChange _ (mateSide_mateSide hsep hcol) φ := by
  rcases toDrawn_mateChange hsep hcol φ with e | e
  · obtain ⟨⟨x | p | p, hφ⟩, b⟩ := φ
    · exact absurd ((mateChange_eq_self_iff _).1 e) (mateSide_seg_ne hsep hcol hφ)
    · rw [mateChange_mateLake] at h
      have h : ψ.1.1 = .along (P.arc p) := congrArg (fun φ : LakeSide P × Bool => φ.1.1) h
      exact absurd (h ▸ ψ.1.2) (not_inColour_arc hcol hφ)
    · exact hφ.elim
  · exact toDrawn_injective (h.trans e.symm)

/-- Flags of the side at one vertex of the boundary are at one vertex of the side. -/
theorem circleSetoid_of_vertexPlace (φ ψ : ColourSide P col × Bool)
    (h : (turnPlace P).SameCycle (vertexPlace (toDrawn φ)) (vertexPlace (toDrawn ψ))) :
    circleSetoid (cornerChange (nextSide hcol)) (mateChange _ (mateSide_mateSide hsep hcol))
      φ ψ := by
  set r := circleSetoid (cornerChange (nextSide hcol)) (mateChange _ (mateSide_mateSide hsep hcol))
  suffices H : ∀ u v : ColourSide P col, (turnPlace P).SameCycle (tailPlace u.1) (tailPlace v.1) →
      r (u, false) (v, false) by
    have hr : ∀ φ : ColourSide P col × Bool, ∃ u : ColourSide P col, r φ (u, false) ∧
        vertexPlace (toDrawn φ) = tailPlace u.1 := by
      rintro ⟨u, _ | _⟩
      · exact ⟨u, Setoid.refl' _ _, rfl⟩
      · refine ⟨nextSide hcol u, circleSetoid_left _ _ _, ?_⟩
        rw [val_nextSide]
        exact congrArg tailPlace (val_nextLake (toLake u))
    obtain ⟨u, hu, hu'⟩ := hr φ
    obtain ⟨v, hv, hv'⟩ := hr ψ
    rw [hu', hv'] at h
    exact Setoid.trans' _ hu (Setoid.trans' _ (H u v h) (Setoid.symm' _ hv))
  clear h
  have hne : ∀ {d : Fin C.size}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by
    rw [h]
    decide
  have hmate : ∀ {p : Point P.count}, C.kind p.1 = .lake →
      col (P.gapBefore (P.matePoint p)) = col p.place := fun {p} hp => by
    rw [← P.mateGap_place (hne hp), hcol.apply_mateGap (x := p.place) hp]
  have hseg : ∀ (p : Point P.count) (h : InColour P col (.seg p.place))
      (h' : InColour P col (.along (P.matePoint p))),
      r (⟨.seg p.place, h⟩, false) (⟨.along (P.matePoint p), h'⟩, false) := fun p h h' => by
    have e : cornerChange (nextSide hcol)
        (mateChange _ (mateSide_mateSide hsep hcol) (⟨.seg p.place, h⟩, false)) =
          (⟨.along (P.matePoint p), h'⟩, false) := by
      rw [mateChange_apply, if_neg (mateSide_seg_ne hsep hcol h)]
      refine Prod.ext (Subtype.ext ?_) rfl
      refine (val_nextSide hcol _).trans ?_
      show P.cutNext (.seg (P.mateGap p.place)) = _
      rw [P.mateGap_place (hne h.1)]
      exact P.cutNext_seg_eq_along rfl rfl
    rw [← e]
    exact Setoid.trans' _ (circleSetoid_right _ _ _) (circleSetoid_left _ _ _)
  have hpoint : ∀ {p : Point P.count}, InColour P col (.seg p.place) →
      ¬ InColour P col (.along p) := fun {p} h h' => by
    have := hcol.point p h.1
    rw [h.2, h'.2] at this
    cases this
  have hinj := Pattern.place_injective (count := P.count)
  rintro ⟨x | p | p, hu⟩ ⟨y | q | q, hv⟩ h
  · obtain ⟨d, rfl⟩ | ⟨p, rfl⟩ := corner_or_point x
    · obtain ⟨e, he, rfl⟩ := sameCycle_turnPlace_corner.1 h
      exact circleSetoid_of_turn hsep hcol hu hv he
    · obtain rfl | rfl := (sameCycle_turnPlace_point (hne hu.1)).1 h
      · exact Setoid.refl' _ _
      · have := hcol.apply_place_matePoint hu.1
        rw [hu.2, hv.2] at this
        cases this
  · obtain ⟨d, rfl⟩ | ⟨p, rfl⟩ := corner_or_point x
    · obtain ⟨e, he, h⟩ := sameCycle_turnPlace_corner.1 h
      exact absurd (congrArg (fun x : Place P.count => x.2.1) h) (Nat.succ_ne_zero _)
    · obtain h | h := (sameCycle_turnPlace_point (hne hu.1)).1 h
      · obtain rfl := hinj h
        exact absurd hv (hpoint hu)
      · obtain rfl := hinj h
        exact hseg p hu hv
  · exact hv.elim
  · obtain rfl | rfl := (sameCycle_turnPlace_point (hne hu.1)).1 h
    · exact absurd hu (hpoint hv)
    · have := hseg _ hv (by rwa [matePoint_matePoint])
      simp only [matePoint_matePoint] at this
      exact Setoid.symm' _ this
  · obtain h | h := (sameCycle_turnPlace_point (hne hu.1)).1 h
    · obtain rfl := hinj h
      exact Setoid.refl' _ _
    · obtain rfl := hinj h
      have h' := (hmate hu.1).symm.trans hv.2
      exact absurd hu (hpoint ⟨hu.1, h'⟩)
  · exact hv.elim
  all_goals exact hu.elim

/-- **No other points of a side are glued in the boundary.** -/
theorem sideInclusion_injective : Function.Injective (sideInclusion hsep hcol) := by
  intro p q e
  obtain ⟨φ, z, rfl⟩ := FlagSpace.exists_point p
  obtain ⟨ψ, w, rfl⟩ := FlagSpace.exists_point q
  obtain ⟨e, h⟩ := FlagSpace.point_eq_point_iff.1 e
  subst e
  refine FlagSpace.point_eq_point_iff.2 ⟨rfl, ?_⟩
  by_cases hz2 : z.1 2 = 0
  · have hz := eq_sidePoint hz2
    by_cases hz1 : z.1 1 = 0
    · rw [hz1] at hz
      subst hz
      exact (sharesCells_vertex_iff 0 φ ψ).2
        (circleSetoid_of_vertexPlace hsep hcol φ ψ ((sharesVertex_iff hsep).1 h))
    · have hb := isBorderedSurface_darts (next := nextLake) (mateLake_mateLake (P := P) hsep)
      have hz' : z.1 1 ∈ Ioc (0 : ℝ) 1 :=
        ⟨(z.2.1 1).lt_of_ne' hz1,
          (exists_edgeArc_eq (s := drawnChanges hsep) (x := toDrawn φ) hz2).1.2⟩
      have e : FlagSpace.point (drawnChanges hsep) (toDrawn φ) (sidePoint 0 (z.1 1)) =
          FlagSpace.point (drawnChanges hsep) (toDrawn ψ) (sidePoint 0 (z.1 1)) :=
        FlagSpace.point_eq_point_iff.2 ⟨rfl, hz ▸ h⟩
      have hmate : ∀ φ, toDrawn ψ = drawnChanges hsep 2 (toDrawn φ) →
          SharesCells (sideChanges hsep hcol) z.1 φ ψ := fun φ h =>
        eq_mateChange hsep hcol h ▸ .step (i := 2) hz2 φ
      obtain ⟨-, h | h | ⟨h1, h | h⟩⟩ := eq_or_eq_of_point_eq (changes_changes hb) hb.comm hz'
        (Ioc_subset_Icc_self hz') e
      · exact toDrawn_injective h ▸ .refl _
      · exact hmate φ h
      all_goals
        have hz0 : z.1 0 = 0 := by
          have := z.2.2
          rw [Fin.sum_univ_three, hz2, h1] at this
          linarith
        have hstep := SharesCells.step (s := sideChanges hsep hcol) hz0 φ
      · have : ψ = sideChanges hsep hcol 0 φ := toDrawn_injective h
        exact this ▸ hstep
      · exact hstep.trans (hmate _ h)
  · have key : ∀ u v, SharesCells (drawnChanges hsep) z.1 u v →
        (InColour P col u.1.1 ↔ InColour P col v.1.1) ∧ ∀ φ ψ, toDrawn φ = u → toDrawn ψ = v →
          SharesCells (sideChanges hsep hcol) z.1 φ ψ := by
      intro u v h
      induction h with
      | rel u v h =>
        obtain ⟨i, hi, rfl⟩ := h
        fin_cases i
        · refine ⟨Iff.rfl, ?_⟩
          rintro φ ψ rfl h
          have : ψ = sideChanges hsep hcol 0 φ := toDrawn_injective h
          exact this ▸ .step hi φ
        · refine ⟨?_, ?_⟩
          · obtain ⟨u, _ | _⟩ := u
            · have := inColour_cutNext_iff hcol (nextLake.symm u).1
              rw [← val_nextLake, Equiv.apply_symm_apply] at this
              exact this
            · show _ ↔ InColour P col (nextLake u).1
              rw [val_nextLake, inColour_cutNext_iff hcol]
          · rintro φ ψ rfl h
            have : ψ = sideChanges hsep hcol 1 φ :=
              toDrawn_injective (h.trans (toDrawn_cornerChange hcol φ).symm)
            exact this ▸ .step hi φ
        · exact absurd hi hz2
      | refl u => exact ⟨Iff.rfl, fun φ ψ h h' => toDrawn_injective (h.trans h'.symm) ▸ .refl _⟩
      | symm u v _ ih => exact ⟨ih.1.symm, fun φ ψ h h' => (ih.2 ψ φ h' h).symm⟩
      | trans u v w _ _ ih ih' =>
        refine ⟨ih.1.trans ih'.1, ?_⟩
        rintro φ ψ rfl h'
        obtain ⟨χ, hχ⟩ := exists_toDrawn (ih.1.1 φ.1.2)
        exact (ih.2 _ χ rfl hχ).trans (ih'.2 χ ψ hχ h')
    exact (key _ _ h).2 φ ψ rfl rfl

end Links5
