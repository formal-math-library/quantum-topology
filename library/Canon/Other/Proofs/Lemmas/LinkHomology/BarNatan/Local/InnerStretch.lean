import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedOuterPicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap

/-!
# Outer pictures over the time of a column

Sections of an outer picture with crossings for holes and of its carried copy are a pair of cuts
of the column, the holes listed with that of the disc first. The map of the column given by a map
over the disc carries held maps to held maps through that map.

## Main definitions

* `OuterPicture.Section.columnCut`.

## Main results

* `OuterPicture.Section.held_comp_columnCut_map`, `OuterPicture.Section.exists_carried`.
-/

noncomputable section

open Set Function

namespace Canon.OuterPicture

open CategoryTheory BarNatan

variable {n : ℕ} {P : OuterPicture n} {c : ℝ × ℝ} {r ρ : ℝ} {L₀ L₁ : Link}
  {T : LinkCobordism L₀ L₁} {a b : ℝ} {X Y : DrawnDiagram}
  (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (M : T.ColumnMotion c r (0, 0) ρ a b)
  (S : P.Section c r ρ X) (S₂ : (P.moved M.planeMap M.spaceMap).Section c r ρ Y)

/-- The crossings outside, in order. -/
private def outsidePoint (i : Fin P.numHoles) : ℝ × ℝ :=
  (hcr i).choose

private theorem ofDisc_eq :
    PictureRegion.ofDisc (0, 0) ρ c r (outsidePoint hcr) =
      ⟨(0, 0), ρ, fun i => P.holes c r (P.discFirst i)⟩ := by
  refine congrArg (PictureRegion.mk ((0 : ℝ), (0 : ℝ)) ρ) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left z => rw [Fin.append_left, P.discFirst_castAdd]; rfl
  | right x =>
    rw [Fin.append_right, P.discFirst_natAdd, holes, Fin.cons_succ]
    exact (hcr x).choose_spec.symm

include hcr in
private theorem map_ofDisc_eq :
    (PictureRegion.ofDisc (0, 0) ρ c r (outsidePoint hcr)).map M.planeMap =
      ⟨(0, 0), ρ, fun i => (P.moved M.planeMap M.spaceMap).holes c r (P.discFirst i)⟩ := by
  rw [ofDisc_eq hcr]
  refine congrArg (PictureRegion.mk ((0 : ℝ), (0 : ℝ)) ρ) (funext fun i => ?_)
  show (P.holes c r (P.discFirst i)).map _ = _
  generalize P.discFirst i = j
  cases j using Fin.cases <;> rfl

/-- The arc diagram with the disc first. -/
private def firstCode : ArcCode (fun i => Fin.cons (α := fun _ => ℕ) n P.size (P.discFirst i)) 0 :=
  (S.fits.exists_discFirst X.drawing.generic).choose

private def firstReindexing : ArcCode.Reindexing P.discFirst (firstCode S) P.code :=
  (S.fits.exists_discFirst X.drawing.generic).choose_spec.some

private theorem isPiece_first : X.link.IsPiece ⟨(0, 0), ρ, fun i => P.holes c r (P.discFirst i)⟩
    (fun i => P.lists (P.discFirst i)) (fun o => o.elim0)
    (fun q => P.circle ((firstReindexing S).free q)) (firstCode S).arc :=
  S.fits.isPiece.of_reindexing (firstReindexing S)

private theorem exists_firstCut :
    ∃ K : Cut (firstCode S) (fun i => S.tangle (P.discFirst i))
        (VirtualTangleDiagram.ofLinkDiagram X.diagram),
      (∀ i x, X.drawing.crossingPoint (K.crossing ⟨i, x⟩) =
          (S.fits.parts S.filling (P.discFirst i)).point x) ∧
        ∀ z, X.drawing.circleSet (K.circle z) = X.link.filledCircle
          (fun i => (S.fits.parts S.filling (P.discFirst i)).ends)
          (fun i => P.lists (P.discFirst i)) (fun o => o.elim0)
          (fun q => P.circle ((firstReindexing S).free q))
          (fun i => (S.fits.parts S.filling (P.discFirst i)).circle) (Equiv.sumAssoc _ _ _ z) :=
  X.drawing.exists_cut S.shadow_mem (isPiece_first S) (fun _ => S.isPlanar_tangle _)
    fun i => (S.fits.parts S.filling (P.discFirst i)).isFilling

include S₂ in
private theorem isPiece_second : Y.link.IsPiece
    ⟨(0, 0), ρ, fun i => (P.moved M.planeMap M.spaceMap).holes c r (P.discFirst i)⟩
    (fun i => (P.moved M.planeMap M.spaceMap).lists (P.discFirst i)) (fun o => o.elim0)
    (fun q => M.spaceMap '' P.circle ((firstReindexing S).free q)) (firstCode S).arc :=
  S₂.fits.isPiece.of_reindexing (firstReindexing S)

private theorem exists_secondCut :
    ∃ K : Cut (firstCode S) (fun i => S₂.tangle (P.discFirst i))
        (VirtualTangleDiagram.ofLinkDiagram Y.diagram),
      (∀ i x, Y.drawing.crossingPoint (K.crossing ⟨i, x⟩) =
          (S₂.fits.parts S₂.filling (P.discFirst i)).point x) ∧
        ∀ z, Y.drawing.circleSet (K.circle z) = Y.link.filledCircle
          (fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).ends)
          (fun i => (P.moved M.planeMap M.spaceMap).lists (P.discFirst i)) (fun o => o.elim0)
          (fun q => M.spaceMap '' P.circle ((firstReindexing S).free q))
          (fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).circle)
          (Equiv.sumAssoc _ _ _ z) :=
  Y.drawing.exists_cut S₂.shadow_mem (isPiece_second M S S₂) (fun _ => S₂.isPlanar_tangle _)
    fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).isFilling

private theorem lists_moved (j : Fin (P.numHoles + 1)) :
    (P.moved M.planeMap M.spaceMap).lists j = fun x => Prod.map M.spaceMap id (P.lists j x) := by
  cases j using Fin.cases <;> rfl

/-- Two sections as a pair of cuts of the column. -/
def Section.columnCut : T.ColumnCut c r a b X.drawing Y.drawing where
  largeRadius := ρ
  motion := M
  numOutside := P.numHoles
  outside := outsidePoint hcr
  numEnds := fun i => Fin.cons (α := fun _ => ℕ) n P.size (P.discFirst i)
  code := firstCode S
  hole := fun i => P.lists (P.discFirst i)
  circle := fun q => P.circle ((firstReindexing S).free q)
  isPiece := ofDisc_eq hcr ▸ isPiece_first S
  isPiece' := by
    rw [map_ofDisc_eq hcr M]
    rw [show (fun i x => Prod.map M.spaceMap id (P.lists (P.discFirst i) x)) =
        fun i => (P.moved M.planeMap M.spaceMap).lists (P.discFirst i) from
      funext fun i => (lists_moved M _).symm]
    exact isPiece_second M S S₂
  tangle := fun i => S.tangle (P.discFirst i)
  point := fun i => (S.fits.parts S.filling (P.discFirst i)).point
  ends := fun i => (S.fits.parts S.filling (P.discFirst i)).ends
  innerCircle := fun i => (S.fits.parts S.filling (P.discFirst i)).circle
  tangle' := fun i => S₂.tangle (P.discFirst i)
  point' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).point
  ends' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).ends
  innerCircle' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).circle
  isPlanar := fun _ => S.isPlanar_tangle _
  isPlanar' := fun _ => S₂.isPlanar_tangle _
  tangle_outside := fun x => by
    have key : ∀ {j j' : Fin (P.numHoles + 1)}, j = j' → j' ≠ 0 → S₂.tangle j = S.tangle j := by
      rintro j _ rfl
      cases j using Fin.cases with
      | zero => exact fun h => (h rfl).elim
      | succ i => exact fun _ => rfl
    exact key (P.discFirst_natAdd x) (Fin.succ_ne_zero x)
  isFilling := fun i => by
    rw [ofDisc_eq hcr]
    exact (S.fits.parts S.filling (P.discFirst i)).isFilling
  isFilling' := fun i => by
    rw [show ((PictureRegion.ofDisc (0, 0) ρ c r (outsidePoint hcr)).hole i).map M.planeMap =
        (P.moved M.planeMap M.spaceMap).holes c r (P.discFirst i) from
      congrArg (fun R : PictureRegion (1 + P.numHoles) => R.hole i) (map_ofDisc_eq hcr M),
      ← lists_moved M]
    exact (S₂.fits.parts S₂.filling (P.discFirst i)).isFilling
  cut := (exists_firstCut S).choose
  cut' := (exists_secondCut M S S₂).choose
  crossingPoint_cut := (exists_firstCut S).choose_spec.1
  crossingPoint_cut' := (exists_secondCut M S S₂).choose_spec.1
  circleSet_cut := (exists_firstCut S).choose_spec.2
  circleSet_cut' := fun z => by
    rw [show (fun i x => Prod.map M.spaceMap id (P.lists (P.discFirst i) x)) =
        fun i => (P.moved M.planeMap M.spaceMap).lists (P.discFirst i) from
      funext fun i => (lists_moved M _).symm]
    exact (exists_secondCut M S S₂).choose_spec.2 z

/-- Its map is that of the sections. -/
theorem Section.columnCut_map
    (g : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
      S₂.filling.code.bracket ℤ S₂.filling.isPlanar) :
    (S.columnCut hcr M S₂).map g =
      (toKobUpToSign ℤ).map (S.cut.cut.map S₂.cut.cut X.drawing.isPlanar_ofLinkDiagram
        Y.drawing.isPlanar_ofLinkDiagram
        (slotFamily (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle) 0 g)) := by
  have h₁ : Cut.IsReindexing (firstReindexing S) (exists_firstCut S).choose S.cut.cut :=
    S.fits.isPiece.isReindexing (fun i => (S.fits.parts S.filling i).isFilling)
      (X.drawing.isTangleIn_ofLinkDiagram S.fits.radius_pos S.shadow_mem) (fun _ => rfl)
      (exists_firstCut S).choose_spec.1 (exists_firstCut S).choose_spec.2 S.cut.crossingPoint_cut
      fun z => S.circle_cut ▸ S.cut.circle_cut z
  have h₂ : Cut.IsReindexing (firstReindexing S) (exists_secondCut M S S₂).choose S₂.cut.cut :=
    S₂.fits.isPiece.isReindexing (fun i => (S₂.fits.parts S₂.filling i).isFilling)
      (Y.drawing.isTangleIn_ofLinkDiagram S₂.fits.radius_pos S₂.shadow_mem) (fun _ => rfl)
      (exists_secondCut M S S₂).choose_spec.1 (exists_secondCut M S S₂).choose_spec.2
      S₂.cut.crossingPoint_cut fun z => S₂.circle_cut ▸ S₂.cut.circle_cut z
  have hslot : (fun i => slotFamily (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle) 0 g
      (P.discFirst i)) =
      slotFamily (hT := (S.columnCut hcr M S₂).isPlanar)
        (hT' := (S.columnCut hcr M S₂).isPlanar') (S.columnCut hcr M S₂).discHole g := by
    funext i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact (slotFamily_self (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle) 0 g).trans
        (slotFamily_self (hT := (S.columnCut hcr M S₂).isPlanar)
          (hT' := (S.columnCut hcr M S₂).isPlanar') (S.columnCut hcr M S₂).discHole g).symm
    | right x =>
      have hne : P.discFirst (Fin.natAdd 1 x) ≠ 0 := by
        rw [P.discFirst_natAdd]; exact Fin.succ_ne_zero x
      exact (slotFamily_of_ne (hT := S.isPlanar_tangle) (hT' := S₂.isPlanar_tangle) hne g).trans
        (slotFamily_of_ne (hT := (S.columnCut hcr M S₂).isPlanar)
          (hT' := (S.columnCut hcr M S₂).isPlanar') (i₀ := (S.columnCut hcr M S₂).discHole)
          (i := Fin.natAdd 1 x)
          (fun h => hne ((congrArg P.discFirst h).trans (P.discFirst_castAdd 0))) g).symm
  refine Eq.symm (toKobUpToSign_map_eq ?_)
  rw [← hslot]
  exact (h₁.map_eq_or_eq_neg h₂ _ _ _).imp (fun e => ⟨Homotopy.ofEq e⟩)
    fun e => ⟨Homotopy.ofEq e⟩

variable {W : VirtualTangleDiagram n} {hW : W.IsPlanar}

/-- **A map over the disc carries held maps to held maps.** -/
theorem Section.held_comp_columnCut_map
    (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar)
    (g : S.filling.code.bracket ℤ S.filling.isPlanar ⟶
      S₂.filling.code.bracket ℤ S₂.filling.isPlanar) :
    S.held hW u ≫ (S.columnCut hcr M S₂).map g = S₂.held hW (u ≫ g) := by
  have hsame : ∀ i, i ≠ 0 → S.tangle i = S₂.tangle i :=
    Fin.cases (fun h => (h rfl).elim) fun _ _ => rfl
  rw [S.columnCut_map hcr M S₂ g]
  refine (S.held_comp_map (Y := Y) (T := S₂.tangle) (hT := S₂.isPlanar_tangle) u S₂.cut.cut hsame
    g).trans ?_
  rw [S.entries_zero]
  rfl

/-- **An outer picture goes along a column.** A motion carries it to one fitting the picture at
the end, and if every pair of cuts of the column gives a value over its time by a map over the
disc with a property, then for each section there the held maps followed by the value are held
maps through such a map, for the pair of cuts that the two sections are. -/
theorem Section.exists_carried {P : OuterPicture n} {X Y : DrawnDiagram}
    (S : P.Section c r ρ X) (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (R : ∀ (K : T.ColumnCut c r a b X.drawing Y.drawing), (K.discBracket ⟶ K.discBracket') → Prop)
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ}
    (hψ : ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, ∃ f, R K f ∧ ψ = K.map f) :
    ∃ M : T.ColumnMotion c r (0, 0) ρ a b, (P.moved M.planeMap M.spaceMap).Fits Y.link c r ρ ∧
      ∀ S₂ : (P.moved M.planeMap M.spaceMap).Section c r ρ Y,
        ∃ f : (S.columnCut hcr M S₂).discBracket ⟶ (S.columnCut hcr M S₂).discBracket',
          R (S.columnCut hcr M S₂) f ∧
            ∀ {W : VirtualTangleDiagram n} {hW : W.IsPlanar}
              (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar),
              S.held hW u ≫ ψ = S₂.held hW (u ≫ f) := by
  obtain ⟨M, hfit⟩ := S.fits.exists_moved hcr hcol hX hY hbig
  refine ⟨M, hfit, fun S₂ => ?_⟩
  obtain ⟨f, hf, rfl⟩ := hψ (S.columnCut hcr M S₂)
  exact ⟨f, hf, fun u => S.held_comp_columnCut_map hcr M S₂ u f⟩

end Canon.OuterPicture

end
