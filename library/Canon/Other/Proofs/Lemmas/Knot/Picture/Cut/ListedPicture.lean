import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MovedOuterPicture

/-!
# Drawn diagrams cut along a listed outer picture

An outer picture is listed by an arc diagram with the hole of the disc in the order of a pair of
cuts of a column. A listing serves the carried copies of the picture too. Drawn diagrams that fit
the picture are cut along it by that arc diagram, and the cuts of a picture and of its carried
copy are a pair of cuts of the column.

## Main definitions

* `OuterPicture.Listing`, `OuterPicture.ListedSection`;
* `OuterPicture.ListedSection.columnCut`.

## Main results

* `OuterPicture.exists_listing`, `OuterPicture.exists_listedSection`.
-/

noncomputable section

open Set Function

namespace Canon.OuterPicture

variable {n : ℕ} (P : OuterPicture n)

/-- An arc diagram of the piece round the disc with the hole of the disc first among `1 + N`. -/
structure Listing where
  /-- The arc diagram. -/
  code : ArcCode (fun i => Fin.cons (α := fun _ => ℕ) n P.size (P.discFirst i)) 0
  /-- It differs from that of the picture by the reordering of the holes. -/
  reindexing : ArcCode.Reindexing P.discFirst code P.code

variable {P} {L : Link} {c : ℝ × ℝ} {r ρ : ℝ}

/-- A picture that fits a link in general position has a listing. -/
theorem exists_listing (h : P.Fits L c r ρ) (hL : L.IsGeneric) : Nonempty P.Listing :=
  let ⟨A, ⟨e⟩⟩ := h.exists_discFirst hL
  ⟨⟨A, e⟩⟩

/-- The listing of a carried picture. -/
abbrev Listing.moved (l : P.Listing) (φ : ℝ × ℝ → ℝ × ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : (P.moved φ ψ).Listing :=
  ⟨l.code, l.reindexing⟩

/-- A drawn diagram cut along a listed outer picture and a filling of the disc. -/
structure ListedSection (l : P.Listing) (c : ℝ × ℝ) (r ρ : ℝ) (X : DrawnDiagram) where
  fits : P.Fits X.link c r ρ
  shadow_mem : ∀ i s, X.link.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ
  /-- The filling of the disc. -/
  filling : X.link.HoleFilling (.disc c r) P.rim
  /-- The cut of the diagram. -/
  cut : BarNatan.Cut l.code (fun i => (fits.parts filling (P.discFirst i)).code)
    (VirtualTangleDiagram.ofLinkDiagram X.diagram)
  crossingPoint_cut : ∀ i x, X.drawing.crossingPoint (cut.crossing ⟨i, x⟩) =
    (fits.parts filling (P.discFirst i)).point x
  circleSet_cut : ∀ z, X.drawing.circleSet (cut.circle z) = X.link.filledCircle
    (fun i => (fits.parts filling (P.discFirst i)).ends) (fun i => P.lists (P.discFirst i))
    (fun o => o.elim0) (fun q => P.circle (l.reindexing.free q))
    (fun i => (fits.parts filling (P.discFirst i)).circle) (Equiv.sumAssoc _ _ _ z)

/-- A drawn diagram is cut along a listing of its outer picture and any filling of the disc. -/
theorem exists_listedSection {X : DrawnDiagram} (l : P.Listing) (h : P.Fits X.link c r ρ)
    (hdisc : ∀ i s, X.link.shadow i s ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ)
    (F : X.link.HoleFilling (.disc c r) P.rim) :
    ∃ S : P.ListedSection l c r ρ X, S.filling = F :=
  let ⟨K, hK, hK'⟩ := X.drawing.exists_cut hdisc (h.isPiece.of_reindexing l.reindexing)
    (fun i => (h.parts F (P.discFirst i)).isPlanar)
    fun i => (h.parts F (P.discFirst i)).isFilling
  ⟨⟨h, hdisc, F, K, hK, hK'⟩, rfl⟩

namespace ListedSection

variable {l : P.Listing} {X X' : DrawnDiagram} (S : P.ListedSection l c r ρ X)

/-- The pieces of the cut diagram. -/
abbrev tangle (i : Fin (1 + P.numHoles)) :
    VirtualTangleDiagram (Fin.cons (α := fun _ => ℕ) n P.size (P.discFirst i)) :=
  (S.fits.parts S.filling (P.discFirst i)).code

/-- Off the disc the pieces are those of the picture, whatever is over the disc. -/
theorem tangle_natAdd (U : VirtualTangleDiagram n) (x : Fin P.numHoles) :
    S.tangle (Fin.natAdd 1 x) = P.pieces U (P.discFirst (Fin.natAdd 1 x)) := by
  have key : ∀ j : Fin (P.numHoles + 1), j ≠ 0 →
      (S.fits.parts S.filling j).code = P.pieces U j := fun j hj => by
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ i => rfl
  exact key _ (by rw [P.discFirst_natAdd]; exact Fin.succ_ne_zero x)

/-- The piece over the disc runs as the picture. -/
theorem isInward_disc (S' : P.ListedSection l c r ρ X') :
    (S'.tangle (Fin.castAdd P.numHoles 0)).isInward =
      (S.tangle (Fin.castAdd P.numHoles 0)).isInward :=
  funext fun o => ((S'.fits.parts S'.filling _).isFilling.isInward_eq o).trans
    ((S.fits.parts S.filling _).isFilling.isInward_eq o).symm

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {Y : DrawnDiagram}
  (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (M : T.ColumnMotion c r (0, 0) ρ a b)
  (S₂ : (P.moved M.planeMap M.spaceMap).ListedSection (l.moved M.planeMap M.spaceMap) c r ρ Y)

include hcr in
private theorem region_eq :
    PictureRegion.ofDisc (0, 0) ρ c r (fun i => (hcr i).choose) =
      ⟨(0, 0), ρ, fun i => P.holes c r (P.discFirst i)⟩ := by
  refine congrArg (PictureRegion.mk ((0 : ℝ), (0 : ℝ)) ρ) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left z => rw [Fin.append_left, P.discFirst_castAdd]; rfl
  | right x =>
    rw [Fin.append_right, P.discFirst_natAdd, holes, Fin.cons_succ]
    exact (hcr x).choose_spec.symm

include hcr in
private theorem map_region_eq :
    (PictureRegion.ofDisc (0, 0) ρ c r (fun i => (hcr i).choose)).map M.planeMap =
      ⟨(0, 0), ρ, fun i => (P.moved M.planeMap M.spaceMap).holes c r (P.discFirst i)⟩ := by
  rw [region_eq hcr]
  refine congrArg (PictureRegion.mk ((0 : ℝ), (0 : ℝ)) ρ) (funext fun i => ?_)
  show (P.holes c r (P.discFirst i)).map _ = _
  generalize P.discFirst i = j
  cases j using Fin.cases <;> rfl

private theorem lists_moved :
    (fun i x => Prod.map M.spaceMap id (P.lists (P.discFirst i) x)) =
      fun i => (P.moved M.planeMap M.spaceMap).lists (P.discFirst i) := by
  funext i
  generalize P.discFirst i = j
  cases j using Fin.cases <;> rfl

/-- The cuts along a picture and its carried copy are a pair of cuts of the column. -/
def columnCut : T.ColumnCut c r a b X.drawing Y.drawing where
  largeRadius := ρ
  motion := M
  numOutside := P.numHoles
  outside := fun i => (hcr i).choose
  numEnds := fun i => Fin.cons (α := fun _ => ℕ) n P.size (P.discFirst i)
  code := l.code
  hole := fun i => P.lists (P.discFirst i)
  circle := fun q => P.circle (l.reindexing.free q)
  isPiece := region_eq hcr ▸ S.fits.isPiece.of_reindexing l.reindexing
  isPiece' := by
    rw [map_region_eq hcr M, lists_moved M]
    exact S₂.fits.isPiece.of_reindexing l.reindexing
  tangle := S.tangle
  point := fun i => (S.fits.parts S.filling (P.discFirst i)).point
  ends := fun i => (S.fits.parts S.filling (P.discFirst i)).ends
  innerCircle := fun i => (S.fits.parts S.filling (P.discFirst i)).circle
  tangle' := S₂.tangle
  point' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).point
  ends' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).ends
  innerCircle' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).circle
  isPlanar := fun i => (S.fits.parts S.filling (P.discFirst i)).isPlanar
  isPlanar' := fun i => (S₂.fits.parts S₂.filling (P.discFirst i)).isPlanar
  tangle_outside := fun x =>
    (S₂.tangle_natAdd S.filling.code x).trans (S.tangle_natAdd S.filling.code x).symm
  isFilling := fun i => by
    rw [region_eq hcr]
    exact (S.fits.parts S.filling (P.discFirst i)).isFilling
  isFilling' := fun i => by
    rw [show ((PictureRegion.ofDisc (0, 0) ρ c r fun i => (hcr i).choose).hole i).map M.planeMap =
        (P.moved M.planeMap M.spaceMap).holes c r (P.discFirst i) from
      congrArg (fun R : PictureRegion (1 + P.numHoles) => R.hole i) (map_region_eq hcr M)]
    rw [congrFun (lists_moved (P := P) M) i]
    exact (S₂.fits.parts S₂.filling (P.discFirst i)).isFilling
  cut := S.cut
  cut' := S₂.cut
  crossingPoint_cut := S.crossingPoint_cut
  crossingPoint_cut' := S₂.crossingPoint_cut
  circleSet_cut := S.circleSet_cut
  circleSet_cut' := fun z => by
    rw [lists_moved M]
    exact S₂.circleSet_cut z

end ListedSection

end Canon.OuterPicture

end
