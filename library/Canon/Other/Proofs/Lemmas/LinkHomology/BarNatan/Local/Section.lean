import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.PlanarColumn
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Value

/-!
# Sections of a column cut

At a time in between, the data that the motion of a pair of cuts carries there cut every drawing of
the slice: the tangle over the disc in one hole and the same crossings outside. Maps over the disc
between two such sections give maps of the formal complexes, and those of changes of drawing are
given by renumbering maps over the disc.

## Main definitions

* `LinkCobordism.ColumnCut.Section`: a cut of a slice along the carried data;
* `LinkCobordism.ColumnCut.Section.map`: the map given by a map over the disc;
* `LinkCobordism.ColumnCut.Section.columnCut`: two sections as a pair of cuts of the column.

## Main results

* `LinkCobordism.ColumnCut.exists_section`, `LinkCobordism.ColumnCut.exists_section_filled`;
* `LinkCobordism.ColumnCut.Section.map_comp`;
* `LinkCobordism.ColumnCut.Section.exists_redraw`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.ColumnCut

open CategoryTheory BarNatan LinkHomology
open UnorientedVirtualTangleDiagram (IsRenumbering)

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {X Y : DrawnDiagram}
  (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- A cut of the slice drawn as `W` at the time `t` along the data of a pair of cuts carried there,
with the same pieces outside the disc. -/
structure Section (t : ℝ) (W : DrawnDiagram) where
  /-- The time is one of the column. -/
  time_mem : t ∈ Icc a b
  /-- The drawing is of the slice. -/
  isSliceAt : T.IsSliceAt t W.link
  /-- The picture is in general position. -/
  isGenericOver : T.IsGenericOver t univ
  /-- The pieces. -/
  tangle : ∀ i, VirtualTangleDiagram (K.numEnds i)
  /-- Their crossings. -/
  point : ∀ i, Fin (tangle i).numCrossings → ℝ × ℝ
  /-- The ends at their crossings. -/
  ends : ∀ i, Fin (tangle i).numCrossings → Fin 4 → PictureEnd
  /-- Their circles. -/
  innerCircle : ∀ i, Fin (tangle i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))
  isPlanar : ∀ i, (tangle i).IsPlanar
  tangle_outside : ∀ x, tangle (Fin.natAdd 1 x) = K.tangle (Fin.natAdd 1 x)
  isPiece : W.link.IsPiece (K.regionAt t) (K.holeAt t) (fun o => o.elim0) (K.circleAt t) K.code.arc
  isFilling : ∀ i, W.link.IsFilling ((K.regionAt t).hole i) (K.holeAt t i) (tangle i) (point i)
    (ends i) (innerCircle i)
  /-- The cut. -/
  cut : BarNatan.Cut K.code tangle (VirtualTangleDiagram.ofLinkDiagram W.diagram)
  crossingPoint_cut : ∀ i x, W.drawing.crossingPoint (cut.crossing ⟨i, x⟩) = point i x
  circleSet_cut : ∀ z, W.drawing.circleSet (cut.circle z) =
    W.link.filledCircle ends (K.holeAt t) (fun o => o.elim0) (K.circleAt t) innerCircle
      (Equiv.sumAssoc _ _ _ z)

variable {K} in
/-- The filling of the disc of a section. -/
def Section.discFilling {t : ℝ} {W : DrawnDiagram} (S : K.Section t W) :
    W.link.HoleFilling (.disc c r) (K.holeAt t K.discHole) where
  code := S.tangle K.discHole
  point := S.point K.discHole
  ends := S.ends K.discHole
  circle := S.innerCircle K.discHole
  isPlanar := S.isPlanar _
  isFilling := K.regionAt_hole_disc t ▸ S.isFilling K.discHole

/-- A filling of the disc at a time of general position gives a section of every drawing of the
slice. -/
theorem exists_section_filled (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) {t : ℝ}
    (ht : t ∈ Icc a b) {W : DrawnDiagram} (hW : T.IsSliceAt t W.link)
    (hgt : T.IsGenericOver t univ)
    (F : W.link.HoleFilling (.disc c r) (K.holeAt t K.discHole)) :
    ∃ S : K.Section t W, S.discFilling = F := by
  have hp := K.isPiece_at hcol hX ht hgt hW
  have hU : ∀ i, ∃ G : W.link.HoleFilling ((K.regionAt t).hole i) (K.holeAt t i),
      (∀ x, i = Fin.natAdd 1 x → G.code = K.tangle i) ∧ (i = K.discHole → HEq G.code F.code ∧
        HEq G.point F.point ∧ HEq G.ends F.ends ∧ HEq G.circle F.circle) := by
    intro i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      refine ⟨⟨F.code, F.point, F.ends, F.circle, F.isPlanar,
        (K.regionAt_hole_disc t).symm ▸ F.isFilling⟩, fun x hx => absurd (congrArg Fin.val hx)
          (by simp; omega), fun _ => ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩
    | right x =>
      have hf := K.isFilling (Fin.natAdd 1 x)
      rw [K.region_hole_outside] at hf
      rw [K.regionAt_hole_outside]
      exact ⟨⟨_, _, _, _, K.isPlanar _, hf.map_crossing (K.motion.planeAt t) (K.motion.spaceAt t)⟩,
        fun _ _ => rfl, fun hx => absurd (congrArg Fin.val hx) (by simp [discHole])⟩
  choose G hsame hdisc using hU
  obtain ⟨cu, hcu, hcu'⟩ := W.drawing.exists_cut (R := K.regionAt t) (fun i s => K.shadow_mem hX
      hcol.lt.le
    (p := (W.link.curve i s, t)) (hW.1.symm.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) ht) hp
    (fun i => (G i).isPlanar) fun i => (G i).isFilling
  refine ⟨⟨ht, hW, hgt, fun i => (G i).code, fun i => (G i).point, fun i => (G i).ends,
    fun i => (G i).circle, fun i => (G i).isPlanar, fun x => hsame _ x rfl, hp,
    fun i => (G i).isFilling, cu, hcu, hcu'⟩, ?_⟩
  have ext : ∀ {F₁ F₂ : W.link.HoleFilling (.disc c r) (K.holeAt t K.discHole)},
      HEq F₁.code F₂.code → HEq F₁.point F₂.point → HEq F₁.ends F₂.ends →
        HEq F₁.circle F₂.circle → F₁ = F₂ := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h₁ h₂ h₃ h₄
    cases h₁
    cases h₂
    cases h₃
    cases h₄
    rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hdisc _ rfl
  exact ext h₁ h₂ h₃ h₄

/-- Every drawing of a slice of a time of general position has a section. -/
theorem exists_section (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) {t : ℝ}
    (ht : t ∈ Icc a b) {W : DrawnDiagram} (hW : T.IsSliceAt t W.link)
    (hgt : T.IsGenericOver t univ) : Nonempty (K.Section t W) := by
  have h := (K.isPiece_at hcol hX ht hgt hW).isHoleList K.discHole
  rw [K.regionAt_hole_disc] at h
  obtain ⟨F⟩ := Link.HoleFilling.nonempty (hW.isGeneric hgt)
    (fun c' r' e => (PictureHole.disc.inj e).2 ▸ hcol.radius_pos) h
  obtain ⟨S, -⟩ := K.exists_section_filled hcol hX ht hW hgt F
  exact ⟨S⟩

/-- The filling of a hole of a pair of cuts at the first time. -/
def placedFilling (i : Fin (1 + K.numOutside)) :
    X.link.HoleFilling (K.region.hole i) (K.hole i) :=
  ⟨K.tangle i, K.point i, K.ends i, K.innerCircle i, K.isPlanar i, K.isFilling i⟩

/-- The filling of a hole of a pair of cuts at the last time. -/
def placedFilling' (i : Fin (1 + K.numOutside)) :
    Y.link.HoleFilling ((K.region.hole i).map K.motion.planeMap)
      (fun j => Prod.map K.motion.spaceMap id (K.hole i j)) :=
  ⟨K.tangle' i, K.point' i, K.ends' i, K.innerCircle' i, K.isPlanar' i, K.isFilling' i⟩

/-- The cut at the first time as a section. -/
def start (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) : K.Section a X where
  time_mem := left_mem_Icc.2 hcol.lt.le
  isSliceAt := hX
  isGenericOver := hcol.generic_start
  tangle := K.tangle
  point := K.point
  ends := K.ends
  innerCircle := K.innerCircle
  isPlanar := K.isPlanar
  tangle_outside _ := rfl
  isPiece := by rw [K.regionAt_start, K.holeAt_start, K.circleAt_start]; exact K.isPiece
  isFilling i := by rw [K.regionAt_start, K.holeAt_start]; exact K.isFilling i
  cut := K.cut
  crossingPoint_cut := K.crossingPoint_cut
  circleSet_cut := by rw [K.holeAt_start, K.circleAt_start]; exact K.circleSet_cut

/-- The cut at the last time as a section. -/
def finish (hcol : T.IsColumn c r a b) (hY : T.IsSliceAt b Y.link) : K.Section b Y where
  time_mem := right_mem_Icc.2 hcol.lt.le
  isSliceAt := hY
  isGenericOver := hcol.generic_end
  tangle := K.tangle'
  point := K.point'
  ends := K.ends'
  innerCircle := K.innerCircle'
  isPlanar := K.isPlanar'
  tangle_outside := K.tangle_outside
  isPiece := K.isPiece'
  isFilling := K.isFilling'
  cut := K.cut'
  crossingPoint_cut := K.crossingPoint_cut'
  circleSet_cut := K.circleSet_cut'

namespace Section

variable {K} {s t u : ℝ} {W W' W'' : DrawnDiagram} (S : K.Section s W) (S' : K.Section t W')
  (S'' : K.Section u W'')

/-- The complex of the piece over the disc. -/
abbrev discBracket : CochainComplex (Mat_ (UndottedCob ℤ (K.numEnds K.discHole))) ℤ :=
  (S.tangle K.discHole).bracket ℤ (S.isPlanar _)

theorem tangle_eq {i : Fin (1 + K.numOutside)} (hi : i ≠ K.discHole) :
    S.tangle i = S'.tangle i := by
  induction i using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
  | right x => rw [S.tangle_outside, S'.tangle_outside]

/-- The pieces away from the disc are crossings. -/
theorem outside_crossing {i : Fin (1 + K.numOutside)} (hi : i ≠ K.discHole) :
    (S.tangle i).numCrossings = 1 ∧ (S.tangle i).numFreeCircles = 0 := by
  induction i using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hi
  | right x =>
    rw [S.tangle_outside]
    exact (K.unchanged_crossing hi).2

/-- The map given by a map over the disc. -/
def map (f : S.discBracket ⟶ S'.discBracket) : W.undottedBracket ℤ ⟶ W'.undottedBracket ℤ :=
  (toKobUpToSign ℤ).map (S.cut.map S'.cut W.drawing.isPlanar_ofLinkDiagram
    W'.drawing.isPlanar_ofLinkDiagram
    (slotFamily (hT := S.isPlanar) (hT' := S'.isPlanar) K.discHole f))

/-- Maps over the disc compose there. -/
theorem map_comp (f : S.discBracket ⟶ S'.discBracket) (g : S'.discBracket ⟶ S''.discBracket) :
    S.map S' f ≫ S'.map S'' g = S.map S'' (f ≫ g) := by
  refine ((toKobUpToSign ℤ).map_comp _ _).symm.trans (congrArg (toKobUpToSign ℤ).map ?_)
  exact S.cut.map_slot_comp S'.cut S''.cut _ _ _ (fun i hi => S.tangle_eq S' hi)
    (fun i hi => S'.tangle_eq S'' hi) f g

theorem start_map_finish (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hY : T.IsSliceAt b Y.link) (f : K.discBracket ⟶ K.discBracket') :
    (K.start hcol hX).map (K.finish hcol hY) f = K.map f :=
  rfl

/-- **A change of drawing** is a renumbering map over the disc. -/
theorem exists_redraw {W' : DrawnDiagram} (S' : K.Section s W')
    {M : W.diagram.Relabelling W'.diagram} (hM : IsRedrawing W W' M) {χ : _}
    (hχ : (MovieStep.relabel M).IsFormalStepMap ℤ W.drawing.isPlanar_ofLinkDiagram
      W'.drawing.isPlanar_ofLinkDiagram χ) :
    ∃ f : S.discBracket ⟶ S'.discBracket, VirtualTangleDiagram.IsRenumberingMap f ∧
      (toKobUpToSign ℤ).map χ = S.map S' f := by
  choose σ τ hpoint hends hinner hsign hσ using fun i =>
    (S.isSliceAt.isFilling_congr S'.isSliceAt (S.isFilling i)).exists_renumbering (S'.isFilling i)
  refine W.drawing.exists_renumberingMap W'.drawing S.cut S'.cut
    (ψ := Homeomorph.refl _) (σ := σ) (τ := τ) (hole := K.holeAt s) (circle := K.circleAt s)
    (ends := S.ends) (ends' := S'.ends) (inner := S.innerCircle) (inner' := S'.innerCircle)
    (fun i => ?_) (fun x => ?_) hσ hsign (fun i x j => ?_) (fun i q => ?_) S.circleSet_cut ?_
    (fun f => ?_) (fun i x => ?_) (fun i hi => ⟨S.tangle_eq S' hi, S.outside_crossing hi⟩) hχ
  · obtain ⟨e, g, h⟩ := S.isSliceAt.exists_reparam S'.isSliceAt
    refine ⟨e i, ?_⟩
    rw [show W.link.curve i = W'.link.curve (e i) ∘ (g i).toFun from funext (h i),
      (g i).surjective.range_comp]
    simp
  · simp [hM.image_eq]
  · simp [hends]
  · simp [hinner]
  · simp only [Homeomorph.refl_apply, id_eq, Prod.map_id, image_id']
    exact S'.circleSet_cut
  · simpa using hM.circleSet_eq f
  · refine W'.drawing.crossingPoint_injective ?_
    exact ((hM.crossingPoint_eq _).trans (S.crossingPoint_cut i x)).trans
      ((hpoint i x).symm.trans (S'.crossingPoint_cut i _).symm)

section ColumnCut

variable (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link) (hst : s < t)

include hcol hst in
theorem isColumn (S : K.Section s W) (S' : K.Section t W') : T.IsColumn c r s t :=
  hcol.restrict S.time_mem.1 hst S'.time_mem.2 S.isGenericOver S'.isGenericOver

include hcol hX hst in
theorem exists_motion (S : K.Section s W) (S' : K.Section t W') :
    Nonempty (T.ColumnMotion c r (0, 0) K.largeRadius s t) :=
  (S.isColumn hcol hst S').exists_motion
    (fun _ hp hpt => K.shadow_mem hX hcol.lt.le hp (Icc_subset_Icc S.time_mem.1 S'.time_mem.2 hpt))
        K.roundDisc_subset

/-- Two sections as a pair of cuts of the column between their times. -/
def columnCut : T.ColumnCut c r s t W.drawing W'.drawing :=
  let N := (S.exists_motion hcol hX hst S').some
  have hmov := K.moved N hcol hX S.time_mem.1 hst.le S'.time_mem.2 S.isGenericOver
      S.isSliceAt W.drawing
  have hR : (PictureRegion.ofDisc (0, 0) K.largeRadius c r fun x =>
      K.motion.planeAt s (K.outside x)).map N.planeMap = K.regionAt t := by
    rw [PictureRegion.map_ofDisc, K.regionAt_eq]
    simp only [hmov.1]
  have hH : (fun i j => Prod.map N.spaceMap id (K.holeAt s i j)) = K.holeAt t :=
    funext₂ fun i j => Prod.ext (hmov.2.1 i j) rfl
  have hC : (fun q => N.spaceMap '' K.circleAt s q) = K.circleAt t := funext hmov.2.2
  { largeRadius := K.largeRadius
    motion := N
    numOutside := K.numOutside
    outside := fun x => K.motion.planeAt s (K.outside x)
    numEnds := K.numEnds
    code := K.code
    hole := K.holeAt s
    circle := K.circleAt s
    isPiece := K.regionAt_eq s ▸ S.isPiece
    isPiece' := by rw [hR, hH, hC]; exact S'.isPiece
    tangle := S.tangle
    point := S.point
    ends := S.ends
    innerCircle := S.innerCircle
    tangle' := S'.tangle
    point' := S'.point
    ends' := S'.ends
    innerCircle' := S'.innerCircle
    isPlanar := S.isPlanar
    isPlanar' := S'.isPlanar
    tangle_outside := fun x => (S'.tangle_outside x).trans (S.tangle_outside x).symm
    isFilling := fun i => by
      have h := S.isFilling i
      rw [congrArg (fun R => R.hole i) (K.regionAt_eq s)] at h
      exact h
    isFilling' := fun i => by
      have h := S'.isFilling i
      rw [← congrArg (fun R => R.hole i) hR, ← congrFun hH i] at h
      exact h
    cut := S.cut
    cut' := S'.cut
    crossingPoint_cut := S.crossingPoint_cut
    crossingPoint_cut' := S'.crossingPoint_cut
    circleSet_cut := S.circleSet_cut
    circleSet_cut' := fun z => by rw [hH, hC]; exact S'.circleSet_cut z }

end ColumnCut

end Section

end Canon.LinkCobordism.ColumnCut

end
