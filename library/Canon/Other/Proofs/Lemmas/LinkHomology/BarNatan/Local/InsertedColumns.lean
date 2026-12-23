import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.NearbyColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.PlacedCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionComp
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Section

/-!
# Columns and insertions of one disc

An insertion into a disc that holds both pictures is one into every other such disc. A pair of
cuts of a column over a disc whose motion fixes what lies outside therefore puts a map over the
disc into the diagrams as any insertion of that disc into them does, up to homotopy and sign.

## Main results

* `Canon.DrawnTangle.Insertion.exists_recentred`;
* `Canon.LinkCobordism.ColumnCut.map_eq_insertion_map`.
-/

noncomputable section

open Set Function

namespace Canon

open CategoryTheory BarNatan

/-- A piece with empty rim in a disc that holds the picture is one in every such disc that holds
the holes. -/
theorem Link.IsPiece.recentred {L : Link} {d : ℕ} {k : Fin d → ℕ} {n : ℕ} {c c' : ℝ × ℝ}
    {r r' : ℝ} {H : Fin d → PictureHole} {hole : ∀ i, Fin (k i) → PictureEnd}
    {rim rim' : Fin 0 → PictureEnd} {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
    {arc : ArcCode.Point k 0 → ArcCode.Point k 0}
    (h : L.IsPiece ⟨c, r, H⟩ hole rim circle arc) (hin : ∀ i s, L.shadow i s ∈ openRoundDisc c r)
    (hr : 0 < r') (hin' : ∀ i s, L.shadow i s ∈ openRoundDisc c' r')
    (hsub : ∀ i, (H i).carrier ⊆ openRoundDisc c' r') :
    L.IsPiece ⟨c', r', H⟩ hole rim' circle arc := by
  obtain rfl : rim' = rim := funext fun o => o.elim0
  have hiff : ∀ i s, L.shadow i s ∈ (show PictureRegion d from ⟨c', r', H⟩).interior ↔
      L.shadow i s ∈ (show PictureRegion d from ⟨c, r, H⟩).interior := fun i s =>
    and_congr_left fun _ => iff_of_true (hin' i s) (hin i s)
  refine ⟨⟨hr, h.proper.hole_radius_pos, hsub, h.proper.disjoint⟩, h.isHoleList,
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hin' i s).ne, fun o => o.elim0, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0⟩,
    fun i j s t hs => h.simple i j s t ((hiff i s).1 hs), h.arc_arc, h.arc_flag, fun x hx => ?_,
    h.circle_injective, ?_⟩
  · obtain ⟨i, s, δ, hδ, h₁, h₂, h₃, h₄, h₅⟩ := h.runsThrough x hx
    exact ⟨i, s, δ, hδ, h₁, h₂, fun hs => h₃ ((hiff i s).1 hs), fun hs => h₄ ((hiff i _).1 hs),
      fun u hu => (hiff i u).2 (h₅ u hu)⟩
  · rw [h.range_circle]
    exact Set.ext fun z => exists_congr fun i =>
      and_congr_right fun _ => forall_congr' fun s => (hiff i s).symm

variable {b : ℕ} {X Y : DrawnDiagram} {c c' c₂ : ℝ × ℝ} {r r' r₂ : ℝ} {W W' : DrawnTangle b}

/-- An insertion into diagrams in a disc that holds both pictures is one, placing maps alike, into
every such disc round the small one. -/
theorem DrawnTangle.Insertion.exists_recentred
    (I : DrawnTangle.Insertion X Y c c' r r' W W' X.asTangle Y.asTangle)
    (hin : ∀ i s, X.link.shadow i s ∈ openRoundDisc c' r')
    (hin' : ∀ i s, Y.link.shadow i s ∈ openRoundDisc c' r')
    (hin₂ : ∀ i s, X.link.shadow i s ∈ openRoundDisc c₂ r₂)
    (hin₂' : ∀ i s, Y.link.shadow i s ∈ openRoundDisc c₂ r₂)
    (hsub : roundDisc c r ⊆ openRoundDisc c₂ r₂) (hr : 0 < r₂) :
    ∃ I₂ : DrawnTangle.Insertion X Y c c₂ r r₂ W W' X.asTangle Y.asTangle,
      ∀ f : W.MapTo W', I₂.map f = I.map f := by
  have hcar : ∀ i : Fin (I.numOutside + 1),
      ((Fin.cons (.disc c r) fun x => .crossing (I.outside x) :
        Fin (I.numOutside + 1) → PictureHole) i).carrier ⊆ openRoundDisc c₂ r₂ := by
    intro i
    induction i using Fin.cases with
    | zero => exact hsub
    | succ x =>
      rintro P rfl
      obtain ⟨-, u, -, -, hu, -⟩ := I.isSlotList x
      exact hu ▸ hin₂ u.1 u.2
  exact ⟨{ I with
    isOver_big := X.isOver_asTangle hr hin₂
    isOver_big' := Y.isOver_asTangle hr hin₂'
    agrees := fun x hx => by
      have mem : ∀ {L : Link}, (∀ i s, L.shadow i s ∈ openRoundDisc c' r') → x ∈ L.image →
          (x 0, x 1) ∈ roundDisc c' r' \ openRoundDisc c r := fun {L} hL h => by
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
        exact ⟨le_of_lt (α := ℝ) (hL i s), hx.2⟩
      exact ⟨fun h => (I.agrees x (mem hin' h)).1 h, fun h => (I.agrees x (mem hin h)).2 h⟩
    isPiece := I.isPiece.recentred hin hr hin₂ hcar
    isPiece' := I.isPiece'.recentred hin' hr hin₂' hcar }, fun _ => rfl⟩

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {s t : ℝ}
  (K : T.ColumnCut c r s t X.drawing Y.drawing)

/-- A pair of cuts whose motion fixes what is outside puts a map over the disc into the diagrams as
an insertion of the disc does. -/
theorem map_eq_insertion_map
    (hfix : (∀ x, K.motion.planeMap (K.outside x) = K.outside x) ∧
      (∀ i j, K.motion.spaceMap (K.hole i j).1 = (K.hole i j).1) ∧
      ∀ j, K.motion.spaceMap '' K.circle j = K.circle j)
    (I : DrawnTangle.Insertion X Y c c' r r' W W' X.asTangle Y.asTangle)
    (hin : ∀ i s, X.link.shadow i s ∈ openRoundDisc c' r')
    (hin' : ∀ i s, Y.link.shadow i s ∈ openRoundDisc c' r')
    (hrim : HEq (K.hole K.discHole) W.rim)
    (hF : (K.placedFilling K.discHole).Same (W.holeFilling I.isOver))
    (hF' : (K.placedFilling' K.discHole).Same (W'.holeFilling I.isOver'))
    (g : K.discBracket ⟶ K.discBracket') (f : W.MapTo W') (hgf : HEq g f) :
    K.map g = (toKobUpToSign ℤ).map (I.map f) := by
  obtain ⟨hplane, hspace, hcirc⟩ := hfix
  have hR : ∀ i, (K.region.hole i).map K.motion.planeMap = K.region.hole i := fun i => by
    induction i using Fin.addCases with
    | left x => simp [PictureRegion.ofDisc, PictureHole.map]
    | right x => simp [PictureRegion.ofDisc, PictureHole.map, hplane]
  have he : ∀ i, (fun j => Prod.map K.motion.spaceMap id (K.hole i j)) = K.hole i := fun i =>
    funext fun j => Prod.ext (hspace i j) rfl
  have hpiece' : Y.link.IsPiece K.region K.hole (fun o => o.elim0) K.circle K.code.arc := by
    have h := K.isPiece'
    rwa [show (PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside).map K.motion.planeMap =
        K.region from congrArg (PictureRegion.mk _ _) (funext hR),
      show (fun i j => Prod.map K.motion.spaceMap id (K.hole i j)) = K.hole from funext he,
      show (fun j => K.motion.spaceMap '' K.circle j) = K.circle from funext hcirc] at h
  have hin₂ : ∀ i u, X.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) K.largeRadius :=
    X.drawing.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut K.circleSet_cut
  have hin₂' : ∀ i u, Y.link.shadow i u ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) K.largeRadius :=
    Y.drawing.shadow_mem_of_cut K.isPiece' K.isFilling' K.cut' K.crossingPoint_cut'
      K.circleSet_cut'
  obtain ⟨I₂, hI⟩ :=
    I.exists_recentred hin hin' hin₂ hin₂' K.roundDisc_subset K.isPiece.proper.radius_pos
  rw [← hI f]
  -- the two pairs of cuts by places of the whole diagrams
  let q : ∀ i, Y.link.HoleFilling (K.region.hole i) (K.hole i) := fun i =>
    ⟨K.tangle' i, K.point' i, K.ends' i, K.innerCircle' i, K.isPlanar' i, by
      have h := K.isFilling' i
      rwa [hR i, he i] at h⟩
  let C : X.link.HoleCut (X.asTangle.holeFilling I₂.isOver_big) K.code K.region.hole K.hole
      K.placedFilling :=
    { circle := K.circle
      refines := .inl ⟨_, _, rfl, K.isPiece⟩
      cut := K.cut
      crossingPoint_cut := K.crossingPoint_cut
      circle_cut := K.circleSet_cut }
  let C' : Y.link.HoleCut I₂.bigFilling' K.code K.region.hole K.hole q :=
    { circle := K.circle
      refines := .inl ⟨_, _, rfl, hpiece'⟩
      cut := K.cut'
      crossingPoint_cut := K.crossingPoint_cut'
      circle_cut := fun z => by
        have h := K.circleSet_cut' z
        rwa [show (fun i j => Prod.map K.motion.spaceMap id (K.hole i j)) = K.hole from funext he,
          show (fun j => K.motion.spaceMap '' K.circle j) = K.circle from funext hcirc] at h }
  have hne : ∀ i, K.region.hole i ≠ .disc (0, 0) K.largeRadius :=
    fun i => K.isPiece.proper.hole_ne_disc i
  have hdisc : K.region.hole K.discHole = .disc c r := K.region_hole_disc
  obtain ⟨π, hπ⟩ := (C.isPiece hne).exists_holeEquiv I₂.isPiece (fun i c₁ r₁ hi => by
    induction i using Fin.addCases with
    | left x =>
      obtain rfl := Subsingleton.elim x 0
      exact ⟨0, hdisc.symm.trans hi⟩
    | right x => exact absurd hi (by rw [K.region_hole_outside]; simp))
    fun j c₁ r₁ hj => by
      induction j using Fin.cases with
      | zero => exact ⟨K.discHole, hdisc.trans hj⟩
      | succ x => exact absurd hj (by simp)
  have hzero : π 0 = K.discHole :=
    K.isPiece.proper.hole_injective ((hπ 0).trans hdisc.symm)
  show (toKobUpToSign ℤ).map (C.cut.map C'.cut X.drawing.isPlanar_ofLinkDiagram
      Y.drawing.isPlanar_ofLinkDiagram
      (slotFamily (hT := K.isPlanar) (hT' := K.isPlanar') K.discHole g)) = _
  refine (Link.HoleCut.toKobUpToSign_map_eq C C' I₂.holeCut I₂.holeCut' hne rfl (fun _ _ _ => rfl)
    _ (f.family fun x => (I₂.outsideEnds x 1).2) π fun j => ?_).symm
  induction j using Fin.cases with
  | zero =>
    refine ⟨(hF.1.symm : b = _).trans (congrArg K.numEnds hzero.symm), (hπ 0).symm, ?_⟩
    rw [hzero]
    refine ⟨hrim.symm, (hF.symm.heq hdisc.symm hrim.symm), ?_, ?_⟩
    · exact Link.HoleFilling.Same.heq (F := W'.fillings I₂.isOver' I₂.rim_eq I₂.isSlotList' 0)
        ⟨hF'.1.symm, hF'.symm.2⟩ hdisc.symm hrim.symm
    · rw [slotFamily_self]
      exact hgf.symm
  | succ x =>
    have hne' : π x.succ ≠ K.discHole := fun h =>
      Fin.succ_ne_zero x (π.injective (h.trans hzero.symm))
    revert hne'
    generalize hy : π x.succ = y
    induction y using Fin.addCases with
    | left z => exact fun h => absurd (congrArg _ (Subsingleton.elim z 0)) h
    | right z =>
      intro hne'
      have hz : (PictureHole.crossing (I₂.outside x)) = K.region.hole (Fin.natAdd 1 z) := by
        rw [← hy]
        exact (hπ x.succ).symm
      have hlist := K.isPiece.isHoleList (Fin.natAdd 1 z)
      rw [← hz] at hlist
      have hk : K.numEnds (Fin.natAdd 1 z) = 4 := hlist.choose
      refine ⟨hk.symm, hz, ?_⟩
      have key : ∀ {k : ℕ} {e : Fin 4 → PictureEnd} {e' : Fin k → PictureEnd} {H : PictureHole}
          (F : X.link.HoleFilling (.crossing (I₂.outside x)) e)
          (G : X.link.HoleFilling H e') (F' : Y.link.HoleFilling (.crossing (I₂.outside x)) e)
          (G' : Y.link.HoleFilling H e') (u : F.code.bracket ℤ F.isPlanar ⟶
            F'.code.bracket ℤ F'.isPlanar)
          (w : G.code.bracket ℤ G.isPlanar ⟶ G'.code.bracket ℤ G'.isPlanar),
          k = 4 → H = .crossing (I₂.outside x) → X.link.IsSlotList (I₂.outside x) e →
          X.link.IsSlotList (I₂.outside x) e' →
          (∀ h : F.code = F'.code, u = eqToHom (by simp only [h])) →
          (∀ h : G.code = G'.code, w = eqToHom (by simp only [h])) →
          F.code = F'.code → HEq e e' ∧ HEq F G ∧ HEq F' G' ∧ HEq u w := by
        rintro k e e' H F G F' G' u w rfl rfl he₁ he₂ hu hw hFF'
        obtain rfl := he₁.unique he₂
        obtain rfl := F.eq_of_crossing G
        obtain rfl := F'.eq_of_crossing G'
        exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, heq_of_eq ((hu hFF').trans (hw hFF').symm)⟩
      refine key _ _ _ _ _ _ hk hz.symm (I₂.isSlotList x) hlist (fun _ => ?_) (fun h => ?_) rfl
      · rfl
      · rw [slotFamily_of_ne hne', sameMap]
        exact dif_pos h

end LinkCobordism.ColumnCut

end Canon

end
