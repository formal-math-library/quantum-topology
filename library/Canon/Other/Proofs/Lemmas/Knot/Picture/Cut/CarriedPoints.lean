import Canon.Other.Proofs.Knot.Cobordism.Category
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.AgreeingLinks
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CutSupport
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement

/-!
# The points of a column cut carried to a time in between

The motion of a column cut carries the ends, crossings and circles outside the disc to those of
every slice in between. At such a time they cut that slice, and the motion of any column over the
same disc during a part of the time moves them in the same way.

## Main definitions

* `LinkCobordism.ColumnMotion.spaceAt`, `LinkCobordism.ColumnMotion.planeAt`: where the motion
  has carried a point at a time;
* `LinkCobordism.ColumnCut.regionAt`, `LinkCobordism.ColumnCut.holeAt`,
  `LinkCobordism.ColumnCut.circleAt`: the carried data of a pair of cuts.

## Main results

* `LinkCobordism.ColumnCut.shadow_mem`: the large disc holds the pictures of all the times;
* `LinkCobordism.ColumnCut.isPiece_at`: they are a piece of the slice;
* `LinkCobordism.ColumnCut.moved`: every motion of a part of the column moves them so.
-/

noncomputable section

open Set Function

namespace Canon

/-- A map of the plane moves a region of a disc hole and crossings by moving the crossings. -/
theorem PictureRegion.map_ofDisc (φ : ℝ × ℝ → ℝ × ℝ) (c₀ : ℝ × ℝ) (ρ : ℝ) (c : ℝ × ℝ) (r : ℝ)
    {N : ℕ} (P : Fin N → ℝ × ℝ) :
    (ofDisc c₀ ρ c r P).map φ = ofDisc c₀ ρ c r fun x => φ (P x) := by
  simp only [PictureRegion.map, ofDisc, Prod.mk.injEq, true_and]
  funext i
  induction i using Fin.addCases with
  | left x => simp [PictureHole.map]
  | right x => simp [PictureHole.map]

/-- At a crossing every end shares its place in the picture with an end over another point. -/
theorem Link.IsSlotList.exists_partner {L : Link} {P : ℝ × ℝ} {k : ℕ} {e : Fin k → PictureEnd}
    (h : L.IsSlotList P e) (j : Fin k) : ∃ j', (e j').1 ≠ (e j).1 := by
  obtain ⟨hk, u, w, positive, -, -, hlt, -, -, -, he⟩ := h
  have hne : L.curve u.1 u.2 ≠ L.curve w.1 w.2 :=
    fun hh => hlt.ne' (congrArg (fun z => z 2) hh)
  refine ⟨Fin.cast hk.symm (Fin.cast hk j + 1), ?_⟩
  rw [he, he]
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  generalize Fin.cast hk j = n
  fin_cases n <;> simp [hne, hne.symm]

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}

/-- A part of the time of a column between two times of general position gives a column. -/
theorem IsColumn.restrict (h : T.IsColumn c r a b) {s t : ℝ} (hs : a ≤ s) (hst : s < t)
    (ht : t ≤ b) (hgs : T.IsGenericOver s univ) (hgt : T.IsGenericOver t univ) :
    T.IsColumn c r s t where
  radius_pos := h.radius_pos
  lt := hst
  subset := (Icc_subset_Icc hs ht).trans h.subset
  generic_start := hgs
  generic_end := hgt
  generic_outside τ hτ := h.generic_outside τ (Icc_subset_Icc hs ht hτ)
  rim_transverse p hp hpt := h.rim_transverse p hp (Icc_subset_Icc hs ht hpt)
  rim_injective p hp q hq hpt := h.rim_injective p hp q hq (Icc_subset_Icc hs ht hpt)

namespace ColumnMotion

variable (M : T.ColumnMotion c r c₀ ρ a b)

/-- Where the motion has carried a point of the plane at a time. -/
def planeAt (t : ℝ) (P : ℝ × ℝ) : ℝ × ℝ :=
  (M.planeFlow (t - a) (P, a)).1

/-- Where the motion has carried a point of space at a time. -/
def spaceAt (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (M.flow (t - a) (x, a)).1

theorem planeAt_start : M.planeAt a = id :=
  funext fun P => by simp [planeAt, M.planeFlow_zero]

theorem spaceAt_start : M.spaceAt a = id :=
  funext fun x => by simp [spaceAt, M.flow_zero]

theorem planeAt_end : M.planeAt b = M.planeMap :=
  rfl

theorem spaceAt_end : M.spaceAt b = M.spaceMap :=
  rfl

theorem continuous_spaceAt (x : EuclideanSpace ℝ (Fin 3)) : Continuous fun t => M.spaceAt t x :=
  (M.contDiff_flow.continuous.comp
    ((continuous_id.sub continuous_const).prodMk continuous_const)).fst

theorem spaceAt_injective (t : ℝ) : Injective (M.spaceAt t) := fun x y h => by
  have h' : M.flow (t - a) (x, a) = M.flow (t - a) (y, a) :=
    Prod.ext h ((M.flow_time (t - a) (x, a)).trans (M.flow_time (t - a) (y, a)).symm)
  have h'' := congrArg (M.flow (-(t - a))) h'
  simpa only [← M.flow_add, neg_add_cancel, M.flow_zero, Prod.mk.injEq, and_true] using h''

theorem spaceAt_shadow (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ((M.spaceAt t x 0, M.spaceAt t x 1) : ℝ × ℝ) = M.planeAt t (x 0, x 1) :=
  M.shadowPoint_flow (t - a) (x, a)

theorem planeAt_mem_openRoundDisc_iff (t : ℝ) (P : ℝ × ℝ) :
    M.planeAt t P ∈ openRoundDisc c r ↔ P ∈ openRoundDisc c r :=
  M.mem_openRoundDisc_iff (t - a) (P, a)

theorem planeAt_mem_roundDisc_iff (t : ℝ) (P : ℝ × ℝ) :
    M.planeAt t P ∈ roundDisc c r ↔ P ∈ roundDisc c r :=
  M.mem_roundDisc_iff (t - a) (P, a)

/-- Outside the open disc the motion carries the first slice along the surface. -/
theorem spaceAt_mem {L : Link} (hL : T.IsSliceAt a L) (hab : a ≤ b)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image)
    (hout : ((x 0, x 1) : ℝ × ℝ) ∉ openRoundDisc c r) {t : ℝ} (ht : t ∈ Icc a b) :
    ((M.spaceAt t x, t) : SpaceTime) ∈ T.carrier ∧
      ((M.spaceAt t x 0, M.spaceAt t x 1) : ℝ × ℝ) ∉ openRoundDisc c r := by
  obtain ⟨h, htime, -⟩ :=
    M.orbit_mem (p := (x, a)) (hL.1.symm.subset hx) (left_mem_Icc.2 hab) (.inl hout) ht
  refine ⟨(show M.flow (t - a) (x, a) = (M.spaceAt t x, t) from Prod.ext rfl htime) ▸ h, ?_⟩
  rw [M.spaceAt_shadow, M.planeAt_mem_openRoundDisc_iff]
  exact hout

end ColumnMotion

namespace ColumnCut

variable {X Y : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)

/-- The region outside the disc at the first time. -/
abbrev region : PictureRegion (1 + K.numOutside) :=
  PictureRegion.ofDisc (0, 0) K.largeRadius c r K.outside

/-- The region outside the disc, carried to a time. -/
abbrev regionAt (t : ℝ) : PictureRegion (1 + K.numOutside) :=
  K.region.map (K.motion.planeAt t)

/-- The ends at the holes, carried to a time. -/
abbrev holeAt (t : ℝ) (i : Fin (1 + K.numOutside)) (j : Fin (K.numEnds i)) : PictureEnd :=
  Prod.map (K.motion.spaceAt t) id (K.hole i j)

/-- The circles outside, carried to a time. -/
abbrev circleAt (t : ℝ) (q : Fin K.code.numFreeCircles) : Set (EuclideanSpace ℝ (Fin 3)) :=
  K.motion.spaceAt t '' K.circle q

theorem regionAt_eq (t : ℝ) : K.regionAt t =
    PictureRegion.ofDisc (0, 0) K.largeRadius c r fun x => K.motion.planeAt t (K.outside x) :=
  PictureRegion.map_ofDisc ..

theorem regionAt_start : K.regionAt a = K.region := by
  rw [regionAt_eq]
  simp [ColumnMotion.planeAt_start]

theorem holeAt_start : K.holeAt a = K.hole := by
  funext i j
  simp [holeAt, ColumnMotion.spaceAt_start]

theorem circleAt_start : K.circleAt a = K.circle := by
  funext q
  simp [circleAt, ColumnMotion.spaceAt_start]

theorem region_hole_disc :
    K.region.hole (Fin.castAdd K.numOutside 0) = .disc c r := by
  simp [PictureRegion.ofDisc]

theorem region_hole_outside (x : Fin K.numOutside) :
    K.region.hole (Fin.natAdd 1 x) = .crossing (K.outside x) := by
  simp [PictureRegion.ofDisc]

theorem regionAt_hole_disc (t : ℝ) :
    (K.regionAt t).hole (Fin.castAdd K.numOutside 0) = .disc c r := by
  simp [PictureRegion.map, PictureRegion.ofDisc, PictureHole.map]

theorem regionAt_hole_outside (t : ℝ) (x : Fin K.numOutside) :
    (K.regionAt t).hole (Fin.natAdd 1 x) = .crossing (K.motion.planeAt t (K.outside x)) := by
  simp [PictureRegion.map, PictureRegion.ofDisc, PictureHole.map]

/-- The ends at the holes are points of the first slice outside the open disc. -/
theorem hole_mem (i : Fin (1 + K.numOutside)) (j : Fin (K.numEnds i)) :
    (K.hole i j).1 ∈ X.link.image ∧
      (((K.hole i j).1 0, (K.hole i j).1 1) : ℝ × ℝ) ∉ openRoundDisc c r :=
  ⟨mem_iUnion.2 ((K.isPiece.isHoleList i).mem_image j), K.hole_notMem i j⟩

/-- The circles outside are components of the first slice off the closed disc. -/
theorem circle_spec (q : Fin K.code.numFreeCircles) :
    ∃ i, K.circle q = range (X.link.curve i) ∧
      ∀ u, X.link.shadow i u ∉ roundDisc c r := by
  obtain ⟨i, hi, hin⟩ := (Set.ext_iff.1 K.isPiece.range_circle _).1 ⟨q, rfl⟩
  refine ⟨i, hi, fun u hu => (Link.mem_interior_iff.1 (hin u)).2 (Fin.castAdd K.numOutside 0) ?_⟩
  rw [K.region_hole_disc]
  exact hu

/-- The large disc holds the closed disc. -/
theorem roundDisc_subset : roundDisc c r ⊆ openRoundDisc ((0 : ℝ), (0 : ℝ)) K.largeRadius := by
  have h := K.isPiece.proper.subset (Fin.castAdd K.numOutside 0)
  rwa [K.region_hole_disc] at h

/-- The large disc holds the pictures of all times of the column. -/
theorem shadow_mem (hL : T.IsSliceAt a X.link) (hab : a ≤ b) {p : SpaceTime} (hp : p ∈ T.carrier)
    (ht : p.2 ∈ Icc a b) : shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) K.largeRadius := by
  by_contra hout
  have hmov : T.IsMovingPart c r a b (shadowPoint p) :=
    .inl fun h => hout (K.roundDisc_subset (le_of_lt (α := ℝ) h))
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (K.motion.flow_back_mem_image hL hab ht
    (x := p.1) (σ := p.2) hp hmov)
  refine hout ?_
  have h := X.drawing.shadow_mem_of_cut K.isPiece K.isFilling K.cut K.crossingPoint_cut
    K.circleSet_cut i s
  rwa [show X.link.shadow i s = shadowPoint p from
    ((congrArg (fun z => ((z 0, z 1) : ℝ × ℝ)) hs).trans
      (K.motion.shadowPoint_flow (a - p.2) (p.1, p.2))).trans
        (K.motion.eq_of_notMem _ _ hout)] at h

section Moved

variable {L L' : Link} {D : LinkDiagram} {c₁ : ℝ × ℝ} {ρ₁ s t : ℝ}
  (N : T.ColumnMotion c r c₁ ρ₁ s t)

/-- A motion of a part of the column takes the carried points on as the motion of the column
does, if its first slice has finitely many points over the rim and the carried circles as
components. -/
private theorem moved_aux (hL₀ : T.IsSliceAt a X.link) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b)
    (hL : T.IsSliceAt s L) (V : D.Drawing L) {m : ℕ} {e : Fin m → PictureEnd}
    (he : L.IsRimList c r e) (hcirc : ∀ q, ∃ i, K.circleAt s q = range (L.curve i)) :
    (∀ x, N.planeMap (K.motion.planeAt s (K.outside x)) = K.motion.planeAt t (K.outside x)) ∧
      (∀ i j, N.spaceMap (K.motion.spaceAt s (K.hole i j).1) =
        K.motion.spaceAt t (K.hole i j).1) ∧
      ∀ q, N.spaceMap '' K.circleAt s q = K.circleAt t q := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs ht
  have hab : a ≤ b := hs.trans (hst.trans ht)
  have hpath : ∀ x ∈ X.link.image, ((x 0, x 1) : ℝ × ℝ) ∉ openRoundDisc c r →
      ContinuousOn (fun σ => K.motion.spaceAt σ x) (Icc s t) ∧ ∀ σ ∈ Icc s t,
        ((K.motion.spaceAt σ x, σ) : SpaceTime) ∈ T.carrier ∧
          ((K.motion.spaceAt σ x 0, K.motion.spaceAt σ x 1) : ℝ × ℝ) ∉ openRoundDisc c r :=
    fun x hx hout => ⟨(K.motion.continuous_spaceAt x).continuousOn, fun σ hσ =>
      K.motion.spaceAt_mem hL₀ hab hx hout (hsub hσ)⟩
  have hspace : ∀ i j, N.spaceMap (K.motion.spaceAt s (K.hole i j).1) =
      K.motion.spaceAt t (K.hole i j).1 := fun i j => by
    obtain ⟨hc, hp⟩ := hpath _ (K.hole_mem i j).1 (K.hole_mem i j).2
    have h := K.isPiece.isHoleList i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [K.region_hole_disc] at h
      refine N.spaceMap_eq_of_rimPath hL hst he hc (fun σ hσ => (hp σ hσ).1) fun σ hσ => ?_
      refine ⟨?_, (hp σ hσ).2⟩
      rw [K.motion.spaceAt_shadow, K.motion.planeAt_mem_roundDisc_iff]
      exact h.mem_roundDisc j
    | right x =>
      rw [K.region_hole_outside] at h
      obtain ⟨j', hj'⟩ := h.exists_partner j
      obtain ⟨-, hp'⟩ := hpath _ (K.hole_mem _ j').1 (K.hole_mem _ j').2
      refine N.spaceMap_eq_of_crossingPath hL hst V hc (fun σ hσ => (hp σ hσ).1)
        (fun σ hσ => (hp' σ hσ).1) (fun σ _ e => hj' (K.motion.spaceAt_injective σ e.symm))
        (fun σ _ => ?_) fun σ hσ => .inl (hp σ hσ).2
      rw [K.motion.spaceAt_shadow, K.motion.spaceAt_shadow, h.shadow_eq j, h.shadow_eq j']
  refine ⟨fun x => ?_, hspace, fun q => ?_⟩
  · have h := K.isPiece.isHoleList (Fin.natAdd 1 x)
    rw [K.region_hole_outside] at h
    obtain ⟨j⟩ : Nonempty (Fin (K.numEnds (Fin.natAdd 1 x))) := ⟨Fin.cast h.choose.symm 0⟩
    rw [← h.shadow_eq j, ← K.motion.spaceAt_shadow, ← N.spaceMap_shadow, hspace,
      K.motion.spaceAt_shadow]
  obtain ⟨i₀, hi₀, hoff⟩ := K.circle_spec q
  obtain ⟨i, hi⟩ := hcirc q
  have hout : ∀ u, X.link.shadow i₀ u ∉ openRoundDisc c r := fun u h =>
    hoff u (le_of_lt (α := ℝ) h)
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hi₀.subset hx
    set z := K.motion.spaceAt s (X.link.curve i₀ u)
    obtain ⟨hzT, hz⟩ := K.motion.spaceAt_mem hL₀ hab (mem_iUnion.2 ⟨i₀, u, rfl⟩) (hout u)
      (hsub (left_mem_Icc.2 hst))
    set P : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ => (N.flow (σ - s) (z, s)).1
    have hP : ∀ σ ∈ Icc s t, ((P σ, σ) : SpaceTime) ∈ T.carrier ∧
        ((P σ 0, P σ 1) : ℝ × ℝ) ∉ openRoundDisc c r := fun σ hσ => by
      obtain ⟨h, htime, -⟩ :=
        N.orbit_mem (p := (z, s)) hzT (left_mem_Icc.2 hst) (.inl hz) hσ
      refine ⟨(show N.flow (σ - s) (z, s) = (P σ, σ) from Prod.ext rfl htime) ▸ h, ?_⟩
      show shadowPoint (N.flow (σ - s) (z, s)) ∉ _
      rw [N.shadowPoint_flow, N.mem_openRoundDisc_iff]
      exact hz
    have hPc : Continuous P := (N.contDiff_flow.continuous.comp
      ((continuous_id.sub continuous_const).prodMk continuous_const)).fst
    set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ => (K.motion.flow (a - σ) (P σ, σ)).1
    have hg : Continuous g := (K.motion.contDiff_flow.continuous.comp
      ((continuous_const.sub continuous_id).prodMk (hPc.prodMk continuous_id))).fst
    have hgs : g s = X.link.curve i₀ u := by
      have hPs : ((P s, s) : SpaceTime) = K.motion.flow (s - a) (X.link.curve i₀ u, a) :=
        Prod.ext (by simp [P, N.flow_zero, z, ColumnMotion.spaceAt])
          (by rw [K.motion.flow_time]; ring)
      show (K.motion.flow (a - s) (P s, s)).1 = _
      rw [hPs, ← K.motion.flow_add, sub_add_sub_cancel, sub_self, K.motion.flow_zero]
    refine ⟨g t, hi₀ ▸ X.link.mem_range_of_path hst hg.continuousOn (fun σ hσ =>
      K.motion.flow_back_mem_image hL₀ hab (hsub hσ) (hP σ hσ).1 (.inl (hP σ hσ).2))
        ⟨u, hgs.symm⟩, ?_⟩
    show (K.motion.flow (t - a) ((K.motion.flow (a - t) (P t, t)).1, a)).1 = _
    rw [show ((K.motion.flow (a - t) (P t, t)).1, a) = K.motion.flow (a - t) (P t, t) from
      Prod.ext rfl (by rw [K.motion.flow_time]; ring), ← K.motion.flow_add, sub_add_sub_cancel,
      sub_self, K.motion.flow_zero]
    rfl
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := hi₀.subset hx
    obtain ⟨hc, hp⟩ := hpath _ (mem_iUnion.2 ⟨i₀, u, rfl⟩) (hout u)
    refine ⟨_, hi.symm.subset (N.spaceMap_symm_mem_range_of_path hL hst hc
      (fun σ hσ => (hp σ hσ).1) (fun σ hσ => .inl (hp σ hσ).2) ?_), N.spaceMap.apply_symm_apply _⟩
    exact hi.subset (mem_image_of_mem _ hx)

/-- **The carried data are a piece of the slice at every time.** -/
theorem isPiece_at (hcol : T.IsColumn c r a b) (hL₀ : T.IsSliceAt a X.link) (ht : t ∈ Icc a b)
    (hgt : T.IsGenericOver t univ) (hL' : T.IsSliceAt t L') :
    L'.IsPiece (K.regionAt t) (K.holeAt t) (fun o => o.elim0) (K.circleAt t) K.code.arc := by
  rcases ht.1.eq_or_lt with rfl | hat
  · rw [K.regionAt_start, K.holeAt_start, K.circleAt_start]
    exact hL₀.isPiece_congr hL' K.isPiece
  obtain ⟨N, hN⟩ := (hcol.restrict le_rfl hat ht.2 hcol.generic_start hgt).exists_piece_transport
    hL₀ hL' K.isPiece
    (fun p hp hpt => K.shadow_mem hL₀ hcol.lt.le hp (Icc_subset_Icc le_rfl ht.2 hpt))
    (i₀ := Fin.castAdd K.numOutside 0) K.region_hole_disc fun i c' r' => by
      refine Fin.addCases (fun z _ => by rw [Subsingleton.elim z 0]) (fun x h => ?_) i
      simp [PictureRegion.ofDisc] at h
  have he := K.isPiece.isHoleList (Fin.castAdd K.numOutside 0)
  rw [K.region_hole_disc] at he
  obtain ⟨hplane, hspace, hcircle⟩ := K.moved_aux N hL₀ le_rfl hat.le ht.2 hL₀ X.drawing he
    fun q => (K.circle_spec q).imp fun i hi => by rw [K.circleAt_start]; exact hi.1
  simp only [ColumnMotion.planeAt_start, ColumnMotion.spaceAt_start, id_eq] at hplane hspace
  rw [K.circleAt_start] at hcircle
  rw [PictureRegion.map_ofDisc, funext hplane] at hN
  rw [K.regionAt_eq]
  convert hN using 1
  · exact funext₂ fun i j => Prod.ext (hspace i j).symm rfl
  · exact funext fun q => (hcircle q).symm

/-- **Every motion of a part of the column takes the carried points on.** -/
theorem moved (hcol : T.IsColumn c r a b) (hL₀ : T.IsSliceAt a X.link) (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) (hgs : T.IsGenericOver s univ) (hL : T.IsSliceAt s L) (V : D.Drawing L) :
    (∀ x, N.planeMap (K.motion.planeAt s (K.outside x)) = K.motion.planeAt t (K.outside x)) ∧
      (∀ i j, N.spaceMap (K.motion.spaceAt s (K.hole i j).1) =
        K.motion.spaceAt t (K.hole i j).1) ∧
      ∀ q, N.spaceMap '' K.circleAt s q = K.circleAt t q := by
  have hp := K.isPiece_at hcol hL₀ ⟨hs, hst.trans ht⟩ hgs hL
  have he := hp.isHoleList (Fin.castAdd K.numOutside 0)
  rw [K.regionAt_hole_disc] at he
  exact K.moved_aux N hL₀ hs hst ht hL V he fun q =>
    ((Set.ext_iff.1 hp.range_circle _).1 ⟨q, rfl⟩).imp fun i hi => hi.1

end Moved

end ColumnCut

end LinkCobordism

end Canon

end
