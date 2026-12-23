import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.AgreeingMotions
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.OuterPicture

/-!
# Outer pictures carried along a column

When the holes outside the disc of a column are crossings, a motion of the column carries an outer
picture round the disc at the first time to one at the last. Two surfaces that agree outside the
disc carry it to one outer picture. The holes may also be listed with that of the disc in the
order of a pair of cuts of a column.

## Main definitions

* `OuterPicture.moved`: an outer picture carried by maps of the plane and of space;
* `OuterPicture.discFirst`: the holes in the order of a pair of cuts.

## Main results

* `OuterPicture.Fits.exists_moved`, `OuterPicture.Fits.moved_fields_eq_of_agreeOff`,
  `OuterPicture.Fits.moved_eq_of_agreeOff`;
* `OuterPicture.Fits.exists_discFirst`.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link.IsPiece

variable {L : Link} {d d₁ : ℕ} {k : Fin d → ℕ} {l : ℕ} {R : PictureRegion d} {A : ArcCode k l}
  {hole : ∀ i, Fin (k i) → PictureEnd} {rim : Fin l → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))} {π : Fin d₁ ≃ Fin d}
  {A₁ : ArcCode (fun i => k (π i)) l}

/-- A piece seen along a reindexing of its arc diagram. -/
theorem of_reindexing (hA : L.IsPiece R hole rim circle A.arc) (h : ArcCode.Reindexing π A₁ A) :
    L.IsPiece ⟨R.centre, R.radius, fun i => R.hole (π i)⟩ (fun i => hole (π i)) rim
      (fun a => circle (h.free a)) A₁.arc := by
  have hint : (show PictureRegion d₁ from ⟨R.centre, R.radius, fun i => R.hole (π i)⟩).interior =
      R.interior :=
    congrArg (openRoundDisc R.centre R.radius \ ·)
      (π.surjective.iUnion_comp fun i => (R.hole i).carrier)
  have hset : ∀ x, setsOff hole rim (ArcCode.reindexPoint π x) =
      setsOff (fun i => hole (π i)) rim x := by
    rintro (⟨i, j⟩ | o) <;> rfl
  refine ⟨⟨hA.proper.radius_pos, fun i => hA.proper.hole_radius_pos (π i),
    fun i => hA.proper.subset (π i), hA.proper.disjoint.comp_of_injective π.injective⟩,
    fun i => hA.isHoleList (π i), hA.isRimList, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_,
    hA.circle_injective.comp h.free.injective, ?_⟩
  · rw [hint]
    exact hA.simple
  · refine (ArcCode.reindexPoint π).injective ?_
    rw [h.arc_eq, h.arc_eq]
    exact hA.arc_arc _
  · rw [← hset, ← hset, h.arc_eq]
    exact hA.arc_flag _
  · rw [hint, ← hset, ← hset, h.arc_eq]
    exact hA.runsThrough _ (by rwa [hset])
  · rw [hint, ← hA.range_circle]
    exact h.free.surjective.range_comp circle

end Link.IsPiece

namespace OuterPicture

variable {n : ℕ} (P : OuterPicture n)

/-- An outer picture carried by a map of space over one of the plane. -/
abbrev moved (φ : ℝ × ℝ → ℝ × ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    OuterPicture n :=
  { P with
    rim := fun j => Prod.map ψ id (P.rim j)
    place := fun i => (P.place i).map φ
    ends := fun i j => Prod.map ψ id (P.ends i j)
    circle := fun a => ψ '' P.circle a
    point := fun i x => φ (P.point i x)
    crossingEnds := fun i x j => Prod.map ψ id (P.crossingEnds i x j)
    innerCircle := fun i a => ψ '' P.innerCircle i a }

/-- The holes of an outer picture, that of the disc first among `1 + N`. -/
abbrev discFirst : Fin (1 + P.numHoles) ≃ Fin (P.numHoles + 1) :=
  finCongr (Nat.add_comm _ _)

theorem discFirst_castAdd (z : Fin 1) : P.discFirst (Fin.castAdd P.numHoles z) = 0 := by
  ext; simp

theorem discFirst_natAdd (x : Fin P.numHoles) : P.discFirst (Fin.natAdd 1 x) = x.succ := by
  ext; simp

namespace Fits

variable {P} {L : Link} {c : ℝ × ℝ} {r ρ : ℝ}

/-- The holes are relisted by an arc diagram. -/
theorem exists_discFirst (h : P.Fits L c r ρ) (hL : L.IsGeneric) :
    ∃ A₁ : ArcCode (fun i => Fin.cons (α := fun _ => ℕ) n P.size (P.discFirst i)) 0,
      Nonempty (ArcCode.Reindexing P.discFirst A₁ P.code) := by
  have hA := h.isPiece
  obtain ⟨A₁, circle₁, hA₁⟩ := Link.exists_isPiece
    (R := ⟨((0 : ℝ), (0 : ℝ)), ρ, fun i => P.holes c r (P.discFirst i)⟩)
    (hole := fun i => P.lists (P.discFirst i)) (rim := fun o : Fin 0 => o.elim0)
    ⟨hA.proper.radius_pos, fun i => hA.proper.hole_radius_pos _, fun i => hA.proper.subset _,
      hA.proper.disjoint.comp_of_injective P.discFirst.injective⟩
    (fun i => hA.isHoleList _) hA.isRimList hL fun i j s t hin => by
      refine hA.simple i j s t ⟨hin.1, fun hm => hin.2 ?_⟩
      obtain ⟨x, hx⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨P.discFirst.symm x, by simpa using hx⟩
  exact ⟨A₁, let ⟨e, _⟩ := hA.exists_reindexing hA₁; ⟨e⟩⟩

variable {L₀ L₁ L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ}

/-- **A motion of the column carries an outer picture with crossings for holes along.** -/
theorem exists_moved (h : P.Fits L c r ρ) (hcr : ∀ i, ∃ Q, P.place i = .crossing Q)
    (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hbig : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ openRoundDisc ((0 : ℝ), (0 : ℝ)) ρ) :
    ∃ M : T.ColumnMotion c r (0, 0) ρ a b, (P.moved M.planeMap M.spaceMap).Fits L' c r ρ := by
  obtain ⟨M, hM⟩ := hcol.exists_piece_transport hL hL' h.isPiece hbig (i₀ := 0) rfl
    (Fin.cases (fun _ _ _ => rfl) fun i c' r' hi => by
      obtain ⟨Q, hQ⟩ := hcr i
      simp [hQ] at hi)
  refine ⟨M, ⟨?_, fun i => ?_⟩⟩
  · have hR : PictureRegion.map M.planeMap ⟨((0 : ℝ), (0 : ℝ)), ρ, P.holes c r⟩ =
        ⟨((0 : ℝ), (0 : ℝ)), ρ, (P.moved M.planeMap M.spaceMap).holes c r⟩ := by
      refine congrArg (PictureRegion.mk ((0 : ℝ), (0 : ℝ)) ρ) (funext ?_)
      exact Fin.cases rfl fun _ => rfl
    rw [hR, show (fun o : Fin 0 => Prod.map M.spaceMap id (o.elim0 : PictureEnd)) =
        fun o => o.elim0 from funext fun o => o.elim0,
      show (fun i j => Prod.map M.spaceMap id (P.lists i j)) =
        (P.moved M.planeMap M.spaceMap).lists from funext (Fin.cases rfl fun _ => rfl)] at hM
    exact hM
  · obtain ⟨Q, hQ⟩ := hcr i
    show L'.IsFilling ((P.place i).map _) _ _ _ _ _
    rw [hQ]
    exact (hQ ▸ h.isFilling i).map_crossing M.planeMap M.spaceMap

/-- Surfaces that agree outside the disc move the places, ends and circles of an outer picture
alike, when their motions are of a column whose disc is one of the holes and keep the first disc,
and the other holes are crossings. -/
theorem moved_fields_eq_of_agreeOff (h : P.Fits L c r ρ) {K₀ K₁ : Link}
    {T' : LinkCobordism K₀ K₁} (hag : LinkCobordism.AgreeOff T T' c r (Icc a b)) (hab : a ≤ b)
    (hL : T.IsSliceAt a L) (hL' : T'.IsSliceAt a L') {D : LinkDiagram} (V : D.Drawing L)
    {x c₁ c₁' : ℝ × ℝ} {r' ρ₁ ρ₁' : ℝ} {l : Fin (P.numHoles + 1)}
    (hl : P.holes c r l = .disc x r')
    (hdisc : ∀ i c' r'', P.place i = .disc c' r'' → c' = x ∧ r'' = r')
    (M : T.ColumnMotion x r' c₁ ρ₁ a b) (M' : T'.ColumnMotion x r' c₁' ρ₁' a b)
    (hM : ∀ u y, ((M.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      ((M.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r))
    (hM' : ∀ u y, ((M'.planeFlow u y).1 ∈ openRoundDisc c r ↔ y.1 ∈ openRoundDisc c r) ∧
      ((M'.planeFlow u y).1 ∈ roundDisc c r ↔ y.1 ∈ roundDisc c r)) :
    (∀ i, (P.place i).map M'.planeMap = (P.place i).map M.planeMap) ∧
      (∀ j, Prod.map M'.spaceMap id (P.rim j) = Prod.map M.spaceMap id (P.rim j)) ∧
      (∀ i j, Prod.map M'.spaceMap id (P.ends i j) = Prod.map M.spaceMap id (P.ends i j)) ∧
      ∀ q, M'.spaceMap '' P.circle q = M.spaceMap '' P.circle q := by
  have hkeep' := fun u y => not_congr (hM' u y).1
  -- off the hole of the column is off its disc
  have hoff : ∀ {l' : Fin (P.numHoles + 1)} {Q : ℝ × ℝ}, l' ≠ l →
      Q ∈ (P.holes c r l').carrier → Q ∉ openRoundDisc x r' := fun {l' Q} hne hQ hin =>
    disjoint_left.1 (h.isPiece.proper.disjoint hne) hQ
      (show Q ∈ (P.holes c r l).carrier by rw [hl]; exact le_of_lt (α := ℝ) hin)
  have hlist : ∀ i, L.IsHoleList (P.place i) (P.ends i) := fun i => h.isPiece.isHoleList i.succ
  have hcross : ∀ {i Q}, P.place i = .crossing Q →
      L.IsSlotList Q (P.ends i) ∧ Q ∉ openRoundDisc c r ∧ Q ∉ openRoundDisc x r' :=
    fun {i Q} hQ => by
    have hs := hlist i
    rw [hQ] at hs
    have hmem : Q ∈ (P.place i).carrier := by rw [hQ]; rfl
    refine ⟨hs, fun hin => disjoint_left.1 (h.place_disjoint i) hmem (le_of_lt (α := ℝ) hin),
      hoff (l' := i.succ) (fun he => ?_) hmem⟩
    rw [← he] at hl
    simp [hQ] at hl
  have hends : ∀ i j, M.spaceMap (P.ends i j).1 = M'.spaceMap (P.ends i j).1 := fun i j => by
    cases hi : P.place i with
    | crossing Q =>
      obtain ⟨hs, hQ, hQ'⟩ := hcross hi
      exact hag.spaceMap_eq_of_isSlotList hab hL M M' hkeep' V hs hQ hQ' j
    | disc c' r'' =>
      obtain ⟨rfl, rfl⟩ := hdisc i c' r'' hi
      have hs := hlist i
      rw [hi] at hs
      refine hag.spaceMap_eq_of_isRimList hab hL M M' hkeep' hs
        (fun u y => and_congr (M.mem_roundDisc_iff u y) (not_congr (M.mem_openRoundDisc_iff u y)))
        (fun u y => and_congr (M'.mem_roundDisc_iff u y)
          (not_congr (M'.mem_openRoundDisc_iff u y)))
        j (fun hin => ?_) (hs.notMem_openRoundDisc j)
      exact disjoint_left.1 (h.place_disjoint i) (by rw [hi]; exact hs.mem_roundDisc j)
        (le_of_lt (α := ℝ) hin)
  have hrim : ∀ j, M.spaceMap (P.rim j).1 = M'.spaceMap (P.rim j).1 := fun j => by
    refine hag.spaceMap_eq_of_isRimList hab hL M M' hkeep' h.isRimList
      (fun u y => and_congr (hM u y).2 (not_congr (hM u y).1))
      (fun u y => and_congr (hM' u y).2 (not_congr (hM' u y).1))
      j (h.isRimList.notMem_openRoundDisc j) ?_
    rcases eq_or_ne 0 l with rfl | hne
    · obtain ⟨rfl, rfl⟩ : c = x ∧ r = r' := by simpa [holes] using hl
      exact h.isRimList.notMem_openRoundDisc j
    · exact hoff hne (h.isRimList.mem_roundDisc j)
  refine ⟨fun i => ?_, fun j => Prod.ext (hrim j).symm rfl,
    fun i j => Prod.ext (hends i j).symm rfl, fun q => ?_⟩
  · cases hi : P.place i with
    | crossing Q =>
      obtain ⟨hs, hQ, hQ'⟩ := hcross hi
      exact congrArg PictureHole.crossing
        (hag.planeMap_eq_of_isSlotList hab hL M M' hkeep' V hs hQ hQ').symm
    | disc c' r'' => rfl
  · obtain ⟨i, hi, hin⟩ := (Set.ext_iff.1 h.isPiece.range_circle _).1 ⟨q, rfl⟩
    rw [hi]
    refine (hag.spaceMap_image_range hab hL M M' hkeep' hL' (fun u y => not_congr (hM u y).1)
      (U := (roundDisc c r)ᶜ) (isClosed_le (by fun_prop) continuous_const).isOpen_compl
      (compl_subset_compl.2 fun P hP => le_of_lt (α := ℝ) hP)
      fun u => ⟨fun hu => (hin u).2 (mem_iUnion.2 ⟨0, hu⟩), fun hu => (hin u).2 ?_⟩).symm
    exact mem_iUnion.2 ⟨l, show _ ∈ (P.holes c r l).carrier by
      rw [hl]; exact le_of_lt (α := ℝ) hu⟩

/-- Surfaces that agree outside the disc carry an outer picture to one outer picture. -/
theorem moved_eq_of_agreeOff (h : P.Fits L c r ρ) (hcr : ∀ i, ∃ Q, P.place i = .crossing Q)
    {K₀ K₁ : Link} {T' : LinkCobordism K₀ K₁}
    (hag : LinkCobordism.AgreeOff T T' c r (Icc a b)) (hab : a ≤ b) (hL : T.IsSliceAt a L)
    (hL' : T'.IsSliceAt a L') {D : LinkDiagram} (V : D.Drawing L)
    (M : T.ColumnMotion c r (0, 0) ρ a b) (M' : T'.ColumnMotion c r (0, 0) ρ a b) :
    P.moved M'.planeMap M'.spaceMap = P.moved M.planeMap M.spaceMap := by
  obtain ⟨hplace, hrim, hends, hcircle⟩ := h.moved_fields_eq_of_agreeOff hag hab hL hL' V
    (l := 0) rfl (fun i _ _ hi => by obtain ⟨Q, hQ⟩ := hcr i; simp [hQ] at hi) M M'
    (fun u y => ⟨M.mem_openRoundDisc_iff u y, M.mem_roundDisc_iff u y⟩)
    fun u y => ⟨M'.mem_openRoundDisc_iff u y, M'.mem_roundDisc_iff u y⟩
  have hinner : ∀ i, (∀ x, P.place i = .crossing (P.point i x)) ∧
      (∀ x j, ∃ j', P.crossingEnds i x j = P.ends i j') ∧ (P.tangle i).numFreeCircles = 0 :=
    fun i => by
      obtain ⟨Q, hQ⟩ := hcr i
      rcases (h.isFilling i).refines with ⟨c', r', hH, -⟩ | ⟨hk, h0⟩
      · simp [hQ] at hH
      · exact ⟨fun x => (hk.hole_eq x).symm,
          fun x j => ⟨_, hk.end_eq x j⟩, h0⟩
  unfold moved
  congr 1
  · exact funext hrim
  · exact funext hplace
  · exact funext₂ hends
  · exact funext hcircle
  · funext i x
    have hp := hplace i
    rw [(hinner i).1 x] at hp
    exact PictureHole.crossing.inj hp
  · funext i x j
    obtain ⟨j', hj'⟩ := (hinner i).2.1 x j
    rw [hj']
    exact hends i j'
  · funext i a
    exact (Fin.cast (hinner i).2.2 a).elim0

end Fits

end OuterPicture

end Canon

end
