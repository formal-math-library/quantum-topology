import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedPoints
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.NestedMotion
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ReindexedPiece

/-!
# The pieces of a column inside a column

The holes of the cuts of a column inside the disc of another lie over the holes of the carried
data of the outer one: over the disc that of the inner column with the crossings beside it, over a
crossing outside that crossing. So at the first time the outer piece is refined by the inner data.

## Main results

* `Link.IsPiece.with_disc`: a piece without rim is one in every disc that holds the picture;
* `LinkCobordism.ColumnCut.exists_refinedHoles`.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link

variable {L : Link} {d : ℕ} {k : Fin d → ℕ} {n : ℕ} {R : PictureRegion d}
  {hole : ∀ i, Fin (k i) → PictureEnd} {circle : Fin n → Set (EuclideanSpace ℝ (Fin 3))}
  {arc : ArcCode.Point k 0 → ArcCode.Point k 0} {rim : Fin 0 → PictureEnd}

/-- A piece without rim is a piece in every disc that holds the picture and the disc holes. -/
theorem IsPiece.with_disc (h : L.IsPiece R hole rim circle arc)
    (hR : ∀ i s, L.shadow i s ∈ openRoundDisc R.centre R.radius) {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ∀ i s, L.shadow i s ∈ openRoundDisc c ρ)
    (hsub : ∀ i c' r', R.hole i = .disc c' r' → roundDisc c' r' ⊆ openRoundDisc c ρ) :
    L.IsPiece ⟨c, ρ, R.hole⟩ hole rim circle arc := by
  have hint : ∀ i s, L.shadow i s ∈ (show PictureRegion d from ⟨c, ρ, R.hole⟩).interior ↔
      L.shadow i s ∈ R.interior := fun i s => by
    simp [mem_interior_iff, hR i s, hc i s]
  refine ⟨⟨hρ, h.proper.hole_radius_pos, fun i => ?_, h.proper.disjoint⟩, h.isHoleList,
    ⟨fun o => o.elim0, fun i s hs => absurd hs (hc i s).ne, fun o => o.elim0, fun o => o.elim0,
      fun o => o.elim0, fun o => o.elim0⟩,
    fun i j s t hs => h.simple i j s t ((hint i s).1 hs), h.arc_arc, h.arc_flag, fun x hx => ?_,
    h.circle_injective, h.range_circle.trans ?_⟩
  · have hl := h.isHoleList i
    show (R.hole i).carrier ⊆ _
    cases hi : R.hole i with
    | disc c' r' => exact hsub i c' r' hi
    | crossing P =>
      rw [hi] at hl
      obtain ⟨-, u, -, -, hu, -⟩ := hl
      rintro _ rfl
      rw [← hu]
      exact hc _ _
  · obtain ⟨i, s, δ, hδ, hs, he, hns, hne, hin⟩ := h.runsThrough x hx
    exact ⟨i, s, δ, hδ, hs, he, fun h' => hns ((hint _ _).1 h'), fun h' => hne ((hint _ _).1 h'),
      fun u hu => (hint _ _).2 (hin u hu)⟩
  · simp only [hint]

/-- Two points of the link over one point of the disc of a piece are in a hole. -/
theorem IsPiece.exists_hole (h : L.IsPiece R hole rim circle arc) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L.image) (hy : y ∈ L.image) (hne : x ≠ y)
    (hsh : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1))
    (hin : ((x 0, x 1) : ℝ × ℝ) ∈ openRoundDisc R.centre R.radius) :
    ∃ i, ((x 0, x 1) : ℝ × ℝ) ∈ (R.hole i).carrier := by
  by_contra hno
  push Not at hno
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hy
  exact hne (h.simple i j s t (mem_interior_iff.2 ⟨hin, hno⟩) hsh)

/-- A crossing keeps its hole, its slots being determined. -/
theorem IsSlotList.exists_refinesHole {P : ℝ × ℝ} {k k' : ℕ} {e : Fin k → PictureEnd}
    {e' : Fin k' → PictureEnd} (h : L.IsSlotList P e) (h' : L.IsSlotList P e') :
    ∃ (E : ArcCode (fun _ : Fin (0 + 1) => k') k)
      (circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      L.RefinesHole (.crossing P) e (fun _ => .crossing P) (fun _ => e') circ E.arc := by
  obtain rfl : k' = k := h'.choose.trans h.choose.symm
  obtain rfl := h.unique h'
  exact ⟨ArcCode.radial _, fun a => a.elim0,
    .inr ⟨⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

end Link

namespace LinkCobordism.ColumnCut

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ}
  {X Y W W' : DrawnDiagram} (K : T.ColumnCut c r a b X.drawing Y.drawing)
  (K' : T.ColumnCut c' r' s t W.drawing W'.drawing)

/-- The holes of a column inside refine the carried holes of the outer column, each hole once. -/
theorem exists_refinedHoles (hcol : T.IsColumn c r a b) (hX : T.IsSliceAt a X.link)
    (hcol' : T.IsColumn c' r' s t) (hs : a ≤ s) (ht : t ≤ b) (hW : T.IsSliceAt s W.link)
    (hin : roundDisc c' r' ⊆ openRoundDisc c r) :
    ∃ (n : Fin (1 + K.numOutside) → ℕ)
      (ξ : ∀ i, Fin (n i + 1) → Fin (1 + K'.numOutside))
      (E : ∀ i, ArcCode (fun j => K'.numEnds (ξ i j)) (K.numEnds i))
      (circ : ∀ i, Fin (E i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      W.link.IsRefinedPiece (K.regionAt s) K.code (K.holeAt s) (fun o => o.elim0) (K.circleAt s)
          (fun i j => K'.region.hole (ξ i j)) E (fun i j => K'.hole (ξ i j)) circ ∧
        ξ (Fin.castAdd _ 0) 0 = Fin.castAdd _ 0 ∧
        Bijective fun p : Fin (∑ i, (n i + 1)) =>
          ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2 := by
  have hsab : s ∈ Icc a b := ⟨hs, hcol'.lt.le.trans ht⟩
  have hcolB := hcol.restrict hs hcol'.lt ht hcol'.generic_start hcol'.generic_end
  have hA := K.isPiece_at hcol hX hsab hcol'.generic_start hW
  have hA' := K'.isPiece
  set P : Fin K.numOutside → ℝ × ℝ := fun x => K.motion.planeAt s (K.outside x)
  have hPB : ∀ x, P x ∉ roundDisc c r := fun x => by
    rw [K.motion.planeAt_mem_roundDisc_iff]
    exact K.outside_notMem x
  have hcar : ∀ y : Fin K'.numOutside,
      (K'.region.hole (Fin.natAdd 1 y)).carrier = {K'.outside y} := fun y => by
    rw [K'.region_hole_outside]
    rfl
  have hcar₀ : (K'.region.hole (Fin.castAdd K'.numOutside 0)).carrier = roundDisc c' r' := by
    rw [K'.region_hole_disc]
    rfl
  have hslot : ∀ y : Fin K'.numOutside,
      W.link.IsSlotList (K'.outside y) (K'.hole (Fin.natAdd 1 y)) := fun y => by
    have h := hA'.isHoleList (Fin.natAdd 1 y)
    rw [K'.region_hole_outside] at h
    exact h
  have hslotP : ∀ x : Fin K.numOutside,
      W.link.IsSlotList (P x) (K.holeAt s (Fin.natAdd 1 x)) := fun x => by
    have h := hA.isHoleList (Fin.natAdd 1 x)
    rw [K.regionAt_hole_outside] at h
    exact h
  -- two points over a crossing
  have hpair : ∀ {Q : ℝ × ℝ} {k : ℕ} {e : Fin k → PictureEnd}, W.link.IsSlotList Q e →
      ∃ x ∈ W.link.image, ∃ y ∈ W.link.image, x ≠ y ∧ ((x 0, x 1) : ℝ × ℝ) = Q ∧
        ((y 0, y 1) : ℝ × ℝ) = Q := fun {Q k e} h => by
    obtain ⟨-, u, w, -, hu, hw, hz, -⟩ := h
    exact ⟨_, mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩,
      fun he => hz.ne' (congrArg (fun z => z 2) he), hu, hw⟩
  -- a crossing of the inner data is over the open disc or one of the outer ones
  have hsplit : ∀ y, K'.outside y ∈ openRoundDisc c r ∨ ∃ x, K'.outside y = P x := by
    refine fun y => or_iff_not_imp_left.2 fun hy => ?_
    obtain ⟨p, hp, q, hq, hpq, hpQ, hqQ⟩ := hpair (hslot y)
    have hpT : ((p, s) : SpaceTime) ∈ T.carrier := hW.1.symm.subset hp
    obtain ⟨i, hi⟩ := hA.exists_hole hp hq hpq (hpQ.trans hqQ.symm)
      (K.shadow_mem hX hcol.lt.le (p := (p, s)) hpT hsab)
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [K.regionAt_hole_disc] at hi
      have hy' : ((p 0, p 1) : ℝ × ℝ) ∉ openRoundDisc c r := by rwa [hpQ]
      exact absurd (congrArg Prod.fst (hcolB.rim_injective (p, s) hpT (q, s) (hW.1.symm.subset hq)
        (left_mem_Icc.2 hcol'.lt.le) (le_antisymm hi (not_lt.1 hy')) rfl (hpQ.trans hqQ.symm))) hpq
    | right x =>
      rw [K.regionAt_hole_outside] at hi
      exact ⟨x, hpQ.symm.trans hi⟩
  -- each outer crossing is one of the inner data
  have hlift : ∀ x, ∃ y, K'.outside y = P x := fun x => by
    obtain ⟨p, hp, q, hq, hpq, hpQ, hqQ⟩ := hpair (hslotP x)
    obtain ⟨i, hi⟩ := hA'.exists_hole hp hq hpq (hpQ.trans hqQ.symm)
      (K'.shadow_mem hW hcol'.lt.le (p := (p, s)) (hW.1.symm.subset hp)
        (left_mem_Icc.2 hcol'.lt.le))
    rw [hpQ] at hi
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      rw [hcar₀] at hi
      exact absurd (le_of_lt (α := ℝ) (hin hi)) (hPB x)
    | right y =>
      rw [hcar] at hi
      exact ⟨y, hi.symm⟩
  have hrim := hA.isHoleList (Fin.castAdd K.numOutside 0)
  rw [K.regionAt_hole_disc] at hrim
  have main : ∀ i, ∃ (n : ℕ) (ξ : Fin (n + 1) → Fin (1 + K'.numOutside))
      (E : ArcCode (fun j => K'.numEnds (ξ j)) (K.numEnds i))
      (circ : Fin E.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))),
      W.link.RefinesHole ((K.regionAt s).hole i) (K.holeAt s i) (fun j => K'.region.hole (ξ j))
          (fun j => K'.hole (ξ j)) circ E.arc ∧
        (∀ z, (K'.region.hole z).carrier ⊆ ((K.regionAt s).hole i).carrier → z ∈ range ξ) ∧
        (i = Fin.castAdd _ 0 → ξ 0 = Fin.castAdd _ 0) := by
    intro i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl := Subsingleton.elim z 0
      classical
      let e := Fintype.equivFin {y // K'.outside y ∈ openRoundDisc c r}
      let ξ : Fin (Fintype.card {y // K'.outside y ∈ openRoundDisc c r} + 1) →
          Fin (1 + K'.numOutside) :=
        Fin.cons (Fin.castAdd _ 0) fun j => Fin.natAdd 1 (e.symm j).1
      have hξ : Injective ξ := Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => by
        have := congrArg Fin.val hj
        simp at this, fun j j' h => e.symm.injective (Subtype.ext (Fin.natAdd_injective _ 1 h))⟩
      have hmem : ∀ y, K'.outside y ∈ openRoundDisc c r → Fin.natAdd 1 y ∈ range ξ := fun y hy =>
        ⟨(e ⟨y, hy⟩).succ, by simp [ξ]⟩
      have hproper : (show PictureRegion _ from ⟨c, r, fun j => K'.region.hole (ξ j)⟩).IsProper :=
        ⟨hcol.radius_pos, fun j => hA'.proper.hole_radius_pos (ξ j), fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · show (K'.region.hole (ξ 0)).carrier ⊆ _
            rw [show ξ 0 = Fin.castAdd _ 0 from Fin.cons_zero .., hcar₀]
            exact hin
          · show (K'.region.hole (ξ j.succ)).carrier ⊆ _
            rw [show ξ j.succ = Fin.natAdd 1 (e.symm j).1 from Fin.cons_succ .., hcar,
              singleton_subset_iff]
            exact (e.symm j).2,
          fun j j' h => hA'.proper.disjoint (hξ.ne h)⟩
      obtain ⟨E, circ, hE⟩ := Link.exists_isPiece hproper (hole := fun j => K'.hole (ξ j))
        (fun j => hA'.isHoleList (ξ j)) hrim (hW.isGeneric hcol'.generic_start)
        fun i j u v hu huv => by
          by_contra hne
          obtain ⟨hB, hno⟩ := Link.mem_interior_iff.1 hu
          obtain ⟨m, hm⟩ := hA'.exists_hole (x := W.link.curve i u) (y := W.link.curve j v)
            (mem_iUnion.2 ⟨i, u, rfl⟩) (mem_iUnion.2 ⟨j, v, rfl⟩) hne huv
            (K'.shadow_mem hW hcol'.lt.le (p := (W.link.curve i u, s))
              (hW.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)) (left_mem_Icc.2 hcol'.lt.le))
          induction m using Fin.addCases with
          | left z =>
            obtain rfl := Subsingleton.elim z 0
            exact hno 0 hm
          | right y =>
            have hy : W.link.shadow i u = K'.outside y := by rwa [hcar] at hm
            obtain ⟨l, hl⟩ := hmem y (hy ▸ hB)
            exact hno l (show _ ∈ (K'.region.hole (ξ l)).carrier by rw [hl]; exact hm)
      refine ⟨_, ξ, E, circ, .inl ⟨c, r, K.regionAt_hole_disc s, hE⟩, fun z hz => ?_, fun _ => rfl⟩
      induction z using Fin.addCases with
      | left z => exact ⟨0, congrArg (Fin.castAdd K'.numOutside) (Subsingleton.elim 0 z)⟩
      | right y =>
        rw [hcar, K.regionAt_hole_disc, singleton_subset_iff] at hz
        exact hmem y ((hsplit y).resolve_right fun ⟨x, hx⟩ => hPB x (hx ▸ hz))
    | right x =>
      obtain ⟨y, hy⟩ := hlift x
      obtain ⟨E, circ, hE⟩ := (hslotP x).exists_refinesHole (hy ▸ hslot y)
      refine ⟨0, fun _ => Fin.natAdd 1 y, E, circ, ?_, fun z hz => ⟨0, ?_⟩, fun h => absurd
        (congrArg Fin.val h) (by simp)⟩
      · rw [K.regionAt_hole_outside]
        simp only [K'.region_hole_outside, hy]
        exact hE
      · rw [K.regionAt_hole_outside] at hz
        induction z using Fin.addCases with
        | left z =>
          obtain rfl := Subsingleton.elim z 0
          rw [hcar₀] at hz
          have hc : c' ∈ roundDisc c' r' :=
            show (c'.1 - c'.1) ^ 2 + (c'.2 - c'.2) ^ 2 ≤ r' ^ 2 by simp; positivity
          have hPc : c' = P x := hz hc
          exact absurd (le_of_lt (α := ℝ) (hin hc)) (hPc ▸ hPB x)
        | right y' =>
          rw [hcar, singleton_subset_iff] at hz
          by_contra hne
          exact Set.disjoint_left.1 (hA'.proper.disjoint hne)
            (show K'.outside y ∈ _ by rw [hcar]; rfl)
            (show K'.outside y ∈ _ by rw [hcar, hy]; exact (show K'.outside y' = P x from hz).symm)
  choose n ξ E circ href hrange hroot using main
  have hp : W.link.IsRefinedPiece (K.regionAt s) K.code (K.holeAt s) (fun o => o.elim0)
      (K.circleAt s) (fun i j => K'.region.hole (ξ i j)) E (fun i j => K'.hole (ξ i j)) circ :=
    ⟨hA, href⟩
  refine ⟨n, ξ, E, circ, hp, hroot _ rfl, fun p q hpq => by_contra fun hne => ?_, fun z => ?_⟩
  · have hd := (Link.isProper_refine hA.proper href).disjoint hne
    have he : K'.region.hole (ξ (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
        K'.region.hole (ξ (finSigmaFinEquiv.symm q).1 (finSigmaFinEquiv.symm q).2) :=
      congrArg K'.region.hole hpq
    simp only [PictureRegion.refine, PictureRegion.hole_mk, he, disjoint_self,
        Set.bot_eq_empty] at hd
    have hne' : ∀ z, (K'.region.hole z).carrier.Nonempty := fun z => by
      induction z using Fin.addCases with
      | left z =>
        obtain rfl := Subsingleton.elim z 0
        exact ⟨c', by rw [hcar₀]; show _ ≤ r' ^ 2; simp; positivity⟩
      | right y => exact ⟨_, by rw [hcar]; rfl⟩
    exact (hne' _).ne_empty hd
  · suffices ∃ i, z ∈ range (ξ i) by
      obtain ⟨i, j, rfl⟩ := this
      refine ⟨finSigmaFinEquiv ⟨i, j⟩, ?_⟩
      exact congrArg (fun u : Σ i, Fin (n i + 1) => ξ u.1 u.2) (Equiv.symm_apply_apply _ _)
    induction z using Fin.addCases with
    | left z => exact ⟨_, 0, (hroot _ rfl).trans (congrArg _ (Subsingleton.elim 0 z))⟩
    | right y =>
      rcases hsplit y with hy | ⟨x, hx⟩
      · refine ⟨Fin.castAdd _ 0, hrange _ _ ?_⟩
        rw [hcar, K.regionAt_hole_disc, singleton_subset_iff]
        exact le_of_lt (α := ℝ) hy
      · refine ⟨Fin.natAdd 1 x, hrange _ _ ?_⟩
        rw [hcar, K.regionAt_hole_outside, hx]
        exact subset_rfl

end LinkCobordism.ColumnCut

end Canon

end
