/-
The two exchanges at a band disc with inward frontier are connected.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Inward
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.RimPath
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.ExchangeLayers

/-!
# The layers at a facing sheet

Where a sheet faces a band disc, the layers of the doubled disc are joined along the disc, and
those of the doubled sheet along the sheets facing the rim, which is one path. So both exchanges
at the frontier are connected.

## Main results

* `PatternedComplex.Pattern.IsFacingSheet.sheet_cases`: the layers at a pair.
* `PatternedComplex.Pattern.IsFacingSheet.isConnected_blow`: two copies of the sheet.
* `PatternedComplex.Pattern.IsFacingSheet.isConnected_blow_symm`: two copies of the disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A I u : Point P.count → Prop}

namespace IsFacingSheet

variable (h : P.IsFacingSheet s A I u)
include h

/-- **At a pair** one of the two sheets is the disc and the other the facing sheet, or both are
neither. -/
theorem sheet_cases {p : Point P.count} (hp : P.IsPaired s A I p) :
    (A p ∧ u (P.upperMate s p)) ∨ (u p ∧ A (P.upperMate s p)) ∨
      (¬ A p ∧ ¬ u p ∧ ¬ A (P.upperMate s p) ∧ ¬ u (P.upperMate s p)) := by
  obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired hp
  have hm : P.IsPaired s A I (P.upperMate s p) :=
    let ⟨f, hf, hf'⟩ := hp
    ⟨f, hf.trans h1.symm, hf'⟩
  have e1 := h.facing p _ hp h2 h1
  have e2 := h.facing _ p hm h2.symm h1.symm
  tauto

/-- The numbers of copies of the sheet, of the disc and of the rest. -/
theorem layerWeight_eq_two_iff (p : Point P.count) : P.layerWeight A u p = 2 ↔ u p := by
  rcases h.layerWeight_cases p with ⟨e, -, e'⟩ | ⟨-, e, e'⟩ | ⟨-, e, e'⟩ <;> simp [e, e']

/-- The disc is left out. -/
theorem layerWeight_eq_zero_iff (p : Point P.count) : P.layerWeight A u p = 0 ↔ A p := by
  rcases h.layerWeight_cases p with ⟨-, e, e'⟩ | ⟨e, -, e'⟩ | ⟨e, -, e'⟩ <;> simp [e, e']

/-- A single point at a fold is glued to the disc or to the facing sheet. -/
theorem layerWeight_gluePoint_ne_one {v : Point P.count} (hk : C.kind v.1 = .glued)
    (hv : P.IsFolded s A I v) (h1 : P.layerWeight A u v = 1) :
    P.layerWeight A u (P.gluePoint v) ≠ 1 := by
  obtain ⟨-, hm2, -, -, h5⟩ := h.upperMate_paired hv.isPaired
  have hgp : P.IsPaired s A I (P.gluePoint v) :=
    (IsCutBandDisc.isPaired_gluePoint h.coorientation v).2 hv.isPaired
  obtain ⟨f, hf, hf'⟩ := id hv
  have hfv : f = v ∨ f = P.upperMate s v := (eq_or_ne f v).imp id fun e => h5 f hf e
  have hAf : ¬ A f := fun e => by
    rcases hfv with rfl | rfl
    · exact absurd ((h.layerWeight_eq_zero_iff f).2 e) (by omega)
    · rcases h.sheet_cases hv.isPaired with ⟨e', -⟩ | ⟨e', -⟩ | ⟨-, -, e', -⟩
      · exact absurd ((h.layerWeight_eq_zero_iff v).2 e') (by omega)
      · exact absurd ((h.layerWeight_eq_two_iff v).2 e') (by omega)
      · exact e' e
  have hg := (hf'.resolve_left fun e => hAf e.1).1
  intro h1'
  rcases hfv with rfl | rfl
  · exact absurd ((h.layerWeight_eq_zero_iff _).2 hg) (by omega)
  · rw [← h.upperMate_gluePoint hv.isPaired] at hg
    rcases h.sheet_cases hgp with ⟨e', -⟩ | ⟨e', -⟩ | ⟨-, -, e', -⟩
    · exact absurd ((h.layerWeight_eq_zero_iff _).2 e') (by omega)
    · exact absurd ((h.layerWeight_eq_two_iff _).2 e') (by omega)
    · exact e' hg

/-- The facing sheets at the two ends of a frontier side are the ends of one arc. -/
theorem upperMate_arc {a : Point P.count} (ha : A a) (hI : ¬ I a) :
    P.upperMate s (P.arc a) = P.arc (P.upperMate s a) := by
  obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired ⟨a, rfl, a, Setoid.refl' _ a, ha, hI⟩
  obtain ⟨ha', hI'⟩ := h.disc.frontier_arc ⟨ha, hI⟩
  obtain ⟨-, -, -, -, h5⟩ := h.upperMate_paired ⟨P.arc a, rfl, _, Setoid.refl' _ _, ha', hI'⟩
  have hst := h.disc.strip a ha hI
  refine (h5 _ ?_ fun e => h2 (P.arc.injective e)).symm
  rw [upperGap_arc h.coorientation (h1.symm ▸ hst), h1, upperGap_arc h.coorientation hst]

/-- The facing sheets at the two sides of an edge are the two sides of one point. -/
theorem upperMate_flip {a : Point P.count} (ha : P.IsPaired s A I a) :
    P.upperMate s (P.flipPoint a) = P.flipPoint (P.upperMate s a) := by
  obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired ha
  obtain ⟨-, -, -, -, h5⟩ :=
    h.upperMate_paired ((IsCutBandDisc.isPaired_flipPoint h.coorientation a).2 ha)
  refine (h5 _ ?_ fun e => h2 (P.flipPoint.injective e)).symm
  rw [upperGap_flipPoint h.coorientation, upperGap_flipPoint h.coorientation, h1]

variable {hA : IsArcSystem P.arc} (hP : P.IsConnected)
include hP

/-- **Two copies of the disc and one of the rest are connected.** -/
theorem isConnected_blow_symm :
    (Carrier.blow (h.isExchange.symm.solvesMatching hA)).IsConnected := by
  have he := h.isExchange.symm
  obtain ⟨a, ha, hI⟩ := h.disc.exists_frontier
  have hpa : P.IsPaired s A I a := ⟨a, rfl, a, Setoid.refl' _ a, ha, hI⟩
  have hzero : u (P.upperMate s a) :=
    (h.facing a _ hpa (h.upperMate_paired hpa).2.1 (h.upperMate_paired hpa).1).2 ha
  have hw : ∀ p, 2 - P.layerWeight A u p = 2 ↔ A p := fun p => by
    rw [← h.layerWeight_eq_zero_iff]
    have := h.isExchange.le_two p
    omega
  refine he.isConnected_blow (hA := hA) h.coorientation hP ((hw a).2 ha)
    ⟨P.upperMate s a, by rw [(h.layerWeight_eq_two_iff _).2 hzero]⟩ (fun b p hp => ?_)
    fun v hk hv h1 => ?_
  · let T := Carrier.blow (he.solvesMatching hA)
    let L : ∀ x, A x → Point T.count := fun x hx =>
      layerCopy hA s (fun p => 2 - P.layerWeight A u p) b x (by rw [(hw x).2 hx]; omega)
    suffices key : ∀ x y, Relation.EqvGen
        (fun a b => A a ∧ (b = P.arc a ∨ b = P.flipPoint a ∨ b = P.pieceGlue I a)) x y →
        (A x ↔ A y) ∧ ∀ hx hy, Relation.EqvGen
          (fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x) (L x hx) (L y hy) from
      (key a p (h.disc.connected a p ha ((hw p).1 hp))).2 ha ((hw p).1 hp)
    intro x y hxy
    induction hxy with
    | rel x y e =>
      obtain ⟨hx, rfl | rfl | rfl⟩ := e
      · exact ⟨(h.disc.arc x).symm, fun _ _ =>
          .rel _ _ (Or.inl (he.arc_layerCopy h.coorientation b x _).symm)⟩
      · exact ⟨(h.disc.flip x).symm, fun _ _ =>
          .rel _ _ (Or.inr (Or.inl (he.flip_layerCopy h.coorientation b x _).symm))⟩
      by_cases hI : I x
      swap
      · refine ⟨iff_of_true hx (by rwa [pieceGlue, if_neg hI]), fun _ hy' => ?_⟩
        rw [show L (P.pieceGlue I x) hy' = L x hx from
          layerCopy_congr b (if_neg hI : P.pieceGlue I x = x) _]
        exact .refl _
      refine ⟨iff_of_true hx (by rw [pieceGlue, if_pos hI]; exact (h.disc.mem x hI).2),
        fun _ hy' => ?_⟩
      by_cases hk : C.kind x.1 = .glued
      · have hm : P.foldMate s A I x = x := (h.foldMate_eq_self_iff x).2 fun e =>
          h.disc.not_side_of_isFolded h.coorientation hx e.2 hI
        refine .rel _ _ (Or.inr (Or.inr ?_))
        rw [show L (P.pieceGlue I x) hy' = _ from
            layerCopy_congr b (if_pos hI : P.pieceGlue I x = P.gluePoint x) _,
          he.glue_layerCopy_of_fixed h.coorientation b x _ hk hm]
      · rw [show L (P.pieceGlue I x) hy' = L x hx from layerCopy_congr b
          (show P.pieceGlue I x = x by rw [pieceGlue, if_pos hI, P.gluePoint_eq_self hk]) _]
        exact .refl _
    | refl x => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => .symm _ _ (ih.2 hx hy)⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx hz =>
        .trans _ _ _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩
  · have := h.isExchange.le_two v
    have := h.layerWeight_gluePoint_ne_one hk (h.isFolded_of_foldMate_ne hv).2 (by omega)
    omega

/-- **Two copies of the facing sheet and one of the rest are connected.** -/
theorem isConnected_blow :
    (Carrier.blow (h.isExchange.solvesMatching hA)).IsConnected := by
  classical
  have he := h.isExchange
  obtain ⟨a, ha, hI⟩ := h.disc.exists_frontier
  have hsheet : ∀ x, A x → P.IsCutRim A I x → u (P.upperMate s x) := fun x hx hr =>
    (h.facing x _ ⟨x, rfl, hr⟩ (h.upperMate_paired ⟨x, rfl, hr⟩).2.1
      (h.upperMate_paired ⟨x, rfl, hr⟩).1).2 hx
  have hq := hsheet a ha ⟨a, Setoid.refl' _ a, ha, hI⟩
  have hpos : ∀ {x}, u x → 0 < P.layerWeight A u x := fun {x} hx => by
    rw [(h.layerWeight_eq_two_iff x).2 hx]; omega
  refine he.isConnected_blow (hA := hA) h.coorientation hP ((h.layerWeight_eq_two_iff _).2 hq)
    ⟨a, (h.layerWeight_eq_zero_iff a).2 ha⟩ (fun b v hv => ?_) fun v hk hm h1 =>
      h.layerWeight_gluePoint_ne_one hk (h.isFolded_of_foldMate_ne hm).2 h1
  let T := Carrier.blow (he.solvesMatching hA)
  let R := Relation.EqvGen fun x y => y = T.arc x ∨ y = T.flipPoint x ∨ y = T.gluePoint x
  let L : ∀ x, u x → Point T.count := fun x hx => layerCopy hA s _ b x (hpos hx)
  have hLc : ∀ {x y}, (e : x = y) → ∀ hx hy, L x hx = L y hy := fun e hx _ =>
    layerCopy_congr b e (hpos hx)
  have hglue : ∀ x hx, ¬ (C.kind x.1 = .glued ∧ P.IsFolded s A I x) →
      ∃ hx', R (L x hx) (L (P.gluePoint x) hx') := fun x hx hf => by
    by_cases hk : C.kind x.1 = .glued
    swap
    · have hx' : u (P.gluePoint x) := (P.gluePoint_eq_self hk).symm ▸ hx
      refine ⟨hx', ?_⟩
      rw [hLc (P.gluePoint_eq_self hk) hx' hx]
      exact .refl _
    have hm := (h.foldMate_eq_self_iff x).2 hf
    refine ⟨(h.layerWeight_eq_two_iff _).1 ((he.apply_glue x hk hm).trans
      ((h.layerWeight_eq_two_iff x).2 hx)), .rel _ _ (Or.inr (Or.inr ?_))⟩
    exact (he.glue_layerCopy_of_fixed h.coorientation b x (hpos hx) hk hm).symm
  -- along the rim
  have hrim : ∀ x y, Relation.EqvGen (P.IsRimStep A I) x y →
      ((A x ∧ P.IsCutRim A I x) ↔ (A y ∧ P.IsCutRim A I y)) ∧
      ∀ hx hy, A x ∧ P.IsCutRim A I x → R (L (P.upperMate s x) hx) (L (P.upperMate s y) hy) := by
    intro x y hxy
    induction hxy with
    | rel x y e =>
      obtain ⟨hx, hr, rfl | ⟨hI, rfl⟩ | ⟨hI, hk, rfl⟩⟩ := e
      · refine ⟨iff_of_true ⟨hx, hr⟩
          ⟨(h.disc.flip x).2 hx, (isCutRim_congr (circleSetoid_left _ _ x)).1 hr⟩,
          fun hx' hy' _ => ?_⟩
        have e := h.upperMate_flip ⟨x, rfl, hr⟩
        rw [hLc e hy' ((h.flip _).2 hx')]
        exact .rel _ _ (Or.inr (Or.inl (he.flip_layerCopy h.coorientation b _ _).symm))
      · refine ⟨iff_of_true ⟨hx, hr⟩
          ⟨(h.disc.arc x).2 hx, _, Setoid.refl' _ _, h.disc.frontier_arc ⟨hx, hI⟩⟩,
          fun hx' hy' _ => ?_⟩
        rw [hLc (h.upperMate_arc hx hI) hy' ((h.arc _).2 hx')]
        exact .rel _ _ (Or.inl (he.arc_layerCopy h.coorientation b _ _).symm)
      · refine ⟨iff_of_true ⟨hx, hr⟩
          ⟨(h.disc.mem x hI).2, (isCutRim_congr (circleSetoid_right _ _ x)).1 hr⟩,
          fun hx' hy' _ => ?_⟩
        rw [hLc (h.upperMate_gluePoint ⟨x, rfl, hr⟩) hy'
          ((h.upperMate_gluePoint ⟨x, rfl, hr⟩) ▸ hy')]
        obtain ⟨_, e⟩ := hglue (P.upperMate s x) hx' fun ⟨_, f, hf, hf'⟩ =>
          h.disc.not_side_of_isFolded h.coorientation hx
            ⟨f, hf.trans (h.upperMate_paired ⟨x, rfl, hr⟩).1, hf'⟩ hI
        exact e
    | refl x => exact ⟨Iff.rfl, fun _ _ _ => .refl _⟩
    | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx e => .symm _ _ (ih.2 hx hy (ih.1.2 e))⟩
    | trans x y z _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hx hz e =>
        by
        have hy := hsheet y (ih.1.1 e).1 (ih.1.1 e).2
        exact .trans _ _ _ (ih.2 hx hy e) (ih'.2 hy hz (ih.1.1 e))⟩
  -- a part of the sheet apart from them would be all
  by_contra hne
  let W : Point P.count → Prop := fun x => ∃ hx, ¬ R (L (P.upperMate s a) hq) (L x hx)
  have hstep : ∀ {x y} (hx : u x) (hy : u y), ¬ R (L (P.upperMate s a) hq) (L x hx) →
      R (L x hx) (L y hy) → W y := fun hx hy hn e =>
    ⟨hy, fun e' => hn (.trans _ _ _ e' (.symm _ _ e))⟩
  obtain ⟨hua, -⟩ := hP.of_closed (G := W) (fun x ⟨hx, hn⟩ => hstep hx ((h.arc x).2 hx) hn
      (.rel _ _ (Or.inl (he.arc_layerCopy h.coorientation b x _).symm)))
    (fun x ⟨hx, hn⟩ => hstep hx ((h.flip x).2 hx) hn
      (.rel _ _ (Or.inr (Or.inl (he.flip_layerCopy h.coorientation b x _).symm))))
    (fun x ⟨hx, hn⟩ => by
      obtain ⟨hx', e⟩ := hglue x hx fun ⟨hk, hf⟩ => by
        obtain ⟨h1, h2, -, -, -⟩ := h.upperMate_paired hf.isPaired
        have hAm : A (P.upperMate s x) := by
          rcases h.sheet_cases hf.isPaired with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e, -⟩
          exacts [absurd hx (h.disjoint x e), e, absurd hx e]
        obtain ⟨f, hf', hfe⟩ := id hf
        have hIm := h.disc.not_side_of_isFolded h.coorientation hAm ⟨f, hf'.trans h1.symm, hfe⟩
        have hpm : P.IsPaired s A I (P.upperMate s x) := ⟨_, rfl, _, Setoid.refl' _ _, hAm, hIm⟩
        obtain ⟨-, -, -, -, h5⟩ := h.upperMate_paired hpm
        have ex : x = P.upperMate s (P.upperMate s x) := h5 x h1.symm h2.symm
        refine hn ?_
        have hxx : u (P.upperMate s (P.upperMate s x)) := ex ▸ hx
        rw [hLc ex hx hxx]
        exact (hrim a _ (h.disc.eqvGen_rimStep ⟨ha, hI⟩ ⟨hAm, hIm⟩)).2 hq hxx
          ⟨ha, a, Setoid.refl' _ a, ha, hI⟩
      exact hstep hx hx' hn e)
    (⟨(h.layerWeight_eq_two_iff v).1 hv, hne⟩ : W v) a
  exact h.disjoint a ha hua

end IsFacingSheet

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
