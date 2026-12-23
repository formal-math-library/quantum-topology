/-
The faces beyond the parallel of a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FaceBoundary
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Tails

/-!
# The faces beyond the parallel of a band disc

A marked edge that leaves the band of the parallel on the side `true` begins at a marked point
inside the disc or above an end of its arcs in the lakes, and it is the only one there. So a face
beyond the parallel without run edges would be bounded by marks of a trivial side that make
circles. There are none, and so each of these faces reaches the band.

## Main results

* `IsBallRim.eq_of_vertexSetoid_of_col_eq_false`: one such edge at a vertex.
* `IsBallRim.exists_runEdge_faceSetoid`: the faces reach the band.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop} (h : P.IsBallRim s A)
include h

variable (hG : C.IsGoodStage) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)
include hG hcol hfalse

omit hcol in
/-- The true marks at a tail of the parallel, by the lake ends of their corner. -/
private theorem exists_lakeCorner_of_trueMark {a : Point P.count} (hA : A a)
    (hx : s a = true ∨ P.IsRim A a) {d : Fin (C.cut P).size}
    (hd : h.opened.vertexSetoid (P.riseDart s a) d) (hk : (C.cut P).kind d = .lake)
    (ht : IsTrueDart col d) (hm : h.opened.mark d = true) :
    ∃ w, P.IsCornerEnd A w ∧ C.kind w.1 = .lake ∧ P.rimCornerSetoid A a w ∧
      ((¬ P.IsRim A w ∧ s w = true ∧ d = P.riseDart s w) ∨
        (P.IsRim A w ∧ d = if s w then (C.cut P).rot (P.riseDart s (P.flipPoint w))
          else (C.cut P).rot ((C.cut P).rot (P.riseDart s w)))) := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  have hku : h.opened.kind (cutEquiv P u) = .lake :=
    h.kind_opened_of_cutKind ((cut_kind P u).symm.trans hk)
  obtain ⟨y, hay, hsy, hy⟩ := h.exists_of_mark hG hA hx hd hku hm
  obtain ⟨hcirc, hAy⟩ := of_rimCornerSetoid h.disc.flip hay
  have hyA : A y := hAy.1 hA
  have hyr : s y = true ∨ P.IsRim A y := hx.imp (fun e => hsy.trans e) (isRim_congr hcirc).1
  rcases hy with ⟨hy, e⟩ | ⟨hy, e⟩ | ⟨hy, e⟩
  · have hkl : C.kind y.1 = .lake := by rw [← kind_riseDart (s := s) y, ← e]; exact hk
    have hnr : ¬ P.IsRim A y := fun hr => h.not_isTrueDart_of_isRunEdge hfalse
      (Or.inr ⟨y, hyA, hkl, Or.inr ⟨hr, rfl⟩⟩) (by rw [e] at ht; exact ht)
    exact ⟨y, hy, hkl, hay, Or.inl ⟨hnr, hyr.resolve_right hnr, e⟩⟩
  · obtain ⟨q, hq, hsq, hq'⟩ := h.exists_along hyr
    rw [hq] at e
    obtain rfl := (cutEquiv P).injective e
    have hkz : C.kind (P.flipPoint y).1 = .lake := by
      have := congrArg (C.cut P).kind hq
      rwa [PatternedComplex.kind_rot, h.flip_riseDart, kind_riseDart, hk] at this
    cases hs : s y
    · refine ⟨P.flipPoint y, hy, hkz, Setoid.trans' _ hay (circleSetoid_left _ _ y), Or.inr
        ⟨(isRim_congr (circleSetoid_left _ _ y)).1 (hyr.resolve_left (by simp [hs])), ?_⟩⟩
      rw [if_pos (by rw [h.coorient.flip, hs]; rfl), flipPoint_flipPoint, hq]
    · obtain rfl := hq' hs
      exact absurd ht (h.not_isTrueDart_upper hfalse hy.1 (by rw [h.coorient.flip, hs]; rfl)
        (Or.inl rfl) ((cut_kind P _).symm.trans hk))
  · cases hs : s y
    · have hr : P.IsRim A y := hyr.resolve_left (by simp [hs])
      rcases hy.2 with hkl | hf
      · exact ⟨y, hy, hkl, hay, Or.inr ⟨hr, by rw [if_neg (by simp [hs]), e]⟩⟩
      · obtain ⟨q, -, hq, -⟩ := h.exists_above_down hr hs
        have hrot : (C.cut P).rot (cutEquiv P (.beside (P.arc q))) = P.riseDart s y := by
          rw [cut_rot, riseDart, upperGap_of_down hs]
          show cutEquiv P (.seg (P.arc (P.arc q)).place) = _
          rw [P.arc_arc, hq]
        have hu : u = .beside (P.arc q) := (cutEquiv P).injective (e.trans (by
          rw [← hrot, PatternedComplex.rot_rot_rot]))
        subst hu
        rcases h.isFarEdge_or_discTail hyA hr hs (r := P.arc q) (by rw [P.arc_arc, hq]) with
          hfar | ⟨p, -, -, hI, -, hp⟩
        · exact absurd ht (h.not_isTrueDart_of_isRunEdge hfalse (Or.inl hfar))
        · obtain rfl : p = y := eq_of_gapBefore_eq (hp.trans (by rw [P.arc_arc, hq]))
          exact absurd hI.2 hf.2
    · obtain ⟨q, hq, -, hq'⟩ := h.exists_along (x := y) (Or.inl hs)
      obtain rfl := hq' hs
      have hu : u = .beside (P.arc y) := (cutEquiv P).injective (e.trans (by
        rw [hq, cut_rot]
        show cutEquiv P (.beside (P.arc (P.flipPoint (P.flipPoint y)))) = _
        rw [flipPoint_flipPoint]))
      subst hu
      exact absurd ht (h.not_isTrueDart_upper hfalse ((h.disc.arc y).2 hyA)
        (by rw [h.coorient.arc, hs]; rfl) (Or.inr rfl) rfl)

/-- **At the vertex of a marked true dart that begins on the side `false` there is no other.** -/
theorem eq_of_vertexSetoid_of_col_eq_false {d e : Fin (C.cut P).size}
    (hd : (C.cut P).kind d = .lake) (htd : IsTrueDart col d) (h0 : col ⟨d, 0⟩ = false)
    (hmd : h.opened.mark d = true) (he : (C.cut P).kind e = .lake) (hte : IsTrueDart col e)
    (hme : h.opened.mark e = true) (hde : h.opened.vertexSetoid d e) : e = d := by
  obtain ⟨a, hA, hx, had⟩ : ∃ a, A a ∧ (s a = true ∨ P.IsRim A a) ∧
      h.opened.vertexSetoid (P.riseDart s a) d := by
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    have ht := h.discTail_of_col_eq_false hcol hfalse ((cut_kind P u).symm.trans hd) htd h0
    rcases u with x | q | r
    · obtain ⟨p, hp, -, hup, rfl⟩ := ht
      refine ⟨p, hp, Or.inl hup, ?_⟩
      rw [riseDart, upperGap_of_up hup]
      exact Setoid.refl' _ _
    · obtain ⟨p, hp, hr, -, hup, e⟩ := ht
      have hsf : s (P.flipPoint p) = false := by rw [h.coorient.flip, hup]; rfl
      have hr' := (isRim_congr (circleSetoid_left _ _ p)).1
        ((isCutRim_iff_isRim h.disc.flip).1 hr)
      refine ⟨P.flipPoint p, (h.disc.flip p).2 hp, Or.inr hr', ?_⟩
      refine Relation.EqvGen.rel _ _ (Or.inl (Eq.symm ((rot_riseDart h.coorient _).trans ?_)))
      refine congrArg (cutEquiv P) ?_
      rw [flipPoint_flipPoint, upperGap_of_up hup]
      obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 e.symm
      exact P.cutNext_seg_eq_along e₁ e₂
    · obtain ⟨p, hp, hr, -, hdn, e⟩ := ht
      refine ⟨p, hp, Or.inr ((isCutRim_iff_isRim h.disc.flip).1 hr), Setoid.symm' _ ?_⟩
      refine Relation.EqvGen.rel _ _ (Or.inl (Eq.trans ?_ (cut_rot P _).symm))
      rw [riseDart, upperGap_of_down hdn, e]
      rfl
  obtain ⟨w, hw, hwk, haw, hwd⟩ := h.exists_lakeCorner_of_trueMark hG hfalse hA hx had hd htd hmd
  obtain ⟨v, hv, hvk, hav, hve⟩ := h.exists_lakeCorner_of_trueMark hG hfalse hA hx
    (Setoid.trans' _ had hde) he hte hme
  have hwv : P.rimCornerSetoid A w v := Setoid.trans' _ (Setoid.symm' _ haw) hav
  have hcirc := (of_rimCornerSetoid h.disc.flip hwv).1
  have heq : v = w := by
    by_cases hr : P.IsRim A w
    · obtain ⟨y, hy, hwy⟩ := h.exists_frontier_of_isRim hw.1 hr
      obtain ⟨z, -, -, -, -, -, huniq⟩ := h.exists_cornerMate (x := y) ⟨hy.1, Or.inr hy⟩
      have hne : ∀ u : Point P.count, C.kind u.1 = .lake → u ≠ y := fun u hu e => by
        subst e
        rw [hy.kind_eq] at hu
        cases hu
      rw [(huniq w hw (Setoid.symm' _ hwy)).resolve_left (hne w hwk),
        (huniq v hv (Setoid.trans' _ (Setoid.symm' _ hwy) hwv)).resolve_left (hne v hvk)]
    · have hrv : ¬ P.IsRim A v := mt (isRim_congr hcirc).2 hr
      obtain ⟨z, -, -, -, hz, -, huniq⟩ := h.exists_cornerMate hw
      refine (huniq v hv hwv).resolve_right fun e => ?_
      obtain ⟨-, hsw, -⟩ := hwd.resolve_right fun e => hr e.1
      obtain ⟨-, hsv, -⟩ := hve.resolve_right fun e => hrv e.1
      rw [e, hz, hsw] at hsv
      cases hsv
  subst heq
  rcases hwd with ⟨hr, -, ed⟩ | ⟨hr, ed⟩ <;> rcases hve with ⟨hr', -, ee⟩ | ⟨hr', ee⟩
  exacts [ee.trans ed.symm, absurd hr' hr, absurd hr hr', ee.trans ed.symm]

omit hG hfalse in
/-- A true gap runs on along the circle of its dart. -/
theorem exists_gapSetoid_boundaryMate {d : Fin (C.cut P).size} {i : Fin (h.parallel.count d + 1)}
    (hi : col ⟨d, i⟩ = true) :
    ∃ j, col ⟨(C.cut P).boundaryMate d, j⟩ = true ∧
      h.parallel.gapSetoid ⟨d, i⟩ ⟨(C.cut P).boundaryMate d, j⟩ := by
  let S : Fin (C.cut P).size → Prop := fun z => ∃ j, h.parallel.gapSetoid ⟨d, i⟩ ⟨z, j⟩
  have hSf : ∀ z, S z → S ((C.cut P).flip z) := fun z ⟨j, hj⟩ =>
    ⟨_, Setoid.trans' _ hj (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩
  have hSg : ∀ z, S z → S ((C.cut P).glue z) := fun z ⟨j, hj⟩ => by
    by_cases hne : (C.cut P).glue z = z
    · rw [hne]; exact ⟨j, hj⟩
    · exact ⟨_, Setoid.trans' _ hj (Relation.EqvGen.rel _ _ (Or.inr ⟨hne, rfl⟩))⟩
  have hle : circleSetoid (C.cut P).flip (C.cut P).glue ≤ Setoid.ker S :=
    circleSetoid_le (fun z => propext ⟨hSf z, fun e => (C.cut P).flip_flip z ▸ hSf _ e⟩)
      fun z => propext ⟨hSg z, fun e => (C.cut P).glue_glue z ▸ hSg _ e⟩
  obtain ⟨j, hj⟩ := Eq.mp (hle (circleSetoid_boundaryMate d)) ⟨i, Setoid.refl' _ _⟩
  exact ⟨j, (hcol.segment _ _ hj).symm.trans hi, hj⟩

variable (htriv : (∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col)
  (hnone : (¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false)
include htriv hnone

/-- A set of marked true darts closed under the edges and even at every vertex is empty: on a
trivial side it would be a marked circle. -/
private theorem eq_empty_of_trueBoundary (B : Set (Fin (C.cut P).size))
    (hB : ∀ x ∈ B, (C.cut P).kind x = .lake ∧ IsTrueDart col x ∧ h.opened.mark x = true ∧
      h.opened.boundaryMate x = (C.cut P).boundaryMate x)
    (hB0 : ∀ x ∈ B, col ⟨x, 0⟩ = true) (hBmate : ∀ x ∈ B, h.opened.boundaryMate x ∈ B)
    (heven : ∀ x, Even (Nat.card {e // e ∈ B ∧ h.opened.vertexSetoid x e})) : B = ∅ := by
  have hsepC := hG.separateCaps.cut hG.steady P
  have hregC := (hG.steady.cut P).hasRegularVertices (hG.capped.cut P)
  have hcount : ∀ x ∈ B, h.parallel.count x = 0 := by
    intro x hx
    obtain ⟨hk, -, -, he⟩ := hB x hx
    have hm := hB0 _ (hBmate x hx)
    rw [he] at hm
    have hkm : (C.cut P).kind ((C.cut P).boundaryMate x) = .lake := hsepC x hk
    have hv : (C.cut P).vertexSetoid ((C.cut P).boundaryMate x) ((C.cut P).next x) := by
      refine (vertexSetoid_of_sameCycle_turn (by rw [hkm]; decide) ?_).1
      have := (Perm.SameCycle.refl (C.cut P).turn ((C.cut P).boundaryMate x)).apply_right
      rwa [turn_apply, boundaryMate_boundaryMate] at this
    have hlast : col ⟨x, Fin.last _⟩ = true := by
      rw [← hcol.corner x hk, hcol.apply_eq_of_vertexSetoid hsepC hregC hkm
        (by
          rw [show (C.cut P).kind ((C.cut P).next x) = .lake from
            ((C.cut P).kind_next x).trans hk]
          decide) hv]
      exact hm
    simpa using (congrArg Fin.val (h.eq_of_col_eq_true hcol hfalse hk hlast (hB0 x hx)))
  by_cases hI : ∃ p, A p ∧ A (P.gluePoint p)
  · refine (htriv hI).no_circle B (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨hk, ht, hm, he⟩ := hB x hx
      refine ⟨⟨by rw [← h.mark_opened_of_isTrueDart hcol hfalse hG hk ht]; exact hm, hk,
        hB0 x hx⟩, hcount x hx, _, hBmate x hx, boundaryMate_ne (by
          rw [h.isUngluable_rimRegions.kind_unglue_of_lake hk]; decide), ?_⟩
      obtain ⟨j, -, hj⟩ := h.exists_gapSetoid_boundaryMate hcol (hB0 x hx)
      have h0 := hcount _ (hBmate x hx)
      rw [he] at h0 ⊢
      rwa [show j = 0 from Fin.ext (by have := j.2; simp only [Fin.val_zero]; omega)] at hj
    · have e : Nat.card {e // e ∈ B ∧ (C.cut P).vertexSetoid x e} =
          Nat.card {e // e ∈ B ∧ h.opened.vertexSetoid x e} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right fun he =>
          ⟨h.vertexSetoid_opened_of_col_eq_true hG hcol hfalse (hB x hx).1 (hB0 x hx),
            h.vertexSetoid_of_opened⟩)
      exact e ▸ heven x
  · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have := hB0 x hx
    rw [hnone hI] at this
    cases this

/-- **A face beyond the parallel has a run edge.** -/
theorem exists_runEdge_faceSetoid
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
    {d : Fin (C.cut P).size} (hd : IsFarSide s A col d) :
    ∃ u, P.IsRunEdge s A u ∧ h.opened.faceSetoid d (cutEquiv P u) := by
  by_contra hno
  let F : Fin (C.cut P).size → Prop := fun v => h.opened.faceSetoid d v
  have hrel : ∀ {x y}, h.opened.faceSetoid x y → (F x ↔ F y) := fun e =>
    ⟨fun a => Setoid.trans' _ a e, fun a => Setoid.trans' _ a (Setoid.symm' _ e)⟩
  have hsep := h.hasSeparateCaps_opened hG
  have hmm : ∀ x : Fin (C.cut P).size, h.opened.boundaryMate (h.opened.boundaryMate x) = x :=
    h.opened.boundaryMate_boundaryMate
  have htrue : ∀ v, IsFarSide s A col v → F v → IsTrueDart col v := fun v hv hFv =>
    (h.isRunEdge_or_isTrueDart hcol hfalse hv).resolve_left fun e =>
      hno ⟨_, e, by rwa [apply_symm_apply]⟩
  have hmate : ∀ v, IsFarSide s A col v → F v →
      IsFarSide s A col (h.opened.boundaryMate v) := fun v hv hFv => by
    obtain ⟨e, ht⟩ := h.boundaryMate_opened_of_isTrueDart hcol hfalse hv.1 (htrue v hv hFv)
    rw [e]
    exact ⟨hG.separateCaps.cut hG.steady P v hv.1, _, Perm.SameCycle.refl _ _, Or.inr ht⟩
  have hfar : ∀ v, F v → IsFarSide s A col v := by
    suffices key : ∀ x y, h.opened.faceSetoid x y →
        ((F x → IsFarSide s A col x) ↔ (F y → IsFarSide s A col y)) from
      fun v hv => (key d v hv).1 (fun _ => hd) hv
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      have hF := hrel (Relation.EqvGen.rel x y hxy)
      obtain ⟨-, -, rfl | ⟨-, rfl⟩⟩ := hxy
      · refine ⟨fun hx hy => ?_, fun hy hx => ?_⟩
        · obtain ⟨hk, e, hde, he⟩ := hx (hF.2 hy)
          exact ⟨((C.cut P).kind_next x).trans hk, e, Perm.sameCycle_apply_left.2 hde, he⟩
        · obtain ⟨hk, e, hde, he⟩ := hy (hF.1 hx)
          exact ⟨((C.cut P).kind_next x).symm.trans hk, e, Perm.sameCycle_apply_left.1 hde, he⟩
      · refine ⟨fun hx hy => hmate x (hx (hF.2 hy)) (hF.2 hy), fun hy hx => ?_⟩
        exact (congrArg (IsFarSide s A col) (hmm x)).mp (hmate _ (hy (hF.1 hx)) (hF.1 hx))
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hnext : ∀ x, h.opened.kind x = .lake → (F (h.opened.next x) ↔ F x) := fun x hx =>
    (hrel (Relation.EqvGen.rel _ _ ⟨hx, (h.opened.kind_next x).trans hx, Or.inl rfl⟩)).symm
  -- the boundary is made of marked true darts
  let B : Set (Fin (C.cut P).size) :=
    {x | h.opened.kind x = .lake ∧ ¬ (F x ↔ F (h.opened.boundaryMate x))}
  have hB : ∀ x ∈ B, (C.cut P).kind x = .lake ∧ IsTrueDart col x ∧ h.opened.mark x = true ∧
      h.opened.boundaryMate x = (C.cut P).boundaryMate x := by
    rintro x ⟨hk, hx⟩
    have hm : h.opened.mark x = true := by
      by_contra hm
      exact hx (hrel (Relation.EqvGen.rel _ _
        ⟨hk, hsep x hk, Or.inr ⟨by simpa using hm, rfl⟩⟩))
    have hx' : (C.cut P).kind x = .lake ∧ IsTrueDart col x := by
      by_cases hF : F x
      · exact ⟨(hfar x hF).1, htrue x (hfar x hF) hF⟩
      · have hF' : F (h.opened.boundaryMate x) := by_contra fun e => hx (iff_of_false hF e)
        obtain ⟨e, ht⟩ := h.boundaryMate_opened_of_isTrueDart hcol hfalse (hfar _ hF').1
          (htrue _ (hfar _ hF') hF')
        rw [hmm] at e
        rw [e]
        exact ⟨hG.separateCaps.cut hG.steady P _ (hfar _ hF').1, ht⟩
    exact ⟨hx'.1, hx'.2, hm, (h.boundaryMate_opened_of_isTrueDart hcol hfalse hx'.1 hx'.2).1⟩
  have heven := hsep.even_card_face_boundary F hnext
  have hB0 : ∀ x ∈ B, col ⟨x, 0⟩ = true := by
    intro x hx
    by_contra h0
    obtain ⟨hk, ht, hm, -⟩ := hB x hx
    have : Subsingleton {e // e ∈ B ∧ h.opened.vertexSetoid x e} := by
      refine ⟨fun e e' => Subtype.ext ?_⟩
      have key : ∀ e : {e // e ∈ B ∧ h.opened.vertexSetoid x e}, e.1 = x := fun e =>
        h.eq_of_vertexSetoid_of_col_eq_false hG hcol hfalse hk ht (by simpa using h0) hm
          (hB _ e.2.1).1 (hB _ e.2.1).2.1 (hB _ e.2.1).2.2.1 e.2.2
      rw [key e, key e']
    have h1 : Nat.card {e // e ∈ B ∧ h.opened.vertexSetoid x e} = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨this, ⟨⟨x, hx, Setoid.refl' _ _⟩⟩⟩
    exact absurd (h1 ▸ heven x) (by decide)
  have hBmate : ∀ x ∈ B, h.opened.boundaryMate x ∈ B := fun x ⟨hk, hx⟩ =>
    ⟨hsep x hk, by rw [hmm]; exact fun e => hx e.symm⟩
  have hempty := h.eq_empty_of_trueBoundary hG hcol hfalse htriv hnone B hB hB0 hBmate heven
  -- so the face is everything
  have hall : ∀ a b, h.opened.boundarySetoid a b → (F a ↔ F b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨hka, -, rfl | rfl⟩ := hab
      · exact (hnext a hka).symm
      · exact by_contra fun e => (Set.eq_empty_iff_forall_notMem.1 hempty) a ⟨hka, e⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨r, hr, hdr⟩ := h.exists_frontier_down
  obtain ⟨hko, hover⟩ :=
    (h.isOver_iff_isCapLake hcol hfalse hG hP htriv hnone).2 (Or.inr (Or.inr hd))
  have hFr : F (cutEquiv P (.along r)) := (hall _ _ ((h.hasConnectedBoundary_opened hG hP).2 _ _
    (h.kind_opened_of_isRimQuadDart ((h.isRimQuadDart_along_iff hdr).2 hr)) hko
    (hover r hr.1 hdr))).2 (Setoid.refl' _ d)
  have := (hfar _ hFr).1
  rw [cut_kind] at this
  rw [show P.cutKind (.along r) = C.kind r.1 from rfl, hr.kind_eq] at this
  cases this

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsBallRim
