/-
A trivial side that holds no cut is a trivial side in the cut complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LiftGaps

/-!
# Trivial sides away from the cuts

Let a surface of the cut complex avoid the cuts, and let the lakes of the complex be coloured by
the lifted surface so that every point of the pattern has the colour `false`. With this colour on
the sides of the cuts the lakes of the cut complex are coloured, and when the colour `true` is a
trivial side for the lifted surface it is one for the surface itself: it is untouched by the cut.

## Main definitions

* `PatternedComplex.Pattern.cutColour`: the colour of the gaps of the cut complex.

## Main results

* `PatternedComplex.Pattern.isTrivialSide_cutColour`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

namespace Pattern

variable {C : PatternedComplex} {P : C.Pattern} {Q : (C.cut P).Pattern} (hQ : IsOnSegments Q)
  {col : Place (lift hQ).count → Bool}

open Classical in
/-- The colour of the lifted surface on the segments, and `false` on the sides of the cuts. -/
noncomputable def cutColour (col : Place (lift hQ).count → Bool) (x : Place Q.count) : Bool :=
  if h : ∃ s, cutGap s = x then col (liftGap hQ h.choose) else false

/-- On a segment the colour is that of the lifted surface. -/
theorem cutColour_cutGap (s : SegGap Q) : cutColour hQ col (cutGap s) = col (liftGap hQ s) := by
  have h : ∃ t, cutGap t = cutGap s := ⟨s, rfl⟩
  rw [cutColour, dif_pos h, cutGap_injective h.choose_spec]

/-- Off the segments the colour is `false`. -/
theorem cutColour_eq_false {x : Place Q.count} {u : P.CutDart} (hx : x.1 = cutEquiv P u)
    (hu : ∀ y, u ≠ .seg y) : cutColour hQ col x = false :=
  dif_neg fun ⟨s, hs⟩ => hu s.1 ((cutEquiv P).injective
    (hx.symm.trans (congrArg Sigma.fst hs).symm))

/-- A coloured gap is on a segment. -/
theorem exists_cutGap_of_cutColour {x : Place Q.count} (hx : cutColour hQ col x = true) :
    ∃ s, cutGap s = x ∧ col (liftGap hQ s) = true := by
  by_cases h : ∃ s, cutGap s = x
  · obtain ⟨s, rfl⟩ := h
    exact ⟨s, rfl, by rwa [cutColour_cutGap] at hx⟩
  · rw [cutColour, dif_neg h] at hx
    cases hx

section Colour

variable {hQ} (hcol : (lift hQ).IsColouring col)
  (hfalse : ∀ r : Point P.count, C.kind r.1 = .lake → col (pointGap hQ r) = false)
include hfalse

/-- A gap of the colour `true` is that of one gap of a segment. -/
theorem eq_of_liftGap_eq {s t : SegGap Q} (hk : C.kind s.1.1 = .lake)
    (hs : col (liftGap hQ s) = true) (h : liftGap hQ s = liftGap hQ t) : s = t := by
  rcases eq_or_exists_pointGap hQ h with e | ⟨r, hr, e⟩
  · exact e
  · exact absurd ((congrArg col e).trans hs) (by rw [hfalse r (hr ▸ hk)]; simp)

include hcol

/-- A face of a lake has one colour. -/
theorem cutColour_nextGap {x : Place Q.count} (hx : (C.cut P).kind x.1 = .lake) :
    cutColour hQ col (Q.nextGap x) = cutColour hQ col x := by
  obtain ⟨v, hv⟩ := (cutEquiv P).surjective x.1
  rw [← hv, cut_kind] at hx
  have hempty : Q.count x.1 = 0 → Q.nextGap x = ⟨cutEquiv P (P.cutNext v), 0⟩ := fun h => by
    rw [nextGap, dif_neg (show ¬ x.2.1 < Q.count x.1 by omega)]
    exact Place.ext_val ((congrArg (C.cut P).next hv.symm).trans (cut_next P v)) rfl
  rcases v with y | p | p
  · obtain ⟨s, rfl⟩ : ∃ s, cutGap s = x :=
      ⟨⟨y, x.2.cast (by rw [← hv]; rfl)⟩, Place.ext_val hv rfl⟩
    have hy : y = s.1 := CutDart.seg.inj ((cutEquiv P).injective hv)
    subst hy
    replace hx : C.kind s.1.1 = .lake := hx
    rw [cutColour_cutGap]
    rcases nextGap_cases hQ s with ⟨t, ht, ht'⟩ | ⟨r, hr, hr', hn⟩
    · rw [ht, cutColour_cutGap, ← ht', hcol.apply_nextGap (x := liftGap hQ s) hx]
    · rw [hn, cutColour_eq_false hQ rfl (by simp), hr', hfalse r (hr ▸ hx)]
  · rw [cutColour_eq_false hQ hv.symm (by simp), hempty (by rw [← hv]; exact hQ p)]
    refine Eq.trans ?_ (hfalse (P.arc p) ((P.kind_arc p).trans hx))
    exact (congrArg (cutColour hQ col) (show (⟨cutEquiv P (P.cutNext (.along p)), 0⟩ :
      Place Q.count) = cutGap ⟨(P.arc p).place, 0⟩ from rfl)).trans (cutColour_cutGap hQ _)
  · rw [cutColour_eq_false hQ hv.symm (by simp), hempty (by rw [← hv]; exact hQ.count_beside p)]
    exact cutColour_eq_false hQ (u := .beside (P.arc (P.flipPoint p))) rfl (by simp)

/-- **The colour on the cut complex is a colouring.** -/
theorem isColouring_cutColour : Q.IsColouring (cutColour hQ col) := by
  refine ⟨fun x y hxy => ?_, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · induction hxy with
    | rel a b hab =>
      obtain ⟨v, hv⟩ := (cutEquiv P).surjective a.1
      rcases v with z | q | q
      · obtain ⟨s, rfl⟩ : ∃ s, cutGap s = a :=
          ⟨⟨z, a.2.cast (by rw [← hv]; rfl)⟩, Place.ext_val hv rfl⟩
        rcases hab with rfl | ⟨hne, rfl⟩
        · obtain ⟨t, ht, ht'⟩ := exists_reverseGap hQ (s := s) C.flip P.count_flip
            (lift hQ).count_flip (C.cut P).flip Q.count_flip (cut_flip P _) (segCount_flip _)
          rw [← ht, cutColour_cutGap, cutColour_cutGap, ht']
          exact hcol.segment _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
        · have hk : C.kind s.1.1 = .glued := by
            have := ((C.cut P).glue_ne_iff _).1 hne
            rwa [show (cutGap s).1 = cutEquiv P (.seg s.1) from rfl, cut_kind] at this
          obtain ⟨t, ht, ht'⟩ := exists_reverseGap hQ (s := s) C.glue P.count_glue
            (lift hQ).count_glue (C.cut P).glue Q.count_glue
            (by rw [cut_glue, cutGlue, if_pos hk]) (segCount_glue _ hk)
          rw [← ht, cutColour_cutGap, cutColour_cutGap, ht']
          exact hcol.segment _ _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨(C.glue_ne_iff _).2 hk, rfl⟩))
      all_goals
        rw [cutColour_eq_false hQ hv.symm (by simp)]
        rcases hab with rfl | ⟨hne, rfl⟩
      · exact (cutColour_eq_false hQ (u := .beside q)
          (by simp only [reverseGap, ← hv, cut_flip]; rfl) (by simp)).symm
      · refine (cutColour_eq_false hQ (u := P.cutGlue (.along q))
          (by simp only [reverseGap, ← hv, cut_glue]) fun y => ?_).symm
        simp only [cutGlue]
        split_ifs <;> simp
      · exact (cutColour_eq_false hQ (u := .along q)
          (by simp only [reverseGap, ← hv, cut_flip]; rfl) (by simp)).symm
      · exact (cutColour_eq_false hQ (u := .beside q)
          (by simp only [reverseGap, ← hv, cut_glue]; rfl) (by simp)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · have h := cutColour_nextGap hcol hfalse (x := ⟨d, Fin.last (Q.count d)⟩) hd
    rwa [nextGap, dif_neg (show ¬ (Fin.last (Q.count d)).1 < Q.count d from lt_irrefl _)] at h
  · obtain ⟨z, rfl⟩ := hQ.segPoint_surjective p
    replace hp : C.kind z.1.1 = .lake := (cut_kind P (.seg z.1)).symm.trans hp
    have h := hcol.point (liftPoint hQ (segPoint z)) (by rw [fst_liftPoint_segPoint]; exact hp)
    rw [gapBefore_liftPoint] at h
    rw [show (segPoint z).place = cutGap ⟨z.1, z.2.succ⟩ from rfl,
      show Q.gapBefore (segPoint z) = cutGap ⟨z.1, z.2.castSucc⟩ from rfl, cutColour_cutGap,
      cutColour_cutGap]
    exact (congrArg col (place_liftPoint hQ z)).symm.trans h
  · have h := cutColour_nextGap hcol hfalse (x := Q.gapBefore p) hp
    rwa [nextGap, dif_pos (show (Q.gapBefore p).2.1 < Q.count (Q.gapBefore p).1 from p.2.2)] at h

omit hcol

/-- The gaps of the side, seen as gaps of segments, in both complexes. -/
theorem bijective_sideGaps :
    Bijective (fun s : {s : SegGap Q // C.kind s.1.1 = .lake ∧ col (liftGap hQ s) = true} =>
      (⟨cutGap s.1, (cut_kind P _).trans s.2.1, (cutColour_cutGap hQ s.1).trans s.2.2⟩ :
        Q.sideGaps (cutColour hQ col))) ∧
    Bijective (fun s : {s : SegGap Q // C.kind s.1.1 = .lake ∧ col (liftGap hQ s) = true} =>
      (⟨liftGap hQ s.1, s.2⟩ : (lift hQ).sideGaps col)) := by
  refine ⟨⟨fun s t h => Subtype.ext (cutGap_injective (congrArg Subtype.val h)), fun x => ?_⟩,
    fun s t h => Subtype.ext (eq_of_liftGap_eq hfalse s.2.1 s.2.2 (congrArg Subtype.val h)),
    fun x => ?_⟩
  · obtain ⟨s, hs, hs'⟩ := exists_cutGap_of_cutColour hQ x.2.2
    refine ⟨⟨s, ?_, hs'⟩, Subtype.ext hs⟩
    have := x.2.1
    rwa [← hs, show (cutGap s).1 = cutEquiv P (.seg s.1) from rfl, cut_kind] at this
  · obtain ⟨s, hs⟩ := exists_liftGap hQ x.1
    exact ⟨⟨s, by
      have := x.2
      rwa [← hs] at this⟩, Subtype.ext hs⟩

/-- On the side, faces are walked alike. -/
theorem exists_pow_nextPerm (hcol : (lift hQ).IsColouring col) {s : SegGap Q}
    (hk : C.kind s.1.1 = .lake) (hs : col (liftGap hQ s) = true) (n : ℕ) :
    ∃ t : SegGap Q, (C.kind t.1.1 = .lake ∧ col (liftGap hQ t) = true) ∧
      (Q.nextPerm ^ n) (cutGap s) = cutGap t ∧
      ((lift hQ).nextPerm ^ n) (liftGap hQ s) = liftGap hQ t := by
  induction n with
  | zero => exact ⟨s, ⟨hk, hs⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨t, ⟨htk, htc⟩, h₁, h₂⟩ := ih
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, h₁, h₂, nextPerm_apply,
      nextPerm_apply]
    rcases nextGap_cases hQ t with ⟨t', ht, ht'⟩ | ⟨r, hr, hr', -⟩
    · refine ⟨t', ⟨?_, ?_⟩, ht, ht'⟩
      · have h := (lift hQ).kind_nextGap (liftGap hQ t)
        rw [ht'] at h
        exact h.trans htk
      · rw [← ht', hcol.apply_nextGap (x := liftGap hQ t) htk]
        exact htc
    · rw [hr', hfalse r (hr ▸ htk)] at htc
      cases htc

end Colour

variable {hQ} (hs : C.HasSteadyBridges) (h : (lift hQ).IsTrivialSide col)
  (hfalse : ∀ r : Point P.count, C.kind r.1 = .lake → col (pointGap hQ r) = false)
include hs h hfalse

omit h in
/-- On coloured segments the gaps of the surface are those of the lifted surface. -/
theorem gapSetoid_cutGap_iff {s t : SegGap Q} (hsk : C.kind s.1.1 = .lake)
    (htk : C.kind t.1.1 = .lake) (htc : col (liftGap hQ t) = true) :
    Q.gapSetoid (cutGap s) (cutGap t) ↔ (lift hQ).gapSetoid (liftGap hQ s) (liftGap hQ t) := by
  have hk : ∀ {d}, C.kind d = .lake → C.kind d ≠ .glued := fun h => by rw [h]; decide
  have hkQ : ∀ {u : P.CutDart}, P.cutKind u = .lake → (C.cut P).kind (cutEquiv P u) ≠ .glued :=
    fun h => by rw [cut_kind, h]; decide
  obtain ⟨m, hm, hm'⟩ := exists_mateGap hQ hs (s := s) (hk hsk)
  rw [Q.gapSetoid_iff_mateGap (hkQ (u := .seg s.1) hsk) (hkQ (u := .seg t.1) htk),
    (lift hQ).gapSetoid_iff_mateGap (x := liftGap hQ s) (y := liftGap hQ t) (hk hsk) (hk htk),
    ← hm, ← hm', cutGap_injective.eq_iff, cutGap_injective.eq_iff]
  exact or_congr ⟨congrArg _, eq_of_liftGap_eq hfalse htk htc⟩
    ⟨congrArg _, eq_of_liftGap_eq hfalse htk htc⟩

omit hs in
/-- On coloured segments the faces of the surface are those of the lifted surface. -/
theorem faceSetoid_cutGap_iff {s t : SegGap Q} (hsk : C.kind s.1.1 = .lake)
    (hsc : col (liftGap hQ s) = true) (htk : C.kind t.1.1 = .lake)
    (htc : col (liftGap hQ t) = true) :
    Q.faceSetoid (cutGap s) (cutGap t) ↔
      (lift hQ).faceSetoid (liftGap hQ s) (liftGap hQ t) := by
  rw [Q.faceSetoid_eq, (lift hQ).faceSetoid_eq]
  refine ⟨fun hh => ?_, fun hh => ?_⟩ <;>
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq hh <;>
    obtain ⟨t', -, h₁, h₂⟩ := exists_pow_nextPerm hfalse h.isColouring hsk hsc n
  · rw [h₁] at hn
    exact ⟨n, by rw [zpow_natCast, h₂, cutGap_injective hn]⟩
  · rw [h₂] at hn
    exact ⟨n, by rw [zpow_natCast, h₁, eq_of_liftGap_eq hfalse htk htc hn.symm]⟩

omit hs h hfalse in
/-- The first gap of a dart has the colour of its tail. -/
private theorem cutColour_seg_zero (d : Fin C.size) :
    cutColour hQ col ⟨cutEquiv P (.seg ⟨d, 0⟩), 0⟩ = col ⟨d, 0⟩ := by
  refine (cutColour_cutGap hQ ⟨⟨d, 0⟩, 0⟩).trans (congrArg col (Place.ext_val rfl ?_))
  show segOffset Q (⟨d, 0⟩ : Place P.count) + 0 = 0
  rw [segOffset_zero]

omit hs h in
/-- A coloured tail is the first segment of a dart. -/
private theorem exists_seg_zero_of_cutColour {u : Fin (C.cut P).size}
    (hu : (C.cut P).kind u = .lake) (huc : cutColour hQ col ⟨u, 0⟩ = true) :
    ∃ d, u = cutEquiv P (.seg ⟨d, 0⟩) ∧ C.kind d = .lake ∧ col ⟨d, 0⟩ = true := by
  obtain ⟨s, hs', hsc⟩ := exists_cutGap_of_cutColour hQ huc
  obtain rfl : cutEquiv P (.seg s.1) = u := congrArg Sigma.fst hs'
  have hsk : C.kind s.1.1 = .lake := (cut_kind P _).symm.trans hu
  have h0 : s.2.1 = 0 := congrArg (fun x : Place Q.count => x.2.1) hs'
  by_cases hi : s.1.2.1 = 0
  · have he : s.1 = ⟨s.1.1, 0⟩ := Place.ext_val rfl hi
    refine ⟨s.1.1, congrArg (fun y => cutEquiv P (.seg y)) he, hsk, ?_⟩
    rw [← cutColour_seg_zero (hQ := hQ) (col := col) s.1.1,
      show cutEquiv P (.seg ⟨s.1.1, 0⟩) = cutEquiv P (.seg s.1) from
        congrArg (fun y => cutEquiv P (.seg y)) he.symm]
    exact huc
  · exfalso
    let r : Point P.count := ⟨s.1.1, ⟨s.1.2.1 - 1, by omega⟩⟩
    have hr : r.place = s.1 := Place.ext_val rfl (Nat.succ_pred_eq_of_ne_zero hi)
    have he : pointGap hQ r = liftGap hQ s := Place.ext_val rfl (by
      show segOffset Q r.place + 0 = segOffset Q s.1 + s.2.1
      rw [hr, h0])
    rw [← he, hfalse r hsk] at hsc
    cases hsc

omit hs h in
/-- The marked tails of the side are those of the lifted one. -/
private theorem isMarkedTail_cutColour_iff (u : Fin (C.cut P).size) :
    Q.IsMarkedTail (cutColour hQ col) u ↔
      ∃ d, u = cutEquiv P (.seg ⟨d, 0⟩) ∧ (lift hQ).IsMarkedTail col d := by
  refine ⟨fun ⟨h₁, h₂, h₃⟩ => ?_, ?_⟩
  · obtain ⟨d, rfl, hd⟩ := exists_seg_zero_of_cutColour hfalse h₂ h₃
    exact ⟨d, rfl, by simpa [cutMark] using h₁, hd⟩
  · rintro ⟨d, rfl, h₁, h₂, h₃⟩
    exact ⟨(cut_mark P _).trans h₁, (cut_kind P _).trans h₂, (cutColour_seg_zero d).trans h₃⟩

omit hs in
/-- The side branches at one vertex at most. -/
private theorem vertexSetoid_of_isBranch_cutColour {u v : Fin (C.cut P).size}
    (hu : Q.IsBranch (cutColour hQ col) u) (hv : Q.IsBranch (cutColour hQ col) v) :
    (C.cut P).vertexSetoid u v := by
  classical
  let z : Fin C.size → Fin (C.cut P).size := fun d => cutEquiv P (.seg ⟨d, 0⟩)
  have hz : Injective z := fun d d' hd =>
    congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective hd))
  have hmarked := isMarkedTail_cutColour_iff hfalse
  have hbr : ∀ u, Q.IsBranch (cutColour hQ col) u → ∃ d, u = z d ∧ (lift hQ).IsBranch col d := by
    intro u hu
    obtain ⟨d, rfl, hd⟩ := (hmarked u).1 hu.1
    refine ⟨d, rfl, hd, hu.2.trans_eq (Nat.card_congr (Equiv.ofBijective
      (fun x : {x // (lift hQ).IsMarkedTail col x ∧ C.vertexSetoid d x} =>
        (⟨z x.1, (hmarked _).2 ⟨x.1, rfl, x.2.1⟩, vertexSetoid_seg_zero_iff.2 x.2.2⟩ :
          {u // Q.IsMarkedTail (cutColour hQ col) u ∧ (C.cut P).vertexSetoid (z d) u}))
      ⟨fun x x' hx => Subtype.ext (hz (congrArg Subtype.val hx)), fun w => ?_⟩).symm)⟩
    obtain ⟨x, hx, hxm⟩ := (hmarked _).1 w.2.1
    exact ⟨⟨x, hxm, vertexSetoid_seg_zero_iff.1 (hx ▸ w.2.2)⟩, Subtype.ext hx.symm⟩
  obtain ⟨d, rfl, hd⟩ := hbr u hu
  obtain ⟨d', rfl, hd'⟩ := hbr v hv
  exact vertexSetoid_seg_zero_iff.2 (h.branch_unique d d' hd hd')

/-- **A trivial side that holds no cut is a trivial side in the cut complex.** -/
theorem isTrivialSide_cutColour : Q.IsTrivialSide (cutColour hQ col) := by
  classical
  obtain ⟨hbQ, hbL⟩ := bijective_sideGaps hfalse
  let eQ := Equiv.ofBijective _ hbQ
  let eL := Equiv.ofBijective _ hbL
  let e : Q.sideGaps (cutColour hQ col) ≃ (lift hQ).sideGaps col := eQ.symm.trans eL
  have heq : ∀ s, e (eQ s) = eL s := fun s => congrArg eL (eQ.symm_apply_apply s)
  have hgapE : ∀ x y, Q.gapSetoid x.1 y.1 ↔ (lift hQ).gapSetoid (e x).1 (e y).1 := fun x y => by
    obtain ⟨s, rfl⟩ := eQ.surjective x
    obtain ⟨t, rfl⟩ := eQ.surjective y
    rw [heq, heq]
    exact gapSetoid_cutGap_iff hs hfalse s.2.1 t.2.1 t.2.2
  have hfaceE : ∀ x y, Q.faceSetoid x.1 y.1 ↔ (lift hQ).faceSetoid (e x).1 (e y).1 := fun x y => by
    obtain ⟨s, rfl⟩ := eQ.surjective x
    obtain ⟨t, rfl⟩ := eQ.surjective y
    rw [heq, heq]
    exact faceSetoid_cutGap_iff h hfalse s.2.1 s.2.2 t.2.1 t.2.2
  -- the vertices
  let z : Fin C.size → Fin (C.cut P).size := fun d => cutEquiv P (.seg ⟨d, 0⟩)
  have hz : Injective z := fun d d' hd =>
    congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective hd))
  have hzcol : ∀ d, cutColour hQ col ⟨z d, 0⟩ = col ⟨d, 0⟩ := cutColour_seg_zero
  let V : {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} ≃
      {u // (C.cut P).kind u = .lake ∧ cutColour hQ col ⟨u, 0⟩ = true} :=
    Equiv.ofBijective (fun d => ⟨z d.1, (cut_kind P _).trans d.2.1, (hzcol d.1).trans d.2.2⟩)
      ⟨fun d d' hd => Subtype.ext (hz (congrArg Subtype.val hd)), fun u => by
        obtain ⟨d, hd, hd'⟩ := exists_seg_zero_of_cutColour hfalse u.2.1 u.2.2
        exact ⟨⟨d, hd'⟩, Subtype.ext hd.symm⟩⟩
  have hmarked := isMarkedTail_cutColour_iff hfalse
  refine ⟨isColouring_cutColour h.isColouring hfalse, ⟨fun x y => ?_, ?_⟩,
    fun u v hu hv => ?_, fun A hA hev => ?_⟩
  · have hxy := h.isDiscSide.1 (e x) (e y)
    suffices ∀ a b, Relation.EqvGen (fun a b : (lift hQ).sideGaps col =>
          (lift hQ).gapSetoid a.1 b.1 ∨ (lift hQ).faceSetoid a.1 b.1) a b →
        Relation.EqvGen (fun a b : Q.sideGaps (cutColour hQ col) =>
          Q.gapSetoid a.1 b.1 ∨ Q.faceSetoid a.1 b.1) (e.symm a) (e.symm b) by
      simpa using this _ _ hxy
    intro a b hab
    induction hab with
    | rel a b hab =>
      refine Relation.EqvGen.rel _ _ ?_
      rw [hgapE, hfaceE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  · rw [Nat.card_congr (Quotient.congr e (ra := Q.gapSetoid.comap Subtype.val)
        (rb := (lift hQ).gapSetoid.comap Subtype.val) hgapE),
      Nat.card_congr (Quotient.congr e (ra := Q.faceSetoid.comap Subtype.val)
        (rb := (lift hQ).faceSetoid.comap Subtype.val) hfaceE),
      ← Nat.card_congr (Quotient.congr V (ra := C.vertexSetoid.comap Subtype.val)
        (rb := (C.cut P).vertexSetoid.comap Subtype.val)
        fun d d' => (vertexSetoid_seg_zero_iff (d := d.1) (e := d'.1)).symm)]
    exact h.isDiscSide.2
  · exact vertexSetoid_of_isBranch_cutColour h hfalse hu hv
  · have hA' : ∀ u ∈ A, ∃ d, u = z d := fun u hu => by
      obtain ⟨d, hd, -⟩ := (hmarked u).1 (hA u hu).1
      exact ⟨d, hd⟩
    have hset := h.no_circle (z ⁻¹' A) (fun d hd => ?_) fun d hd => ?_
    · refine Set.eq_empty_iff_forall_notMem.2 fun u hu => ?_
      obtain ⟨d, rfl⟩ := hA' u hu
      exact (Set.eq_empty_iff_forall_notMem.1 hset) d hu
    · obtain ⟨hm, hc0, w, hw, hwd, hg⟩ := hA (z d) hd
      obtain ⟨d', hd', hdm⟩ := (hmarked _).1 hm
      obtain rfl := hz hd'
      obtain ⟨d', rfl⟩ := hA' w hw
      have hdm' : (lift hQ).IsMarkedTail col d' := by
        obtain ⟨x, hx, hxm⟩ := (hmarked _).1 (hA _ hw).1
        rwa [hz hx]
      have hP0 : P.count d = 0 := by
        by_contra hne
        let r : Point P.count := ⟨d, ⟨0, Nat.pos_of_ne_zero hne⟩⟩
        have he : pointGap hQ r = (⟨d, 0⟩ : Place (lift hQ).count) := Place.ext_val rfl (by
          show segOffset Q r.place + 0 = 0
          rw [segOffset_succ (x := ⟨d, 0⟩) (y := r.place) rfl rfl, segOffset_zero,
            show segCount Q ⟨d, 0⟩ = 0 from hc0])
        have h3 := hdm.2.2
        rw [← he, hfalse r hdm.2.1] at h3
        cases h3
      refine ⟨hdm, ?_, d', hw, fun hx => hwd (congrArg z hx), ?_⟩
      · show liftCount Q d = 0
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
        rw [hi]
        exact hc0
      · have he : ∀ x : Fin C.size,
            liftGap hQ ⟨⟨x, 0⟩, 0⟩ = (⟨x, 0⟩ : Place (lift hQ).count) := fun x =>
          Place.ext_val rfl (by show segOffset Q _ + 0 = 0; rw [segOffset_zero])
        have := (gapSetoid_cutGap_iff hs hfalse (s := ⟨⟨d, 0⟩, 0⟩) (t := ⟨⟨d', 0⟩, 0⟩) hdm.2.1
          hdm'.2.1 (by rw [he]; exact hdm'.2.2)).1 hg
        rwa [he, he] at this
    · refine (Nat.card_congr (Equiv.ofBijective
        (fun x : {x // x ∈ z ⁻¹' A ∧ C.vertexSetoid d x} =>
          (⟨z x.1, x.2.1, vertexSetoid_seg_zero_iff.2 x.2.2⟩ :
            {u // u ∈ A ∧ (C.cut P).vertexSetoid (z d) u}))
        ⟨fun x x' hx => Subtype.ext (hz (congrArg Subtype.val hx)), fun w => ?_⟩)).symm ▸ hev _ hd
      obtain ⟨x, hx⟩ := hA' w.1 w.2.1
      exact ⟨⟨x, (hx ▸ w.2.1 : z x ∈ A), vertexSetoid_seg_zero_iff.1 (hx ▸ w.2.2)⟩,
        Subtype.ext hx.symm⟩

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
