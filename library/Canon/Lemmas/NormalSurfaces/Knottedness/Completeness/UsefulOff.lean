/-
Usefulness for the discs that avoid some darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.UsefulRestrict
import Canon.Lemmas.NormalSurfaces.Knottedness.Unglue

/-!
# Usefulness off a set of darts

A double has a product component between its two copies, which a purge drops. The discs that
matter for the stage after it have no points there, so usefulness is asked of them only. The discs
without points off a closed list of darts are those of the list, with the same trivial sides.

## Main definitions

* `PatternedComplex.IsUsefulOff`: the discs without points on a set have trivial boundary.

## Main results

* `PatternedComplex.IsClosedList.isUsefulOff`, `PatternedComplex.IsUsefulOff.restrict`.
* `PatternedComplex.IsUsefulOff.unglue_of_eq_empty`: ungluing no region.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- The discs without points on the darts given that cross the pattern at most three times have
trivial boundary. -/
def IsUsefulOff (C : PatternedComplex) (N : Finset (Fin C.size)) : Prop :=
  ∀ S : C.Pattern, S.IsDisc → S.crossings ≤ 3 → (∀ d ∈ N, S.count d = 0) → S.HasTrivialBoundary

/-- Patterns with the same numbers and, seen as numbers, the same arcs are equal. -/
private theorem eq_of_arc_val {S T : C.Pattern} (e : T.count = S.count)
    (ha : ∀ (x : Point T.count) (y : Point S.count), x.1 = y.1 → x.2.1 = y.2.1 →
      (T.arc x).1 = (S.arc y).1 ∧ (T.arc x).2.1 = (S.arc y).2.1) : T = S := by
  obtain ⟨count', _, _, _, arc', _, _, _, _, _⟩ := T
  obtain ⟨count, _, _, _, arc, _, _, _, _, _⟩ := S
  obtain rfl : count' = count := e
  obtain rfl : arc' = arc := Equiv.ext fun x =>
    Point.ext_val (ha x x rfl rfl).1 (ha x x rfl rfl).2
  rfl

namespace IsClosedList

variable {L : List (Fin C.size)} (h : C.IsClosedList L)
include h

/-- A pattern of the list whose extension is a disc is a disc. -/
theorem isDisc_of_extendPattern (Q : (C.restrict L h).Pattern)
    (hT : (h.extendPattern Q).IsDisc) : Q.IsDisc := by
  obtain ⟨hc, hχ, x, hx⟩ := hT
  obtain ⟨p, rfl⟩ := (h.extendEquiv Q).surjective x
  refine ⟨fun a b => (eqvGen_iff_of_saturated (h.extendPoint Q) (h.extendEquiv Q).injective
    (r := fun u v => v = Q.arc u ∨ v = Q.flipPoint u ∨ v = Q.gluePoint u)
    (fun u v huv => ?_) (fun u v huv => ?_) (fun u v huv => ?_) a b).1 (hc _ _), ?_, p, hx⟩
  · rcases huv with rfl | rfl | rfl
    exacts [.inl (h.arc_extendPoint Q u).symm, .inr (.inl (h.flipPoint_extendPoint Q u).symm),
      .inr (.inr (h.gluePoint_extendPoint Q u).symm)]
  · rcases huv with rfl | rfl | rfl
    exacts [⟨_, (h.arc_extendPoint Q u).symm, .inl rfl⟩,
      ⟨_, (h.flipPoint_extendPoint Q u).symm, .inr (.inl rfl)⟩,
      ⟨_, (h.gluePoint_extendPoint Q u).symm, .inr (.inr rfl)⟩]
  · obtain ⟨w, rfl⟩ := (h.extendEquiv Q).surjective u
    refine ⟨w, rfl, ?_⟩
    rw [h.extendEquiv_apply Q, h.arc_extendPoint, h.flipPoint_extendPoint,
      h.gluePoint_extendPoint] at huv
    exact huv.imp (fun e => (h.extendEquiv Q).injective e) fun e =>
      e.imp (fun e => (h.extendEquiv Q).injective e) fun e => (h.extendEquiv Q).injective e
  · rw [← hχ, Pattern.eulerChar, Pattern.eulerChar,
      numCircles_congr (h.extendEquiv Q) (a' := (h.extendPattern Q).flipPoint)
        (b' := (h.extendPattern Q).gluePoint) (fun x => (h.flipPoint_extendPoint Q x).symm)
        (fun x => (h.gluePoint_extendPoint Q x).symm),
      numCircles_congr (h.extendEquiv Q) (a' := (h.extendPattern Q).arc)
        (b' := (h.extendPattern Q).gluePoint) (fun x => (h.arc_extendPoint Q x).symm)
        (fun x => (h.gluePoint_extendPoint Q x).symm),
      numCircles_congr (h.extendEquiv Q) (a' := (h.extendPattern Q).arc)
        (b' := (h.extendPattern Q).flipPoint) (fun x => (h.arc_extendPoint Q x).symm)
        (fun x => (h.flipPoint_extendPoint Q x).symm)]
    rfl

/-- A pattern with all its points on the list extends one of the list. -/
theorem exists_extendPattern_eq (S : C.Pattern) (hS : ∀ d, d ∉ L → S.count d = 0) :
    ∃ Q : (C.restrict L h).Pattern, h.extendPattern Q = S := by
  let cnt : Fin (C.restrict L h).size → ℕ := fun i => S.count (L.get i)
  let out : Point cnt → Point S.count := fun p => ⟨L.get p.1, p.2⟩
  have hout : Function.Bijective out := by
    refine ⟨fun p q e => Point.ext_val (h.get_injective (congrArg Sigma.fst e))
      (congrArg (fun z : Point S.count => (z.2 : ℕ)) e), fun q => ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, L.get i = q.1 := List.mem_iff_get.1 (by
      by_contra hn
      have := q.2.2
      have := hS q.1 hn
      omega)
    exact ⟨⟨i, ⟨q.2.1, by
      show q.2.1 < S.count (L.get i)
      rw [hi]
      exact q.2.2⟩⟩, Point.ext_val hi rfl⟩
  let ι : Point cnt ≃ Point S.count := Equiv.ofBijective out hout
  have hplace : ∀ x : Place cnt, ∀ k, (succPlace S.count)^[k] ⟨L.get x.1, x.2⟩ =
      (fun z : Place cnt => (⟨L.get z.1, z.2⟩ : Place S.count)) ((succPlace cnt)^[k] x) := by
    intro x k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      generalize (succPlace cnt)^[k] x = z
      by_cases hz : z.2.1 < cnt z.1
      · rw [succPlace, dif_pos (show z.2.1 < S.count (L.get z.1) from hz), succPlace, dif_pos hz]
      · rw [succPlace, dif_neg (show ¬ z.2.1 < S.count (L.get z.1) from hz), succPlace, dif_neg hz]
        exact Place.ext_val (h.get_next z.1).symm rfl
  have hinj : Function.Injective fun z : Place cnt => (⟨L.get z.1, z.2⟩ : Place S.count) :=
    fun x y e => Place.ext_val (h.get_injective (congrArg Sigma.fst e))
      (congrArg (fun z : Place S.count => (z.2 : ℕ)) e)
  have hbetween : ∀ p q r : Point cnt,
      Between (out p).place (out q).place (out r).place ↔ Between p.place q.place r.place := by
    intro p q r
    simp only [Between, show ∀ p : Point cnt, (out p).place =
      (⟨L.get p.place.1, p.place.2⟩ : Place S.count) from fun _ => rfl, hplace, hinj.eq_iff, ne_eq]
  have hι : ∀ p, ι p = out p := fun _ => rfl
  have hsymm : ∀ p, out (ι.symm p) = p := fun p => ι.apply_symm_apply p
  have hcf : ∀ i, cnt ((C.restrict L h).flip i) = cnt i := fun i =>
    (congrArg S.count (get_restrict_flip h i)).trans (S.count_flip _)
  have hcg : ∀ i, cnt ((C.restrict L h).glue i) = cnt i := fun i =>
    (congrArg S.count (get_restrict_glue h i)).trans (S.count_glue _)
  have hglue : ∀ p : Point cnt, out (reversePoint (C := C.restrict L h) (C.restrict L h).glue
      (C.restrict L h).glue_glue hcg p) = S.gluePoint (out p) := by
    intro p
    have hg : L.get ((C.restrict L h).glue p.1) = C.glue (L.get p.1) := get_restrict_glue h p.1
    by_cases e : (C.restrict L h).glue p.1 = p.1
    · have e' : C.glue (L.get p.1) = L.get p.1 := hg.symm.trans (congrArg L.get e)
      rw [reversePoint_apply_of_eq e]
      exact (reversePoint_apply_of_eq e').symm
    · have e' : C.glue (L.get p.1) ≠ L.get p.1 := fun e'' =>
        e (h.get_injective (hg.trans e''))
      refine Point.ext_val ?_ ?_
      · show L.get (reversePoint (C := C.restrict L h) _ _ hcg p).1 = _
        rw [fst_reversePoint, hg]
        exact (S.fst_gluePoint (out p)).symm
      · show ((reversePoint (C := C.restrict L h) _ _ hcg p).2 : ℕ) = _
        rw [val_reversePoint _ hcg e]
        exact (val_reversePoint C.glue_glue S.count_glue (p := out p) e').symm
  let Q : (C.restrict L h).Pattern :=
    { count := cnt
      count_flip := hcf
      count_glue := hcg
      count_eq_zero_of_cap := fun i hi => S.count_eq_zero_of_cap _ hi
      arc := ι.symm.permCongr S.arc
      arc_arc := fun p => by simp [S.arc_arc]
      arc_ne := fun p e => S.arc_ne (ι p) (by simpa using congrArg ι e)
      sameRegion_arc := fun p => (h.sameRegion_iff _ _).2 (by
        have := S.sameRegion_arc (out p)
        rw [← hsymm (S.arc (out p))] at this
        exact this)
      between_arc := fun p q => by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, hι]
        rw [← hbetween, ← hbetween, hsymm, hsymm]
        exact S.between_arc (out p) (out q)
      arc_glue := fun p => by
        refine ι.injective ?_
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, hι, hglue, hsymm]
        exact S.arc_glue (out p) }
  refine ⟨Q, ?_⟩
  have hcount : h.extendCount Q = S.count := funext fun d => by
    by_cases hd : d ∈ L
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hd
      exact h.extendCount_get Q i
    · rw [extendCount, dif_neg hd, hS d hd]
  refine eq_of_arc_val hcount fun x y hd hi => ?_
  obtain ⟨p, rfl⟩ := (h.extendEquiv Q).surjective x
  obtain rfl : out p = y := Point.ext_val hd hi
  have e : S.arc (out p) = out (Q.arc p) := (hsymm _).symm
  rw [h.extendEquiv_apply Q, h.arc_extendPoint Q, e]
  exact ⟨rfl, rfl⟩

/-- A colouring on a list, spread to the complex by `false`, is a colouring. -/
private theorem isColouring_of_extendPlace {Q : (C.restrict L h).Pattern}
    {cQ : Place Q.count → Bool} (hc : Q.IsColouring cQ)
    {col : Place (h.extendPattern Q).count → Bool} (hcol : ∀ x, col (h.extendPlace Q x) = cQ x)
    (hoff : ∀ z, z.1 ∉ L → col z = false) : (h.extendPattern Q).IsColouring col := by
  have hpt : ∀ p : Point (h.extendPattern Q).count, ∃ q, h.extendPoint Q q = p :=
    (h.extendEquiv Q).surjective
  refine ⟨fun x y hxy => ?_, fun d hd => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hiff : x.1 ∈ L ↔ y.1 ∈ L := Iff.of_eq (Setoid.eqvGen_le
      (s := Setoid.ker fun w : Place (h.extendPattern Q).count => w.1 ∈ L) (by
        rintro u v (rfl | ⟨-, rfl⟩)
        · exact propext (h.flip_mem_iff u.1).symm
        · exact propext (h.glue_mem_iff u.1).symm) hxy)
    by_cases hx : x.1 ∈ L
    · obtain ⟨a, rfl⟩ := h.exists_extendPlace Q hx
      obtain ⟨b, rfl⟩ := h.exists_extendPlace Q (hiff.1 hx)
      rw [hcol, hcol]
      exact hc.segment a b ((h.gapSetoid_extendPlace_iff Q a b).1 hxy)
    · rw [hoff x hx, hoff y fun hy => hx (hiff.2 hy)]
  · by_cases hd' : d ∈ L
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hd'
      refine (congrArg col ?_).trans (((hcol _).trans (hc.corner i hd)).trans
        ((hcol _).symm.trans (congrArg col ?_)))
      · exact Place.ext_val (h.get_next i).symm rfl
      · exact Place.ext_val rfl (h.extendCount_get Q i).symm
    · have hn : C.next d ∉ L := fun hn => hd' ((h.flip_mem_iff d).1 (by
        rw [← C.rot_rot_rot (C.flip d), ← next_apply]
        exact h.rot_mem _ (h.rot_mem _ hn)))
      rw [hoff _ hn, hoff _ hd']
  · obtain ⟨q, rfl⟩ := hpt p
    exact (congrArg col (h.place_extendPoint Q q)).trans ((hcol _).trans ((hc.point q hp).trans
      ((congrArg (fun b => !b) (hcol _).symm).trans
        (congrArg (fun z => !col z) (Place.ext_val rfl rfl)))))
  · obtain ⟨q, rfl⟩ := hpt p
    rw [h.arc_extendPoint]
    exact (congrArg col (h.place_extendPoint Q (Q.arc q))).trans ((hcol _).trans
      ((hc.arc q hp).trans ((hcol _).symm.trans (congrArg col (Place.ext_val rfl rfl)))))

/-- A colour that is a disc on a list is one in the complex. -/
private theorem isDiscSide_of_extendPlace {Q : (C.restrict L h).Pattern}
    {cQ : Place Q.count → Bool} (ht : Q.IsDiscSide cQ)
    {col : Place (h.extendPattern Q).count → Bool} (hcol : ∀ x, col (h.extendPlace Q x) = cQ x)
    (hpos : ∀ z, col z = true → z.1 ∈ L) : (h.extendPattern Q).IsDiscSide col := by
  obtain ⟨hdisc, hcount⟩ := ht
  have htail : ∀ i : Fin (C.restrict L h).size,
      h.extendPlace Q ⟨i, 0⟩ = ⟨L.get i, 0⟩ := fun i => Place.ext_val rfl rfl
  have hget : ∀ d, col ⟨d, 0⟩ = true → ∃ i, L.get i = d := fun d hd =>
    List.mem_iff_get.1 (hpos _ hd)
  let e : Q.sideGaps cQ ≃ (h.extendPattern Q).sideGaps col :=
    Equiv.ofBijective (fun x => ⟨h.extendPlace Q x.1, x.2.1, (hcol x.1).trans x.2.2⟩)
      ⟨fun _ _ hxy => Subtype.ext (h.extendPlace_injective Q (congrArg Subtype.val hxy)),
        fun z => by
          obtain ⟨x, hx⟩ := h.exists_extendPlace Q (hpos z.1 z.2.2)
          have hz := z.2
          rw [← hx, hcol] at hz
          exact ⟨⟨x, hz⟩, Subtype.ext hx⟩⟩
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    refine (eqvGen_iff_of_saturated e e.injective (fun a b hab => ?_) (fun a v hav => ?_)
      (fun u b hub => ?_) a b).2 (hdisc a b)
    · exact hab.imp (h.gapSetoid_extendPlace_iff Q _ _).2 (h.faceSetoid_extendPlace_iff Q _ _).2
    · obtain ⟨b, rfl⟩ := e.surjective v
      exact ⟨b, rfl, hav.imp (h.gapSetoid_extendPlace_iff Q _ _).1
        (h.faceSetoid_extendPlace_iff Q _ _).1⟩
    · obtain ⟨a, rfl⟩ := e.surjective u
      exact ⟨a, rfl, hub.imp (h.gapSetoid_extendPlace_iff Q _ _).1
        (h.faceSetoid_extendPlace_iff Q _ _).1⟩
  · let eV : {i // (C.restrict L h).kind i = .lake ∧ cQ ⟨i, 0⟩ = true} ≃
        {d // C.kind d = .lake ∧ col ⟨d, 0⟩ = true} :=
      Equiv.ofBijective
        (fun i => ⟨L.get i.1, i.2.1, htail i.1 ▸ (hcol _).trans i.2.2⟩)
        ⟨fun _ _ hij => Subtype.ext (h.get_injective (congrArg Subtype.val hij)), fun d => by
          obtain ⟨i, hi⟩ := hget d.1 d.2.2
          have hd : C.kind (L.get i) = .lake ∧ col ⟨L.get i, 0⟩ = true := hi ▸ d.2
          exact ⟨⟨i, hd.1, (hcol _).symm.trans ((congrArg col (htail i)).trans hd.2)⟩,
            Subtype.ext hi⟩⟩
    have ev := Nat.card_congr (Quotient.congr
      (ra := (C.restrict L h).vertexSetoid.comap Subtype.val)
      (rb := C.vertexSetoid.comap Subtype.val) eV fun i j => (h.vertexSetoid_get_iff i.1 j.1).symm)
    have eg := Nat.card_congr (Quotient.congr (ra := Q.gapSetoid.comap Subtype.val)
      (rb := (h.extendPattern Q).gapSetoid.comap Subtype.val) e
      fun a b => (h.gapSetoid_extendPlace_iff Q a.1 b.1).symm)
    have ef := Nat.card_congr (Quotient.congr (ra := Q.faceSetoid.comap Subtype.val)
      (rb := (h.extendPattern Q).faceSetoid.comap Subtype.val) e
      fun a b => (h.faceSetoid_extendPlace_iff Q a.1 b.1).symm)
    omega

/-- **A trivial side on a list is one of the complex.** -/
theorem hasTrivialBoundary_extendPattern {Q : (C.restrict L h).Pattern}
    (ht : Q.HasTrivialBoundary) : (h.extendPattern Q).HasTrivialBoundary := by
  classical
  obtain ⟨cQ, ht⟩ := ht
  have hc := ht.isColouring
  let place : (z : Place (h.extendPattern Q).count) → z.1 ∈ L → Place Q.count := fun z hz =>
    Classical.choose (h.exists_extendPlace Q hz)
  have hplace : ∀ z hz, h.extendPlace Q (place z hz) = z := fun z hz =>
    Classical.choose_spec (h.exists_extendPlace Q hz)
  let col : Place (h.extendPattern Q).count → Bool := fun z =>
    if hz : z.1 ∈ L then cQ (place z hz) else false
  have hcol : ∀ x, col (h.extendPlace Q x) = cQ x := fun x => by
    show dite _ _ _ = _
    have hx : (h.extendPlace Q x).1 ∈ L := List.get_mem L x.1
    rw [dif_pos hx]
    exact congrArg cQ (h.extendPlace_injective Q (hplace _ hx))
  have hoff : ∀ z, z.1 ∉ L → col z = false := fun z hz => dif_neg hz
  have hpos : ∀ z, col z = true → z.1 ∈ L := fun z hz =>
    by_contra fun hn => by simp [hoff z hn] at hz
  have htail : ∀ i : Fin (C.restrict L h).size,
      h.extendPlace Q ⟨i, 0⟩ = ⟨L.get i, 0⟩ := fun i => Place.ext_val rfl rfl
  have hpt : ∀ p : Point (h.extendPattern Q).count, ∃ q, h.extendPoint Q q = p :=
    (h.extendEquiv Q).surjective
  have hmark : ∀ i, Q.IsMarkedTail cQ i ↔ (h.extendPattern Q).IsMarkedTail col (L.get i) :=
    fun i => by
      refine and_congr_right' (and_congr_right' ?_)
      rw [← hcol, htail]
      rfl
  have hget : ∀ d, col ⟨d, 0⟩ = true → ∃ i, L.get i = d := fun d hd =>
    List.mem_iff_get.1 (hpos _ hd)
  refine ⟨col, h.isColouring_of_extendPlace hc hcol hoff,
    h.isDiscSide_of_extendPlace ht.isDiscSide hcol hpos, fun d d' hd hd' => ?_,
    fun A hA heven => ?_⟩
  · obtain ⟨i, rfl⟩ := hget d hd.1.2.2
    obtain ⟨j, rfl⟩ := hget d' hd'.1.2.2
    have hbr : ∀ k, (h.extendPattern Q).IsBranch col (L.get k) → Q.IsBranch cQ k := by
      intro k hk
      refine ⟨(hmark k).2 hk.1, hk.2.trans (Nat.card_le_card_of_surjective
        (fun m : {m // Q.IsMarkedTail cQ m ∧ (C.restrict L h).vertexSetoid k m} =>
          (⟨L.get m.1, (hmark _).1 m.2.1, (h.vertexSetoid_get_iff _ _).2 m.2.2⟩ :
            {d // (h.extendPattern Q).IsMarkedTail col d ∧ C.vertexSetoid (L.get k) d})) ?_)⟩
      rintro ⟨z, hz, hv⟩
      obtain ⟨m, rfl⟩ := hget z hz.2.2
      exact ⟨⟨m, (hmark m).2 hz, (h.vertexSetoid_get_iff _ _).1 hv⟩, rfl⟩
    exact (h.vertexSetoid_get_iff i j).2 (ht.branch_unique i j (hbr i hd) (hbr j hd'))
  · have hAL : ∀ d ∈ A, ∃ i, L.get i = d := fun d hd => hget d (hA d hd).1.2.2
    have himg := ht.no_circle (L.get ⁻¹' A) (fun i hi => ?_) fun i hi => ?_
    · refine Set.eq_empty_iff_forall_notMem.2 fun d hd => ?_
      obtain ⟨i, rfl⟩ := hAL d hd
      exact Set.eq_empty_iff_forall_notMem.1 himg i hd
    · obtain ⟨h1, h2, z, hz, hne, hg⟩ := hA _ hi
      obtain ⟨j, rfl⟩ := hAL z hz
      refine ⟨(hmark i).2 h1, (h.extendCount_get Q i).symm.trans h2, j, hz,
        fun e' => hne (congrArg L.get e'), (h.gapSetoid_extendPlace_iff Q _ _).1 ?_⟩
      exact (Iff.of_eq (congrArg₂ (fun a b => (h.extendPattern Q).gapSetoid a b) (htail i)
        (htail j))).2 hg
    · refine (Nat.card_congr (Equiv.ofBijective
        (fun k : {j // j ∈ L.get ⁻¹' A ∧ (C.restrict L h).vertexSetoid i j} =>
          (⟨L.get k.1, k.2.1, (h.vertexSetoid_get_iff _ _).2 k.2.2⟩ :
            {d // d ∈ A ∧ C.vertexSetoid (L.get i) d}))
        ⟨fun _ _ hkl => Subtype.ext (h.get_injective (congrArg Subtype.val hkl)), fun d => by
          obtain ⟨hd, hv⟩ := d.2
          obtain ⟨j, hj⟩ := hAL _ hd
          refine ⟨⟨j, ?_, (h.vertexSetoid_get_iff _ _).1 (hj.symm ▸ hv)⟩, Subtype.ext hj⟩
          exact Set.mem_preimage.2 (hj.symm ▸ hd)⟩)).symm ▸ heven _ hi

/-- **A complex useful on a closed list is useful off the other darts.** -/
theorem isUsefulOff {N : Finset (Fin C.size)} (hN : ∀ d, d ∉ L → d ∈ N)
    (hu : (C.restrict L h).IsUseful) : C.IsUsefulOff N := by
  intro S hS hcr hoff
  obtain ⟨Q, rfl⟩ := h.exists_extendPattern_eq S fun d hd => hoff d (hN d hd)
  refine h.hasTrivialBoundary_extendPattern (hu Q (h.isDisc_of_extendPattern Q hS) ?_)
  rwa [h.crossings_extendPattern] at hcr

end IsClosedList

/-- **Usefulness off some darts passes to closed lists without them.** -/
theorem IsUsefulOff.restrict {N : Finset (Fin C.size)} (hC : C.IsUsefulOff N)
    {L : List (Fin C.size)} (h : C.IsClosedList L) (hLN : ∀ d ∈ L, d ∉ N) :
    (C.restrict L h).IsUseful := fun Q hQ hx => by
  obtain ⟨col, ht⟩ := hC (h.extendPattern Q) (h.isDisc_extendPattern Q hQ)
    (by rw [h.crossings_extendPattern]; exact hx)
    fun d hd => by_contra fun hne => hLN d (h.mem_of_extendCount Q hne) hd
  exact ⟨_, h.isTrivialSide_of_extendPattern Q hQ ht⟩

/-- **Ungluing no region keeps usefulness off some darts.** -/
theorem IsUsefulOff.unglue_of_eq_empty {W : Finset (Fin C.size)} (hW : C.IsUngluable W)
    (he : W = ∅) {N : Finset (Fin C.size)} (h : C.IsUsefulOff N) :
    (C.unglue hW).IsUsefulOff N := by
  subst he
  have e : C.unglue hW = C := table_injective <| congrArg List.ofFn <| funext
    fun (d : Fin C.size) => by
    have hm : (C.unglue hW).mark d = C.mark d := by
      rw [Bool.eq_iff_iff, mark_unglue]
      exact ⟨fun h => h.elim id (by rintro ⟨x, y, -, -, hx, -⟩; simp at hx), .inl⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ hm)))
    · exact congrArg RegionKind.code (by simp [unglue, unglueKind])
    · show (hW.keptGlue d : ℕ) = C.glue d
      rw [hW.keptGlue_apply, if_neg (Finset.notMem_empty d)]
  have key : ∀ (C' : PatternedComplex), C' = C → ∀ N' : Finset (Fin C'.size), HEq N N' →
      C'.IsUsefulOff N' := by
    rintro _ rfl N' hN
    exact eq_of_heq hN ▸ h
  exact key _ e _ HEq.rfl

end NormalSurfaces.Knottedness.PatternedComplex
