/-
The outer chain of a band disc with the quads over its frontier unglued.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.RimPath
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafChain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Marks

/-!
# The outer chain of a band disc

A corner of the upper copy of a band disc has two ends, crossed oppositely, and in the complex
with the quads unglued the segments that rise from them are two sides of one edge. The frontier is
one path, so the quads make one chain: it is closed exactly when the disc has no arc in the lakes.

## Main results

* `PatternedComplex.Pattern.IsBallRim.exists_cornerMate`,
  `PatternedComplex.Pattern.IsBallRim.boundaryMate_seg_upperGap`: the two ends of a corner and
  the mates of their rising segments.
* `PatternedComplex.Pattern.IsBallRim.exists_frontier_of_isRim`: a corner on the rim has an end
  on the frontier.
* `PatternedComplex.Pattern.IsBallRim.exists_rimChain`: the quads are an outer chain.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

/-- The walk of a second involution from one of its fixed points stays on the sign opposite to
that point and ends at another fixed point. -/
private theorem signedWalk_from {E : Type*} [Finite E] {a b : Perm E} (σ : E → Bool)
    (ha : ∀ z, a (a z) = z) (haσ : ∀ z, σ (a z) = !σ z) (hbσ : ∀ z, b z ≠ z → σ (b z) = !σ z)
    (c : Perm E) (x : E) (hc : ∀ z, c (c z) = z) (hx : c x = x)
    (hmove : ∀ z, c z ≠ z → c z = b z) (hcls : ∀ z, circleSetoid a c x z) :
    ∃ (l : List E) (v w : E), l.Nodup ∧ (∀ z, z ∈ l ↔ σ z = !σ x) ∧
      (∀ p ∈ l.zip l.tail, b p.1 = a p.2) ∧ l.head? = some v ∧ l.getLast? = some w ∧
      a v = x ∧ c w = w ∧ w ≠ x := by
  have haf : ∀ z, a z ≠ z := fun z e => by simpa [e] using haσ z
  obtain ⟨l, hnd, hcover, hsteps, hhead, hlast⟩ := exists_walk ha haf hc hx
  have hstep : ∀ p ∈ l.zip l.tail, b p.1 = a p.2 ∧ b p.1 ≠ p.1 := fun p hp => by
    obtain ⟨e, hne⟩ := hsteps p hp
    rw [hmove _ hne] at e hne
    exact ⟨e, hne⟩
  have hσ : ∀ i, ∀ hi : i < l.length, σ l[i] = !σ x := fun i => by
    induction i with
    | zero =>
      intro hi
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some_inj] at hhead
      rw [hhead, haσ]
    | succ i ih =>
      intro hi
      obtain ⟨e, hne⟩ := hstep (l[i], l[i + 1]) (List.mem_iff_getElem.2
        ⟨i, by simp only [List.length_zip, List.length_tail]; omega, by simp⟩)
      have := hbσ _ hne
      rw [e, haσ, ih (by omega)] at this
      simpa using this
  have hmem : ∀ z ∈ l, σ z = !σ x := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hz
    exact hσ i hi
  obtain ⟨w, hw⟩ : ∃ w, l.getLast? = some w := by
    cases hl : l.getLast? with
    | none => simp [List.getLast?_eq_none_iff.1 hl] at hhead
    | some w => exact ⟨w, rfl⟩
  refine ⟨l, a x, w, (List.nodup_append.1 hnd).1, fun z => ⟨hmem z, fun hz => ?_⟩,
    fun p hp => (hstep p hp).1, hhead, hw, ha x, hlast w hw⟩
  exact ((hcover z).2 (hcls z)).resolve_right fun hm => by
    simpa [haσ, hz] using hmem _ hm

/-- **One signed walk through all**: if two involutions, the first fixed point free, change a sign
where they move and make one class, then the members of negative sign are one run, closed when
the second has no fixed point and else from the one fixed point to the other. -/
private theorem exists_signedWalk {E : Type*} [Finite E] [Nonempty E] {a b : Perm E}
    (σ : E → Bool) (ha : ∀ z, a (a z) = z) (hb : ∀ z, b (b z) = z)
    (haσ : ∀ z, σ (a z) = !σ z) (hbσ : ∀ z, b z ≠ z → σ (b z) = !σ z)
    (hall : ∀ z w, circleSetoid a b z w) :
    ∃ (l : List E) (closed : Bool), l ≠ [] ∧ l.Nodup ∧ (∀ z, z ∈ l ↔ σ z = false) ∧
      (∀ p ∈ l.zip l.tail, b p.1 = a p.2) ∧ (closed = true ↔ ∀ z, b z ≠ z) ∧
      ∀ v ∈ l.head?, ∀ w ∈ l.getLast?, if closed then b w = a v
        else a v ≠ w ∧ ∀ z, b z = z ↔ (z = a v ∨ z = w) := by
  classical
  have haf : ∀ z, a z ≠ z := fun z e => by simpa [e] using haσ z
  have hwalk := signedWalk_from σ ha haσ hbσ
  obtain ⟨x₀, hx₀⟩ : ∃ x, σ x = true := by
    by_cases h₀ : σ (Classical.arbitrary E) = true
    · exact ⟨_, h₀⟩
    · exact ⟨a (Classical.arbitrary E), by rw [haσ]; simpa using h₀⟩
  by_cases hopen : ∃ z, b z = z
  · obtain ⟨z₀, hz₀⟩ := hopen
    obtain ⟨x, hx, hxσ⟩ : ∃ x, b x = x ∧ σ x = true := by
      by_cases h₀ : σ z₀ = true
      · exact ⟨z₀, hz₀, h₀⟩
      obtain ⟨l, -, w, -, hmem, -, -, hl, -, hw, -⟩ := hwalk b z₀ hb hz₀ (fun _ _ => rfl) (hall _)
      exact ⟨w, hw, by simpa [h₀] using (hmem w).1 (List.mem_of_getLast? hl)⟩
    obtain ⟨l, v, w, hnd, hmem, hsteps, hhead, hlast, hv, hw, hwx⟩ :=
      hwalk b x hb hx (fun _ _ => rfl) (hall x)
    refine ⟨l, false, fun e => by simp [e] at hhead, hnd, fun z => by simp [hmem, hxσ], hsteps,
      iff_of_false (by simp) fun hf => hf x hx, fun v' hv' w' hw' => ?_⟩
    obtain rfl : v = v' := Option.some.inj (hhead.symm.trans hv')
    obtain rfl : w = w' := Option.some.inj (hlast.symm.trans hw')
    rw [if_neg (by simp), hv]
    refine ⟨hwx.symm, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · exact or_iff_not_imp_left.2 fun hzx => (existsUnique_other_fixed ha haf hb hx).unique
        ⟨hzx, hz, hall x z⟩ ⟨hwx, hw, hall x w⟩
    · rintro (rfl | rfl)
      exacts [hx, hw]
  · simp only [not_exists] at hopen
    let f : E → E := fun z => if z = x₀ ∨ z = b x₀ then z else b z
    have hf : Function.Involutive f := fun z => by
      by_cases hz : z = x₀ ∨ z = b x₀
      · simp [f, hz]
      · have hz' : ¬ (b z = x₀ ∨ b z = b x₀) := by
          rintro (e | e)
          exacts [hz (Or.inr (by rw [← e, hb])), hz (Or.inl (b.injective e))]
        simp only [f, if_neg hz, if_neg hz', hb]
    let c : Perm E := hf.toPerm f
    have hx : c x₀ = x₀ := by simp [c, f]
    have hfix : ∀ z, c z = z → z = x₀ ∨ z = b x₀ := fun z hz => by
      by_contra hn
      exact hopen z (by simpa [c, f, hn] using hz)
    have hmove : ∀ z, c z ≠ z → c z = b z := fun z hz => by
      by_cases hz' : z = x₀ ∨ z = b x₀
      · exact absurd (by simp [c, f, hz']) hz
      · simp [c, f, hz']
    have hxy : circleSetoid a c x₀ (b x₀) := by
      obtain ⟨z, ⟨hne, hz, hc⟩, -⟩ := existsUnique_other_fixed (b := c) ha haf hf hx
      exact (hfix z hz).resolve_left hne ▸ hc
    have hle : circleSetoid a b ≤ circleSetoid a c :=
      circleSetoid_le (circleSetoid_left a c) fun z => by
        by_cases hz : z = x₀ ∨ z = b x₀
        · rcases hz with rfl | rfl
          · exact hxy
          · rw [hb]
            exact Setoid.symm' _ hxy
        · have e := circleSetoid_right a c z
          rwa [show c z = b z by simp [c, f, hz]] at e
    obtain ⟨l, v, w, hnd, hmem, hsteps, hhead, hlast, hv, hw, hwx⟩ :=
      hwalk c x₀ hf hx hmove fun z => hle (hall x₀ z)
    refine ⟨l, true, fun e => by simp [e] at hhead, hnd, fun z => by simp [hmem, hx₀], hsteps,
      iff_of_true rfl hopen, fun v' hv' w' hw' => ?_⟩
    obtain rfl : v = v' := Option.some.inj (hhead.symm.trans hv')
    obtain rfl : w = w' := Option.some.inj (hlast.symm.trans hw')
    rw [if_pos rfl, (hfix w hw).resolve_left hwx, hb, hv]

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- Across a segment rising from the disc lies the one rising from the next side kept. -/
private theorem glue_seg_upperGap {p : Point P.count} (hp : A p) :
    ((C.cut P).unglue h.isUngluable_rimRegions).glue (cutEquiv P (.seg (P.upperGap s p))) =
      cutEquiv P (.seg (P.upperGap s
        (P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) p))) := by
  rw [glue_unglue]
  by_cases hf : P.IsFrontier A p
  · rw [if_pos ((h.seg_upperGap_mem_rimRegions_iff hp).2 hf), pieceGlue,
      if_neg fun e => hf.2 e.2]
  · have hg : A (P.gluePoint p) := not_not.1 fun e => hf ⟨hp, e⟩
    rw [if_neg (mt (h.seg_upperGap_mem_rimRegions_iff hp).1 hf), pieceGlue, if_pos ⟨hp, hg⟩,
      cut_glue]
    by_cases hk : C.kind p.1 = .glued
    · rw [cutGlue, if_pos (by rw [kind_upperGap, hk]), upperGap_gluePoint h.coorient hk]
      rfl
    · rw [cutGlue, if_neg (by rwa [kind_upperGap]), P.gluePoint_eq_self hk]

/-- **A corner has two ends**, crossed oppositely, and their rising segments are mates. -/
theorem exists_cornerMate {x : Point P.count} (hx : P.IsCornerEnd A x) :
    ∃ y, P.IsCornerEnd A y ∧ y ≠ x ∧ P.rimCornerSetoid A x y ∧ s y = !s x ∧
      ((C.cut P).unglue h.isUngluable_rimRegions).boundaryMate
        (cutEquiv P (.seg (P.upperGap s x))) = cutEquiv P (.seg (P.upperGap s y)) ∧
      ∀ u, P.IsCornerEnd A u → P.rimCornerSetoid A x u → u = x ∨ u = y := by
  classical
  set I := fun q => A q ∧ A (P.gluePoint q)
  set X := (C.cut P).unglue h.isUngluable_rimRegions
  let g := h.disc.isCutBandDisc.gluePerm
  have hfixed : ∀ u, P.IsCornerEnd A u → g u = u := fun u hu =>
    (pieceGlue_eq_self_iff hu.1).2 hu
  have hflip : ∀ u, X.flip (cutEquiv P (.seg (P.upperGap s u))) =
      cutEquiv P (.seg (P.upperGap s (P.flipPoint u))) := fun u => by
    rw [upperGap_flipPoint h.coorient]
    exact cut_flip P _
  have hA : ∀ u, P.rimCornerSetoid A x u → A u := fun u hu =>
    Eq.mp ((circleSetoid_le (r := Setoid.ker A) (fun q => propext (h.disc.flip q).symm)
      fun q => propext (h.disc.isCutBandDisc.gluePerm_mem_iff q).symm) hu) hx.1
  have hd : X.glue (cutEquiv P (.seg (P.upperGap s x))) = cutEquiv P (.seg (P.upperGap s x)) := by
    rw [h.glue_seg_upperGap hx.1, show P.pieceGlue I x = x from hfixed x hx]
  obtain ⟨_, ⟨p, hp, hps, rfl⟩, hmate⟩ := exists_apply_eq_chainEnd X.flip_flip X.flip_ne
    X.glue_glue hd
    (P := fun d => ∃ p, P.rimCornerSetoid A x p ∧ s p = s x ∧
      d = cutEquiv P (.seg (P.upperGap s p)))
    ⟨x, Setoid.refl' _ _, rfl, rfl⟩ (by
      rintro _ ⟨p, hp, hps, rfl⟩ hne
      have hfp : P.rimCornerSetoid A x (P.flipPoint p) :=
        Setoid.trans' _ hp (circleSetoid_left _ _ _)
      have hgl := h.glue_seg_upperGap (hA _ hfp)
      rw [hflip] at hne ⊢
      rw [hgl] at hne ⊢
      refine ⟨_, Setoid.trans' _ hfp (circleSetoid_right _ _ _), ?_, rfl⟩
      by_cases hI : I (P.flipPoint p)
      · rw [show P.pieceGlue I (P.flipPoint p) = P.gluePoint (P.flipPoint p) from if_pos hI]
          at hne ⊢
        by_cases hk : C.kind (P.flipPoint p).1 = .glued
        · rw [h.coorient.glue _ hk, h.coorient.flip, hps, Bool.not_not]
        · exact absurd (by rw [P.gluePoint_eq_self hk]) hne
      · exact absurd (by rw [show P.pieceGlue I (P.flipPoint p) = _ from if_neg hI]) hne)
  have hy : P.rimCornerSetoid A x (P.flipPoint p) :=
    Setoid.trans' _ hp (circleSetoid_left _ _ _)
  rw [hflip] at hmate
  have hyA := hA _ hy
  have hyfix : X.glue (cutEquiv P (.seg (P.upperGap s (P.flipPoint p)))) =
      cutEquiv P (.seg (P.upperGap s (P.flipPoint p))) := by
    rw [hmate]
    exact apply_chainEnd X.flip_flip X.flip_ne X.glue_glue hd
  have hyend : P.IsCornerEnd A (P.flipPoint p) := by
    refine ⟨hyA, or_iff_not_imp_right.2 fun hf => ?_⟩
    have hI : I (P.flipPoint p) := ⟨hyA, not_not.1 fun e => hf ⟨hyA, e⟩⟩
    rw [h.glue_seg_upperGap hyA,
      show P.pieceGlue I (P.flipPoint p) = P.gluePoint (P.flipPoint p) from if_pos hI] at hyfix
    cases hk : C.kind (P.flipPoint p).1 with
    | lake => rfl
    | glued =>
      have := congrArg Sigma.fst (CutDart.seg.inj ((cutEquiv P).injective hyfix))
      rw [fst_upperGap, fst_upperGap, fst_gluePoint] at this
      exact absurd this ((C.glue_ne_iff _).2 hk)
    | cap =>
      have := P.count_eq_zero_of_cap _ hk
      have := (P.flipPoint p).2.2
      omega
  have hys : s (P.flipPoint p) = !s x := by rw [h.coorient.flip, hps]
  have hne : P.flipPoint p ≠ x := fun e => by simp [e] at hys
  refine ⟨_, hyend, hne, hy, hys, hmate.symm, fun u hu hxu => or_iff_not_imp_left.2 fun hux => ?_⟩
  exact (existsUnique_other_fixed (a := P.flipPoint) (b := g) P.flipPoint_flipPoint P.flipPoint_ne
    h.disc.isCutBandDisc.pieceGlue_pieceGlue (hfixed x hx)).unique
      ⟨hux, hfixed u hu, hxu⟩ ⟨hne, hfixed _ hyend, hy⟩

/-- **The two ends of a corner rise along one edge**: their segments are mates in the boundary. -/
theorem boundaryMate_seg_upperGap {x y : Point P.count} (hx : P.IsCornerEnd A x)
    (hy : P.IsCornerEnd A y) (hxy : P.rimCornerSetoid A x y) (hne : y ≠ x) :
    ((C.cut P).unglue h.isUngluable_rimRegions).boundaryMate
      (cutEquiv P (.seg (P.upperGap s x))) = cutEquiv P (.seg (P.upperGap s y)) := by
  obtain ⟨z, -, -, -, -, hmate, honly⟩ := h.exists_cornerMate hx
  rw [(honly y hy hxy).resolve_left hne, hmate]

/-- **A corner at a point of the rim reaches the frontier.** -/
theorem exists_frontier_of_isRim {x : Point P.count} (hA : A x) (hr : P.IsRim A x) :
    ∃ y, P.IsFrontier A y ∧ P.rimCornerSetoid A x y := by
  by_contra hno
  let S : Point P.count → Prop := fun u => A u ∧ P.rimCornerSetoid A x u
  have hf : ∀ u, S u → S (P.flipPoint u) := fun u ⟨hu, e⟩ =>
    ⟨(h.disc.flip u).2 hu, Setoid.trans' _ e (circleSetoid_left _ _ u)⟩
  have hg : ∀ u, S u → S (P.gluePoint u) := fun u ⟨hu, e⟩ => by
    have hgu : A (P.gluePoint u) := not_not.1 fun e' => hno ⟨u, ⟨hu, e'⟩, e⟩
    have := circleSetoid_right P.flipPoint (P.pieceGlue fun q => A q ∧ A (P.gluePoint q)) u
    rw [show P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) u = P.gluePoint u from
      if_pos ⟨hu, hgu⟩] at this
    exact ⟨hgu, Setoid.trans' _ e this⟩
  have hle : circleSetoid P.flipPoint P.gluePoint ≤ Setoid.ker S :=
    circleSetoid_le (fun u => propext ⟨hf u, fun e => P.flipPoint_flipPoint u ▸ hf _ e⟩)
      fun u => propext ⟨hg u, fun e => P.gluePoint_gluePoint u ▸ hg _ e⟩
  obtain ⟨-, q, hq, hn⟩ := hr
  exact hn (Eq.mp (hle hq) ⟨hA, Setoid.refl' _ x⟩).1

/-- **The frontier is one class**: the other end of a side and the other frontier end at a corner
join all frontier ends. -/
private theorem circleSetoid_frontier {a b : Perm {p // P.IsFrontier A p}}
    (ha : ∀ z, (a z).1 = P.arc z.1)
    (hb : ∀ z w, P.rimCornerSetoid A z.1 w.1 → w = z ∨ w = b z)
    (z₀ w₀ : {p // P.IsFrontier A p}) : circleSetoid a b z₀ w₀ := by
  let I : Point P.count → Prop := fun q => A q ∧ A (P.gluePoint q)
  let E := {p // P.IsFrontier A p}
  let T : Point P.count → Prop := fun u =>
    ∃ z, circleSetoid a b z₀ z ∧ P.rimCornerSetoid A z.1 u
  have hfront : ∀ w : E, T w.1 ↔ circleSetoid a b z₀ w := fun w => by
    refine ⟨fun ⟨z, hz, hzw⟩ => ?_, fun hw => ⟨w, hw, Setoid.refl' _ _⟩⟩
    rcases hb z w hzw with rfl | rfl
    · exact hz
    · exact Setoid.trans' _ hz (circleSetoid_right a b z)
  have hcorner : ∀ u v, P.rimCornerSetoid A u v → (T u ↔ T v) := fun u v huv =>
    ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, Setoid.trans' _ e huv⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, Setoid.trans' _ e (Setoid.symm' _ huv)⟩⟩
  have key : ∀ u v, Relation.EqvGen (P.IsRimStep A I) u v → (T u ↔ T v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, -, rfl | ⟨hI, rfl⟩ | ⟨hI, -, rfl⟩⟩ := huv
      · exact hcorner _ _ (circleSetoid_left _ _ u)
      · have hf : P.IsFrontier A u := ⟨hu, fun e => hI ⟨hu, e⟩⟩
        have hstep := circleSetoid_left a b (⟨u, hf⟩ : E)
        rw [hfront ⟨u, hf⟩, ← ha ⟨u, hf⟩, hfront]
        exact ⟨fun e => Setoid.trans' _ e hstep,
          fun e => Setoid.trans' _ e (Setoid.symm' _ hstep)⟩
      · refine hcorner _ _ ?_
        have := circleSetoid_right P.flipPoint (P.pieceGlue I) u
        rwa [show P.pieceGlue I u = P.gluePoint u from if_pos hI] at this
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hpath := h.disc.isCutBandDisc.eqvGen_rimStep (p := z₀.1) (q := w₀.1)
    ⟨z₀.2.1, fun e => z₀.2.2 e.2⟩ ⟨w₀.2.1, fun e => w₀.2.2 e.2⟩
  exact (hfront w₀).1 ((key _ _ hpath).1 ((hfront z₀).2 (Setoid.refl' _ _)))

/-- **The darts of different quads differ**, and those of one quad. -/
private theorem nodup_flatMap_quadDarts {l : List (Point P.count)} (hnd : l.Nodup)
    (hl : ∀ p ∈ l, P.IsFrontier A p ∧ s p = false) :
    ((l.map fun p => cutEquiv P (.along p)).flatMap fun o =>
      [o, (C.cut P).next o, (C.cut P).next ((C.cut P).next o),
        (C.cut P).next ((C.cut P).next ((C.cut P).next o))]).Nodup := by
  rw [List.flatMap_map, List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨hf, hd⟩ := hl p hp
    obtain ⟨q, hq, -, e₁, e₂, e₃, -⟩ := h.cutNext_quad hf hd
    have hne₁ : P.upperGap s (P.arc p) ≠ P.upperGap s p := fun e => P.arc_ne p <|
      h.disc.apart _ _ hf.isRim ((h.disc.arc _).2 hf.1) e.symm
    have hne₂ : p ≠ q := fun e => by
      rw [e, hq] at hd
      cases hd
    simp only [cut_next, e₁, e₂, e₃]
    simp [hne₁, hne₂]
  · refine List.pairwise_iff_forall_sublist.2 fun {v w} hvw => ?_
    have hne : v ≠ w := by simpa using hnd.sublist hvw
    obtain ⟨hv, hvd⟩ := hl v (hvw.subset (by simp))
    obtain ⟨hw, hwd⟩ := hl w (hvw.subset (by simp))
    intro d hd hd'
    -- a dart of a quad leads round it to the name
    have hback : (C.cut P).next.SameCycle d (cutEquiv P (.along w)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl | rfl | rfl
      exacts [.refl _ _, (Perm.SameCycle.refl _ _).apply_left,
        (Perm.SameCycle.refl _ _).apply_left.apply_left,
        (Perm.SameCycle.refl _ _).apply_left.apply_left.apply_left]
    obtain ⟨n, hn⟩ := hback.exists_nat_pow_eq
    obtain ⟨q, hq, -, e₁, e₂, e₃, e₄⟩ := h.cutNext_quad hv hvd
    have hclose : ∀ m, ∃ u, ((C.cut P).next ^ m) d = cutEquiv P u ∧
        (u = .along v ∨ u = .seg (P.upperGap s (P.arc v)) ∨ u = .along q ∨
          u = .seg (P.upperGap s v)) := fun m => by
      induction m with
      | zero =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, cut_next, e₁, e₂, e₃] at hd
        rcases hd with rfl | rfl | rfl | rfl
        exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr (Or.inl rfl)⟩,
          ⟨_, rfl, Or.inr (Or.inr (Or.inl rfl))⟩, ⟨_, rfl, Or.inr (Or.inr (Or.inr rfl))⟩]
      | succ m ih =>
        obtain ⟨u, hu, hu'⟩ := ih
        refine ⟨P.cutNext u, by rw [pow_succ', Perm.mul_apply, hu, cut_next], ?_⟩
        rcases hu' with rfl | rfl | rfl | rfl
        exacts [Or.inr (Or.inl e₁), Or.inr (Or.inr (Or.inl e₂)), Or.inr (Or.inr (Or.inr e₃)),
          Or.inl e₄]
    obtain ⟨u, hu, hu'⟩ := hclose n
    have := (cutEquiv P).injective (hn.symm.trans hu)
    rcases hu' with rfl | rfl | rfl | rfl
    · exact hne (CutDart.along.inj this).symm
    · cases this
    · rw [CutDart.along.inj this, hq] at hwd
      cases hwd
    · cases this

/-- **A side of a quad is marked exactly before a lake.** -/
private theorem mark_seg_of_boundaryMate (hG : C.IsGoodStage) {x y : Point P.count}
    (hx : P.IsFrontier A x) (hy : P.IsCornerEnd A y)
    (hm : ((C.cut P).unglue h.isUngluable_rimRegions).boundaryMate
      (cutEquiv P (.seg (P.upperGap s x))) = cutEquiv P (.seg (P.upperGap s y))) :
    ((C.cut P).unglue h.isUngluable_rimRegions).mark (cutEquiv P (.seg (P.upperGap s x))) = true ↔
      C.kind y.1 = .lake := by
  set X := (C.cut P).unglue h.isUngluable_rimRegions
  have hW := (h.seg_upperGap_mem_rimRegions_iff hx.1).2 hx
  refine ⟨fun hmk => hy.2.resolve_right fun hf => ?_, fun hk => ?_⟩
  · rcases (mark_unglue _ _).1 hmk with e | ⟨u, v, -, hv, -, hvW, hk⟩
    · rw [cut_mark] at e
      have hkl := (hG.marksOnSeams _ e).1
      rw [kind_upperGap, hx.kind_eq] at hkl
      simp at hkl
    · rcases eq_or_eq_boundaryMate (C := X) (d := cutEquiv P (.seg (P.upperGap s x))) (e := v)
          (by rw [kind_unglue_of_mem _ hW]; decide)
          (by rw [kind_unglue_of_not_mem _ hvW, hk]; decide) hv with e | e
      · exact hvW (e ▸ hW)
      · exact hvW ((e.trans hm) ▸ (h.seg_upperGap_mem_rimRegions_iff hf.1).2 hf)
  · refine (mark_unglue _ _).2 (Or.inr ⟨cutEquiv P (.seg (P.upperGap s x)),
      cutEquiv P (.seg (P.upperGap s y)), Setoid.refl' _ _, ?_, hW,
      h.isUngluable_rimRegions.not_mem (by simp [cutKind, kind_upperGap, hk]),
      by simp [cutKind, kind_upperGap, hk]⟩)
    rw [← hm]
    exact circleSetoid_boundaryMate (C := X) _

/-- The four sides of the quad on a kept side of a frontier arc. -/
private theorem exists_quad {p : Point P.count} (hp : P.IsFrontier A p) (hs : s p = false) :
    let X := (C.cut P).unglue h.isUngluable_rimRegions
    X.next (cutEquiv P (.along p)) = cutEquiv P (.seg (P.upperGap s (P.arc p))) ∧
      ∃ q, s q = true ∧
        X.next (cutEquiv P (.seg (P.upperGap s (P.arc p)))) = cutEquiv P (.along q) ∧
        X.next (cutEquiv P (.along q)) = cutEquiv P (.seg (P.upperGap s p)) ∧
        X.next (cutEquiv P (.seg (P.upperGap s p))) = cutEquiv P (.along p) := by
  obtain ⟨q, hq, -, e₁, e₂, e₃, e₄⟩ := h.cutNext_quad hp hs
  exact ⟨(cut_next P _).trans (congrArg _ e₁), q, hq, (cut_next P _).trans (congrArg _ e₂),
    (cut_next P _).trans (congrArg _ e₃), (cut_next P _).trans (congrArg _ e₄)⟩

/-- The outer side of a quad and the opposite one are marked. -/
private theorem mark_quad (hG : C.IsGoodStage) {p : Point P.count} (hp : P.IsFrontier A p)
    (hs : s p = false) :
    let X := (C.cut P).unglue h.isUngluable_rimRegions
    X.mark (cutEquiv P (.along p)) = true ∧
      X.mark (X.next (X.next (cutEquiv P (.along p)))) = true := by
  intro X
  refine ⟨(h.mark_along hG hp.1 hs).2 (Or.inr hp), ?_⟩
  obtain ⟨n₁, q, -, n₂, -, -⟩ := h.exists_quad hp hs
  have hqW : X.next (X.next (cutEquiv P (.along p))) ∈ P.rimRegions s A :=
    h.isUngluable_rimRegions.next_mem _ (h.isUngluable_rimRegions.next_mem _
      ((h.along_mem_rimRegions_iff hp.1 hs).2 hp))
  rw [n₁, n₂] at hqW ⊢
  refine (mark_unglue _ _).2 (Or.inr ⟨_, (C.cut P).flip (cutEquiv P (.along q)),
    Setoid.refl' _ _, circleSetoid_left _ _ _, hqW,
    h.isUngluable_rimRegions.not_mem (by simp [cutKind, cutFlip]),
    by simp [cutKind, cutFlip]⟩)

/-- The disc has no ends in the lakes exactly when at no corner a frontier side meets such an
end. -/
private theorem lakeEnds_eq_zero_iff : P.lakeEnds A = 0 ↔
    ∀ p, P.IsFrontier A p → ∀ u, P.IsCornerEnd A u → P.rimCornerSetoid A p u →
      C.kind u.1 ≠ .lake := by
  refine ⟨fun h₀ p hp u hu hpu hk => ?_, fun hfree => ?_⟩
  · have : Nonempty {p // A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p} :=
      ⟨⟨u, hu.1, hk, (h.isRim_iff_of_corner hpu).1 hp.isRim⟩⟩
    exact Nat.card_pos.ne' h₀
  · have : IsEmpty {p // A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p} := ⟨fun ⟨u, hu, hk, hr⟩ => by
      obtain ⟨p, hp, hup⟩ := h.exists_frontier_of_isRim hu hr
      exact hfree p hp u ⟨hu, Or.inl hk⟩ (Setoid.symm' _ hup) hk⟩
    exact Nat.card_of_isEmpty

open Classical in
/-- The other ends at the corners of the frontier sides pair those sides, but for the ends in the
lakes. -/
private theorem exists_frontierMate :
    ∃ (b : Perm {p // P.IsFrontier A p}) (oth : {p // P.IsFrontier A p} → Point P.count),
      Function.Involutive b ∧ ∀ z, P.IsCornerEnd A (oth z) ∧ P.rimCornerSetoid A z.1 (oth z) ∧
        s (oth z) = !s z.1 ∧ ((C.cut P).unglue h.isUngluable_rimRegions).boundaryMate
          (cutEquiv P (.seg (P.upperGap s z.1))) = cutEquiv P (.seg (P.upperGap s (oth z))) ∧
        (∀ u, P.IsCornerEnd A u → P.rimCornerSetoid A z.1 u → u = z.1 ∨ u = oth z) ∧
        (b z ≠ z → (b z).1 = oth z) ∧ (b z = z ↔ C.kind (oth z).1 = .lake) ∧
        ∀ v : {p // P.IsFrontier A p}, v.1 = oth z → b z = v := by
  let E := {p : Point P.count // P.IsFrontier A p}
  have hend : ∀ z : E, P.IsCornerEnd A z.1 := fun z => ⟨z.2.1, Or.inr z.2⟩
  choose oth ho₁ ho₂ ho₃ ho₄ ho₅ ho₆ using fun z : E => h.exists_cornerMate (hend z)
  let f : E → E := fun z => if hz : P.IsFrontier A (oth z) then ⟨oth z, hz⟩ else z
  have hff : Function.Involutive f := fun z => by
    by_cases hz : P.IsFrontier A (oth z)
    · have e : oth ⟨oth z, hz⟩ = z.1 := ((ho₆ ⟨oth z, hz⟩ z.1 (hend z)
        (Setoid.symm' _ (ho₃ z))).resolve_left (ho₂ z).symm).symm
      simp only [f, dif_pos hz, e, dif_pos z.2]
      rfl
    · simp only [f, dif_neg hz]
  let b : Perm E := hff.toPerm f
  have hb : ∀ z, b z ≠ z → (b z).1 = oth z := fun z hz => by
    by_cases hf : P.IsFrontier A (oth z)
    · exact congrArg Subtype.val (dif_pos hf : b z = _)
    · exact absurd (dif_neg hf : b z = z) hz
  have hbfix : ∀ z, b z = z ↔ C.kind (oth z).1 = .lake := fun z => by
    refine ⟨fun hz => (ho₁ z).2.resolve_right fun hf => ho₂ z ?_, fun hk => dif_neg fun hf => ?_⟩
    · exact congrArg Subtype.val ((dif_pos hf : b z = _).symm.trans hz)
    · simp [hf.kind_eq] at hk
  exact ⟨b, oth, hff, fun z => ⟨ho₁ z, ho₃ z, ho₄ z, ho₅ z, ho₆ z, hb z, hbfix z, fun v e =>
    (dif_pos (e ▸ v.2) : b z = _).trans (Subtype.ext e.symm)⟩⟩

/-- **The quads make one outer chain**, closed unless the disc has arcs in the lakes. -/
theorem exists_rimChain (hG : C.IsGoodStage) : ∃ out closed,
    ((C.cut P).unglue h.isUngluable_rimRegions).IsOuterChain out closed ∧
    (∀ o, o ∈ out ↔ ∃ p, P.IsFrontier A p ∧ s p = false ∧ o = cutEquiv P (.along p)) ∧
    (closed = true ↔ P.lakeEnds A = 0) := by
  classical
  set I := fun q => A q ∧ A (P.gluePoint q)
  set X := (C.cut P).unglue h.isUngluable_rimRegions
  let E := {p : Point P.count // P.IsFrontier A p}
  have : Nonempty E := h.disc.exists_frontier.elim fun p hp => ⟨⟨p, hp⟩⟩
  let sd : Point P.count → Fin X.size := fun p => cutEquiv P (.seg (P.upperGap s p))
  let o : E → Fin X.size := fun z => cutEquiv P (.along z.1)
  obtain ⟨b, oth, hff, hbp⟩ := h.exists_frontierMate
  choose ho₁ ho₃ ho₄ ho₅ ho₆ hb hbfix hbeq using hbp
  let a : Perm E := P.arc.subtypePerm (p := fun p => p ∈ {p | P.IsFrontier A p}) fun p =>
    ⟨fun hp => P.arc_arc p ▸ h.isFrontier_arc hp, h.isFrontier_arc⟩
  -- the frontier is one class
  have hall : ∀ z w : E, circleSetoid a b z w := fun z w =>
    h.circleSetoid_frontier (fun _ => rfl) (fun u v huv => by
      rcases ho₆ u v.1 ⟨v.2.1, Or.inr v.2⟩ huv with e | e
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (hbeq u v e).symm) z w
  obtain ⟨l, closed, hne, hnd, hmem, hsteps, hclosed, hends⟩ := exists_signedWalk
    (a := a) (b := b) (fun z => s z.1) (fun z => Subtype.ext (P.arc_arc z.1)) hff
    (fun z => h.coorient.arc z.1) (fun z hz => (congrArg s (hb z hz)).trans (ho₄ z)) hall
  -- the four sides of a quad
  have hrim : ∀ z : E, s z.1 = false → X.next (o z) = sd (a z).1 ∧
      ∃ q, s q = true ∧ X.next (sd (a z).1) = cutEquiv P (.along q) ∧
        X.next (cutEquiv P (.along q)) = sd z.1 ∧ X.next (sd z.1) = o z := fun z hz =>
    h.exists_quad z.2 hz
  have hthree : ∀ z : E, s z.1 = false → X.next (X.next (X.next (o z))) = sd z.1 ∧
      X.next (X.next (X.next (X.next (o z)))) = o z := fun z hz => by
    obtain ⟨n₁, q, -, n₂, n₃, n₄⟩ := hrim z hz
    exact ⟨by rw [n₁, n₂, n₃], by rw [n₁, n₂, n₃, n₄]⟩
  -- a side is unmarked before another and marked before a lake
  have hinner : ∀ z, b z ≠ z →
      X.mark (sd z.1) = false ∧ X.boundaryMate (sd z.1) = sd (b z).1 := fun z hz =>
    ⟨Bool.eq_false_iff.2 fun hm => hz ((hbfix z).2
      ((h.mark_seg_of_boundaryMate hG z.2 (ho₁ z) (ho₅ z)).1 hm)), (hb z hz).symm ▸ ho₅ z⟩
  have hlake : ∀ z, b z = z → X.mark (sd z.1) = true := fun z hz =>
    (h.mark_seg_of_boundaryMate hG z.2 (ho₁ z) (ho₅ z)).2 ((hbfix z).1 hz)
  have ho : ∀ z : E, s z.1 = false → o z ∈ P.rimRegions s A := fun z hz =>
    (h.along_mem_rimRegions_iff z.2.1 hz).2 z.2
  refine ⟨l.map o, closed, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun d => ?_, ?_⟩
  · simpa using hne
  · have hmap : l.map o = (l.map Subtype.val).map fun p => cutEquiv P (.along p) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact h.nodup_flatMap_quadDarts (hnd.map Subtype.val_injective) fun p hp => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      exact ⟨z.2, (hmem z).1 hz⟩
  · intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    exact kind_unglue_of_mem _ (ho z ((hmem z).1 hz))
  · intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    exact (hthree z ((hmem z).1 hz)).2
  · intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
    exact h.mark_quad hG z.2 ((hmem z).1 hz)
  · intro p hp
    rw [← List.map_tail, List.zip_map] at hp
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := List.mem_map.1 hp
    simp only [Prod.map_fst, Prod.map_snd]
    have hv := (hmem v).1 (List.of_mem_zip hvw).1
    have hw := (hmem w).1 (List.mem_of_mem_tail (List.of_mem_zip hvw).2)
    rw [(hthree v hv).1, (hrim w hw).1]
    have e : b v = a w := hsteps _ hvw
    obtain ⟨m₁, m₂⟩ := hinner v fun e' => by
      have := (congrArg (fun z : E => s z.1) (e'.symm.trans e)).trans (h.coorient.arc w.1)
      simp [hv, hw] at this
    rw [e] at m₂
    exact ⟨by rw [← m₂, mark_boundaryMate]; exact m₁, m₂⟩
  · intro d hd d' hd'
    rw [List.head?_map] at hd
    rw [List.getLast?_map] at hd'
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hd
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hd'
    rw [(hthree w ((hmem w).1 (List.mem_of_getLast? hw))).1,
      (hrim v ((hmem v).1 (List.mem_of_head? hv))).1]
    have := hends v hv w hw
    cases closed
    · exact ⟨hlake _ ((this.2 _).2 (Or.inl rfl)), hlake _ ((this.2 _).2 (Or.inr rfl))⟩
    · obtain ⟨m₁, m₂⟩ := hinner w (hclosed.1 rfl w)
      rw [show b w = a v from this] at m₂
      exact ⟨by rw [← m₂, mark_boundaryMate]; exact m₁, m₂⟩
  · constructor
    · intro hd
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hd
      exact ⟨z.1, z.2, (hmem z).1 hz, rfl⟩
    · rintro ⟨p, hp, hps, rfl⟩
      exact List.mem_map.2 ⟨⟨p, hp⟩, (hmem ⟨p, hp⟩).2 hps, rfl⟩
  · rw [hclosed, h.lakeEnds_eq_zero_iff]
    refine ⟨fun hfree p hp u hu hpu hk => hfree ⟨p, hp⟩ ((hbfix _).2 ?_),
      fun h₀ z hz => h₀ _ z.2 _ (ho₁ z) (ho₃ z) ((hbfix z).1 hz)⟩
    rcases ho₆ ⟨p, hp⟩ u hu hpu with e | e
    · simp [e, hp.kind_eq] at hk
    · exact e ▸ hk

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
