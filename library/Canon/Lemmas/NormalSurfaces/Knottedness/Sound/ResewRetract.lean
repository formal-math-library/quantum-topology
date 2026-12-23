/-
Trivial walks of a resewn complex seen in the complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.CutSpherical
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewWalk

/-!
# Forgetting a subdivision

A face cochain of the resewn complex in the universal group of the complex gives the old corners
their potentials and crosses the arcs by one, so each segment of an unmarked edge is crossed as
the edge. Sliding along segments of lines of marks is sliding along the lines, and a vertex where
three marks meet is an old one. So a trivial subdivided walk comes from a trivial walk.

## Main definitions

* `PatternedComplex.Pattern.resewRetract`: the potentials of the complex on the subdivided one.

## Main results

* `PatternedComplex.Pattern.isTrivialWalk_of_isLiftedWalk`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} (P : C.Pattern)

/-- A potential at the points of a dart: the value of crossing its edge on the smaller of the two
darts of the edge, one on the other. -/
noncomputable def pointPotential (d : Fin C.size) : C.FacePi :=
  if d < C.boundaryMate d then C.faceValue [d] else 1

/-- The potentials at the corners of the subdivided complex in the group of the faces. -/
noncomputable def resewCorner : P.CutDart → C.FacePi
  | .seg x => if x.2.1 = 0 then C.faceCorner x.1 else pointPotential x.1
  | .along q => pointPotential q.1
  | .beside _ => 1

/-- Crossing an arc in a lake. -/
theorem crossing_resewCorner_along {q : Point P.count} (hq : C.kind q.1 ≠ .glued) :
    (C.resew P).crossing (fun d => P.resewCorner ((resewEquiv P).symm d))
      (resewEquiv P (.along q)) = 1 := by
  rw [crossing, P.resew_turn_along hq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp [resewCorner, Point.place]

/-- The first segment of an edge is crossed as the edge. -/
theorem crossing_resewCorner_seg_zero {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    (C.resew P).crossing (fun z => P.resewCorner ((resewEquiv P).symm z))
      (resewEquiv P (.seg ⟨d, 0⟩)) = C.crossing C.faceCochain.corner d := by
  rw [crossing, crossing, P.resew_turn_seg_zero hd, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply]
  rfl

/-- A segment of an unmarked edge is crossed as the edge. -/
theorem crossing_resewCorner_seg {x : Place P.count} (hx : C.kind x.1 ≠ .glued)
    (hm : C.mark x.1 = false) :
    (C.resew P).crossing (fun d => P.resewCorner ((resewEquiv P).symm d))
      (resewEquiv P (.seg x)) = C.crossing C.faceCochain.corner x.1 := by
  rcases eq_zero_or_exists_place x with h | ⟨q, rfl⟩
  · obtain ⟨d, i⟩ := x
    obtain rfl : i = 0 := Fin.ext h
    exact P.crossing_resewCorner_seg_zero hx
  · rw [crossing, P.resew_turn_seg_place hx, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [resewCorner, Point.place, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, pointPotential,
      fst_matePoint, boundaryMate_boundaryMate, faceValue, walkValue_cons, walkValue_nil, mul_one]
    have h : C.boundaryMate q.1 ≠ q.1 := boundaryMate_ne hx
    rcases lt_or_gt_of_ne h.symm with hlt | hlt
    · rw [if_pos hlt, if_neg hlt.asymm, inv_one, mul_one]
    · rw [if_neg hlt.asymm, if_pos hlt, one_mul]
      exact (eq_inv_of_mul_eq_one_right (C.faceCochain.crossing_mate q.1 hx hm)).symm

/-- The potentials of the complex on the subdivided one. -/
noncomputable def resewRetract : (C.resew P).FaceCochain C.FacePi where
  corner d := P.resewCorner ((resewEquiv P).symm d)
  crossing_mate d hd hm := by
    obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
    rw [resew_kind] at hd
    rw [resew_mark] at hm
    rcases u with x | q | q
    · replace hd : C.kind x.1 ≠ .glued := hd
      replace hm : C.mark x.1 = false := hm
      rw [P.resew_boundaryMate_seg hd, P.crossing_resewCorner_seg hd hm,
        P.crossing_resewCorner_seg (by rw [fst_mateGap]; exact kind_boundaryMate_ne hd)
          (by rw [fst_mateGap, mark_boundaryMate]; exact hm), fst_mateGap]
      exact C.faceCochain.crossing_mate _ hd hm
    · replace hd : C.kind q.1 ≠ .glued := hd
      rw [P.resew_boundaryMate_along hd, P.crossing_resewCorner_along hd,
        P.crossing_resewCorner_along (by rw [P.kind_arc]; exact hd), one_mul]
    · exact absurd rfl hd

/-- The retraction at a corner. -/
theorem resewRetract_hom (u : P.CutDart) :
    P.resewRetract.hom ((C.resew P).faceCorner (resewEquiv P u)) = P.resewCorner u :=
  (P.resewRetract.hom_corner _).trans (congrArg P.resewCorner ((resewEquiv P).symm_apply_apply u))

/-- A subdivided walk has the value of the walk in the faces. -/
theorem hom_faceValue_of_isLiftedWalk {L : List (Fin (C.resew P).size)} {l : List (Fin C.size)}
    (h : P.IsLiftedWalk L l) :
    P.resewRetract.hom ((C.resew P).faceValue L) = C.faceValue l := by
  rw [faceValue, map_walkValue]
  simp only [FaceCochain.hom_corner]
  exact h.walkValue_eq (q := P.resewRetract.corner) (q' := C.faceCochain.corner)
    (fun p hp => P.crossing_resewCorner_along (by rw [hp]; exact RegionKind.noConfusion))
    fun d hd => P.crossing_resewCorner_seg_zero (by rw [hd]; exact RegionKind.noConfusion)

/-- The only marked darts are segments of marked edges. -/
theorem exists_seg_of_mark {d : Fin (C.resew P).size} (h : (C.resew P).mark d = true) :
    ∃ x, d = resewEquiv P (.seg x) ∧ C.mark x.1 = true := by
  obtain ⟨u, rfl⟩ := (resewEquiv P).surjective d
  rw [resew_mark] at h
  rcases u with x | q | q
  exacts [⟨x, rfl, h⟩, Bool.noConfusion h, Bool.noConfusion h]

/-- **Round an old vertex** the sectors are those of the complex. -/
theorem sector_seg_zero {d : Fin C.size} (hd : C.kind d ≠ .glued) {y : Fin (C.resew P).size}
    (h : (C.resew P).Sector (resewEquiv P (.seg ⟨d, 0⟩)) y) :
    ∃ e, y = resewEquiv P (.seg ⟨e, 0⟩) ∧ C.Sector d e := by
  obtain ⟨h₁, h₂, n, hn, rfl, hmin⟩ := h
  rw [P.resew_turn_pow_seg_zero hd, resew_mark] at h₂
  rw [resew_mark] at h₁
  refine ⟨(C.turn ^ n) d, P.resew_turn_pow_seg_zero hd n, h₁, h₂, n, hn, rfl, fun i hi hin => ?_⟩
  have := hmin i hi hin
  rwa [P.resew_turn_pow_seg_zero hd, resew_mark] at this

/-- **Round a point** the one other marked corner is the segment beyond. -/
theorem sector_seg_place {q : Point P.count} (hq : C.kind q.1 ≠ .glued)
    {y : Fin (C.resew P).size} (h : (C.resew P).Sector (resewEquiv P (.seg q.place)) y) :
    y = resewEquiv P (.seg (P.matePoint q).place) := by
  obtain ⟨h₁, h₂, n, hn, rfl, hmin⟩ := h
  have hq' : C.kind (P.matePoint q).1 ≠ .glued := by
    rw [fst_matePoint]; exact kind_boundaryMate_ne hq
  have hm : C.mark (P.matePoint q).1 = true := by
    rw [fst_matePoint, mark_boundaryMate]
    rwa [resew_mark] at h₁
  have e₁ : ((C.resew P).turn ^ 1) (resewEquiv P (.seg q.place)) =
      resewEquiv P (.along (P.matePoint q)) := by
    rw [pow_one, P.resew_turn_seg_place hq]
  have e₂ : ((C.resew P).turn ^ 2) (resewEquiv P (.seg q.place)) =
      resewEquiv P (.seg (P.matePoint q).place) := by
    rw [pow_succ', Perm.mul_apply, e₁, P.resew_turn_along hq']
  rcases (by omega : n = 1 ∨ n = 2 ∨ 2 < n) with rfl | rfl | hn'
  · rw [e₁, resew_mark] at h₂
    exact Bool.noConfusion h₂
  · exact e₂
  · have := hmin 2 (by omega) hn'
    rw [e₂, resew_mark] at this
    exact absurd (hm.symm.trans this) (by decide)

/-- **Sliding** along segments is sliding along their lines. -/
theorem slide_of_resew {d d' : Fin (C.resew P).size} {a b : (C.resew P).FacePi}
    (h : (C.resew P).Slide d a d' b) :
    (C.resew P).mark d' = (C.resew P).mark d ∧
      ∀ x, d = resewEquiv P (.seg x) → C.mark x.1 = true → C.kind x.1 ≠ .glued →
        ∀ y, d' = resewEquiv P (.seg y) →
          C.Slide x.1 (P.resewRetract.hom a) y.1 (P.resewRetract.hom b) := by
  induction h with
  | refl d =>
    refine ⟨rfl, fun x hx _ _ y hy => ?_⟩
    obtain rfl := CutDart.seg.inj ((resewEquiv P).injective (hx.symm.trans hy))
    rw [map_one]
    exact Slide.refl _
  | @vertex d z hdz hzd hne =>
    refine ⟨by rw [mark_boundaryMate, hdz.1, hdz.2.1], fun x hx hm hk y hy => ?_⟩
    subst hx
    rw [map_mul, map_mul, map_inv, map_inv]
    rcases eq_zero_or_exists_place x with h | ⟨q, rfl⟩
    · obtain ⟨e, i⟩ := x
      obtain rfl : i = 0 := Fin.ext h
      obtain ⟨f, rfl, hef⟩ := P.sector_seg_zero hk hdz
      have hf : C.kind f ≠ .glued := hef.kind_ne_iff.2 hk
      obtain ⟨g, hg, hfg⟩ := P.sector_seg_zero hf hzd
      obtain rfl : g = e :=
        congrArg Sigma.fst (CutDart.seg.inj ((resewEquiv P).injective hg.symm))
      rw [P.resew_boundaryMate_seg hf] at hy
      obtain rfl := CutDart.seg.inj ((resewEquiv P).injective hy)
      rw [P.resew_turn_seg_zero hk, P.resew_turn_seg_zero hf, P.resewRetract_hom,
        P.resewRetract_hom, P.resewRetract_hom, P.resewRetract_hom, fst_mateGap]
      exact Slide.vertex hef hfg fun e' => hne (by subst e'; rfl)
    · obtain rfl := P.sector_seg_place hk hdz
      have hq : C.kind (P.matePoint q).1 ≠ .glued := by
        rw [fst_matePoint]; exact kind_boundaryMate_ne hk
      rw [P.resew_boundaryMate_seg (x := (P.matePoint q).place) hq] at hy
      obtain rfl := CutDart.seg.inj ((resewEquiv P).injective hy)
      rw [P.resew_turn_seg_place hk, P.resew_turn_seg_place hq, P.resewRetract_hom,
        P.resewRetract_hom, P.resewRetract_hom, P.resewRetract_hom, P.matePoint_matePoint]
      simp only [resewCorner, Point.place, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte,
        mul_inv_cancel, fst_mateGap, fst_matePoint, boundaryMate_boundaryMate]
      exact Slide.refl _
  | @reverse d d' a b h ih =>
    refine ⟨by rw [mark_boundaryMate, mark_boundaryMate, ih.1], fun x hx hm hk y hy => ?_⟩
    have hd : d = resewEquiv P (.seg (P.mateGap x)) := by
      rw [← boundaryMate_boundaryMate d, hx, P.resew_boundaryMate_seg hk]
    have hk' : C.kind (P.mateGap x).1 ≠ .glued := by
      rw [fst_mateGap]; exact kind_boundaryMate_ne hk
    have hm' : C.mark (P.mateGap x).1 = true := by rw [fst_mateGap, mark_boundaryMate, hm]
    obtain ⟨z, hz, -⟩ := P.exists_seg_of_mark (d := d') (by
      rw [ih.1, hd, resew_mark]; exact hm')
    have hkz : C.kind z.1 ≠ .glued := by
      have := h.crossing_eq.1.1 (by rw [hd, resew_kind]; exact hk')
      rwa [hz, resew_kind] at this
    rw [hz, P.resew_boundaryMate_seg hkz] at hy
    obtain rfl := CutDart.seg.inj ((resewEquiv P).injective hy)
    have := (ih.2 _ hd hm' hk' _ hz).reverse
    rw [fst_mateGap, boundaryMate_boundaryMate] at this
    rw [map_inv, map_inv, fst_mateGap]
    exact this
  | @symm d d' a b h ih =>
    refine ⟨ih.1.symm, fun x hx hm hk y hy => ?_⟩
    have hm' : (C.resew P).mark d = true := by
      rw [← ih.1, hx, resew_mark]; exact hm
    obtain ⟨z, hz, hzm⟩ := P.exists_seg_of_mark hm'
    obtain rfl := CutDart.seg.inj ((resewEquiv P).injective (hz.symm.trans hy))
    have hkz : C.kind z.1 ≠ .glued := by
      have := h.crossing_eq.1.2 (by rw [hx, resew_kind]; exact hk)
      rwa [hz, resew_kind] at this
    rw [map_inv, map_inv]
    exact (ih.2 z hz hzm hkz x hx).symm
  | @trans d d' d'' a b a' b' h h' ih ih' =>
    refine ⟨ih'.1.trans ih.1, fun x hx hm hk y hy => ?_⟩
    obtain ⟨z, hz, hzm⟩ := P.exists_seg_of_mark (d := d') (by
      rw [ih.1, hx, resew_mark]; exact hm)
    have hkz : C.kind z.1 ≠ .glued := by
      have := h.crossing_eq.1.1 (by rw [hx, resew_kind]; exact hk)
      rwa [hz, resew_kind] at this
    rw [map_mul, map_mul]
    exact (ih.2 x hx hm hk z hz).trans (ih'.2 z hz hzm hkz y hy)

/-- A marked segment reached from a crossed one is nowhere glued. -/
theorem exists_seg_of_slide {d : Fin C.size} {d' : Fin (C.resew P).size}
    {a b : (C.resew P).FacePi}
    (h : (C.resew P).Slide (resewEquiv P (.seg ⟨d, 0⟩)) a d' b) (hm : C.mark d = true)
    (hd : C.kind d = .lake) :
    ∃ y, d' = resewEquiv P (.seg y) ∧ C.kind y.1 ≠ .glued ∧ C.mark y.1 = true ∧
      C.Slide d (P.resewRetract.hom a) y.1 (P.resewRetract.hom b) := by
  have hk : C.kind d ≠ .glued := by rw [hd]; exact RegionKind.noConfusion
  obtain ⟨y, hy, hym⟩ := P.exists_seg_of_mark (d := d') (by
    rw [(P.slide_of_resew h).1, resew_mark]; exact hm)
  refine ⟨y, hy, ?_, hym, (P.slide_of_resew h).2 _ rfl hm hk y hy⟩
  have := h.crossing_eq.1.1 (by rw [resew_kind]; exact hk)
  rwa [hy, resew_kind] at this

/-- Marks that go round in sectors without returning at the second step meet at an old vertex. -/
theorem exists_zero_of_sectors {x : Fin 3 → Fin (C.resew P).size} (hx : Function.Injective x)
    {σ : Fin 3 → Fin 3} (hσ : ∀ i, σ (σ i) ≠ i)
    (h : ∀ i, (C.resew P).Sector (x i) (x (σ i)))
    (hk : ∀ i, (C.resew P).kind (x i) ≠ .glued) :
    ∃ f : Fin 3 → Fin C.size, (∀ i, x i = resewEquiv P (.seg ⟨f i, 0⟩)) ∧
      Function.Injective f ∧ (∀ i, C.kind (f i) ≠ .glued) ∧ ∀ i, C.Sector (f i) (f (σ i)) := by
  have key : ∀ i, ∃ e, x i = resewEquiv P (.seg ⟨e, 0⟩) ∧ C.kind e ≠ .glued := fun i => by
    obtain ⟨y, hy, -⟩ := P.exists_seg_of_mark (h i).1
    have hky := hk i
    rw [hy, resew_kind] at hky
    rcases eq_zero_or_exists_place y with h | ⟨q, rfl⟩
    · obtain ⟨e, j⟩ := y
      obtain rfl : j = 0 := Fin.ext h
      exact ⟨e, hy, hky⟩
    · have h₁ := P.sector_seg_place hky (hy ▸ h i)
      have h₂ := P.sector_seg_place (q := P.matePoint q)
        (by rw [fst_matePoint]; exact kind_boundaryMate_ne hky) (h₁ ▸ h (σ i))
      rw [P.matePoint_matePoint, ← hy] at h₂
      exact absurd (hx h₂) (hσ i)
  choose f hf hkf using key
  refine ⟨f, hf, fun i j e => hx (by rw [hf, hf, e]), hkf, fun i => ?_⟩
  obtain ⟨e, he, hs⟩ := P.sector_seg_zero (hkf i) (hf i ▸ h i)
  rw [hf] at he
  rwa [show f (σ i) = e from congrArg Sigma.fst (CutDart.seg.inj ((resewEquiv P).injective he))]

/-- **Trivial subdivided walks come from trivial walks.** -/
theorem isTrivialWalk_of_isLiftedWalk {L : List (Fin (C.resew P).size)} {l : List (Fin C.size)}
    (hl : P.IsLiftedWalk L l) (h : (C.resew P).IsTrivialWalk L) : C.IsTrivialWalk l := by
  cases h with
  | null hm hv =>
    exact .null (hl.mark_eq_false hm)
      (by rw [← P.hom_faceValue_of_isLiftedWalk hl, hv, map_one])
  | @line n d x s t a b he hd hx hst hsl hb ha =>
    obtain ⟨m, hm⟩ := hl.exists_rotate n
    rw [he, List.cons_append] at hm
    obtain ⟨e, r, rfl, hlr, hke, hr⟩ := hm.exists_of_cons hd
    obtain ⟨ls, r', rfl, hs, hr'⟩ := hr.exists_append
    obtain ⟨f, lt, hxf, rfl, hkf, ht⟩ := hr'.exists_of_cons (by rw [mark_boundaryMate]; exact hx)
    rw [List.forall_mem_append] at hst
    obtain ⟨y, rfl, hky, hym, hslide⟩ := P.exists_seg_of_slide hsl
      (by rwa [resew_mark] at hd) hke
    rw [P.resew_boundaryMate_seg hky] at hxf
    have hfy : f = C.boundaryMate y.1 :=
      (congrArg Sigma.fst (CutDart.seg.inj ((resewEquiv P).injective hxf))).symm
    refine .line m (s := ls) (t := lt) (by rw [hlr, hfy]; rfl) (by rwa [resew_mark] at hd) hym
      (List.forall_mem_append.2 ⟨hs.mark_eq_false hst.1, ht.mark_eq_false hst.2⟩) hslide ?_ ?_
    · rw [← P.hom_faceValue_of_isLiftedWalk hs, ← map_mul, hb, map_one]
    · rw [← P.hom_faceValue_of_isLiftedWalk ht, ← map_mul, ha, map_one]
  | tripod n d x s a b he hd hs hinj hsec =>
    obtain ⟨m, hm⟩ := hl.exists_rotate n
    rw [he] at hm
    simp only [List.cons_append, List.append_assoc] at hm
    obtain ⟨e₀, r, h₀, hlr, hk₀, hr⟩ := hm.exists_of_cons (hd 0)
    obtain ⟨l₀, r', rfl, hs₀, hr'⟩ := hr.exists_append
    obtain ⟨e₁, r, h₁, rfl, hk₁, hr⟩ := hr'.exists_of_cons (hd 1)
    obtain ⟨l₁, r', rfl, hs₁, hr'⟩ := hr.exists_append
    obtain ⟨e₂, l₂, h₂, rfl, hk₂, hs₂⟩ := hr'.exists_of_cons (hd 2)
    let e : Fin 3 → Fin C.size := ![e₀, e₁, e₂]
    let S : Fin 3 → List (Fin C.size) := ![l₀, l₁, l₂]
    have hde : ∀ i, d i = resewEquiv P (.seg ⟨e i, 0⟩) := fun i => by
      fin_cases i <;> assumption
    have hke : ∀ i, C.kind (e i) = .lake := fun i => by fin_cases i <;> assumption
    have hSs : ∀ i, P.IsLiftedWalk (s i) (S i) := fun i => by fin_cases i <;> assumption
    have hem : ∀ i, C.mark (e i) = true := fun i => by
      have := hd i
      rwa [hde i, resew_mark] at this
    have hval : ∀ i (u v : P.CutDart),
        b i * (C.resew P).faceValue (s i) * a (i + 1) =
          (C.resew P).faceCorner (resewEquiv P u) *
            ((C.resew P).faceCorner (resewEquiv P v))⁻¹ →
        P.resewRetract.hom (b i) * C.faceValue (S i) * P.resewRetract.hom (a (i + 1)) =
          P.resewCorner u * (P.resewCorner v)⁻¹ := fun i u v h => by
      rw [← P.hom_faceValue_of_isLiftedWalk (hSs i), ← map_mul, ← map_mul, h, map_mul, map_inv,
        P.resewRetract_hom, P.resewRetract_hom]
    have hsl : ∀ i, ∃ y, (C.resew P).Slide (resewEquiv P (.seg ⟨e i, 0⟩)) (a i) y (b i) ∧
        ((C.resew P).kind (x i) ≠ .glued ↔ (C.resew P).kind y ≠ .glued) := fun i => by
      rcases hsec with h | h
      · exact ⟨_, hde i ▸ (h i).2.1, Iff.rfl⟩
      · exact ⟨_, hde i ▸ (h i).2.1, fun hh => kind_boundaryMate_ne hh, fun hh hg => hh (by
          rw [boundaryMate_of_glued hg, hg])⟩
    have hkx : ∀ i, (C.resew P).kind (x i) ≠ .glued := fun i => by
      obtain ⟨y, hy, hiff⟩ := hsl i
      obtain ⟨z, rfl, hz, -⟩ := P.exists_seg_of_slide hy (hem i) (hke i)
      exact hiff.2 (by rw [resew_kind]; exact hz)
    have hrot : l.rotate m = e 0 :: S 0 ++ e 1 :: S 1 ++ e 2 :: S 2 := by
      rw [hlr]
      simp [e, S]
    have hS : ∀ i, ∀ u ∈ S i, C.mark u = false := fun i => (hSs i).mark_eq_false (hs i)
    rcases hsec with h | h
    · obtain ⟨f, hf, hfi, hkf, hsf⟩ := P.exists_zero_of_sectors hinj (σ := fun i => i + 1)
        (fun i => by fin_cases i <;> decide) (fun i => (h i).1) hkx
      refine .tripod m e f S (fun i => P.resewRetract.hom (a i))
        (fun i => P.resewRetract.hom (b i)) hrot hem hS hfi (Or.inl fun i => ⟨hsf i, ?_, ?_⟩)
      · obtain ⟨y, hy, -, -, hs'⟩ := P.exists_seg_of_slide (hde i ▸ (h i).2.1) (hem i) (hke i)
        rw [hf] at hy
        rwa [← show f i = y.1 from
          congrArg Sigma.fst (CutDart.seg.inj ((resewEquiv P).injective hy))] at hs'
      · have := (h i).2.2
        rw [hf i, hf (i + 1), P.resew_turn_seg_zero (hkf i)] at this
        exact hval i _ _ this
    · obtain ⟨f, hf, hfi, hkf, hsf⟩ := P.exists_zero_of_sectors hinj (σ := fun i => i - 1)
        (fun i => by fin_cases i <;> decide)
        (fun i => by simpa using (h (i - 1)).1) hkx
      refine .tripod m e f S (fun i => P.resewRetract.hom (a i))
        (fun i => P.resewRetract.hom (b i)) hrot hem hS hfi
        (Or.inr fun i => ⟨by simpa using hsf (i + 1), ?_, ?_⟩)
      · obtain ⟨y, hy, -, -, hs'⟩ := P.exists_seg_of_slide (hde i ▸ (h i).2.1) (hem i) (hke i)
        rw [hf i, P.resew_boundaryMate_seg (hkf i)] at hy
        rwa [← show C.boundaryMate (f i) = y.1 from
          congrArg Sigma.fst (CutDart.seg.inj ((resewEquiv P).injective hy))] at hs'
      · have := (h i).2.2
        rw [hf i, hf (i + 1), P.resew_turn_seg_zero (hkf (i + 1))] at this
        exact hval i _ _ this

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
