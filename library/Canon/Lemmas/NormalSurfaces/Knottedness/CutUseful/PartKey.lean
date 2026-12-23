/-
The key of a half of a compressed sheet.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CompressedKey
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.ChainClasses
import Canon.Lemmas.NormalSurfaces.Knottedness.CutUseful.SheetHalf
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide

/-!
# The key of a half

The surface parallel to a half of a sheet along a surface `D` has two points for each point of
`D` off the sheet and one on the edge leaving the sheet at each coloured vertex. So with the
Euler characteristics its key is the crossings less four times that of `D` and four times the
coloured vertices less edges and faces.

## Main results

* `PatternedComplex.Pattern.IsSheetHalf.isHalfTail_iff`: the marks at the vertices.
* `PatternedComplex.Pattern.IsSheetHalf.count_halfSurface`.
* `PatternedComplex.Pattern.IsSheetHalf.pushoffKey_add_eq`: **the identity**.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles

variable {C : PatternedComplex} {D : C.Pattern} {S : Finset (Fin C.size)}
  {M : Finset (Fin (C.cut D).size)}

variable (D M) in
/-- The half has a point near the tail of the first segment. -/
def IsHalfTail (d : Fin C.size) : Prop :=
  IsTailMark M (cutEquiv D (.seg ⟨d, 0⟩))

namespace IsSheetHalf

variable (h : D.IsSheetHalf S M)
include h

/-- Flipping the tails of the half gives its heads. -/
theorem isHeadMark_seg_last (hS : C.IsPushable S) (d : Fin C.size) :
    IsHeadMark M (cutEquiv D (.seg ⟨d, Fin.last _⟩)) ↔ D.IsHalfTail M (C.flip d) := by
  rw [← (h.pushable hS).isTailMark_flip, cut_flip]
  exact Iff.of_eq (congrArg (fun x => IsTailMark M (cutEquiv D (.seg x)))
    (Place.ext_val rfl (by simp)))

/-- **The tails of the half at the vertices**: those of the sheet with a coloured gap there. -/
theorem isHalfTail_iff (hS : C.IsPushable S) (d : Fin C.size) :
    D.IsHalfTail M d ↔
      IsTailMark S d ∧ D.halfColour M ⟨C.flip (C.next⁻¹ d), 0⟩ = true := by
  have hprev : (C.cut D).next⁻¹ (cutEquiv D (.seg ⟨d, 0⟩)) =
      cutEquiv D (.seg ⟨C.next⁻¹ d, Fin.last _⟩) := by
    rw [Perm.inv_eq_iff_eq, cut_next]
    exact congrArg (cutEquiv D)
      (D.cutNext_seg_eq_seg rfl (C.next.apply_symm_apply d).symm rfl).symm
  have hflip : (C.cut D).flip (cutEquiv D (.seg ⟨C.next⁻¹ d, Fin.last _⟩)) =
      cutEquiv D (.seg ⟨C.flip (C.next⁻¹ d), 0⟩) := by
    rw [cut_flip]
    exact congrArg (cutEquiv D ∘ CutDart.seg) (Place.ext_val rfl (by simp))
  refine ⟨fun e => ⟨(Pattern.isTailMark_seg_zero hS d).1
    (h.part.isTailMark (isPushable_compressedRegions hS) e), ?_⟩, fun ⟨e, ec⟩ => ⟨?_, ?_, ?_⟩⟩
  · have := e.2.2
    rw [hprev, hflip] at this
    exact decide_eq_true this
  · exact fun e' => e.1 (mem_compressedRegions.1 (h.part.subset e') :
      D.IsCompressedDart S (.seg _))
  · rw [cut_flip]
    exact fun e' => e.2.1 (mem_compressedRegions.1 (h.part.subset e') :
      D.IsCompressedDart S (.seg _))
  · rw [hprev, hflip]
    exact of_decide_eq_true ec

/-- The tails follow the chains of edges. -/
theorem isHalfTail_flip_glue (hS : C.IsPushable S) {x : Fin C.size} (hx : C.kind x = .glued) :
    D.IsHalfTail M (C.flip (C.glue x)) ↔ D.IsHalfTail M x := by
  have hM := h.pushable hS
  have hk : (C.cut D).kind (cutEquiv D (.seg ⟨x, 0⟩)) = .glued := (cut_kind D _).trans hx
  have e : (C.cut D).flip ((C.cut D).glue (cutEquiv D (.seg ⟨x, 0⟩))) =
      cutEquiv D (.seg ⟨C.flip (C.glue x), 0⟩) := by
    rw [cut_glue, cut_flip]
    simp only [cutGlue, hx, if_true, cutFlip]
    exact congrArg (cutEquiv D ∘ CutDart.seg) (Place.ext_val rfl (by simp [D.count_glue]))
  rw [IsHalfTail, ← e, hM.isTailMark_flip, hM.isHeadMark_glue hk]
  rfl

/-- At a dart of the sheet the half has a tail just when the gap there is coloured. -/
theorem isHalfTail_rot (hS : C.IsLakeSheet S) {u : Fin C.size} (hu : u ∈ S) :
    D.IsHalfTail M (C.rot u) ↔ D.halfColour M ⟨u, 0⟩ = true := by
  have hfu : C.flip u ∉ S := hS.apart u hu
  have hprev : C.next⁻¹ (C.rot u) = C.flip u := by
    rw [Perm.inv_eq_iff_eq, C.next_flip]
  have hu' : C.flip (C.next⁻¹ (C.rot u)) = u := by rw [hprev, C.flip_flip]
  rw [h.isHalfTail_iff hS.pushable, hu', and_iff_right_iff_imp]
  refine fun _ => ⟨fun e => hfu ?_, fun e => ?_, by rwa [hu']⟩
  · rwa [← hS.pushable.next_mem, C.next_flip]
  · have h2 : C.next⁻¹ u ∈ S := by
      rw [← hS.pushable.next_mem]
      rwa [show C.next (C.next⁻¹ u) = u from C.next.apply_symm_apply u]
    refine hS.apart _ h2 ?_
    have hid : C.next (C.flip (C.rot u)) = C.flip (C.next⁻¹ u) := by
      rw [C.next_flip, next_inv_apply, C.flip_flip, eq_comm, Perm.inv_eq_iff_eq, C.rot_rot_rot]
    rw [← hid, hS.pushable.next_mem]
    exact e

/-- A tail of the half is at a coloured dart of the sheet. -/
theorem exists_rot_eq_of_isHalfTail (hS : C.IsPushable S) {d : Fin C.size}
    (hd : D.IsHalfTail M d) :
    ∃ u ∈ S, D.halfColour M ⟨u, 0⟩ = true ∧ C.rot u = d := by
  obtain ⟨e, ec⟩ := (h.isHalfTail_iff hS d).1 hd
  refine ⟨_, e.2.2, ec, ?_⟩
  rw [← C.next_flip, C.flip_flip]
  exact C.next.apply_symm_apply d

open Classical in
/-- **The points of the surface parallel to a half**: one for each point of `D` off the sheet,
and one for each tail or head at the vertices. -/
theorem count_halfSurface (hS : C.IsPushable S) (d : Fin C.size) :
    (h.halfSurface hS).count d = D.offCount S d +
      ((if D.IsHalfTail M d then 1 else 0) + if D.IsHalfTail M (C.flip d) then 1 else 0) := by
  show ∑ i, markCount (IsTailMark M) (IsHeadMark M) (cutEquiv D (.seg ⟨d, i⟩)) = _
  simp only [markCount, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (f := fun i => if IsTailMark _ _ then 1 else 0),
    Fin.sum_univ_castSucc (f := fun i => if IsHeadMark _ _ then 1 else 0)]
  simp only [h.isHeadMark_seg_last hS,
    show (if IsTailMark M (cutEquiv D (.seg ⟨d, 0⟩)) then 1 else 0) =
      if D.IsHalfTail M d then 1 else 0 from if_congr Iff.rfl rfl rfl]
  have hL := isPushable_compressedRegions (D := D) hS
  have hon : ∀ (i : Fin (D.count d + 1)) {j : Fin (D.count d + 1)},
      cutEquiv D (.seg ⟨d, i⟩) ∈ M → IsOff S d → False := fun i _ e ho =>
    ho.1 (mem_compressedRegions.1 (h.part.subset e) : D.IsCompressedDart S (.seg _))
  have hoff : ∀ (i : Fin (D.count d + 1)), IsOff S d →
      (C.cut D).flip (cutEquiv D (.seg ⟨d, i⟩)) ∉ M := fun i ho e => by
    rw [cut_flip] at e
    exact ho.2 (mem_compressedRegions.1 (h.part.subset e) : D.IsCompressedDart S (.seg _))
  have key : ∀ i : Fin (D.count d),
      ((if IsTailMark M (cutEquiv D (.seg ⟨d, i.succ⟩)) then 1 else 0) +
        if IsHeadMark M (cutEquiv D (.seg ⟨d, i.castSucc⟩)) then 1 else 0) =
      if IsOff S d then 1 else 0 := by
    intro i
    by_cases ho : IsOff S d
    · have ht : IsTailMark M (cutEquiv D (.seg ⟨d, i.succ⟩)) ↔
          D.halfSide M (D.arc ⟨d, i⟩) = true := by
        have hp : (C.cut D).next⁻¹ (cutEquiv D (.seg ⟨d, i.succ⟩)) =
            cutEquiv D (.along (D.arc ⟨d, i⟩)) := by
          rw [Perm.inv_eq_iff_eq, cut_next]
          simp only [cutNext, D.arc_arc]
          rfl
        rw [IsTailMark, hp, cut_flip, cut_flip]
        refine ⟨fun e => decide_eq_true e.2.2, fun e => ⟨fun e' => hon _ (j := 0) e' ho,
          fun e' => hoff i.succ ho ?_, of_decide_eq_true e⟩⟩
        rwa [cut_flip]
      have hh : IsHeadMark M (cutEquiv D (.seg ⟨d, i.castSucc⟩)) ↔
          D.halfSide M ⟨d, i⟩ = true := by
        rw [IsHeadMark, cut_next,
          D.cutNext_seg_eq_along (x := ⟨d, i.castSucc⟩) (q := ⟨d, i⟩) rfl rfl, cut_flip, cut_flip]
        refine ⟨fun e => decide_eq_true e.2.2, fun e => ⟨fun e' => hon _ (j := 0) e' ho,
          fun e' => hoff i.castSucc ho ?_, of_decide_eq_true e⟩⟩
        rwa [cut_flip]
      rw [if_pos ho, if_congr ht rfl rfl, if_congr hh rfl rfl, h.halfSide_arc]
      cases D.halfSide M ⟨d, i⟩ <;> rfl
    · rw [if_neg ho, if_neg, if_neg]
      · exact fun e => ho ((Pattern.isHeadMark_seg_of_lt i.castSucc i.2).1
          ((h.part.isHeadMark_iff hL _).2 (.inl e)))
      · exact fun e => ho ((Pattern.isTailMark_seg_of_pos hS i.succ (Nat.succ_pos i.1)).1
          (h.part.isTailMark hL e))
  have hsum := (Finset.sum_add_distrib (s := Finset.univ)
    (f := fun i : Fin (D.count d) =>
      if IsTailMark M (cutEquiv D (.seg ⟨d, i.succ⟩)) then 1 else 0)
    (g := fun i : Fin (D.count d) =>
      if IsHeadMark M (cutEquiv D (.seg ⟨d, i.castSucc⟩)) then 1 else 0)).symm
  rw [Finset.sum_congr rfl fun i _ => key i] at hsum
  have hn : (∑ _i : Fin (D.count d), if IsOff S d then 1 else 0) = D.offCount S d := by
    simp [offCount]
  omega

end IsSheetHalf

/-- A colour that changes at every point: twice the coloured gaps are the points and the two
ends. -/
theorem two_mul_card_alternating (n : ℕ) (a : Fin (n + 1) → Bool)
    (h : ∀ i : Fin n, a i.succ = !a i.castSucc) :
    2 * Nat.card {i // a i = true} =
      n + (if a 0 = true then 1 else 0) + if a (Fin.last n) = true then 1 else 0 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction n with
  | zero =>
    rw [Fin.sum_univ_one, show Fin.last 0 = 0 from rfl]
    cases a 0 <;> rfl
  | succ n ih =>
    have e := ih (fun i => a i.castSucc) fun i => by
      have := h i.castSucc
      rwa [Fin.succ_castSucc] at this
    have hl := h (Fin.last n)
    rw [Fin.succ_last] at hl
    rw [Fin.castSucc_zero] at e
    rw [Fin.sum_univ_castSucc, Nat.mul_add, e, hl]
    cases a (Fin.last n).castSucc <;> simp <;> omega

/-- Off the copy of the surface the regions of a set of the cut are left as wholes. -/
theorem isSaturated_notBeside {M : Finset (Fin (C.cut D).size)} :
    ((Perm.SameCycle.setoid (C.cut D).next).comap Subtype.val).IsSaturated
      {u : {u // u ∈ M} | ∀ q, (cutEquiv D).symm u.1 ≠ .beside q} := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ (e : (C.cut D).next.SameCycle u v) hK q hq
  obtain ⟨a, rfl⟩ := (cutEquiv D).surjective u
  obtain ⟨n, hn⟩ := e.symm.exists_nat_pow_eq
  rw [Equiv.symm_apply_eq] at hq
  change v = _ at hq
  rw [hq, Perm.coe_pow, iterate_cut_next] at hn
  have hbes : ∀ k, ∃ r, D.cutNext^[k] (.beside q) = .beside r := by
    intro k
    induction k with
    | zero => exact ⟨q, rfl⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨D.arc (D.flipPoint r), by rw [iterate_succ_apply', hr]; rfl⟩
  obtain ⟨r, hr⟩ := hbes n
  rw [hr] at hn
  exact hK r ((Equiv.symm_apply_eq _).2 hn.symm)

namespace IsSheetHalf

variable (h : D.IsSheetHalf S M)
include h

open Classical in
/-- The points at the vertices, summed over a set of darts: each coloured dart of the sheet gives
two, seen along its edge there from either end. -/
theorem sum_halfTail (hS : C.IsLakeSheet S) (q : Fin C.size → Prop) [DecidablePred q] :
    ∑ d with q d, (if D.IsHalfTail M d then 1 else 0) =
      ∑ u ∈ S with q (C.rot u), if D.halfColour M ⟨u, 0⟩ = true then 1 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ => C.rot u) (fun u hu => ?_) (fun u _ v _ e => C.rot.injective e)
    (fun d hd => ?_) fun _ _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu.1.2, (h.isHalfTail_rot hS hu.1.1).2 hu.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨u, hu, hc, rfl⟩ := h.exists_rot_eq_of_isHalfTail hS.pushable hd.2
    exact ⟨u, by simp [hu, hd.1, hc], rfl⟩

/-- **The coloured vertices** are as many as the edges leaving the sheet there. -/
theorem halfVertices_eq (hS : C.IsLakeSheet S) (hv : C.HasSheetVertices S) :
    D.halfVertices M =
      Nat.card (Quotient (C.endSetoid.comap
        (Subtype.val : {d // D.IsHalfTail M d} → Fin C.size))) := by
  let f : {d // D.halfColour M ⟨d, 0⟩ = true} → {d // D.IsHalfTail M d} := fun u =>
    ⟨C.rot u.1, (h.isHalfTail_rot hS (h.mem_of_halfColour (x := ⟨u.1, 0⟩) u.2)).2 u.2⟩
  have hrot : ∀ d, C.vertexSetoid d (C.rot d) := fun d => Relation.EqvGen.rel _ _ (.inl rfl)
  have hchain : ∀ {x y}, C.endSetoid x y → C.vertexSetoid x y := fun {x y} e => by
    induction e with
    | rel a b e =>
      rw [e.2]
      refine Setoid.trans' _ (Relation.EqvGen.rel a (C.next (C.glue a)) (.inr ⟨e.1, rfl⟩))
        (Setoid.symm' _ ?_)
      have := hrot (C.flip (C.glue a))
      rwa [← C.next_flip, C.flip_flip] at this
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  refine Nat.card_eq_of_bijective
    (Quotient.map f fun u v e => hv.sheet u.1 (h.mem_of_halfColour (x := ⟨u.1, 0⟩) u.2) v.1
      (h.mem_of_halfColour (x := ⟨v.1, 0⟩) v.2) e) ⟨fun a b => ?_, fun q => ?_⟩
  · induction a using Quotient.inductionOn with | _ u => ?_
    induction b using Quotient.inductionOn with | _ v => ?_
    intro e
    refine Quotient.sound ?_
    show C.vertexSetoid u.1 v.1
    exact Setoid.trans' _ (hrot u.1) (Setoid.trans' _
      (hchain (Quotient.exact e :)) (Setoid.symm' _ (hrot v.1)))
  · induction q using Quotient.inductionOn with | _ d => ?_
    obtain ⟨u, hu, hc, hd⟩ := h.exists_rot_eq_of_isHalfTail hS.pushable d.2
    exact ⟨⟦⟨u, hc⟩⟧, congrArg _ (Subtype.ext hd)⟩

/-- Points of the sheet: half of them have the side. -/
theorem two_mul_card_halfSide (hS : C.IsPushable S) :
    2 * Nat.card {q : Point D.count // q.1 ∈ S ∧ D.halfSide M q = true} =
      ∑ d ∈ S, D.count d := by
  let e : {q : Point D.count // q.1 ∈ S ∧ D.halfSide M q = true} ≃
      {q : Point D.count // q.1 ∈ S ∧ ¬ D.halfSide M q = true} :=
    D.arc.subtypeEquiv fun q => by
      rw [hS.mem_iff_of_sameRegion (D.sameRegion_arc q), h.halfSide_arc]
      cases D.halfSide M q <;> simp
  rw [← D.card_points_mem S, two_mul]
  conv_lhs => arg 2; rw [Nat.card_congr e]
  rw [← Nat.card_sum]
  exact Nat.card_congr ((Equiv.sumCongr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q : Point D.count => q.1 ∈ S)
      fun q => D.halfSide M q = true).symm
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun q : Point D.count => q.1 ∈ S)
      fun q => ¬ D.halfSide M q = true).symm).trans (Equiv.sumCompl _))

/-- The inner edges of a half: at each point of the sheet, one pair of sides. -/
theorem innerEdgeEnds_eq (hS : C.IsLakeSheet S) :
    (C.cut D).innerEdgeEnds M = ∑ d ∈ S, D.count d := by
  classical
  rw [← h.two_mul_card_halfSide hS.pushable, innerEdgeEnds, ← Nat.card_eq_finsetCard, two_mul,
    ← Nat.card_sum]
  have hmem : ∀ u : D.CutDart, (cutEquiv D u ∈ M ∧ (C.cut D).flip (cutEquiv D u) ∈ M) ↔
      ∃ q : {q : Point D.count // q.1 ∈ S ∧ D.halfSide M q = true},
        u = .along q.1 ∨ u = .beside q.1 := by
    intro u
    rw [cut_flip]
    constructor
    · rintro ⟨e₁, e₂⟩
      have c₁ := mem_compressedRegions.1 (h.part.subset e₁)
      have c₂ := mem_compressedRegions.1 (h.part.subset e₂)
      rcases u with x | q | q
      · exact absurd c₂ (hS.apart x.1 c₁)
      · exact ⟨⟨q, c₁, decide_eq_true e₂⟩, .inl rfl⟩
      · exact ⟨⟨q, c₂, decide_eq_true e₁⟩, .inr rfl⟩
    · rintro ⟨⟨q, hq, ht⟩, e⟩
      have hb : cutEquiv D (.beside q) ∈ M := of_decide_eq_true ht
      have ha : cutEquiv D (.along q) ∈ M := by
        have := h.part.flip_mem _ hb (by rw [cut_flip]; exact mem_compressedRegions.2 hq)
        rwa [cut_flip] at this
      rcases e with rfl | rfl
      exacts [⟨ha, hb⟩, ⟨hb, ha⟩]
  refine (Nat.card_eq_of_bijective (Sum.elim
    (fun q : {q : Point D.count // q.1 ∈ S ∧ D.halfSide M q = true} =>
      (⟨cutEquiv D (.along q.1), Finset.mem_filter.2 ((hmem _).2 ⟨q, .inl rfl⟩)⟩ : {x // x ∈ _}))
    fun q => ⟨cutEquiv D (.beside q.1), Finset.mem_filter.2 ((hmem _).2 ⟨q, .inr rfl⟩)⟩)
    ⟨?_, ?_⟩).symm
  · rintro (⟨q, hq⟩ | ⟨q, hq⟩) (⟨r, hr⟩ | ⟨r, hr⟩) e <;>
      have e := (cutEquiv D).injective (congrArg Subtype.val e :) <;> simp at e <;> simp [e]
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := (cutEquiv D).surjective v
    obtain ⟨q, e | e⟩ := (hmem u).1 (Finset.mem_filter.1 hv)
    · exact ⟨.inl q, Subtype.ext (by subst e; rfl)⟩
    · exact ⟨.inr q, Subtype.ext (by subst e; rfl)⟩

/-- **The regions of a half**: its faces and one for each curve of `D`. -/
theorem regionCount_eq :
    (C.cut D).regionCount M = D.halfFaces M + numCircles D.flipPoint D.arc := by
  let K : Set {u // u ∈ M} := {u | ∀ q, (cutEquiv D).symm u.1 ≠ .beside q}
  have hsat : ((Perm.SameCycle.setoid (C.cut D).next).comap Subtype.val).IsSaturated K :=
    isSaturated_notBeside
  rw [regionCount, NormalSurfaces.card_quotient_eq_add_of_isSaturated _ hsat]
  congr 1
  · let g : {x // D.halfColour M x = true} → K := fun x =>
      ⟨⟨cutEquiv D (.seg x.1), of_decide_eq_true x.2⟩, fun q e => by simp at e⟩
    refine (Nat.card_eq_of_bijective (Quotient.map g fun x y e => ?_)
      ⟨fun a b => ?_, fun u => ?_⟩).symm
    · have e : D.faceSetoid x.1 y.1 := e
      rw [faceSetoid_eq] at e
      obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq e
      rw [Perm.coe_pow, show ⇑D.nextPerm = D.nextGap from funext D.nextPerm_apply] at hn
      show (C.cut D).next.SameCycle _ _
      have := sameRegion_iterate_nextGap (P := D) x.1 n
      rw [hn] at this
      exact this
    · induction a using Quotient.inductionOn with | _ x => ?_
      induction b using Quotient.inductionOn with | _ y => ?_
      intro e
      obtain ⟨n, hn⟩ :=
        (Quotient.exact e : (C.cut D).next.SameCycle _ _).exists_nat_pow_eq
      rw [Perm.coe_pow, iterate_cut_next] at hn
      obtain ⟨k, hk⟩ := exists_iterate_nextGap ((cutEquiv D).injective hn)
      refine Quotient.sound ?_
      show D.faceSetoid x.1 y.1
      rw [faceSetoid_eq]
      exact ⟨k, by rw [zpow_natCast, Perm.coe_pow,
        show ⇑D.nextPerm = D.nextGap from funext D.nextPerm_apply, hk]⟩
    · induction u using Quotient.inductionOn with | _ u => ?_
      obtain ⟨⟨v, hv⟩, hK⟩ := u
      obtain ⟨w, rfl⟩ := (cutEquiv D).surjective v
      rcases w with x | q | q
      · exact ⟨⟦⟨x, decide_eq_true hv⟩⟧, rfl⟩
      · refine ⟨⟦⟨(D.arc q).place, decide_eq_true ?_⟩⟧, Quotient.sound ?_⟩
        · have := (h.part.next_mem (cutEquiv D (.along q))).2 hv
          rwa [cut_next] at this
        · show (C.cut D).next.SameCycle _ _
          refine Perm.SameCycle.symm ⟨1, ?_⟩
          simp only [zpow_one]
          exact cut_next D _
      · exact absurd (Equiv.symm_apply_apply _ _) (hK q)
  · let g : (Kᶜ : Set {u // u ∈ M}) → Point D.count := fun u => (not_forall_not.1 u.2).choose
    have hg : ∀ u, u.1.1 = cutEquiv D (.beside (g u)) := fun u =>
      (Equiv.symm_apply_eq _).1 (not_forall_not.1 u.2).choose_spec
    have hside : ∀ u, D.halfSide M (g u) = true := fun u => decide_eq_true (hg u ▸ u.1.2)
    have hiter : ∀ n q, D.cutNext^[n] (.beside q) =
        .beside (((D.arc * D.flipPoint) ^ n) q) := by
      intro n q
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, pow_succ']; rfl
    have hwd : ∀ u v : (Kᶜ : Set {u // u ∈ M}), (C.cut D).next.SameCycle u.1.1 v.1.1 →
        circleSetoid D.flipPoint D.arc (g u) (g v) := fun u v e => by
      obtain ⟨n, hn⟩ := e.exists_nat_pow_eq
      rw [hg u, hg v, Perm.coe_pow, iterate_cut_next, hiter] at hn
      refine (circleSetoid_iff_sameCycle D.flipPoint_flipPoint D.arc_arc _ _).2 (.inl ⟨n, ?_⟩)
      rw [zpow_natCast]
      exact CutDart.beside.inj ((cutEquiv D).injective hn)
    refine Nat.card_eq_of_bijective (Quotient.map g fun u v e => hwd u v e)
      ⟨fun a b => ?_, fun q => ?_⟩
    · induction a using Quotient.inductionOn with | _ u => ?_
      induction b using Quotient.inductionOn with | _ v => ?_
      intro e
      have hkeep : ∀ n q, D.halfSide M (((D.arc * D.flipPoint) ^ n) q) = D.halfSide M q := by
        intro n q
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, Perm.mul_apply, h.halfSide_arc, h.halfSide_flipPoint,
            Bool.not_not, ih]
      rcases (circleSetoid_iff_sameCycle D.flipPoint_flipPoint D.arc_arc _ _).1
        (Quotient.exact e :) with e | e <;> obtain ⟨n, hn⟩ := e.exists_nat_pow_eq
      · refine Quotient.sound ?_
        show (C.cut D).next.SameCycle u.1.1 v.1.1
        refine ⟨n, ?_⟩
        rw [zpow_natCast, hg u, hg v, Perm.coe_pow, iterate_cut_next, hiter, hn]
      · have := hkeep n (D.flipPoint (g u))
        rw [hn, hside, h.halfSide_flipPoint, hside] at this
        simp at this
    · induction q using Quotient.inductionOn with | _ q => ?_
      have key : ∀ r, D.halfSide M r = true → circleSetoid D.flipPoint D.arc r q →
          ∃ u, (Quotient.map g fun u v e => hwd u v e :
            Quotient
              (((Perm.SameCycle.setoid (C.cut D).next).comap Subtype.val).comap Subtype.val) →
              Quotient (circleSetoid D.flipPoint D.arc)) u = ⟦q⟧ := fun r hr hrq => by
        let u : (Kᶜ : Set {u // u ∈ M}) :=
          ⟨⟨cutEquiv D (.beside r), of_decide_eq_true hr⟩,
            fun e => e r (Equiv.symm_apply_apply _ _)⟩
        refine ⟨⟦u⟧, Quotient.sound ?_⟩
        rwa [show g u = r from (CutDart.beside.inj ((cutEquiv D).injective (hg u))).symm]
      by_cases hq : D.halfSide M q = true
      · exact key q hq (Setoid.refl' _ _)
      · exact key (D.flipPoint q) (by rw [h.halfSide_flipPoint]; simp [hq])
          (Setoid.symm' _ (circleSetoid_left _ _ q))

open Classical in
/-- The coloured gaps on the sheet, at some edges: twice their number. -/
theorem two_mul_card_halfColour (hS : C.IsPushable S) (q : Fin C.size → Prop) [DecidablePred q] :
    2 * Nat.card {x // D.halfColour M x = true ∧ q x.1} =
      ∑ d ∈ S with q d, (D.count d + (if D.halfColour M ⟨d, 0⟩ = true then 1 else 0) +
        if D.halfColour M ⟨d, Fin.last _⟩ = true then 1 else 0) := by
  let e : {x : Place D.count // D.halfColour M x = true ∧ q x.1} ≃
      Σ d : {d // d ∈ S.filter fun d => q d}, {i : Fin (D.count d.1 + 1) //
        D.halfColour M ⟨d.1, i⟩ = true} :=
    { toFun := fun x => ⟨⟨x.1.1, Finset.mem_filter.2 ⟨h.mem_of_halfColour x.2.1, x.2.2⟩⟩,
        ⟨x.1.2, x.2.1⟩⟩
      invFun := fun y => ⟨⟨y.1.1, y.2.1⟩, y.2.2, (Finset.mem_filter.1 y.1.2).2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.mul_sum, ← Finset.sum_coe_sort (S.filter _)]
  refine Finset.sum_congr rfl fun d _ => two_mul_card_alternating _ _ fun i => ?_
  have hd := (Finset.mem_filter.1 d.2).1
  rw [show (⟨d.1, i.castSucc⟩ : Place D.count) = D.gapBefore ⟨d.1, i⟩ from rfl,
    h.halfColour_gapBefore hd, show (⟨d.1, i.succ⟩ : Place D.count) = Point.place ⟨d.1, i⟩ from rfl,
    h.halfColour_place hS hd]

/-- A sum over the sheet of values at last gaps is one at first gaps. -/
theorem sum_halfColour_last (hS : C.IsPushable S) (q : Fin C.size → Prop) [DecidablePred q] :
    ∑ d ∈ S with q d, (if D.halfColour M ⟨d, Fin.last _⟩ = true then 1 else 0) =
      ∑ u ∈ S with q (C.next⁻¹ u), if D.halfColour M ⟨u, 0⟩ = true then 1 else 0 := by
  classical
  refine Finset.sum_equiv C.next (fun d => ?_) fun d _ => ?_
  · simp only [Finset.mem_filter, hS.next_mem,
      show C.next⁻¹ (C.next d) = d from C.next.symm_apply_apply d]
  · rw [h.halfColour_corner]

/-- **The key of a half.** -/
theorem pushoffKey_add_eq (hS : C.IsLakeSheet S) (hv : C.HasSheetVertices S) :
    pushoffKey (h.pushable hS.pushable) + 4 * D.eulerChar +
        4 * (D.halfVertices M + D.halfFaces M) =
      (pushoff (h.pushable hS.pushable)).crossings + 2 * D.halfEdgeEnds M := by
  classical
  set gA : Fin C.size → ℕ := fun d =>
    (if D.IsHalfTail M d then 1 else 0) + if D.IsHalfTail M (C.flip d) then 1 else 0 with hgA
  have hcount : (h.halfSurface hS.pushable).count = D.offCount S + gA :=
    funext (h.count_halfSurface hS.pushable)
  have hlin : (C.cut D).linKey (pushoff (h.pushable hS.pushable)).count =
      C.linKey (D.offCount S) + C.linKey gA := by
    rw [← linKey_lift (h.isOnSegments_pushoff hS.pushable), ← linKey_add, ← hcount]
    rfl
  have hsplit : C.linKey D.count = C.linKey (D.offCount S) + C.linKey (D.onCount S) := by
    rw [← linKey_add, offCount_add_onCount]
  have hon := D.linKey_onCount hS.pushable
  have hG := congrArg (Nat.cast : ℕ → ℤ) (D.sum_glued_onCount hS)
  push_cast at hG
  rw [hG] at hon
  have hχ := D.four_mul_eulerChar_eq
  rw [Contraction.numCircles_comm D.arc D.flipPoint] at hχ
  -- the points at the vertices
  have hV : D.halfVertices M = ∑ r ∈ C.edgeReps, gA r := by
    rw [h.halfVertices_eq hS hv,
      card_chain_quotient_eq _ fun x hx => h.isHalfTail_flip_glue hS.pushable hx]
  let a₀ := ∑ u ∈ S, if D.halfColour M ⟨u, 0⟩ = true then 1 else 0
  have hflip : ∀ (q : Fin C.size → Prop) [DecidablePred q],
      ∑ d with q d, (if D.IsHalfTail M (C.flip d) then 1 else 0) =
        ∑ d with q (C.flip d), (if D.IsHalfTail M d then 1 else 0) := fun q _ => by
    refine Finset.sum_equiv C.flip (fun d => ?_) fun d _ => rfl
    simp [C.flip_flip]
  have hall : ∑ d, gA d = 2 * a₀ := by
    have h1 := h.sum_halfTail hS fun _ => True
    have h2 := hflip fun _ => True
    simp only [Finset.filter_true] at h1 h2
    simp only [hgA, Finset.sum_add_distrib, h2, h1]
    omega
  have hkind : ∀ u, C.kind (C.rot u) = C.kind (C.flip u) := fun u => by
    rw [← C.next_flip, next_apply, C.kind_next]
  have hkind' : ∀ u, C.kind (C.flip (C.rot u)) = C.kind (C.flip (C.next⁻¹ u)) := fun u => by
    rw [← C.kind_next (C.flip (C.rot u)), ← next_apply, C.next_flip, next_inv_apply, C.flip_flip]
    congr 1
    rw [eq_comm, Perm.inv_eq_iff_eq, C.rot_rot_rot]
  have hnong : ∑ d with C.kind d ≠ .glued, gA d =
      (∑ u ∈ S with C.kind (C.flip u) ≠ .glued, if D.halfColour M ⟨u, 0⟩ = true then 1 else 0) +
        ∑ d ∈ S with C.kind (C.flip d) ≠ .glued,
          if D.halfColour M ⟨d, Fin.last _⟩ = true then 1 else 0 := by
    rw [h.sum_halfColour_last hS.pushable]
    simp only [hgA, Finset.sum_add_distrib, hflip fun d => C.kind d ≠ .glued,
      h.sum_halfTail hS fun d => C.kind d ≠ .glued,
      h.sum_halfTail hS fun d => C.kind (C.flip d) ≠ .glued, hkind, hkind']
  -- the gaps
  have hlast : ∑ d ∈ S, (if D.halfColour M ⟨d, Fin.last _⟩ = true then 1 else 0) = a₀ := by
    have := h.sum_halfColour_last hS.pushable fun _ => True
    simpa only [Finset.filter_true] using this
  have hgaps : 2 * Nat.card {x // D.halfColour M x = true} = ∑ d ∈ S, D.count d + 2 * a₀ := by
    have := h.two_mul_card_halfColour hS.pushable fun _ => True
    simp only [Finset.filter_true, and_true, Finset.sum_add_distrib, hlast] at this
    omega
  have hgapsm := h.two_mul_card_halfColour hS.pushable fun d => C.kind (C.flip d) ≠ .glued
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hgapsm
  have hGS := Finset.sum_filter_add_sum_filter_not S (fun d => C.kind (C.flip d) = .glued) D.count
  have hR := h.regionCount_eq
  have hI := h.innerEdgeEnds_eq hS
  have hlinA : C.linKey gA = 4 * (D.halfVertices M : ℤ) -
      ((∑ d, gA d : ℕ) + (∑ d with C.kind d ≠ .glued, gA d : ℕ)) := by
    rw [linKey, hV]
    push_cast
    ring
  rw [hall, hnong] at hlinA
  simp only [pushoffKey, halfEdgeEnds, hlin, hR, hI]
  have hgaps' := congrArg (Nat.cast : ℕ → ℤ) hgaps
  have hgapsm' := congrArg (Nat.cast : ℕ → ℤ) hgapsm
  have hGS' := congrArg (Nat.cast : ℕ → ℤ) hGS
  push_cast at hlinA hgaps' hgapsm' hGS' ⊢
  linarith

end IsSheetHalf

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
