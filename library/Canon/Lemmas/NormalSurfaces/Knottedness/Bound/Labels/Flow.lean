/-
Labellings of the points of a two-sided surface and their flows.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Gaps.Complex
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.CutSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims

/-!
# Labellings and their flows

A labelling names some curves of a surface so that glued regions get as many named arcs between
corresponding darts. At a gap of a glued region its defect is the number of named points below
there and below on the other side, less all named points of the dart. The defects at the gaps to
which the sides of a two-sided surface turn their upper sides, signed by the crossing, are a flow
on the surface: round a point they are the changes of the number of named points beside it.

## Main definitions

* `PatternedComplex.Pattern.IsLabelling`, `labelDefect`, `labelFlow`, `labelLevel`.
* `PatternedComplex.Pattern.totalDefect`, `IsLeastLabelling`: least total defect for given
  numbers of named points of every type.

## Main results

* `PatternedComplex.Pattern.IsLabelling.isFlowOn`: the flow.
* `PatternedComplex.Pattern.labelFlow_add`: the upper and the lower flow.
* `PatternedComplex.Pattern.IsLabelling.exists_isLeastLabelling`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s ℓ : Point P.count → Bool)

/-- One for a named point, nothing for the others. -/
def labelWeight (p : Point P.count) : ℕ :=
  if ℓ p then 1 else 0

/-- A naming of whole curves that gives glued regions as many named arcs between corresponding
darts. -/
structure IsLabelling : Prop where
  /-- The ends of an arc are named alike. -/
  arc : ∀ p, ℓ (P.arc p) = ℓ p
  /-- The sides of a point are named alike. -/
  flip : ∀ p, ℓ (P.flipPoint p) = ℓ p
  /-- Glued regions have as many named arcs between corresponding darts. -/
  matching : ∀ d, C.kind d = .glued → ∀ e,
    (∑ i with (P.arc ⟨d, i⟩).1 = e, P.labelWeight ℓ ⟨d, i⟩) =
      ∑ i with (P.arc ⟨C.glue d, i⟩).1 = C.glue e, P.labelWeight ℓ ⟨C.glue d, i⟩

/-- The named points below a gap here and below it in the glued region, less all of the dart. -/
def labelDefect (x : Place P.count) : ℤ :=
  P.copiesBelow (P.labelWeight ℓ) x + P.copiesBelow (P.labelWeight ℓ) (P.glueGap x) -
    P.copiesOn (P.labelWeight ℓ) x.1

/-- The defect on the upper side of a point, signed by the crossing there. -/
def labelFlow (p : Point P.count) : ℤ :=
  if C.kind p.1 = .glued then sideSign (s p) * P.labelDefect ℓ (P.upperGap s p) else 0

/-- The named points of the dart above the upper side of a point, or below it, whichever lies
down from there, negated. -/
def labelLevel (p : Point P.count) : ℤ :=
  if s p then -P.copiesBelow (P.labelWeight ℓ) (P.upperGap s p)
  else P.copiesBelow (P.labelWeight ℓ) (P.upperGap s p) - P.copiesOn (P.labelWeight ℓ) p.1

/-- The defects of all gaps in glued regions, without signs. -/
def totalDefect : ℕ :=
  ∑ x : Place P.count with C.kind x.1 = .glued, (P.labelDefect ℓ x).natAbs

open Classical in
/-- The named points of one type on one dart. -/
noncomputable def typeNumber (d : Fin C.size) (T : Finset (Fin C.size × Fin C.size)) : ℕ :=
  (Finset.univ.filter fun i : Fin (P.count d) => ℓ ⟨d, i⟩ = true ∧ P.curveType ⟨d, i⟩ = T).card

/-- Of the labellings with the same numbers of named points of every type it has the least total
defect. -/
structure IsLeastLabelling : Prop extends P.IsLabelling ℓ where
  /-- No other has less. -/
  least : ∀ ℓ', P.IsLabelling ℓ' → P.typeNumber ℓ' = P.typeNumber ℓ →
    P.totalDefect ℓ ≤ P.totalDefect ℓ'

variable {P s ℓ}

/-- The gap after a point seen from the glued region is the one before its partner. -/
theorem glueGap_place {p : Point P.count} (hp : C.kind p.1 = .glued) :
    P.glueGap p.place = P.gapBefore (P.gluePoint p) := by
  have := p.2.2
  have : P.count (C.glue p.1) = P.count p.1 := P.count_glue _
  refine Place.ext_val (by simp [Point.place, gapBefore]) ?_
  simp only [glueGap, reverseGap, gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ,
    P.val_gluePoint hp]
  omega

/-- The copies below the gap after a point are those below it and its own. -/
theorem copiesBelow_place (w : Point P.count → ℕ) (p : Point P.count) :
    P.copiesBelow w p.place = P.copiesBelow w (P.gapBefore p) + w p := by
  obtain ⟨d, i⟩ := p
  have hset : (Finset.univ.filter fun j : Fin (P.count d) => j.1 < i.1 + 1) =
      insert i (Finset.univ.filter fun j : Fin (P.count d) => j.1 < i.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  show ∑ j with j.1 < i.1 + 1, (w ⟨d, j⟩ : ℤ) = ∑ j with j.1 < i.1, (w ⟨d, j⟩ : ℤ) + w ⟨d, i⟩
  rw [hset, Finset.sum_insert (by simp), add_comm]

/-- Both sides of a glued gap have one defect. -/
theorem labelDefect_glueGap (h : P.IsLabelling ℓ) (x : Place P.count) :
    P.labelDefect ℓ (P.glueGap x) = P.labelDefect ℓ x := by
  unfold labelDefect
  rw [P.glueGap_glueGap, fst_glueGap, copiesOn_glue h.matching]
  ring

/-- A glued gap without a strip has no defect. -/
theorem IsLabelling.labelDefect_eq_zero (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    {x : Place P.count} (hst : ¬ P.IsStrip x) (hk : C.kind x.1 = .glued) :
    P.labelDefect ℓ x = 0 := by
  have := copies_defect_eq_zero h.matching hA hst hk
  unfold labelDefect
  omega

/-- Across a strip the defect is negated. -/
theorem IsLabelling.labelDefect_stripMate (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    {x : Place P.count} (hst : P.IsStrip x) (hk : C.kind x.1 = .glued) :
    P.labelDefect ℓ (P.stripMate x) = -P.labelDefect ℓ x := by
  have := copiesBelow_strip h.matching hA
    (fun p => by simp only [labelWeight, h.arc]) hst hk
  unfold labelDefect
  omega

/-- A defect on the upper side makes a strip there. -/
theorem IsLabelling.isStrip_of_labelFlow_ne (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    {p : Point P.count} (hp : P.labelFlow s ℓ p ≠ 0) : P.IsStrip (P.upperGap s p) := by
  by_contra hst
  rw [labelFlow] at hp
  split_ifs at hp with hk
  · rw [h.labelDefect_eq_zero hA hst (by rwa [fst_upperGap]), mul_zero] at hp
    exact hp rfl
  · exact hp rfl

/-- A point in a lake or cap has no flow. -/
theorem labelFlow_eq_zero {p : Point P.count} (hp : C.kind p.1 ≠ .glued) :
    P.labelFlow s ℓ p = 0 :=
  if_neg hp

/-- **The defects on the upper sides are a flow on the surface.** -/
theorem IsLabelling.isFlowOn (h : P.IsLabelling ℓ) (hA : IsArcSystem P.arc)
    (hs : P.IsCoorientation s) :
    IsFlowOn P.arc P.flipPoint P.gluePoint (P.labelFlow s ℓ) (P.labelLevel s ℓ) where
  apply₀ p := by
    simp only [labelFlow, P.kind_arc]
    split
    next hk =>
      rw [hs.arc, sideSign_not]
      by_cases hst : P.IsStrip (P.upperGap s p)
      · rw [upperGap_arc hs hst, h.labelDefect_stripMate hA hst (by rwa [fst_upperGap])]
        ring
      · have hst' : ¬ P.IsStrip (P.upperGap s (P.arc p)) := fun e => by
          have := upperGap_arc hs e
          rw [P.arc_arc] at this
          exact hst (this ▸ e.stripMate.1)
        rw [h.labelDefect_eq_zero hA hst (by rwa [fst_upperGap]),
          h.labelDefect_eq_zero hA hst' (by rwa [fst_upperGap, P.kind_arc])]
        ring
    next => rfl
  corner p := by
    have hw : ∀ q, P.labelWeight ℓ (P.flipPoint q) = P.labelWeight ℓ q := fun q => by
      simp only [labelWeight, h.flip]
    have h₁ := P.copiesBelow_flipGap hw (P.upperGap s p)
    have h₂ := P.copiesBelow_flipGap hw (P.flipGap (P.upperGap s p))
    rw [P.flipGap_flipGap, fst_flipGap, fst_upperGap] at h₂
    rw [fst_upperGap] at h₁
    simp only [labelLevel, upperGap_flipPoint hs, hs.flip, fst_flipPoint]
    cases s p <;> simp <;> omega
  jump p hp := by
    have hk : C.kind p.1 = .glued := by_contra fun e => hp (P.gluePoint_eq_self e)
    have hT := copiesOn_glue (P := P) h.matching p.1
    simp only [labelFlow, if_pos hk, labelLevel, upperGap_gluePoint hs hk, hs.glue p hk,
      labelDefect, fst_upperGap, fst_gluePoint]
    cases s p <;> simp [sideSign] <;> omega
  nonneg p hp := by
    refine (labelFlow_eq_zero fun hk => ?_).ge
    exact (C.glue_ne_iff p.1).2 hk ((P.fst_gluePoint p).symm.trans (congrArg Sigma.fst hp))

/-- **The upper and the lower flow** add up to the name here less the name there. -/
theorem labelFlow_add {p : Point P.count}
    (hk : C.kind p.1 = .glued) :
    P.labelFlow s ℓ p + P.labelFlow (fun q => !s q) ℓ p =
      (P.labelWeight ℓ p : ℤ) - P.labelWeight ℓ (P.gluePoint p) := by
  have hk' : C.kind (P.gluePoint p).1 = .glued := by rw [fst_gluePoint, C.kind_glue, hk]
  have h₁ := copiesBelow_place (P := P) (P.labelWeight ℓ) p
  have h₂ := copiesBelow_place (P := P) (P.labelWeight ℓ) (P.gluePoint p)
  simp only [labelFlow, if_pos hk]
  cases hsp : s p
  · rw [upperGap_of_down hsp, upperGap_of_up (by simp [hsp]), labelDefect, labelDefect,
      glueGap_place hk, P.glueGap_gapBefore hk]
    simp only [sideSign, Bool.not_false, if_true, Bool.false_eq_true, if_false, gapBefore,
      Point.place] at *
    omega
  · rw [upperGap_of_up hsp, upperGap_of_down (by simp [hsp]), labelDefect, labelDefect,
      glueGap_place hk, P.glueGap_gapBefore hk]
    simp only [sideSign, Bool.not_true, if_true, Bool.false_eq_true, if_false, gapBefore,
      Point.place] at *
    omega

/-! ### Naming the others -/

/-- The others are one less the named. -/
theorem labelWeight_not (p : Point P.count) :
    (P.labelWeight (fun q => !ℓ q) p : ℤ) = 1 - P.labelWeight ℓ p := by
  cases h : ℓ p <;> simp [labelWeight, h]

/-- The others are a labelling. -/
theorem IsLabelling.not (h : P.IsLabelling ℓ) : P.IsLabelling fun p => !ℓ p where
  arc p := by simp [h.arc]
  flip p := by simp [h.flip]
  matching d hd e := by
    refine Nat.cast_injective (R := ℤ) ?_
    simp only [Nat.cast_sum, labelWeight_not, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [← Nat.cast_sum, ← Nat.cast_sum, h.matching d hd e]
    refine congrArg (fun n : ℕ => (n : ℤ) - _) ?_
    refine Finset.card_equiv (Fin.revPerm.trans (finCongr (P.count_glue d).symm)) fun i => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨C.glue d, (Fin.revPerm.trans (finCongr (P.count_glue d).symm)) i⟩ : Point P.count) =
      P.gluePoint ⟨d, i⟩ from Point.ext_val (P.fst_gluePoint ⟨d, i⟩).symm (by
        rw [P.val_gluePoint hd]
        have := i.2
        simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
        omega), P.arc_gluePoint, fst_gluePoint, C.glue.apply_eq_iff_eq]

/-- The copies below a gap when each point has one. -/
theorem copiesBelow_not (x : Place P.count) :
    P.copiesBelow (P.labelWeight fun q => !ℓ q) x = x.2.1 - P.copiesBelow (P.labelWeight ℓ) x := by
  simp only [copiesBelow, labelWeight_not, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  rw [Fin.card_filter_val_lt, min_eq_right (by omega)]

/-- The others have the opposite defects. -/
theorem labelDefect_not (x : Place P.count) :
    P.labelDefect (fun q => !ℓ q) x = -P.labelDefect ℓ x := by
  have hon : P.copiesOn (P.labelWeight fun q => !ℓ q) x.1 =
      P.count x.1 - P.copiesOn (P.labelWeight ℓ) x.1 := by
    simp [copiesOn, labelWeight_not, Finset.sum_sub_distrib]
  have hv : ((P.glueGap x).2.1 : ℤ) + x.2.1 = P.count x.1 := by
    show ((P.count x.1 - x.2.1 : ℕ) : ℤ) + _ = _
    omega
  simp only [labelDefect, copiesBelow_not, hon]
  omega

/-- The others have the opposite flow. -/
theorem labelFlow_not (p : Point P.count) :
    P.labelFlow s (fun q => !ℓ q) p = -P.labelFlow s ℓ p := by
  simp only [labelFlow, labelDefect_not]
  split <;> ring

/-- The others have as much total defect. -/
theorem totalDefect_not : P.totalDefect (fun q => !ℓ q) = P.totalDefect ℓ := by
  simp [totalDefect, labelDefect_not]

open Classical in
/-- The named and the others of one type make up the type. -/
theorem typeNumber_add_not (d : Fin C.size) (T : Finset (Fin C.size × Fin C.size)) :
    P.typeNumber ℓ d T + P.typeNumber (fun q => !ℓ q) d T =
      (Finset.univ.filter fun i : Fin (P.count d) => P.curveType ⟨d, i⟩ = T).card := by
  rw [typeNumber, typeNumber, ← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin (P.count d) => P.curveType ⟨d, i⟩ = T)
    fun i => ℓ ⟨d, i⟩ = true, Finset.filter_filter, Finset.filter_filter]
  refine congrArg₂ _ ?_ ?_ <;>
    exact congrArg Finset.card (Finset.filter_congr fun i _ => by simp [and_comm])

/-- The others of a least labelling are least. -/
theorem IsLeastLabelling.not (h : P.IsLeastLabelling ℓ) :
    P.IsLeastLabelling fun p => !ℓ p where
  toIsLabelling := h.toIsLabelling.not
  least ℓ' hℓ' he := by
    rw [totalDefect_not, ← totalDefect_not (ℓ := ℓ')]
    refine h.least _ hℓ'.not (funext₂ fun d T => ?_)
    have := typeNumber_add_not (P := P) (ℓ := ℓ') d T
    have := typeNumber_add_not (P := P) (ℓ := ℓ) d T
    have := congrFun₂ he d T
    omega

/-! ### Numbers of the types -/

open Classical in
/-- The named arcs between two darts are given by the numbers of the types that have them. -/
theorem sum_labelWeight_eq (hN : P.IsNormal) (ℓ : Point P.count → Bool) (d e : Fin C.size) :
    ∑ i with (P.arc ⟨d, i⟩).1 = e, P.labelWeight ℓ ⟨d, i⟩ =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin C.size × Fin C.size) => (d, e) ∈ T),
        P.typeNumber ℓ d T := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter
      fun T : Finset (Fin C.size × Fin C.size) => (d, e) ∈ T)
    (g := fun i => P.curveType ⟨d, i⟩) fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩]
  · refine Finset.sum_congr rfl fun T hT => ?_
    simp only [labelWeight, Finset.sum_boole, Nat.cast_id, Finset.filter_filter, typeNumber]
    refine congrArg Finset.card (Finset.filter_congr fun i _ =>
      ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩)
    have hmem : (d, e) ∈ P.curveType ⟨d, i⟩ := h.2 ▸ (Finset.mem_filter.1 hT).2
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hmem
    have he := congrArg Prod.fst hxe
    obtain rfl := hN.eq_of_sameCurve (Finset.mem_filter.1 hx).2 he.symm
    exact congrArg Prod.snd hxe
  · exact Finset.mem_image.2 ⟨⟨d, i⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, .refl _⟩,
      Prod.ext rfl (Finset.mem_filter.1 hi).2⟩

/-- Whole curves with the numbers of a labelling in every type are a labelling. -/
theorem IsLabelling.of_typeNumber (hN : P.IsNormal) {ℓ' : Point P.count → Bool}
    (h : P.IsLabelling ℓ) (harc : ∀ p, ℓ' (P.arc p) = ℓ' p)
    (hflip : ∀ p, ℓ' (P.flipPoint p) = ℓ' p) (he : P.typeNumber ℓ' = P.typeNumber ℓ) :
    P.IsLabelling ℓ' where
  arc := harc
  flip := hflip
  matching d hd e := by
    simp only [sum_labelWeight_eq hN ℓ', he, ← sum_labelWeight_eq hN ℓ]
    exact h.matching d hd e

/-- **Some labelling with given numbers has the least total defect.** -/
theorem IsLabelling.exists_isLeastLabelling (h : P.IsLabelling ℓ) :
    ∃ ℓ', P.IsLeastLabelling ℓ' ∧ P.typeNumber ℓ' = P.typeNumber ℓ := by
  classical
  obtain ⟨ℓ', hℓ', hmin⟩ := (Finset.univ.filter fun m : Point P.count → Bool =>
    P.IsLabelling m ∧ P.typeNumber m = P.typeNumber ℓ).exists_min_image P.totalDefect
      ⟨ℓ, Finset.mem_filter.2 ⟨Finset.mem_univ _, h, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ' hmin
  exact ⟨ℓ', ⟨hℓ'.1, fun m hm he => hmin m ⟨hm, he.trans hℓ'.2⟩⟩, hℓ'.2⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
