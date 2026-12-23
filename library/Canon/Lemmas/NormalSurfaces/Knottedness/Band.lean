/-
Bands on patterns.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Chords
import Canon.Lemmas.NormalSurfaces.Knottedness.Carrier
import Canon.Lemmas.NormalSurfaces.Knottedness.Cost
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Count
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Lemmas.NormalSurfaces.Pattern.FlagBand

/-!
# Bands

A band exchanges the arcs at two facing points, in their region and in the one glued to it. On the
double of the surface it is one band of flag surfaces when the region is a lake and two when it is
glued. So a band does not raise the cost when the points are on one curve of a two-sided surface
and crossed oppositely, or, in a lake, when they are on different components.

## Main definitions

* `PatternedComplex.Pattern.IsBandable`: facing, from the glued region as well.
* `PatternedComplex.Pattern.band`.

## Main results

* `PatternedComplex.Pattern.cost_band_le_of_sameCurve`,
  `PatternedComplex.Pattern.cost_band_le_of_not_connected`.
* `PatternedComplex.Pattern.eulerChar_band`: a band in a lake along one curve adds one.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

/-- The exchange on one of two copies is the exchange there. -/
theorem repair_prodCongrLeft {Φ : Type*} [DecidableEq Φ] (f : Bool → Perm Φ) (a b : Φ)
    (i : Bool) : repair (prodCongrLeft f) (a, i) (b, i) =
      prodCongrLeft (Function.update f i (repair (f i) a b)) := by
  refine Equiv.ext fun u => ?_
  obtain ⟨x, j⟩ := u
  have hswap : ∀ y k, swap ((f i a, i) : Φ × Bool) (b, i) (y, k) =
      if k = i then (swap (f i a) b y, k) else (y, k) := by
    intro y k
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, swap_apply_def, swap_apply_def]
      split_ifs <;> simp_all
    · rw [if_neg hk, swap_apply_of_ne_of_ne (by simp [hk]) (by simp [hk])]
  show repair _ _ _ (x, j) = _
  simp only [repair, Perm.mul_apply, prodCongrLeft_apply, hswap]
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

/-- The double of a permutation, as one on each copy. -/
theorem doublePerm_eq_prodCongrLeft {Φ : Type*} (r : Perm Φ) :
    doublePerm r = prodCongrLeft fun _ => r :=
  Equiv.ext fun _ => rfl

namespace Pattern

variable (P : C.Pattern)

/-- The arcs of a pattern are disjoint chords. -/
theorem isChordSystem : IsChordSystem P.arc :=
  ⟨P.arc_arc, P.arc_ne, P.sameRegion_arc, P.between_arc⟩

/-- The points face one another and so do they seen from the glued region. -/
structure IsBandable (p q : Point P.count) : Prop where
  /-- The points face one another. -/
  facing : Facing P.arc p q
  /-- So do they seen from the glued region. -/
  facing_glue : C.kind p.1 = .glued → Facing P.arc (P.gluePoint p) (P.gluePoint q)

variable {P} {p q : Point P.count}

/-- The points of a band are of one kind. -/
theorem IsBandable.kind_eq (h : P.IsBandable p q) : C.kind q.1 = C.kind p.1 :=
  C.kind_eq_of_sameRegion h.facing.sameRegion

/-- In a lake the second exchange does nothing. -/
theorem band_eq_repair_of_lake (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) :
    FlagMove.band P.arc P.gluePoint p q = repair P.arc p q := by
  have hq : C.kind q.1 ≠ .glued := h.kind_eq ▸ hp
  rw [FlagMove.band, P.gluePoint_eq_self hp, P.gluePoint_eq_self hq]
  conv_lhs => rw [repair]
  rw [(repair_apply P.arc_arc P.arc_ne h.facing.ne).1, swap_self, ← Perm.one_def, one_mul,
    mul_one]

/-- A point of a glued region has another copy there. -/
theorem gluePoint_ne {x : Point P.count} (hx : C.kind x.1 = .glued) : P.gluePoint x ≠ x := fun e =>
  (C.glue_ne_iff x.1).2 hx (by rw [← fst_gluePoint, e])

/-- Two points of one region and their copies in the glued region differ. -/
theorem not_sameRegion_gluePoint {x : Point P.count} (hp : C.kind p.1 = .glued)
    (hx : C.SameRegion p.1 x.1) : ¬ C.SameRegion p.1 (P.gluePoint x).1 := fun e => by
  refine C.glue_not_sameCycle x.1 ((C.kind_eq_of_sameRegion hx).trans hp) ?_
  rw [fst_gluePoint] at e
  exact hx.symm.trans e

/-- **The arcs after a band are disjoint chords.** -/
theorem isChordSystem_band (h : P.IsBandable p q) :
    IsChordSystem (FlagMove.band P.arc P.gluePoint p q) := by
  have h₁ := h.facing.isChordSystem_repair P.isChordSystem
  by_cases hp : C.kind p.1 = .glued
  swap
  · rw [band_eq_repair_of_lake h hp]; exact h₁
  have hF := h.facing_glue hp
  have hreg : ∀ {x : Point P.count}, C.SameRegion p.1 x.1 →
      ¬ C.SameRegion p.1 (P.gluePoint x).1 := fun hx => not_sameRegion_gluePoint hp hx
  have hout : ∀ x, ¬ C.SameRegion p.1 x.1 → repair P.arc p q x = P.arc x := fun x hx =>
    repair_of_ne P.arc_arc (fun e => hx (e ▸ Perm.SameCycle.refl _ _))
      (fun e => hx (e ▸ P.sameRegion_arc p)) (fun e => hx (e ▸ h.facing.sameRegion))
      fun e => hx (e ▸ h.facing.sameRegion.trans (P.sameRegion_arc q))
  have gp : ¬ C.SameRegion p.1 (P.gluePoint p).1 := hreg (Perm.SameCycle.refl _ _)
  have gq : ¬ C.SameRegion p.1 (P.gluePoint q).1 := hreg h.facing.sameRegion
  refine (Facing.isChordSystem_repair h₁ ⟨hF.sameRegion, hF.ne, by rw [hout _ gp]; exact hF.arc_ne,
    fun r r₁ r₂ r₃ r₄ => ?_, by rw [hout _ gp, hout _ gq]; exact hF.side⟩ : _)
  rw [hout _ gp] at r₂
  rw [hout _ gq] at r₄
  by_cases hr : C.SameRegion p.1 r.1
  · exact iff_of_false (fun e => gp (hr.trans e.sameRegion)) fun e => gq (hr.trans e.sameRegion)
  · rw [hout r hr]
    exact hF.sep r r₁ r₂ r₃ r₄

/-- The half of a flag of the double: the copy, changed in one region of every glued pair. -/
noncomputable def half (u : Point P.count × Bool) : Bool :=
  if C.kind u.1.1 = .glued then
    xor u.2 (decide (regionKey u.1.1 < regionKey (C.glue u.1.1)))
  else u.2

/-- The ends of an arc are on one half. -/
theorem half_arc (u : Point P.count × Bool) : half (doublePerm P.arc u) = half u := by
  have h := P.sameRegion_arc u.1
  show half (P.arc u.1, u.2) = half u
  by_cases hk : C.kind u.1.1 = .glued
  · have hk' : C.kind (P.arc u.1).1 = .glued := (C.kind_eq_of_sameRegion h).trans hk
    simp only [half, if_pos hk, if_pos hk', regionKey_eq_iff.2 h,
      regionKey_eq_iff.2 (sameRegion_glue hk h)]
  · have hk' : C.kind (P.arc u.1).1 ≠ .glued := fun e => hk ((C.kind_eq_of_sameRegion h) ▸ e)
    simp only [half, if_neg hk, if_neg hk']

/-- Changing the polygon changes the half. -/
theorem half_swap (u : Point P.count × Bool) :
    half (doubleSwap P.gluePoint P.gluePoint_gluePoint u) = !half u := by
  obtain ⟨x, i⟩ := u
  rw [doubleSwap_apply]
  by_cases hk : C.kind x.1 = .glued
  · have hne := gluePoint_ne hk
    have hkey : regionKey x.1 ≠ regionKey (C.glue x.1) := fun e =>
      C.glue_not_sameCycle x.1 hk (regionKey_eq_iff.1 e)
    simp only [if_neg hne, half, fst_gluePoint, C.kind_glue, if_pos hk, C.glue_glue]
    rcases lt_or_gt_of_ne hkey with h | h <;> simp [h, h.not_gt]
  · simp [P.gluePoint_eq_self hk, half, hk]

/-- Facing points are on one half. -/
theorem half_eq (h : P.IsBandable p q) (i : Bool) : half (p, i) = half (q, i) := by
  have hs := h.facing.sameRegion
  by_cases hk : C.kind p.1 = .glued
  · simp only [half, if_pos hk, if_pos (h.kind_eq.trans hk), regionKey_eq_iff.2 hs,
      regionKey_eq_iff.2 (sameRegion_glue hk hs)]
  · simp only [half, if_neg hk, if_neg (show C.kind q.1 ≠ .glued from h.kind_eq ▸ hk)]

/-- The band on the first copy of the double. -/
noncomputable def doubleBand (p q : Point P.count) : Perm (Point P.count × Bool) :=
  FlagMove.band (doublePerm P.arc) (doubleSwap P.gluePoint P.gluePoint_gluePoint)
    (p, false) (q, false)

/-- In a lake one band makes the exchange on both copies. -/
theorem doubleBand_of_lake (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) :
    doubleBand p q = doublePerm (FlagMove.band P.arc P.gluePoint p q) := by
  have hq : C.kind q.1 ≠ .glued := h.kind_eq ▸ hp
  rw [band_eq_repair_of_lake h hp, doubleBand, FlagMove.band, doubleSwap_apply, doubleSwap_apply,
    if_pos (P.gluePoint_eq_self hp), if_pos (P.gluePoint_eq_self hq), Bool.not_false,
    doublePerm_eq_prodCongrLeft, repair_prodCongrLeft, repair_prodCongrLeft,
    doublePerm_eq_prodCongrLeft]
  congr 1
  funext i
  cases i <;> simp [Function.update]

/-- In a glued region the band on the first copy makes the exchange there and leaves the other
copy. -/
theorem doubleBand_of_glued (h : P.IsBandable p q) (hp : C.kind p.1 = .glued) :
    doubleBand p q = prodCongrLeft
      (Function.update (fun _ => P.arc) false (FlagMove.band P.arc P.gluePoint p q)) := by
  rw [doubleBand, FlagMove.band, doubleSwap_apply, doubleSwap_apply, if_neg (gluePoint_ne hp),
    if_neg (gluePoint_ne (h.kind_eq.trans hp)), doublePerm_eq_prodCongrLeft,
    repair_prodCongrLeft, repair_prodCongrLeft]
  congr 1
  funext i
  cases i <;> simp [Function.update, FlagMove.band]

/-- In a glued region a band on either copy makes the exchange. -/
theorem band_doubleBand_of_glued (h : P.IsBandable p q) (hp : C.kind p.1 = .glued) :
    FlagMove.band (doubleBand p q) (doubleSwap P.gluePoint P.gluePoint_gluePoint)
        (p, true) (q, true) =
      doublePerm (FlagMove.band P.arc P.gluePoint p q) := by
  rw [doubleBand_of_glued h hp, FlagMove.band, doubleSwap_apply, doubleSwap_apply,
    if_neg (gluePoint_ne hp), if_neg (gluePoint_ne (h.kind_eq.trans hp)),
    repair_prodCongrLeft, repair_prodCongrLeft, doublePerm_eq_prodCongrLeft]
  congr 1
  funext i
  cases i <;> simp [Function.update, FlagMove.band]

/-- The flags after a band are those of a closed surface. -/
theorem isFlagSurface_double_band (h : P.IsBandable p q) :
    FlagSurface.IsFlagSurface (doublePerm (FlagMove.band P.arc P.gluePoint p q))
      (doublePerm P.flipPoint) (doubleSwap P.gluePoint P.gluePoint_gluePoint) := by
  obtain ⟨h₁, hkeep⟩ := isFlagSurface_band P.isBorderedSurface.isFlagSurface_double (ρ := half)
    (a := (p, false)) (b := (q, false)) (fun e => h.facing.ne (congrArg Prod.fst e)) half_arc
    half_swap (half_eq h false)
  by_cases hp : C.kind p.1 = .glued
  · have h₂ := (isFlagSurface_band (r₀ := doubleBand p q) h₁ (ρ := half)
      (a := (p, true)) (b := (q, true)) (fun e => h.facing.ne (congrArg Prod.fst e)) hkeep
      half_swap (half_eq h true)).1
    rwa [band_doubleBand_of_glued h hp] at h₂
  · rwa [← doubleBand_of_lake h hp]

/-- **The band of a pattern**: the arcs at two facing points are exchanged. -/
noncomputable def band (h : P.IsBandable p q) : C.Pattern where
  count := P.count
  count_flip := P.count_flip
  count_glue := P.count_glue
  count_eq_zero_of_cap := P.count_eq_zero_of_cap
  arc := FlagMove.band P.arc P.gluePoint p q
  arc_arc := (isChordSystem_band h).arc_arc
  arc_ne := (isChordSystem_band h).arc_ne
  sameRegion_arc := (isChordSystem_band h).sameRegion
  between_arc := (isChordSystem_band h).between
  arc_glue x := by
    show _ = P.gluePoint _
    have hc := isChordSystem_band h
    set s := FlagMove.band P.arc P.gluePoint p q
    by_cases hx : C.kind x.1 = .glued
    · have hne : ∀ y : Point P.count, C.kind y.1 = .glued → P.gluePoint y ≠ y := fun _ =>
        gluePoint_ne
      have := congrArg Prod.fst ((isFlagSurface_double_band h).comm (x, false))
      rw [doubleSwap_apply, if_neg (hne x hx)] at this
      change s (P.gluePoint x) = (doubleSwap P.gluePoint _ (s x, false)).1 at this
      rwa [doubleSwap_apply,
        if_neg (hne (s x) ((C.kind_eq_of_sameRegion (hc.sameRegion x)).trans hx))] at this
    · show s (P.gluePoint x) = P.gluePoint (s x)
      rw [P.gluePoint_eq_self hx, P.gluePoint_eq_self
        (fun e => hx ((C.kind_eq_of_sameRegion (hc.sameRegion x)) ▸ e))]

/-- A band keeps a coorientation that crosses its points oppositely. -/
theorem isCoorientation_band {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (h : P.IsBandable p q) (hpq : s p ≠ s q) : (band h).IsCoorientation s where
  flip := hs.flip
  glue := hs.glue
  arc x := by
    show s (FlagMove.band P.arc P.gluePoint p q x) = !s x
    have hq : s q = !s p := (Bool.eq_not_iff).2 hpq.symm
    have key : ∀ (τ : Perm (Point P.count)) (a b : Point P.count), (∀ y, τ (τ y) = y) →
        (∀ y, τ y ≠ y) → (∀ y, s (τ y) = !s y) → a ≠ b → s b = !s a →
        ∀ y, s (repair τ a b y) = !s y := by
      intro τ a b hτ hτ' hsτ hab hsb y
      obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ' hab
      by_cases c₁ : y = a
      · subst c₁; rw [v1, hsb]
      by_cases c₂ : y = τ a
      · subst c₂; rw [v3, hsτ, hsτ, hsb]
      by_cases c₃ : y = b
      · subst c₃; rw [v2, hsb, Bool.not_not]
      by_cases c₄ : y = τ b
      · subst c₄; rw [v4, hsτ, hsτ, hsb, Bool.not_not]
      rw [repair_of_ne hτ c₁ c₂ c₃ c₄, hsτ]
    have h₁ := key P.arc p q P.arc_arc P.arc_ne hs.arc h.facing.ne hq
    by_cases hp : C.kind p.1 = .glued
    · refine key _ _ _ (repair_repair P.arc_arc) (repair_ne P.arc_ne) h₁
        (P.gluePoint.injective.ne h.facing.ne) ?_ x
      rw [hs.glue p hp, hs.glue q (h.kind_eq.trans hp), hq]
    · rw [band_eq_repair_of_lake h hp]
      exact h₁ x

/-- The cost of a band by the defect of the double. -/
theorem cost_band_le_of_defect (h : P.IsBandable p q)
    (hd : (band h).doubleDefect ≤ P.doubleDefect) : (band h).cost ≤ P.cost := by
  have : (band h).crossings = P.crossings := rfl
  unfold cost
  omega

/-- **A band along a curve of a two-sided surface does not raise the cost.** -/
theorem cost_band_le_of_sameCurve {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (h : P.IsBandable p q) (hsame : P.SameCurve p q) (hpq : s p ≠ s q) :
    (band h).cost ≤ P.cost := by
  refine cost_band_le_of_defect h ?_
  let D₀ := doublePerm P.arc
  let D₁ := doublePerm P.flipPoint
  let D₂ := doubleSwap P.gluePoint P.gluePoint_gluePoint
  have hcirc : ∀ (r : Perm (Point P.count × Bool)) (i : Bool),
      (∀ x, r (x, i) = (P.arc x, i)) → circleSetoid D₁ r (p, i) (q, i) := by
    intro r i hr
    exact circleSetoid_le (r := (circleSetoid D₁ r).comap fun x => (x, i))
      (fun x => by
        show circleSetoid D₁ r (x, i) (P.arc x, i)
        rw [← hr x]
        exact circleSetoid_right _ _ _)
      (fun x => circleSetoid_left D₁ r (x, i)) hsame
  have hne : ∀ i, ((p, i) : Point P.count × Bool) ≠ (q, i) := fun i e =>
    h.facing.ne (congrArg Prod.fst e)
  have hfs := P.isBorderedSurface.isFlagSurface_double
  have h₁ := defect_band_le hfs (a := (p, false)) (b := (q, false)) (hne false)
    (fun e => h.facing.arc_ne (congrArg Prod.fst e)) (ρ := half) half_arc half_swap
    (half_eq h false) (Or.inl ⟨hcirc D₀ false fun _ => rfl, fun u => s u.1,
      fun u => hs.flip u.1, fun u => hs.arc u.1, hpq⟩)
  by_cases hp : C.kind p.1 = .glued
  swap
  · rw [show FlagMove.band D₀ D₂ (p, false) (q, false) = _ from doubleBand_of_lake h hp] at h₁
    exact h₁
  obtain ⟨hfs', hkeep⟩ := isFlagSurface_band hfs (ρ := half) (hne false) half_arc half_swap
    (half_eq h false)
  change FlagSurface.IsFlagSurface (doubleBand p q) D₁ D₂ at hfs'
  have hval : ∀ x, doubleBand p q (x, true) = (P.arc x, true) := fun x => by
    simp [doubleBand_of_glued h hp, Function.update]
  have hsign : ∀ u, s (doubleBand p q u).1 = !s u.1 := fun u => by
    obtain ⟨x, _ | _⟩ := u
    · rw [doubleBand_of_glued h hp]
      simp [Function.update]
      exact (isCoorientation_band hs h hpq).arc x
    · rw [hval]
      exact hs.arc x
  have h₂ := defect_band_le hfs' (a := (p, true)) (b := (q, true)) (hne true)
    (fun e => h.facing.arc_ne (congrArg Prod.fst ((hval p).symm.trans e))) (ρ := half) hkeep
    half_swap (half_eq h true) (Or.inl ⟨hcirc _ true hval, fun u => s u.1,
      fun u => hs.flip u.1, hsign, hpq⟩)
  rw [band_doubleBand_of_glued h hp] at h₂
  exact h₂.trans h₁

/-- **A band in a lake between two components does not raise the cost.** -/
theorem cost_band_le_of_not_connected (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    (hcomp : ¬ FlagSurface.flagSetoid P.arc P.flipPoint P.gluePoint p q) :
    (band h).cost ≤ P.cost := by
  refine cost_band_le_of_defect h ?_
  have h₁ := defect_band_le P.isBorderedSurface.isFlagSurface_double (a := (p, false))
    (b := (q, false)) (fun e => h.facing.ne (congrArg Prod.fst e))
    (fun e => h.facing.arc_ne (congrArg Prod.fst e)) (ρ := half) half_arc half_swap
    (half_eq h false) (Or.inr fun e => hcomp ?_)
  · rw [show FlagMove.band _ _ ((p, false) : Point P.count × Bool) (q, false) = _ from
      doubleBand_of_lake h hp] at h₁
    exact h₁
  refine FlagSurface.flagSetoid_le (r := (FlagSurface.flagSetoid P.arc P.flipPoint
    P.gluePoint).comap Prod.fst) (fun u => FlagSurface.flagSetoid_apply₀ _ _ _ u.1)
    (fun u => FlagSurface.flagSetoid_apply₁ _ _ _ u.1) (fun u => ?_) e
  show FlagSurface.flagSetoid _ _ _ u.1 (doubleSwap P.gluePoint P.gluePoint_gluePoint u).1
  rw [doubleSwap_apply]
  split_ifs
  · exact Setoid.refl' _ _
  · exact FlagSurface.flagSetoid_apply₂ _ _ _ u.1

/-- **A band in a lake along a curve adds one to the Euler characteristic.** -/
theorem eulerChar_band {s : Point P.count → Bool} (hs : P.IsCoorientation s)
    (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) (hsame : P.SameCurve p q)
    (hpq : s p ≠ s q) : (band h).eulerChar = P.eulerChar + 1 := by
  have hc : numCircles (repair P.arc p q) P.flipPoint = numCircles P.arc P.flipPoint + 1 := by
    rw [Contraction.numCircles_comm, Contraction.numCircles_comm P.arc]
    rcases numCircles_repair P.flipPoint_flipPoint P.flipPoint_ne P.arc_arc P.arc_ne h.facing.ne
      h.facing.arc_ne with ⟨-, e, -⟩ | ⟨e, -⟩ | ⟨-, -, -, e⟩
    · exact absurd ((Contraction.circleSetoid_comm _ _).symm ▸ hsame) e
    · exact e
    · exact absurd ⟨s, hs.flip, hs.arc, hpq⟩ e
  have e₁ := P.four_mul_numCircles_arc_gluePoint
  have e₂ := (band h).four_mul_numCircles_arc_gluePoint
  have e₃ : numCircles (band h).flipPoint (band h).gluePoint =
      numCircles P.flipPoint P.gluePoint := rfl
  have e₄ : numCircles (band h).arc (band h).flipPoint = numCircles P.arc P.flipPoint + 1 := by
    rw [show (band h).arc = repair P.arc p q from band_eq_repair_of_lake h hp]
    exact hc
  change _ = ∑ d, P.count d + ∑ d with _, P.count d at e₂
  unfold eulerChar
  omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
