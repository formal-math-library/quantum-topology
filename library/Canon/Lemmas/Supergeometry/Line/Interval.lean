import Canon.Lemmas.Supergeometry.GermMaps
import Canon.Lemmas.Supergeometry.Line.DomainObject
import Canon.Lemmas.Supergeometry.Line.Translations

/-!
# Intervals

An isometry of the super Euclidean line over a superdomain whose time shift is nowhere negative
gives a bordism from the line `t = 0` to itself: an interval for every parameter.

## Main definitions

* `Supermanifold.line q W`: the product `S × ℝ^{1|1}` with the core `t = 0`.
* `Supermanifold.interval g h`: the interval.

## Main results

* `Supermanifold.isGluing_interval`: the gluing of two intervals.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

variable (q W) in
/-- The product of a superdomain and the super Euclidean line, with the core `t = 0`. -/
def line : LineObject (superDomain p q W) :=
  .ofDomain q (V := overOpens W) (fun _ h => h) (mem_overOpens 0)

theorem range_incl_line : range (line q W).incl = lineTime (W := W) ⁻¹' {0} :=
  range_zeroIncl (fun _ h => h) (mem_overOpens 0)

variable (g : LineIsometry ((superDomain p q W).functions ⊤))

theorem lineTime_move_inv (x : overOpens W) :
    lineTime (move g⁻¹ x) = lineTime x - domainValue g.shift (lineParam x) := by
  refine (lineTime_move g⁻¹ x).trans ((congrArg (· + _) (map_neg _ g.shift)).trans ?_)
  exact neg_add_eq_sub _ _

theorem mem_image_move (P : ℝ → Prop) {x : overOpens W} :
    x ∈ (LocalHom.ofHom (move g)).image {y : overOpens W | P (lineTime y)} ↔
      P (lineTime x - domainValue g.shift (lineParam x)) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine (congrArg P ?_).mpr hy
    exact sub_eq_of_eq_add' ((lineTime_move g y.1).trans
      (congrArg (domainValue g.shift · + _) (lineParam_move g y.1).symm))
  · exact fun h => ⟨⟨move g⁻¹ x, trivial⟩, (congrArg P (lineTime_move_inv g x)).mpr h,
      move_move_inv g x⟩

theorem mem_image_id {A : Set (overOpens W)} {y : overOpens W} :
    y ∈ (LocalHom.ofHom (.id (line q W).total)).image A ↔ y ∈ A :=
  Set.ext_iff.1 (LocalHom.image_ofHom_id (M := (line q W).total) A) y

theorem mem_remainder {y : overOpens W} :
    y ∈ LineBordism.remainder (Y₀ := line q W) (Y₁ := line q W) (.ofHom (move g))
      (.ofHom (.id (line q W).total)) ↔
        0 ≤ lineTime y ∧ lineTime y ≤ domainValue g.shift (lineParam y) := by
  refine (not_congr (or_congr (mem_image_move g fun h => 0 < h)
    (mem_image_id (q := q) (A := {x | lineTime x < 0})))).trans ?_
  exact not_or.trans ((and_congr (not_lt.trans sub_nonpos)
    (not_lt (a := lineTime y) (b := 0))).trans and_comm)

theorem mem_minus_union_core {y : overOpens W} :
    y ∈ ((line q W).minus ∪ range (line q W).incl : Set (line q W).total.space) ↔
      lineTime y ≤ 0 :=
  (or_congr (Iff.refl (lineTime y < 0)) (Set.ext_iff.1 (range_incl_line (q := q)) y)).trans
    le_iff_lt_or_eq.symm

theorem injective_move : Function.Injective (move g) :=
  Function.LeftInverse.injective (g := move g⁻¹) (move_inv_move g)

variable {g} in
/-- The interval between the points zero and `g` of the line. -/
def interval (h : ∀ s, 0 ≤ domainValue g.shift s) : LineBordism (line q W) (line q W) where
  family := (line q W).toLineFamily
  source := .ofHom (move g)
  target := .ofHom (.id _)
  isIsometry_source := (moveIsometry g).isIsometry
  isIsometry_target := (line q W).isIsometry_id
  core_subset_source := fun _ _ => trivial
  core_subset_target := fun _ _ => trivial
  injOn_source := fun _ _ _ _ h => Subtype.ext (injective_move g h)
  injOn_target := Subtype.val_injective.injOn
  disjoint_source := disjoint_left.2 fun y h₁ h₂ =>
    (sub_pos.1 ((mem_image_move g fun h => 0 < h).1 h₁)).not_ge
      ((mem_minus_union_core.1 (mem_image_id.1 h₂)).trans (h _))
  disjoint_target := disjoint_left.2 fun y h₁ h₂ => not_lt_of_ge
    (mem_minus_union_core.1 (mem_image_id.1 h₂))
      ((mem_image_id (q := q) (A := {x | 0 < lineTime x})).1 h₁)
  isProperMap_core := by
    refine (congrArg IsProperMap (funext fun _ => proj_productLine _)).mpr ?_
    exact isProperMap_band (continuous_domainValue g.shift) h fun _ => mem_remainder g
  isThickening V₀ V₁ h₀ h₁ := by
    have hO : IsOpen {y : overOpens W | (0 < lineTime y ∨ y ∈ V₁) ∧
        (lineTime y < domainValue g.shift (lineParam y) ∨ move g⁻¹ y ∈ V₀)} :=
      ((isOpen_lt continuous_const continuous_lineTime).union V₁.2).inter
        ((isOpen_lt continuous_lineTime ((continuous_domainValue _).comp
          continuous_lineParam)).union (V₀.2.preimage (move g⁻¹).toContinuousMap.continuous))
    refine fun y hy => mem_interior.2 ⟨_, fun y hy => ?_, hO, ?_⟩
    · rcases lt_or_ge (lineTime y) 0 with h | h
      · exact .inr ((mem_image_id (q := q) (A := {x | x ∈ V₁ ∧ lineTime x < 0})).2
          ⟨hy.1.resolve_left h.not_gt, h⟩)
      rcases lt_or_ge (domainValue g.shift (lineParam y)) (lineTime y) with h' | h'
      · exact .inl (.inr ⟨⟨move g⁻¹ y, trivial⟩, ⟨hy.2.resolve_left h'.not_gt,
          (sub_pos.2 h').trans_eq (lineTime_move_inv g y).symm⟩, move_move_inv g y⟩)
      · exact .inl (.inl ((mem_remainder g).2 ⟨h, h'⟩))
    · have h := (mem_remainder g).1 hy
      exact ⟨h.1.lt_or_eq.imp id fun e => h₁ (range_incl_line.superset e.symm),
        h.2.lt_or_eq.imp id fun e => h₀ (range_incl_line.superset
          ((lineTime_move_inv g y).trans (sub_eq_zero.2 e)))⟩

variable {g} {g₁ g₂ : LineIsometry ((superDomain p q W).functions ⊤)}

theorem mem_core_interval (h : ∀ s, 0 ≤ domainValue g.shift s) {y : overOpens W} :
    y ∈ (interval h).core ↔ 0 ≤ lineTime y ∧ lineTime y ≤ domainValue g.shift (lineParam y) :=
  mem_remainder g

theorem mem_range_outgoing (h : ∀ s, 0 ≤ domainValue g.shift s) (x : (interval h).core) :
    x ∈ range (interval h).outgoing.toFun ↔ lineTime (W := W) x.1 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact range_incl_line.subset y.2
  · exact fun h => ⟨⟨x.1, range_incl_line.superset h⟩, rfl⟩

theorem domainValue_shift_mul (s : W) : domainValue (g₂ * g₁).shift s =
    domainValue g₂.shift s + domainValue g₁.shift s := by
  refine (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_add _ _ _) ((map_mul _ _ _).trans
    ((congrArg (· * _) (evalAt_of_odd g₂.oddIsometry.parity_translation _)).trans
      (zero_mul _)))).trans (add_zero _))

variable (h₁ : ∀ s, 0 ≤ domainValue g₁.shift s) (h₂ : ∀ s, 0 ≤ domainValue g₂.shift s)
  (h : ∀ s, 0 ≤ domainValue (g₂ * g₁).shift s)

/-- The map of the first of two intervals to the interval that is glued from them. -/
def intervalFirst : Germ (interval h₁).core (interval h).core :=
  Quot.mk _ ⟨.ofHom (move g₂), fun _ _ => trivial, by
    rintro _ ⟨y, hy, rfl⟩
    have hy := (mem_core_interval h₁).1 hy
    have e := lineTime_move g₂ y.1
    refine (mem_core_interval h).2 ⟨(add_nonneg (h₂ _) hy.1).trans_eq e.symm, e.trans_le ?_⟩
    refine (add_le_add_right hy.2 _).trans_eq ((domainValue_shift_mul _).symm.trans ?_)
    exact congrArg (domainValue (g₂ * g₁).shift) (lineParam_move g₂ y.1).symm⟩

/-- The map of the second of two intervals to the interval that is glued from them. -/
def intervalSecond : Germ (interval h₂).core (interval h).core :=
  Quot.mk _ ⟨.ofHom (.id _), fun _ _ => trivial, by
    rintro _ ⟨y, hy, rfl⟩
    have hy := (mem_core_interval h₂).1 hy
    refine (mem_core_interval h).2 ⟨hy.1, hy.2.trans ?_⟩
    exact (le_add_of_nonneg_right (h₁ _)).trans_eq (domainValue_shift_mul _).symm⟩

theorem intervalFirst_apply (x : (interval h₁).core) :
    ((intervalFirst h₁ h₂ h).toFun x).1 = move g₂ x.1 :=
  toFun_mk_ofHom _ _ _

theorem intervalSecond_apply (x : (interval h₂).core) :
    ((intervalSecond h₁ h₂ h).toFun x).1 = x.1 :=
  toFun_mk_ofHom _ _ _

theorem bijective_interval : Function.Bijective (Sum.elim
    (fun x : ((range (interval h₁).outgoing.toFun)ᶜ : Set (interval h₁).core) =>
      (intervalFirst h₁ h₂ h).toFun x.1) (intervalSecond h₁ h₂ h).toFun) := by
  have k₁ (x : (interval h₁).core) := intervalFirst_apply h₁ h₂ h x
  have k₂ (x : (interval h₂).core) := intervalSecond_apply h₁ h₂ h x
  refine ⟨.sumElim (fun x y e => Subtype.ext (Subtype.ext ?_)) (fun x y e => Subtype.ext ?_)
    fun x y e => ?_, fun y => ?_⟩
  · exact injective_move g₂ ((k₁ _).symm.trans ((congrArg Subtype.val e).trans (k₁ _)))
  · exact (k₂ x).symm.trans ((congrArg Subtype.val e).trans (k₂ y))
  · have e := (k₁ x.1).symm.trans ((congrArg Subtype.val e).trans (k₂ y))
    have hx := (mem_core_interval h₁).1 x.1.2
    have hy := (mem_core_interval h₂).1 y.2
    have hx' : lineTime (W := W) x.1.1 ≠ 0 := fun h => x.2 ((mem_range_outgoing h₁ x.1).2 h)
    have e₁ := lineTime_move g₂ x.1.1
    have e₂ := lineParam_move g₂ x.1.1
    rw [e] at e₁ e₂
    rw [e₂, e₁] at hy
    exact hx' (((add_le_iff_nonpos_right _).1 hy.2).antisymm hx.1)
  · have hy := (mem_core_interval h).1 y.2
    rw [domainValue_shift_mul] at hy
    rcases le_or_gt (lineTime (W := W) y.1) (domainValue g₂.shift (lineParam (W := W) y.1))
      with h' | h'
    · exact ⟨.inr ⟨y.1, (mem_core_interval h₂).2 ⟨hy.1, h'⟩⟩, Subtype.ext (k₂ _)⟩
    · have e₁ := lineTime_move_inv g₂ y.1
      have e₂ := lineParam_move g₂⁻¹ y.1
      have hx : move g₂⁻¹ y.1 ∈ (interval h₁).core := by
        refine (mem_core_interval h₁).2 ?_
        rw [e₁, e₂]
        exact ⟨sub_nonneg.2 h'.le, sub_le_iff_le_add'.2 hy.2⟩
      exact ⟨.inl ⟨⟨_, hx⟩, fun hr => (sub_pos.2 h').ne' (e₁.symm.trans
        ((mem_range_outgoing h₁ ⟨_, hx⟩).1 hr))⟩,
          Subtype.ext ((k₁ _).trans (move_move_inv g₂ y.1))⟩

/-- Two intervals are glued to the interval of the product of the isometries. -/
theorem isGluing_interval :
    LineBordism.IsGluing (intervalFirst h₁ h₂ h) (intervalSecond h₁ h₂ h) :=
  ⟨⟨⟨_, rfl, (moveIsometry g₂).isIsometry⟩, ⟨_, rfl, (line q W).isIsometry_id⟩⟩,
    ⟨Quot.sound (agreeNear_ofHom_comp (move_mul g₂ g₁) _),
      Quot.sound (agreeNear_ofHom_comp (f := .id _) rfl _),
      Quot.sound ((agreeNear_ofHom_comp (f := .id _) rfl _).trans
        (agreeNear_ofHom_comp (g := .id _) rfl _).symm)⟩,
    bijective_interval h₁ h₂ h⟩

end Supermanifold

end
