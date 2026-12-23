/-
Tangles whose crossings are matched have the same codes.
-/
import Canon.Lemmas.Tangle.PresentsReparam
import Canon.Lemmas.Tangle.MarkingPoints
import Canon.Lemmas.Tangle.EventBigon
import Canon.Lemmas.Tangle.EventWindows

/-!
# Tangles with matched crossings have the same codes

The code of the plane diagram of a tangle (`TangleB.RawPD.Presents`) records which passages of the
components through the crossings lie over one another, which of two such passages is in front,
the sign of the pair of their projected velocities, and the order in which the passages follow
each other along every component.  This file makes that precise.

A *matching* of the crossings of two tangles `T` and `T'` with the same end points
(`TangleB.IsCrossingMatch`) is a relation between the parameters at which the components of `T`
pass through crossings and the parameters at which the same components of `T'` do, which is
one-to-one, keeps the order along every component, commutes with the shifts of the parameter of
a closed component by integers, and respects the three data above.  A marking of `T` by a code is
carried along a matching to a marking of `T'` by the same code
(`TangleB.RawPD.IsMarking.of_isCrossingMatch`), so that the two tangles have the same codes
(`TangleB.RawPD.Presents.of_isCrossingMatch`).

The relation is symmetric in the two tangles (`TangleB.IsCrossingMatch.symm`), which is what the
proof that a code is constant along an isotopy of plane diagrams uses
(`Canon/Lemmas/Tangle/PresentsStable.lean`).
-/

open Set

namespace TangleB

variable {a b k l : ℕ}

/-! ### The components of one tangle -/

/-- The components of a member of a family of tangles are the curves of the family. -/
theorem curve_family (F : ℝ → TangleB k l) (u : ℝ) (y : Fin k ⊕ Fin l) :
    (F u).curve y = familyCurve F y u := by
  cases y <;> rfl

/-- The components of a tangle are the curves of the constant family. -/
theorem curve_eq_familyCurve (T : TangleB k l) (y : Fin k ⊕ Fin l) :
    T.curve y = familyCurve (fun _ => T) y 0 :=
  curve_family (fun _ => T) 0 y

/-- The points of the components at the parameters of their parameter sets are points of the
tangle. -/
theorem curve_mem_carrier_of_mem (T : TangleB k l) {y : Fin k ⊕ Fin l} {τ : ℝ}
    (hτ : τ ∈ familyDomain y) : T.curve y τ ∈ T.carrier := by
  rw [curve_eq_familyCurve]
  exact EventBigon.familyCurve_mem_carrier (fun _ => T) 0 y hτ

/-- Every point of a tangle is a point of a component at a parameter of its parameter set. -/
theorem exists_curve_eq_of_mem_carrier (T : TangleB k l) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ∃ y, ∃ τ ∈ familyDomain y, T.curve y τ = p := by
  obtain ⟨y, τ, hτ, h⟩ := (mem_carrier_iff_familyCurve (fun _ => T) 0).1 hp
  exact ⟨y, τ, hτ, by rw [curve_eq_familyCurve]; exact h⟩

/-- Two parameters of the components of a tangle with the same point belong to the same
component and differ by an integer, which is zero on an arc. -/
theorem curve_eq_imp_add_intCast (T : TangleB k l) {y y' : Fin k ⊕ Fin l} {τ τ' : ℝ}
    (hτ : τ ∈ familyDomain y) (hτ' : τ' ∈ familyDomain y') (h : T.curve y τ = T.curve y' τ') :
    y = y' ∧ ∃ m : ℤ, (y.isLeft → m = 0) ∧ τ = τ' + m := by
  rw [curve_eq_familyCurve, curve_eq_familyCurve] at h
  exact familyCurve_eq_imp (fun _ => T) 0 hτ hτ' h

/-- Shifting the parameter of a closed component by an integer does not change the point. -/
theorem curve_add_intCast (T : TangleB k l) (y : Fin k ⊕ Fin l) (τ : ℝ) {z : ℤ}
    (hz : y.isLeft → z = 0) : T.curve y (τ + z) = T.curve y τ := by
  rcases y with i | j
  · rw [hz rfl, Int.cast_zero, add_zero]
  · exact circle_add_int T j τ z

/-- Shifting the parameter of a closed component by an integer does not change the velocity. -/
theorem deriv_curve_add_intCast (T : TangleB k l) (y : Fin k ⊕ Fin l) (τ : ℝ) {z : ℤ}
    (hz : y.isLeft → z = 0) : deriv (T.curve y) (τ + z) = deriv (T.curve y) τ := by
  rcases y with i | j
  · rw [hz rfl, Int.cast_zero, add_zero]
  · exact deriv_add_intCast_of_periodic (T.circle_periodic j) τ z

/-- Over a point of the plane which is a crossing and under or over a given point lies another
point of the tangle. -/
theorem exists_ne_of_proj_mem_crossings (T : TangleB k l) {p : ℝ × ℝ × ℝ}
    (h : proj p ∈ T.crossings) : ∃ q ∈ T.carrier, p ≠ q ∧ proj p = proj q := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hne, h1, h2⟩ := h
  by_cases hp : p = q₁
  · exact ⟨q₂, hq₂, hp ▸ hne, h2.symm⟩
  · exact ⟨q₁, hq₁, hp, h1.symm⟩

/-- A point of an arc over a crossing is not an end point of the arc. -/
theorem mem_Ioo_of_proj_arc_mem_crossings (T : TangleB k l) {i : Fin k} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : proj (T.arc i t) ∈ T.crossings) : t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨q, hq, hne, hpq⟩ := T.exists_ne_of_proj_mem_crossings h
  exact T.mem_Ioo_of_proj_arc_eq ht hq hne hpq

/-! ### Matchings of the crossings of two tangles -/

/-- The relation `R` matches the crossings of the tangles `T` and `T'`: the two tangles have the
same height and the same end points; `R y τ σ` relates a parameter `τ` at which the component `y`
of `T` passes through a crossing to a parameter `σ` of the same component of `T'`; every passage
of `T` and every passage of `T'` through a crossing is related to one of the other tangle; the
relation keeps the order of the parameters along a component, and is compatible with the shifts
of the parameter of a closed component by integers; two related pairs give two different points
over one point of the plane in `T` exactly when they do in `T'`, and then the same one of the two
is in front and the projected velocities form a pair of the same sign in both tangles. -/
structure IsCrossingMatch (T T' : TangleB k l) (R : Fin k ⊕ Fin l → ℝ → ℝ → Prop) : Prop where
  /-- The two tangles have the same height. -/
  height_eq : T'.height = T.height
  /-- The two tangles have the same end points. -/
  endPoint_eq : ∀ e, T'.endPoint e = T.endPoint e
  /-- Related parameters are parameters of the component. -/
  mem : ∀ y τ σ, R y τ σ → τ ∈ familyDomain y ∧ σ ∈ familyDomain y
  /-- Related parameters are passages through crossings. -/
  mem_crossings : ∀ y τ σ, R y τ σ → proj (T.curve y τ) ∈ T.crossings
  /-- Every passage of the first tangle through a crossing is related to a parameter. -/
  exists_right : ∀ y, ∀ τ ∈ familyDomain y, proj (T.curve y τ) ∈ T.crossings → ∃ σ, R y τ σ
  /-- Every passage of the second tangle through a crossing is related to a parameter. -/
  exists_left : ∀ y, ∀ σ ∈ familyDomain y, proj (T'.curve y σ) ∈ T'.crossings → ∃ τ, R y τ σ
  /-- The relation keeps the order along every component. -/
  lt_iff : ∀ y τ σ τ₂ σ₂, R y τ σ → R y τ₂ σ₂ → (τ < τ₂ ↔ σ < σ₂)
  /-- The relation commutes with the shifts of the parameter of a closed component. -/
  add_int : ∀ (j : Fin l) (τ σ : ℝ) (z : ℤ), R (Sum.inr j) τ σ → R (Sum.inr j) (τ + z) (σ + z)
  /-- Two related pairs are the two branches of a crossing in both tangles or in neither. -/
  cross_iff : ∀ y τ σ y' τ' σ', R y τ σ → R y' τ' σ' →
    (T.curve y τ ≠ T.curve y' τ' ∧ proj (T.curve y τ) = proj (T.curve y' τ') ↔
      T'.curve y σ ≠ T'.curve y' σ' ∧ proj (T'.curve y σ) = proj (T'.curve y' σ'))
  /-- The same branch is in front in both tangles. -/
  depth_iff : ∀ y τ σ y' τ' σ', R y τ σ → R y' τ' σ' → T.curve y τ ≠ T.curve y' τ' →
    proj (T.curve y τ) = proj (T.curve y' τ') →
    ((T.curve y τ).2.1 < (T.curve y' τ').2.1 ↔ (T'.curve y σ).2.1 < (T'.curve y' σ').2.1)
  /-- The projected velocities of the two branches form a pair of the same sign in both
  tangles. -/
  det_iff : ∀ y τ σ y' τ' σ', R y τ σ → R y' τ' σ' → T.curve y τ ≠ T.curve y' τ' →
    proj (T.curve y τ) = proj (T.curve y' τ') →
    (0 < det2 (proj (deriv (T.curve y) τ)) (proj (deriv (T.curve y') τ')) ↔
      0 < det2 (proj (deriv (T'.curve y) σ)) (proj (deriv (T'.curve y') σ')))

namespace IsCrossingMatch

variable {T T' : TangleB k l} {R : Fin k ⊕ Fin l → ℝ → ℝ → Prop}

/-- A matching relates a parameter of the first tangle to at most one parameter of the
second. -/
theorem right_unique (h : IsCrossingMatch T T' R) {y : Fin k ⊕ Fin l} {τ σ σ₂ : ℝ}
    (h1 : R y τ σ) (h2 : R y τ σ₂) : σ = σ₂ := by
  have h3 := (h.lt_iff y τ σ τ σ₂ h1 h2).not.1 (lt_irrefl τ)
  have h4 := (h.lt_iff y τ σ₂ τ σ h2 h1).not.1 (lt_irrefl τ)
  exact le_antisymm (not_lt.1 h4) (not_lt.1 h3)

/-- Two related pairs that give one point of the first tangle give one point of the second. -/
theorem curve_eq (h : IsCrossingMatch T T' R) {y y' : Fin k ⊕ Fin l} {τ σ τ' σ' : ℝ}
    (h1 : R y τ σ) (h2 : R y' τ' σ') (he : T.curve y τ = T.curve y' τ') :
    T'.curve y σ = T'.curve y' σ' := by
  obtain ⟨rfl, m, hm0, hm⟩ := T.curve_eq_imp_add_intCast (h.mem _ _ _ h1).1 (h.mem _ _ _ h2).1 he
  rcases y with i | j
  · have hm' : m = 0 := hm0 rfl
    rw [hm', Int.cast_zero, add_zero] at hm
    subst hm
    rw [h.right_unique h1 h2]
  · have h3 := h.add_int j τ' σ' m h2
    rw [← hm] at h3
    rw [h.right_unique h1 h3]
    exact T'.curve_add_intCast (Sum.inr j) σ' (by simp)

/-- Two related pairs over one point of the plane in the first tangle lie over one point of the
plane in the second. -/
theorem proj_eq (h : IsCrossingMatch T T' R) {y y' : Fin k ⊕ Fin l} {τ σ τ' σ' : ℝ}
    (h1 : R y τ σ) (h2 : R y' τ' σ') (he : proj (T.curve y τ) = proj (T.curve y' τ')) :
    proj (T'.curve y σ) = proj (T'.curve y' σ') := by
  by_cases hpt : T.curve y τ = T.curve y' τ'
  · rw [h.curve_eq h1 h2 hpt]
  · exact ((h.cross_iff _ _ _ _ _ _ h1 h2).1 ⟨hpt, he⟩).2

/-- The parameters of the second tangle that a matching relates are passages through
crossings. -/
theorem mem_crossings' (h : IsCrossingMatch T T' R) {y : Fin k ⊕ Fin l} {τ σ : ℝ}
    (h1 : R y τ σ) : proj (T'.curve y σ) ∈ T'.crossings := by
  obtain ⟨q, hq, hne, hpq⟩ := T.exists_ne_of_proj_mem_crossings (h.mem_crossings y τ σ h1)
  obtain ⟨y', τ', hτ', rfl⟩ := T.exists_curve_eq_of_mem_carrier hq
  have hc' : proj (T.curve y' τ') ∈ T.crossings := hpq ▸ h.mem_crossings y τ σ h1
  obtain ⟨σ', h2⟩ := h.exists_right y' τ' hτ' hc'
  obtain ⟨hne', hp'⟩ := (h.cross_iff _ _ _ _ _ _ h1 h2).1 ⟨hne, hpq⟩
  exact ⟨_, T'.curve_mem_carrier_of_mem (h.mem _ _ _ h1).2, _, T'.curve_mem_carrier_of_mem (h.mem _ _ _ h2).2,
    hne', rfl, hp'.symm⟩

/-- A matching of the crossings of two tangles, read backwards, is a matching. -/
theorem symm (h : IsCrossingMatch T T' R) : IsCrossingMatch T' T fun y σ τ => R y τ σ where
  height_eq := h.height_eq.symm
  endPoint_eq e := (h.endPoint_eq e).symm
  mem y σ τ hR := (h.mem y τ σ hR).symm
  mem_crossings y σ τ hR := h.mem_crossings' hR
  exists_right := h.exists_left
  exists_left := h.exists_right
  lt_iff y σ τ σ₂ τ₂ h1 h2 := (h.lt_iff y τ σ τ₂ σ₂ h1 h2).symm
  add_int j σ τ z hR := h.add_int j τ σ z hR
  cross_iff y σ τ y' σ' τ' h1 h2 := (h.cross_iff y τ σ y' τ' σ' h1 h2).symm
  depth_iff y σ τ y' σ' τ' h1 h2 hne hp := by
    obtain ⟨hne', hp'⟩ := (h.cross_iff y τ σ y' τ' σ' h1 h2).2 ⟨hne, hp⟩
    exact (h.depth_iff y τ σ y' τ' σ' h1 h2 hne' hp').symm
  det_iff y σ τ y' σ' τ' h1 h2 hne hp := by
    obtain ⟨hne', hp'⟩ := (h.cross_iff y τ σ y' τ' σ' h1 h2).2 ⟨hne, hp⟩
    exact (h.det_iff y τ σ y' τ' σ' h1 h2 hne' hp').symm

end IsCrossingMatch

/-! ### The parameters of the darts on the second tangle -/

/-- The parameter of the component `y` of the second tangle that a matching `R` relates to the
parameter `τ` of the first; on a closed component it is moved into `[0, 1)` by an integer
shift. -/
noncomputable def matchPar (R : Fin k ⊕ Fin l → ℝ → ℝ → Prop) (y : Fin k ⊕ Fin l) (τ : ℝ) : ℝ :=
  Sum.elim (fun _ => Classical.epsilon (R y τ)) (fun _ => Int.fract (Classical.epsilon (R y τ))) y

/-- The matched parameter lies in `[0, 1]` and is related to the given parameter, on a closed
component up to an integer shift. -/
theorem IsCrossingMatch.exists_matchPar {T T' : TangleB k l}
    {R : Fin k ⊕ Fin l → ℝ → ℝ → Prop} (h : IsCrossingMatch T T' R) {y : Fin k ⊕ Fin l} {τ : ℝ}
    (hτ : τ ∈ familyDomain y) (hc : proj (T.curve y τ) ∈ T.crossings) :
    matchPar R y τ ∈ Icc (0 : ℝ) 1 ∧
      ∃ z : ℤ, (y.isLeft → z = 0) ∧ R y (τ + z) (matchPar R y τ) := by
  have hR : R y τ (Classical.epsilon (R y τ)) := Classical.epsilon_spec (h.exists_right y τ hτ hc)
  rcases y with i | j
  · refine ⟨(h.mem _ _ _ hR).2, 0, fun _ => rfl, ?_⟩
    rw [Int.cast_zero, add_zero]
    exact hR
  · refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      -⌊Classical.epsilon (R (Sum.inr j) τ)⌋, by simp, ?_⟩
    have h2 := h.add_int j τ _ (-⌊Classical.epsilon (R (Sum.inr j) τ)⌋) hR
    have e : Classical.epsilon (R (Sum.inr j) τ) +
        ((-⌊Classical.epsilon (R (Sum.inr j) τ)⌋ : ℤ) : ℝ) =
        matchPar R (Sum.inr j) τ := by
      change _ = Int.fract (Classical.epsilon (R (Sum.inr j) τ))
      rw [← Int.self_sub_floor]
      push_cast
      ring
    rwa [e] at h2

namespace RawPD

variable {T T' : TangleB k l} {R : Fin k ⊕ Fin l → ℝ → ℝ → Prop} {P : RawPD a b}
  {o : P.Orientation} {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

/-- The parameters of the darts of a code on the second of two tangles with matched crossings: a
dart at a crossing is moved along the matching, an end point keeps its parameter. -/
noncomputable def matchDartPar (R : Fin k ⊕ Fin l → ℝ → ℝ → Prop) (comp : P.Dart → Fin k ⊕ Fin l)
    (par : P.Dart → ℝ) : P.Dart → ℝ
  | Sum.inl x => matchPar R (comp (Sum.inl x)) (par (Sum.inl x))
  | Sum.inr e => par (Sum.inr e)

/-- **A marking is carried along a matching of the crossings.**  A marking of a tangle by a code
gives a marking, by the same code, of every tangle whose crossings are matched with those of the
first: the darts at the crossings are moved along the matching, the end points stay. -/
theorem IsMarking.of_isCrossingMatch (hm : P.IsMarking o T comp par)
    (h : IsCrossingMatch T T' R) : P.IsMarking o T' comp (matchDartPar R comp par) := by
  have hA : ∀ x : P.Crossing × ZMod 4,
      proj (T.curve (comp (Sum.inl x)) (par (Sum.inl x))) ∈ T.crossings := fun x =>
    hm.proj_markPoint_mem_crossings x
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hm
  have hdom : ∀ d, par d ∈ familyDomain (comp d) := fun d =>
    EventBigon.Icc_subset_familyDomain _ (h2 d)
  -- the parameter of the first tangle to which the new parameter of a dart is related
  have hC : ∀ x : P.Crossing × ZMod 4, ∃ τ₁ : ℝ,
      R (comp (Sum.inl x)) τ₁ (matchDartPar R comp par (Sum.inl x)) ∧
      T.curve (comp (Sum.inl x)) τ₁ = T.curve (comp (Sum.inl x)) (par (Sum.inl x)) ∧
      deriv (T.curve (comp (Sum.inl x))) τ₁ =
        deriv (T.curve (comp (Sum.inl x))) (par (Sum.inl x)) ∧
      ∃ z : ℤ, ((comp (Sum.inl x)).isLeft → z = 0) ∧ τ₁ = par (Sum.inl x) + z := by
    intro x
    obtain ⟨-, z, hz0, hR⟩ := h.exists_matchPar (hdom (Sum.inl x)) (hA x)
    exact ⟨_, hR, T.curve_add_intCast _ _ hz0, T.deriv_curve_add_intCast _ _ hz0, z, hz0, rfl⟩
  choose τ₁ hR hcurve hderiv z hz0 hz using hC
  have hIcc : ∀ d, matchDartPar R comp par d ∈ Icc (0 : ℝ) 1 := by
    rintro (x | e)
    · exact (h.exists_matchPar (hdom (Sum.inl x)) (hA x)).1
    · exact h2 _
  -- the end points keep their points
  have hEnd : ∀ e : Fin a ⊕ Fin b, T'.curve (comp (Sum.inr e)) (par (Sum.inr e)) =
      T.curve (comp (Sum.inr e)) (par (Sum.inr e)) := by
    rintro (i | i)
    · obtain ⟨e, he1, he2, -, -⟩ := h7 i
      rw [he1, he2]
      exact h.endPoint_eq e
    · obtain ⟨e, he1, he2, -, -⟩ := h10 i
      rw [he1, he2]
      exact h.endPoint_eq e
  refine ⟨?_, hIcc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hc, hp⟩ := h1 x
    refine ⟨hc, ?_⟩
    change matchPar R (comp (Sum.inl (P.opp x))) (par (Sum.inl (P.opp x))) =
      matchPar R (comp (Sum.inl x)) (par (Sum.inl x))
    rw [hc, hp]
  · intro c
    exact (h.cross_iff _ _ _ _ _ _ (hR (c, 0)) (hR (c, 1))).1 (by rw [hcurve, hcurve]; exact h3 c)
  · intro c
    obtain ⟨hne, hp⟩ := h3 c
    have hne' : T.curve (comp (Sum.inl (c, 1))) (τ₁ (c, 1)) ≠
        T.curve (comp (Sum.inl (c, 0))) (τ₁ (c, 0)) := by
      rw [hcurve, hcurve]
      exact hne.symm
    have hp' : proj (T.curve (comp (Sum.inl (c, 1))) (τ₁ (c, 1))) =
        proj (T.curve (comp (Sum.inl (c, 0))) (τ₁ (c, 0))) := by
      rw [hcurve, hcurve]
      exact hp.symm
    have hd := h.depth_iff _ _ _ _ _ _ (hR (c, 1)) (hR (c, 0)) hne' hp'
    rw [hcurve, hcurve] at hd
    have hp'' := ((h.cross_iff _ _ _ _ _ _ (hR (c, 1)) (hR (c, 0))).1 ⟨hne', hp'⟩).2
    rw [h4 c]
    constructor
    · rintro ⟨-, hlt⟩
      exact ⟨hp'', hd.1 hlt⟩
    · rintro ⟨-, hlt⟩
      exact ⟨hp.symm, hd.2 hlt⟩
  · intro c
    obtain ⟨hne, hp⟩ := h3 c
    have hd := h.det_iff _ _ _ _ _ _ (hR (c, 0)) (hR (c, 1)) (by rw [hcurve, hcurve]; exact hne)
      (by rw [hcurve, hcurve]; exact hp)
    rw [hderiv, hderiv] at hd
    rw [h5 c]
    exact hd
  · refine ⟨?_, ?_, ?_⟩
    · intro c _
      exact h.mem_crossings' (hR (c, 0))
    · intro c _ c' _ hcc
      have hcc' : proj (T'.curve (comp (Sum.inl (c, 0)))
          (matchDartPar R comp par (Sum.inl (c, 0)))) =
          proj (T'.curve (comp (Sum.inl (c', 0)))
            (matchDartPar R comp par (Sum.inl (c', 0)))) := hcc
      have e := h.symm.proj_eq (hR (c, 0)) (hR (c', 0)) hcc'
      rw [hcurve, hcurve] at e
      exact h6.injOn (mem_univ c) (mem_univ c') e
    · intro x' hx'
      obtain ⟨p, hp, q, hq, hne, hpx, hqx⟩ := hx'
      obtain ⟨y, σ, hσ, rfl⟩ := T'.exists_curve_eq_of_mem_carrier hp
      have hcr : proj (T'.curve y σ) ∈ T'.crossings :=
        ⟨_, hp, q, hq, hne, rfl, hqx.trans hpx.symm⟩
      obtain ⟨τ, hτ⟩ := h.exists_left y σ hσ hcr
      obtain ⟨c, -, hc⟩ := h6.surjOn (h.mem_crossings y τ σ hτ)
      refine ⟨c, mem_univ c, ?_⟩
      have hc' : proj (T.curve (comp (Sum.inl (c, 0))) (τ₁ (c, 0))) = proj (T.curve y τ) := by
        rw [hcurve]
        exact hc
      rw [← hpx]
      exact h.proj_eq (hR (c, 0)) hτ hc'
  · intro i
    obtain ⟨e, he1, he2, he3, he4⟩ := h7 i
    exact ⟨e, he1, he2, he3, by rw [h.endPoint_eq e]; exact he4⟩
  · have e : (fun i : Fin a => (T'.curve (comp (Sum.inr (Sum.inl i)))
        (matchDartPar R comp par (Sum.inr (Sum.inl i)))).1) =
        fun i : Fin a => (T.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 :=
      funext fun i => by
        change (T'.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i)))).1 = _
        rw [hEnd]
    rw [e]
    exact h8
  · intro e he
    rw [h.endPoint_eq e] at he
    obtain ⟨i, hi⟩ := h9 e he
    refine ⟨i, ?_⟩
    change T'.curve (comp (Sum.inr (Sum.inl i))) (par (Sum.inr (Sum.inl i))) = _
    rw [hEnd, hi, h.endPoint_eq e]
  · intro i
    obtain ⟨e, he1, he2, he3, he4⟩ := h10 i
    exact ⟨e, he1, he2, he3, by rw [h.endPoint_eq e, h.height_eq]; exact he4⟩
  · have e : (fun i : Fin b => (T'.curve (comp (Sum.inr (Sum.inr i)))
        (matchDartPar R comp par (Sum.inr (Sum.inr i)))).1) =
        fun i : Fin b => (T.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1 :=
      funext fun i => by
        change (T'.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i)))).1 = _
        rw [hEnd]
    rw [e]
    exact h11
  · intro e he
    rw [h.endPoint_eq e, h.height_eq] at he
    obtain ⟨i, hi⟩ := h12 e he
    refine ⟨i, ?_⟩
    change T'.curve (comp (Sum.inr (Sum.inr i))) (par (Sum.inr (Sum.inr i))) = _
    rw [hEnd, hi, h.endPoint_eq e]
  · intro d hd
    obtain ⟨δ, hδ, hce, hsp, hfree⟩ := h13 d hd
    -- a dart on a closed component is a dart at a crossing
    have hclosed : ∀ (d' : P.Dart) (j : Fin l), comp d' = Sum.inr j → ∃ x, d' = Sum.inl x := by
      rintro (x | i | i) j hj
      · exact ⟨x, rfl⟩
      · obtain ⟨e, he1, -⟩ := h7 i
        rw [he1] at hj
        exact absurd hj (by simp)
      · obtain ⟨e, he1, -⟩ := h10 i
        rw [he1] at hj
        exact absurd hj (by simp)
    rcases hcd : comp d with i | j
    · -- the dart lies on an arc
      rw [hcd] at hsp hfree hce
      have hsp' : par (P.edge d) = par d + δ := hsp
      -- a dart at a crossing of the arc is related to its new parameter
      have hRarc : ∀ x : P.Crossing × ZMod 4, comp (Sum.inl x) = Sum.inl i →
          R (Sum.inl i) (par (Sum.inl x)) (matchDartPar R comp par (Sum.inl x)) := by
        intro x hx
        have hRx := hR x
        have hzx : z x = 0 := hz0 x (by rw [hx]; rfl)
        have hτx : τ₁ x = par (Sum.inl x) := by rw [hz x, hzx, Int.cast_zero, add_zero]
        rwa [hx, hτx] at hRx
      -- the position of a dart of the arc with respect to a matched pair is kept
      have hcmp : ∀ d' : P.Dart, comp d' = Sum.inl i → ∀ s s' : ℝ, R (Sum.inl i) s s' →
          (par d' < s ↔ matchDartPar R comp par d' < s') ∧
          (s < par d' ↔ s' < matchDartPar R comp par d') := by
        intro d' hd' s s' hs
        have hs0 : s ∈ Ioo (0 : ℝ) 1 :=
          T.mem_Ioo_of_proj_arc_mem_crossings (h.mem _ _ _ hs).1 (h.mem_crossings _ _ _ hs)
        have hs0' : s' ∈ Ioo (0 : ℝ) 1 :=
          T'.mem_Ioo_of_proj_arc_mem_crossings (h.mem _ _ _ hs).2 (h.mem_crossings' hs)
        rcases d' with x | e
        · exact ⟨h.lt_iff _ _ _ _ _ (hRarc x hd') hs, h.lt_iff _ _ _ _ _ hs (hRarc x hd')⟩
        · have hpe : par (Sum.inr e) = 0 ∨ par (Sum.inr e) = 1 := by
            rcases e with i' | i'
            · obtain ⟨e', -, he2, -⟩ := h7 i'
              rw [he2]
              cases e'.2 <;> simp
            · obtain ⟨e', -, he2, -⟩ := h10 i'
              rw [he2]
              cases e'.2 <;> simp
          change (par (Sum.inr e) < s ↔ par (Sum.inr e) < s') ∧
            (s < par (Sum.inr e) ↔ s' < par (Sum.inr e))
          rcases hpe with h0 | h0 <;> rw [h0]
          · exact ⟨iff_of_true hs0.1 hs0'.1,
              iff_of_false (not_lt.2 hs0.1.le) (not_lt.2 hs0'.1.le)⟩
          · exact ⟨iff_of_false (not_lt.2 hs0.2.le) (not_lt.2 hs0'.2.le),
              iff_of_true hs0.2 hs0'.2⟩
      -- the two ends of the arc of the code keep their order
      have hmono : matchDartPar R comp par d < matchDartPar R comp par (P.edge d) := by
        have hlt : par d < par (P.edge d) := by rw [hsp']; linarith
        rcases hde : P.edge d with x | e
        · rw [hde] at hlt hce
          exact ((hcmp d hcd _ _ (hRarc x hce)).1).1 hlt
        · rw [hde] at hlt hce
          rcases d with x | e₀
          · exact ((hcmp (Sum.inr e) hce _ _ (hRarc x hcd)).2).1 hlt
          · exact hlt
      refine ⟨matchDartPar R comp par (P.edge d) - matchDartPar R comp par d, sub_pos.2 hmono,
        hce, ?_, ?_⟩
      · change matchDartPar R comp par (P.edge d) = matchDartPar R comp par d +
          (matchDartPar R comp par (P.edge d) - matchDartPar R comp par d)
        ring
      · intro θ hθ hc
        have hd1 := hIcc d
        have hd2 := hIcc (P.edge d)
        have hσ : matchDartPar R comp par d + θ ∈ familyDomain (Sum.inl i : Fin k ⊕ Fin l) :=
          ⟨by linarith [hd1.1, hθ.1], by linarith [hd2.2, hθ.2]⟩
        obtain ⟨s, hs⟩ := h.exists_left (Sum.inl i) _ hσ hc
        have l1 : par d < s := ((hcmp d hcd _ _ hs).1).2 (by linarith [hθ.1])
        have l2 : s < par (P.edge d) := ((hcmp (P.edge d) hce _ _ hs).2).2 (by linarith [hθ.2])
        have key := hfree (s - par d) ⟨by linarith, by linarith⟩
        rw [add_sub_cancel] at key
        exact key (h.mem_crossings _ _ _ hs)
    · -- the dart lies on a closed component
      rw [hcd] at hsp hfree hce
      obtain ⟨zz, hzz⟩ := hsp
      obtain ⟨x, rfl⟩ := hclosed d j hcd
      obtain ⟨x', hx'⟩ := hclosed (P.edge (Sum.inl x)) j hce
      have hR1 := hR x
      rw [hcd] at hR1
      have hR2 := hR x'
      have hcx' : comp (Sum.inl x') = Sum.inr j := by rw [← hx']; exact hce
      rw [hcx'] at hR2
      have hR3 := h.add_int j _ _ (-(zz + z x' - z x)) hR2
      have e3 : τ₁ x' + ((-(zz + z x' - z x) : ℤ) : ℝ) = τ₁ x + δ := by
        have e : par (Sum.inl x') = par (Sum.inl x) + δ + zz := by rw [← hx']; linarith
        rw [hz x', hz x, e]
        push_cast
        ring
      rw [e3] at hR3
      have hlt : matchDartPar R comp par (Sum.inl x) <
          matchDartPar R comp par (Sum.inl x') + ((-(zz + z x' - z x) : ℤ) : ℝ) :=
        (h.lt_iff _ _ _ _ _ hR1 hR3).1 (by linarith)
      refine ⟨matchDartPar R comp par (Sum.inl x') + ((-(zz + z x' - z x) : ℤ) : ℝ) -
        matchDartPar R comp par (Sum.inl x), sub_pos.2 hlt, hce, ?_, ?_⟩
      · refine ⟨zz + z x' - z x, ?_⟩
        rw [hx']
        push_cast
        ring
      · intro θ hθ hc
        obtain ⟨s, hs⟩ := h.exists_left (Sum.inr j) _ (mem_univ _) hc
        have l1 : τ₁ x < s := (h.lt_iff _ _ _ _ _ hR1 hs).2 (by linarith [hθ.1])
        have l2 : s < τ₁ x + δ := (h.lt_iff _ _ _ _ _ hs hR3).2 (by linarith [hθ.2])
        have key := hfree (s - τ₁ x) ⟨by linarith, by linarith⟩
        have e4 : par (Sum.inl x) + (s - τ₁ x) = s + ((-z x : ℤ) : ℝ) := by
          rw [hz x]
          push_cast
          ring
        rw [e4, T.curve_add_intCast (Sum.inr j) s (z := -z x) (by simp)] at key
        exact key (h.mem_crossings _ _ _ hs)
  · rw [h14]
    have hiff : ∀ j : Fin l, (∀ t, proj (T.circle j t) ∉ T.crossings) ↔
        ∀ t, proj (T'.circle j t) ∉ T'.crossings := by
      intro j
      constructor
      · intro hj t hc
        obtain ⟨τ, hτ⟩ := h.exists_left (Sum.inr j) t (mem_univ t) hc
        exact hj τ (h.mem_crossings _ _ _ hτ)
      · intro hj t hc
        obtain ⟨σ, hσ⟩ := h.exists_right (Sum.inr j) t (mem_univ t) hc
        exact hj σ (h.mem_crossings' hσ)
    simp only [hiff]

/-- **Tangles with matched crossings have the same codes.**  A code of the plane diagram of a
tangle is a code of the plane diagram of every tangle in generic position whose crossings are
matched with those of the first. -/
theorem Presents.of_isCrossingMatch (hP : P.Presents o T) (hT' : T'.HasGenericProjection)
    (h : IsCrossingMatch T T' R) : P.Presents o T' := by
  obtain ⟨-, comp, par, hm⟩ := hP
  exact ⟨hT', comp, _, hm.of_isCrossingMatch h⟩

end RawPD

/-! ### Matchings from lists of the crossings -/

/-- Two different points of space over one point of the plane have different depths. -/
theorem depth_ne_of_proj_eq {p q : ℝ × ℝ × ℝ} (hne : p ≠ q) (hp : proj p = proj q) :
    p.2.1 ≠ q.2.1 := by
  intro hy
  have h1 : p.1 = q.1 := (congrArg Prod.fst hp : (proj p).1 = (proj q).1)
  have h2 : p.2.2 = q.2.2 := (congrArg Prod.snd hp : (proj p).2 = (proj q).2)
  exact hne (Prod.ext h1 (Prod.ext hy h2))

/-- Shifting a parameter of a component by an integer, which is zero on an arc, gives a parameter
of the component. -/
theorem add_intCast_mem_familyDomain {y : Fin k ⊕ Fin l} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    {n : ℤ} (hn : y.isLeft → n = 0) : τ + n ∈ familyDomain y := by
  rcases y with i | j
  · rw [hn rfl, Int.cast_zero, add_zero]
    exact hτ
  · exact mem_univ _

/-- The functions `κ` and `w` list the passages of the tangle `T` through its crossings: for
every index `x` the parameters `w (x, false)` and `w (x, true)` of the components `κ (x, false)`
and `κ (x, true)` give two different points of `T` over one point of the plane, different indices
give different points of the plane, and every crossing of `T` is obtained. -/
structure IsCrossingList (T : TangleB k l) {ι : Type*} (κ : ι × Bool → Fin k ⊕ Fin l)
    (w : ι × Bool → ℝ) : Prop where
  /-- The listed parameters are parameters of the listed components. -/
  mem : ∀ q, w q ∈ familyDomain (κ q)
  /-- The two passages of an index are different points. -/
  ne : ∀ x, T.curve (κ (x, false)) (w (x, false)) ≠ T.curve (κ (x, true)) (w (x, true))
  /-- The two passages of an index lie over one point of the plane. -/
  proj_eq : ∀ x, proj (T.curve (κ (x, false)) (w (x, false))) =
    proj (T.curve (κ (x, true)) (w (x, true)))
  /-- Different indices give different crossings. -/
  injective : Function.Injective fun x => proj (T.curve (κ (x, false)) (w (x, false)))
  /-- Every crossing is listed. -/
  surj : ∀ c ∈ T.crossings, ∃ x, proj (T.curve (κ (x, false)) (w (x, false))) = c

namespace IsCrossingList

variable {T T' : TangleB k l} {ι : Type*} {κ : ι × Bool → Fin k ⊕ Fin l} {w w' : ι × Bool → ℝ}

/-- Both passages of an index lie over the crossing of the index. -/
theorem proj_curve (h : IsCrossingList T κ w) (x : ι) (b : Bool) :
    proj (T.curve (κ (x, b)) (w (x, b))) = proj (T.curve (κ (x, false)) (w (x, false))) := by
  cases b
  · rfl
  · exact (h.proj_eq x).symm

/-- The two passages of an index are different points, in either order. -/
theorem curve_ne (h : IsCrossingList T κ w) (x : ι) (b : Bool) :
    T.curve (κ (x, b)) (w (x, b)) ≠ T.curve (κ (x, !b)) (w (x, !b)) := by
  cases b
  · exact h.ne x
  · exact (h.ne x).symm

/-- Two listed passages are different points over one point of the plane exactly when they are
the two passages of one index. -/
theorem cross_iff (h : IsCrossingList T κ w) (q q' : ι × Bool) :
    (T.curve (κ q) (w q) ≠ T.curve (κ q') (w q') ∧
      proj (T.curve (κ q) (w q)) = proj (T.curve (κ q') (w q'))) ↔ q.1 = q'.1 ∧ q.2 ≠ q'.2 := by
  obtain ⟨x, b⟩ := q
  obtain ⟨x', b'⟩ := q'
  constructor
  · rintro ⟨hne, hp⟩
    rw [h.proj_curve x b, h.proj_curve x' b'] at hp
    have hx : x = x' := h.injective hp
    subst hx
    exact ⟨rfl, fun hb : b = b' => hne (by rw [hb])⟩
  · rintro ⟨hx, hb⟩
    have hx' : x = x' := hx
    subst hx'
    have hb' : b' = !b := by
      have hb'' : b ≠ b' := hb
      revert hb''
      cases b <;> cases b' <;> simp
    subst hb'
    exact ⟨h.curve_ne x b, by rw [h.proj_curve x b, h.proj_curve x (!b)]⟩

/-- The listed passages lie over crossings. -/
theorem proj_mem_crossings (h : IsCrossingList T κ w) (q : ι × Bool) :
    proj (T.curve (κ q) (w q)) ∈ T.crossings := by
  obtain ⟨x, b⟩ := q
  exact ⟨_, T.curve_mem_carrier_of_mem (h.mem (x, b)), _, T.curve_mem_carrier_of_mem (h.mem (x, !b)),
    h.curve_ne x b, rfl, by rw [h.proj_curve x b, h.proj_curve x (!b)]⟩

/-- Every passage of a tangle in generic position through a crossing is a listed passage, up to
an integer shift of the parameter on a closed component. -/
theorem exists_eq_add_int (h : IsCrossingList T κ w) (hT : T.HasGenericProjection)
    {y : Fin k ⊕ Fin l} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hc : proj (T.curve y τ) ∈ T.crossings) :
    ∃ (q : ι × Bool) (n : ℤ), κ q = y ∧ (y.isLeft → n = 0) ∧ τ = w q + n := by
  obtain ⟨x, hx⟩ := h.surj _ hc
  rcases hT.2.2 _ (T.curve_mem_carrier_of_mem (h.mem (x, false))) _
    (T.curve_mem_carrier_of_mem (h.mem (x, true))) _ (T.curve_mem_carrier_of_mem hτ) (h.proj_eq x)
    ((h.proj_eq x).symm.trans hx) with h1 | h1 | h1
  · exact absurd h1 (h.ne x)
  · obtain ⟨hy, m, hm0, hm⟩ := T.curve_eq_imp_add_intCast hτ (h.mem (x, true)) h1.symm
    exact ⟨(x, true), m, hy.symm, hm0, hm⟩
  · obtain ⟨hy, m, hm0, hm⟩ := T.curve_eq_imp_add_intCast hτ (h.mem (x, false)) h1.symm
    exact ⟨(x, false), m, hy.symm, hm0, hm⟩

/-- Two listed passages of one component whose parameters agree up to integer shifts, which are
zero on an arc, are the same passage with the same shift. -/
theorem eq_of_add_int_eq (h : IsCrossingList T κ w) {q q' : ι × Bool} {n n' : ℤ}
    (hκ : κ q = κ q') (hn : (κ q).isLeft → n = 0 ∧ n' = 0) (he : w q + n = w q' + n') :
    q = q' ∧ n = n' := by
  have hpt : T.curve (κ q) (w q) = T.curve (κ q') (w q') := by
    have e1 := T.curve_add_intCast (κ q) (w q) (z := n) fun hl => (hn hl).1
    have e2 := T.curve_add_intCast (κ q') (w q') (z := n') fun hl => (hn (hκ ▸ hl)).2
    rw [← e1, ← e2, he, hκ]
  have hq : q = q' := by
    obtain ⟨x, b⟩ := q
    obtain ⟨x', b'⟩ := q'
    have hp := congrArg proj hpt
    rw [h.proj_curve x b, h.proj_curve x' b'] at hp
    have hx : x = x' := h.injective hp
    subst hx
    by_contra hne
    have hb : b ≠ b' := fun hb => hne (by rw [hb])
    exact ((h.cross_iff (x, b) (x, b')).2 ⟨rfl, hb⟩).1 hpt
  subst hq
  refine ⟨rfl, ?_⟩
  have : (n : ℝ) = n' := by linarith
  exact_mod_cast this

/-- **A matching from two lists of crossings.**  Let the passages of two tangles in generic
position, with the same height and the same end points, through their crossings be listed by the
same indices on the same components.  If the listed parameters, shifted by integers on the closed
components, follow each other in the same order in both tangles, and at every index the same
passage is in front and the projected velocities form a pair of the same sign in both tangles,
then the relation that relates the two parameters of each index, shifted by the same integer,
matches the crossings of the two tangles. -/
theorem isCrossingMatch (h : IsCrossingList T κ w) (h' : IsCrossingList T' κ w')
    (hT : T.HasGenericProjection) (hT' : T'.HasGenericProjection)
    (hheight : T'.height = T.height) (hend : ∀ e, T'.endPoint e = T.endPoint e)
    (horder : ∀ (q q' : ι × Bool) (n n' : ℤ), κ q = κ q' → ((κ q).isLeft → n = 0 ∧ n' = 0) →
      (w q + n < w q' + n' ↔ w' q + n < w' q' + n'))
    (hdepth : ∀ x, (T.curve (κ (x, false)) (w (x, false))).2.1 <
        (T.curve (κ (x, true)) (w (x, true))).2.1 ↔
      (T'.curve (κ (x, false)) (w' (x, false))).2.1 <
        (T'.curve (κ (x, true)) (w' (x, true))).2.1)
    (hdet : ∀ x, 0 < det2 (proj (deriv (T.curve (κ (x, false))) (w (x, false))))
        (proj (deriv (T.curve (κ (x, true))) (w (x, true)))) ↔
      0 < det2 (proj (deriv (T'.curve (κ (x, false))) (w' (x, false))))
        (proj (deriv (T'.curve (κ (x, true))) (w' (x, true))))) :
    IsCrossingMatch T T' fun y τ σ =>
      ∃ (q : ι × Bool) (n : ℤ), κ q = y ∧ (y.isLeft → n = 0) ∧ τ = w q + n ∧ σ = w' q + n where
  height_eq := hheight
  endPoint_eq := hend
  mem := by
    rintro y τ σ ⟨q, n, rfl, hn, rfl, rfl⟩
    exact ⟨add_intCast_mem_familyDomain (h.mem q) hn, add_intCast_mem_familyDomain (h'.mem q) hn⟩
  mem_crossings := by
    rintro y τ σ ⟨q, n, rfl, hn, rfl, rfl⟩
    rw [T.curve_add_intCast _ _ hn]
    exact h.proj_mem_crossings q
  exists_right := by
    intro y τ hτ hc
    obtain ⟨q, n, hq, hn, rfl⟩ := h.exists_eq_add_int hT hτ hc
    exact ⟨w' q + n, q, n, hq, hn, rfl, rfl⟩
  exists_left := by
    intro y σ hσ hc
    obtain ⟨q, n, hq, hn, rfl⟩ := h'.exists_eq_add_int hT' hσ hc
    exact ⟨w q + n, q, n, hq, hn, rfl, rfl⟩
  lt_iff := by
    rintro y τ σ τ₂ σ₂ ⟨q, n, rfl, hn, rfl, rfl⟩ ⟨q', n', hq', hn', rfl, rfl⟩
    exact horder q q' n n' hq'.symm fun hl => ⟨hn hl, hn' hl⟩
  add_int := by
    rintro j τ σ z ⟨q, n, hq, -, rfl, rfl⟩
    exact ⟨q, n + z, hq, by simp, by push_cast; ring, by push_cast; ring⟩
  cross_iff := by
    rintro y τ σ y' τ' σ' ⟨q, n, rfl, hn, rfl, rfl⟩ ⟨q', n', rfl, hn', rfl, rfl⟩
    rw [T.curve_add_intCast _ _ hn, T.curve_add_intCast _ _ hn', T'.curve_add_intCast _ _ hn,
      T'.curve_add_intCast _ _ hn', h.cross_iff, h'.cross_iff]
  depth_iff := by
    rintro y τ σ y' τ' σ' ⟨q, n, rfl, hn, rfl, rfl⟩ ⟨q', n', rfl, hn', rfl, rfl⟩ hne hp
    rw [T.curve_add_intCast _ _ hn, T.curve_add_intCast _ _ hn'] at hne hp
    rw [T.curve_add_intCast _ _ hn, T.curve_add_intCast _ _ hn', T'.curve_add_intCast _ _ hn,
      T'.curve_add_intCast _ _ hn']
    obtain ⟨hx, hb⟩ := (h.cross_iff q q').1 ⟨hne, hp⟩
    obtain ⟨x, b⟩ := q
    obtain ⟨x', b'⟩ := q'
    have hx' : x = x' := hx
    subst hx'
    have n1 := depth_ne_of_proj_eq (h.ne x) (h.proj_eq x)
    have n2 := depth_ne_of_proj_eq (h'.ne x) (h'.proj_eq x)
    have hd := hdepth x
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact hd
    · constructor
      · intro hlt
        rcases lt_or_gt_of_ne n2 with h2 | h2
        · exact absurd (hd.2 h2) (lt_asymm hlt)
        · exact h2
      · intro hlt
        rcases lt_or_gt_of_ne n1 with h1 | h1
        · exact absurd (hd.1 h1) (lt_asymm hlt)
        · exact h1
    · exact absurd rfl hb
  det_iff := by
    rintro y τ σ y' τ' σ' ⟨q, n, rfl, hn, rfl, rfl⟩ ⟨q', n', rfl, hn', rfl, rfl⟩ hne hp
    rw [T.curve_add_intCast _ _ hn, T.curve_add_intCast _ _ hn'] at hne hp
    rw [T.deriv_curve_add_intCast _ _ hn, T.deriv_curve_add_intCast _ _ hn',
      T'.deriv_curve_add_intCast _ _ hn, T'.deriv_curve_add_intCast _ _ hn']
    obtain ⟨hx, hb⟩ := (h.cross_iff q q').1 ⟨hne, hp⟩
    obtain ⟨x, b⟩ := q
    obtain ⟨x', b'⟩ := q'
    have hx' : x = x' := hx
    subst hx'
    have hjet : ∀ (S : TangleB k l) (v : ι × Bool → ℝ), IsCrossingList S κ v → ∀ q,
        (S.curve (κ q) (v q), deriv (S.curve (κ q)) (v q)) ∈ S.jets := by
      intro S v hv q
      have e := (mem_jets_iff_familyCurve (fun _ => S) 0).2 ⟨κ q, v q, hv.mem q, rfl⟩
      rwa [← curve_eq_familyCurve] at e
    have n1 := hT.2.1 _ (hjet T w h (x, false)) _ (hjet T w h (x, true)) (h.ne x) (h.proj_eq x)
    have n2 := hT'.2.1 _ (hjet T' w' h' (x, false)) _ (hjet T' w' h' (x, true)) (h'.ne x)
      (h'.proj_eq x)
    have hswap : ∀ u v : ℝ × ℝ, det2 u v = -det2 v u := fun u v => by
      unfold det2
      ring
    have hd := hdet x
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact hd
    · rw [hswap, hswap (proj (deriv (T'.curve (κ (x, true))) (w' (x, true))))]
      constructor
      · intro hlt
        rcases lt_or_gt_of_ne n2 with h2 | h2
        · linarith
        · have := hd.2 h2
          linarith
      · intro hlt
        rcases lt_or_gt_of_ne n1 with h1 | h1
        · linarith
        · have := hd.1 h1
          linarith
    · exact absurd rfl hb

end IsCrossingList

end TangleB
