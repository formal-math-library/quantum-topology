/-
The events of a moving tangle are the singular moments of its projection.
-/
import Canon.Lemmas.Links3.Proofs.Knot.MovingSurfaceLink
import Canon.Lemmas.Links3.Proofs.Tangle.Motion
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GeneralPosition
import Canon.Published3.Tangle.Shadow
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Cusps, tangencies and triple points of a moving tangle

A smooth family of tangles in the slab has its own predicates for a cusp, a tangency, a triple point
and general position. They are the predicates of `Published3.MovingCurves` for the projection of the
family to the plane. A point of the tangle is named there by a component and a parameter of the unit
interval, so that a closed component has two names for its first point.

## Main results

* `Published3.Links.MovingShadow.isGenericAt_iff`, `isCuspAt_iff`, `isTangencyAt_iff`,
  `isTripleAt_iff`: the events at a time.
* `Published3.Links.MovingShadow.isInGeneralPosition_iff`: general position.
* `Published3.Links.MovingShadow.tangleShadow_eq_map`: the projection is a translate of the official
  projection `Published3.tangleShadow` of the copy of the family in a box.
-/

noncomputable section

open Canon Set Filter Topology
open Published3.Links.MovingSurfaceLink (iteratedDeriv_param_eventuallyEq)
open scoped Manifold ContDiff

namespace Published3.Links.MovingShadow

variable {n m : ℕ} {T : Canon.Tangle n m} (H : T.Motion)

/-- The projection of a moving tangle to the plane. -/
def curves : MovingCurves 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) T.Component where
  finrank_eq_two' := by simp
  toFun t c s := H.plane c (t, s)
  domain := T.domain
  ordConnected' := Sum.rec (fun _ => ordConnected_Icc) fun _ => ordConnected_Ico
  nontrivial' := Sum.rec (fun _ => ⟨0, by simp [Tangle.domain], 1 / 2, by
    norm_num [Tangle.domain], by norm_num⟩) fun _ => ⟨0, by simp [Tangle.domain], 1 / 2, by
    norm_num [Tangle.domain], by norm_num⟩
  contMDiff' c := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact H.contDiff_plane c
  interior' _ _ _ _ _ := BoundarylessManifold.isInteriorPoint

variable {H}

/-- A parameter of a component and a period that moves it into the domain of the component. -/
theorem exists_mem_domain (c : T.Component) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℤ, T.IsPeriod c k ∧ t + k ∈ T.domain c := by
  rcases c with i | i
  · exact ⟨0, rfl, by simpa [Tangle.domain] using ht⟩
  · refine ⟨-⌊t⌋, trivial, ?_⟩
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩

/-- The parameter of the point `x` of the projection is `a`, up to a period. -/
def IsAt (x : (curves H).Point) (a : T.Component × ℝ) : Prop :=
  a.1 = x.1 ∧ ∃ k, T.IsPeriod x.1 k ∧ (x.2 : ℝ) = a.2 + k

/-- Every parameter belongs to a point. -/
theorem exists_isAt (a : T.Component × ℝ) (ha : a.2 ∈ Icc (0 : ℝ) 1) :
    ∃ x : (curves H).Point, IsAt x a := by
  obtain ⟨k, hk, hka⟩ := exists_mem_domain a.1 ha
  exact ⟨⟨a.1, _, hka⟩, rfl, k, hk, rfl⟩

/-- Every point has a parameter. -/
theorem isAt_self (x : (curves H).Point) : IsAt x (x.1, (x.2 : ℝ)) :=
  ⟨rfl, 0, Tangle.isPeriod_zero, by simp⟩

/-- The parameter of a point lies in the unit interval. -/
theorem mem_Icc (x : (curves H).Point) : (x.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨i | i, t, ht⟩ := x
  exacts [ht, Ico_subset_Icc_self ht]

variable {τ : ℝ} {x y : (curves H).Point} {a b : T.Component × ℝ}

/-- The position of the point with a given parameter. -/
theorem pos_eq (hx : IsAt x a) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (curves H).pos τ x = H.plane a.1 (τ, a.2) := by
  obtain ⟨c, t⟩ := a
  obtain ⟨rfl : c = x.1, k, hk, h : (x.2 : ℝ) = t + k⟩ := hx
  change frontProjection (H.curve x.1 (τ, x.2)) = _
  rw [h]
  exact congrArg frontProjection ((H.admits τ hτ).add_period hk t)

/-- Different points belong to different points of the moving tangle. -/
theorem eq_iff (hx : IsAt x a) (hy : IsAt y b) (ha : a.2 ∈ Icc (0 : ℝ) 1) (hb : b.2 ∈ Icc (0 : ℝ) 1)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : x = y ↔ H.curve a.1 (τ, a.2) = H.curve b.1 (τ, b.2) := by
  obtain ⟨c, t⟩ := a
  obtain ⟨d, u⟩ := b
  obtain ⟨rfl : c = x.1, k, hk, h1 : (x.2 : ℝ) = t + k⟩ := hx
  obtain ⟨rfl : d = y.1, l, hl, h2 : (y.2 : ℝ) = u + l⟩ := hy
  have hA := H.admits τ hτ
  constructor
  · rintro rfl
    rw [← hA.add_period hk t, ← hA.add_period hl u, ← h1, ← h2]
  · intro h
    obtain ⟨h3 : x.1 = y.1, j, hj, h4 : u = t + j⟩ := hA.eq_imp _ _ _ ha _ hb h
    obtain ⟨c, t', ht'⟩ := x
    obtain ⟨d, u', hu'⟩ := y
    obtain rfl : c = d := h3
    have h5 : t' = u' := Tangle.eq_of_mem_domain (k := k + -j + -l) ht' hu' (by
      push_cast
      linarith [h1, h2]) fun i hi => by
        subst hi
        exact (hk.add hj.neg).add hl.neg
    subst h5
    rfl

/-- The derivatives along the curves at the point with a given parameter. -/
theorem iteratedDeriv_eq (hx : IsAt x a) (hτ : τ ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    iteratedDeriv l (fun s => H.plane x.1 (τ, s)) x.2 =
      iteratedDeriv l (fun s => H.plane a.1 (τ, s)) a.2 := by
  obtain ⟨c, t⟩ := a
  obtain ⟨rfl : c = x.1, k, hk, h : (x.2 : ℝ) = t + k⟩ := hx
  rw [h]
  have h1 := congrFun (iteratedDeriv_comp_add_const l (fun s => H.plane x.1 (τ, s)) (k : ℝ)) t
  rw [← h1]
  refine congrArg (fun f => iteratedDeriv l f t) (funext fun s => ?_)
  exact congrArg frontProjection ((H.admits τ hτ).add_period hk s)

/-- The derivatives along the curves. -/
theorem partialDeriv_param (hx : IsAt x a) (hτ : τ ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    (curves H).partialDeriv 0 l τ x = partialParam^[l] (H.plane a.1) (τ, a.2) := by
  simp only [MovingCurves.partialDeriv, extChartAt_model_space_eq_id, iteratedDeriv_zero]
  exact (iteratedDeriv_eq hx hτ l).trans
    (iteratedDeriv_param_eventuallyEq l (H.contDiff_plane a.1).contDiffAt).self_of_nhds

/-- The derivatives of the projection are smooth. -/
theorem contDiff_partialParam_plane (c : T.Component) (l : ℕ) :
    ContDiff ℝ ∞ (partialParam^[l] (H.plane c)) := by
  induction l with
  | zero => exact H.contDiff_plane c
  | succ l ih =>
    rw [Function.iterate_succ']
    exact contDiff_partialParam ih

/-- The other derivatives. -/
theorem partialDeriv_mixed (hx : IsAt x a) (hτ : τ ∈ Ioo (0 : ℝ) 1) (l : ℕ) :
    (curves H).partialDeriv 1 l τ x = partialTime (partialParam^[l] (H.plane a.1)) (τ, a.2) := by
  simp only [MovingCurves.partialDeriv, extChartAt_model_space_eq_id, iteratedDeriv_one]
  have h : (fun t' => iteratedDeriv l (fun s => H.plane x.1 (t', s)) x.2) =ᶠ[𝓝 τ]
      fun t' => partialParam^[l] (H.plane a.1) (t', a.2) := by
    filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with t' ht'
    exact (iteratedDeriv_eq hx ht' l).trans
      (iteratedDeriv_param_eventuallyEq l (H.contDiff_plane a.1).contDiffAt).self_of_nhds
  refine (EventuallyEq.deriv_eq h).trans ?_
  have h1 := hasDerivAt_along (hasDerivAt_const τ a.2)
    ((contDiff_partialParam_plane (H := H) a.1 l).differentiable (by simp) (τ, a.2))
  rw [zero_smul, add_zero] at h1
  exact h1.deriv

/-- The tangent vectors of the projection. -/
theorem tangent_eq (hx : IsAt x a) (hτ : τ ∈ Icc (0 : ℝ) 1) : (curves H).partialDeriv 0 1 τ x =
    frontProjection (deriv (fun s => H.curve a.1 (τ, s)) a.2) :=
  (partialDeriv_param hx hτ 1).trans (H.partialParam_plane a.1 τ a.2)

/-- Two vectors of the plane are linearly independent exactly when their determinant is not zero. -/
theorem linearIndependent_iff {u v u' v' : ℝ × ℝ} (hu : u = u') (hv : v = v') :
    LinearIndependent ℝ ![u, v] ↔ Link.planeCross u' v' ≠ 0 := by
  rw [hu, hv]
  exact ⟨planeCross_ne_zero_of_linearIndependent, PlaneDiagram.linearIndependent_of_planeCross⟩

/-- At the time `τ` the projection is generic off the set `S` of points: outside `S` there are no
cusps, and a tangency or a triple point has all its points in `S`. -/
structure GenericOff (τ : ℝ) (S : Set (curves H).Point) : Prop where
  tangent_ne_zero : ∀ x, x ∉ S → (curves H).partialDeriv 0 1 τ x ≠ 0
  transversal : ∀ x y, ¬(x ∈ S ∧ y ∈ S) → x ≠ y → (curves H).pos τ x = (curves H).pos τ y →
    LinearIndependent ℝ ![(curves H).partialDeriv 0 1 τ x, (curves H).partialDeriv 0 1 τ y]
  double : ∀ x y z, ¬(x ∈ S ∧ y ∈ S ∧ z ∈ S) → (curves H).pos τ x = (curves H).pos τ y →
    (curves H).pos τ y = (curves H).pos τ z → x = y ∨ y = z ∨ x = z

/-- Generic projections off a set of parameters and off a set of points. -/
theorem isGenericOff_iff (hτ : τ ∈ Icc (0 : ℝ) 1) {W : T.Component → Set ℝ}
    {S : Set (curves H).Point}
    (hW : ∀ x a, IsAt x a → a.2 ∈ Icc (0 : ℝ) 1 → (a.2 ∈ W a.1 ↔ x ∈ S)) :
    T.IsGenericOff (fun c t => H.curve c (τ, t)) W ↔ GenericOff τ S := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x y hxy hne hp => ?_, fun x y z hS h1 h2 => ?_⟩
    · rw [tangent_eq (isAt_self x) hτ]
      exact h.immersed _ _ (mem_Icc x) fun hm => hx ((hW _ _ (isAt_self x) (mem_Icc x)).1 hm)
    · refine (linearIndependent_iff (tangent_eq (isAt_self x) hτ)
        (tangent_eq (isAt_self y) hτ)).2 ?_
      refine h.transverse (x.1, x.2) (y.1, y.2) (mem_Icc x) (mem_Icc y) ?_ hp ?_
      · rwa [hW _ _ (isAt_self x) (mem_Icc x), hW _ _ (isAt_self y) (mem_Icc y)]
      · rwa [Ne, eq_iff (isAt_self x) (isAt_self y) (mem_Icc x) (mem_Icc y) hτ] at hne
    · rw [eq_iff (isAt_self x) (isAt_self y) (mem_Icc x) (mem_Icc y) hτ,
        eq_iff (isAt_self y) (isAt_self z) (mem_Icc y) (mem_Icc z) hτ,
        eq_iff (isAt_self x) (isAt_self z) (mem_Icc x) (mem_Icc z) hτ]
      have h3 := h.double (x.1, x.2) (y.1, y.2) (z.1, z.2) (mem_Icc x) (mem_Icc y) (mem_Icc z) (by
        rwa [hW _ _ (isAt_self x) (mem_Icc x), hW _ _ (isAt_self y) (mem_Icc y),
          hW _ _ (isAt_self z) (mem_Icc z)]) h1 (h1.trans h2)
      tauto
  · intro h
    refine ⟨fun c t ht hn => ?_, fun p q hp hq hn hm hne => ?_, fun p q r hp hq hr hn e1 e2 => ?_⟩
    · obtain ⟨x, hx⟩ := exists_isAt (H := H) (c, t) ht
      have := h.tangent_ne_zero x fun h => hn ((hW _ _ hx ht).2 h)
      rwa [tangent_eq hx hτ] at this
    · obtain ⟨x, hx⟩ := exists_isAt (H := H) p hp
      obtain ⟨y, hy⟩ := exists_isAt (H := H) q hq
      exact (linearIndependent_iff (tangent_eq hx hτ) (tangent_eq hy hτ)).1 (h.transversal x y
        (by rwa [← hW _ _ hx hp, ← hW _ _ hy hq]) (by rwa [Ne, eq_iff hx hy hp hq hτ])
        ((pos_eq hx hτ).trans (hm.trans (pos_eq hy hτ).symm)))
    · obtain ⟨x, hx⟩ := exists_isAt (H := H) p hp
      obtain ⟨y, hy⟩ := exists_isAt (H := H) q hq
      obtain ⟨z, hz⟩ := exists_isAt (H := H) r hr
      have := h.double x y z (by rwa [← hW _ _ hx hp, ← hW _ _ hy hq, ← hW _ _ hz hr])
        ((pos_eq hx hτ).trans (e1.trans (pos_eq hy hτ).symm))
        ((pos_eq hy hτ).trans (e1.symm.trans (e2.trans (pos_eq hz hτ).symm)))
      rw [eq_iff hx hy hp hq hτ, eq_iff hy hz hq hr hτ, eq_iff hx hz hp hr hτ] at this
      tauto

/-- The projection is generic off some points, none of which is an end of an arc. -/
theorem exists_genericOff (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ S : Set (curves H).Point, GenericOff τ S ∧
    ∀ x ∈ S, ∀ a, IsAt x a → ∀ i, a.1 = .inl i → a.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨η, h0, -, -, h⟩ := H.exists_margin
  have hS : ∀ (x : (curves H).Point) a, IsAt x a → (a.2 ∈ T.middle η a.1 ↔
      (x.2 : ℝ) ∈ T.middle η x.1) := by
    rintro ⟨c, t, ht⟩ ⟨d, u⟩ ⟨rfl : d = c, k, hk, h : t = u + k⟩
    rcases d with i | i
    · obtain rfl : k = 0 := hk
      rw [Int.cast_zero, add_zero] at h
      exact iff_of_eq (congrArg (· ∈ T.middle η (.inl i)) h.symm)
    · exact iff_of_true trivial trivial
  refine ⟨{x | (x.2 : ℝ) ∈ T.middle η x.1},
    (isGenericOff_iff hτ fun x a hx _ => hS x a hx).1 (h τ hτ), ?_⟩
  rintro x hx ⟨c, t⟩ ha i rfl
  have h1 : t ∈ Ioo η (1 - η) := (hS x _ ha).2 hx
  exact ⟨h0.trans h1.1, h1.2.trans (by linarith)⟩

/-- **Events** in terms of the points of the projection. -/
theorem isEventAt_iff {k : ℕ} {a : Fin k → T.Component × ℝ} {x : Fin k → (curves H).Point}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (ha : ∀ l, (a l).2 ∈ Icc (0 : ℝ) 1) (hx : ∀ l, IsAt (x l) (a l)) :
    H.IsEventAt τ a ↔ (∀ l i, (a l).1 = .inl i → (a l).2 ∈ Ioo (0 : ℝ) 1) ∧ Function.Injective x ∧
      (∀ l l', (curves H).pos τ (x l) = (curves H).pos τ (x l')) ∧
      (∀ l y, (curves H).pos τ y = (curves H).pos τ (x l) → y ∈ range x) ∧
      GenericOff τ (range x) := by
  have hτ' := Ioo_subset_Icc_self hτ
  have hW : ∀ y b, IsAt y b → b.2 ∈ Icc (0 : ℝ) 1 → (b.2 ∈ H.eventSet τ a b.1 ↔ y ∈ range x) :=
    fun y b hy hb => ⟨fun ⟨_, l, hl⟩ => ⟨l, ((eq_iff hy (hx l) hb (ha l) hτ').2 hl).symm⟩,
      fun ⟨l, hl⟩ => ⟨hb, l, (eq_iff hy (hx l) hb (ha l) hτ').1 hl.symm⟩⟩
  constructor
  · intro h
    refine ⟨h.arc_mem, fun l l' hl => h.injective l l'
      ((eq_iff (hx l) (hx l') (ha l) (ha l') hτ').1 hl), fun l l' => ?_, fun l y hy => ?_,
      (isGenericOff_iff hτ' hW).1 h.genericOff⟩
    · rw [pos_eq (hx l) hτ', pos_eq (hx l') hτ']
      exact h.meets l l'
    · rw [pos_eq (hx l) hτ', pos_eq (isAt_self y) hτ'] at hy
      exact (hW _ _ (isAt_self y) (mem_Icc y)).1 (h.mem_eventSet l _ _ (mem_Icc y) hy)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨hτ, ha, h1, fun l l' hl => h2 ((eq_iff (hx l) (hx l') (ha l) (ha l') hτ').2 hl),
      fun l l' => ?_, fun l c t ht hl => ?_, (isGenericOff_iff hτ' hW).2 h5⟩
    · rw [← pos_eq (hx l) hτ', ← pos_eq (hx l') hτ']
      exact h3 l l'
    · obtain ⟨y, hy⟩ := exists_isAt (H := H) (c, t) ht
      exact (hW _ _ hy ht).2 (h4 l y (by rw [pos_eq (hx l) hτ', pos_eq hy hτ', hl]))

/-- **Cusps** agree: a cusp of the projection of a moving tangle is a cusp of the moving tangle. -/
theorem isCuspAt_iff (hτ : τ ∈ Ioo (0 : ℝ) 1) (ha : a.2 ∈ Icc (0 : ℝ) 1) (hx : IsAt x a) :
    (curves H).IsCuspAt τ x ↔ H.IsCuspAt τ a := by
  have hτ' := Ioo_subset_Icc_self hτ
  have he := isEventAt_iff (a := ![a]) (x := ![x]) hτ (by simpa using ha) (by simpa using hx)
  rw [Matrix.range_cons_empty] at he
  have h1 : (curves H).partialDeriv 0 1 τ x = _ := partialDeriv_param hx hτ' 1
  have h2 := linearIndependent_iff (partialDeriv_param hx hτ' 2) (partialDeriv_param hx hτ' 3)
  have h3 := linearIndependent_iff (partialDeriv_param hx hτ' 2) (partialDeriv_mixed hx hτ 1)
  constructor
  · intro h
    obtain ⟨S, hS, hend⟩ := exists_genericOff (H := H) hτ'
    have h0 : (curves H).partialDeriv 0 1 τ x = 0 := (h.tangent_eq_zero_iff x).2 rfl
    have hd : ∀ y, (curves H).pos τ y = (curves H).pos τ x → y = x := fun y hy =>
      by_contra fun hn => (h.transversal x y (Ne.symm hn) hy.symm).ne_zero 0 h0
    refine ⟨he.2 ⟨?_, Function.injective_of_subsingleton _, ?_, ?_, ?_, ?_, ?_⟩, h1.symm.trans h0,
      h2.1 h.semicubical, h3.1 h.unfolds⟩
    · exact Fin.forall_fin_one.2 fun i hi =>
        hend x (by_contra fun hn => hS.tangent_ne_zero x hn h0) a hx i hi
    · exact fun l l' => by rw [Subsingleton.elim l l']
    · exact Fin.forall_fin_one.2 hd
    · exact fun y hy h0 => hy ((h.tangent_eq_zero_iff y).1 h0)
    · exact fun y z _ => h.transversal y z
    · exact fun y z w _ => h.hasNoTriplePoint y z w
  · intro h
    obtain ⟨-, -, -, -, h6⟩ := he.1 h.event
    refine ⟨fun y => ⟨fun hy => by_contra fun hn => h6.tangent_ne_zero y hn hy, ?_⟩,
      h2.2 h.third_ne, h3.2 h.speed_ne, fun y z hyz => h6.transversal y z
        (fun hm => hyz (hm.1.trans hm.2.symm)) hyz, fun y z w hy hz => ?_⟩
    · rintro rfl
      exact h1.trans h.eq_zero
    · by_cases hm : y ∈ ({x} : Set _) ∧ z ∈ ({x} : Set _) ∧ w ∈ ({x} : Set _)
      · exact .inl (hm.1.trans hm.2.1.symm)
      · exact h6.double y z w hm hy hz

/-- **Tangencies** agree: a tangency of the projection of a moving tangle is a tangency of the
moving tangle. -/
theorem isTangencyAt_iff (hτ : τ ∈ Ioo (0 : ℝ) 1) (ha : a.2 ∈ Icc (0 : ℝ) 1)
    (hb : b.2 ∈ Icc (0 : ℝ) 1) (hx : IsAt x a) (hy : IsAt y b) :
    (curves H).IsTangencyAt τ x y ↔ H.IsTangencyAt τ a b := by
  have hτ' := Ioo_subset_Icc_self hτ
  have he := isEventAt_iff (a := ![a, b]) (x := ![x, y]) hτ (Fin.forall_fin_two.2 ⟨ha, hb⟩)
    (Fin.forall_fin_two.2 ⟨hx, hy⟩)
  rw [Matrix.range_cons_cons_empty] at he
  have h1 : (curves H).partialDeriv 0 1 τ x = partialParam (H.plane a.1) (τ, a.2) :=
    partialDeriv_param hx hτ' 1
  have h2 : (curves H).partialDeriv 0 1 τ y = partialParam (H.plane b.1) (τ, b.2) :=
    partialDeriv_param hy hτ' 1
  -- the branches bend in different ways and pass through each other
  have h3 : ∀ r : ℝ, r ≠ 0 → partialParam (H.plane b.1) (τ, b.2) =
      r • partialParam (H.plane a.1) (τ, a.2) →
      (LinearIndependent ℝ ![(curves H).partialDeriv 0 1 τ x,
          r ^ 2 • (curves H).partialDeriv 0 2 τ x - (curves H).partialDeriv 0 2 τ y] ↔
        Link.planeCross (partialParam (H.plane b.1) (τ, b.2))
        (partialParam (partialParam (H.plane a.1)) (τ, a.2) -
          r⁻¹ ^ 2 • partialParam (partialParam (H.plane b.1)) (τ, b.2)) ≠ 0) := fun r hr h => by
    rw [h, MovingSurfaceLink.planeCross_smul_sub hr, linearIndependent_iff h1 (congrArg₂
      (fun v w => r ^ 2 • v - w) (partialDeriv_param hx hτ' 2) (partialDeriv_param hy hτ' 2)), Ne,
      Ne, mul_eq_zero, or_iff_right (inv_ne_zero hr)]
    rfl
  have h4 : ∀ r : ℝ, r ≠ 0 → partialParam (H.plane b.1) (τ, b.2) =
      r • partialParam (H.plane a.1) (τ, a.2) →
      (LinearIndependent ℝ ![(curves H).partialDeriv 0 1 τ x,
          (curves H).partialDeriv 1 0 τ x - (curves H).partialDeriv 1 0 τ y] ↔
        Link.planeCross (partialParam (H.plane b.1) (τ, b.2))
          (partialTime (H.plane a.1) (τ, a.2) - partialTime (H.plane b.1) (τ, b.2)) ≠ 0) :=
    fun r hr h => by
      rw [h, linearIndependent_iff h1 (congrArg₂ (fun v w => v - w) (partialDeriv_mixed hx hτ 0)
        (partialDeriv_mixed hy hτ 0)), Link.planeCross, Link.planeCross]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_assoc, ← mul_sub, Ne, mul_eq_zero,
        hr, false_or]
      rfl
  constructor
  · intro h
    obtain ⟨r, hr, hs⟩ := h.simple
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact h.tangent_ne_zero y (by rw [hr, zero_smul])
    have hr' := h2.symm.trans (hr.trans (congrArg (r • ·) h1))
    obtain ⟨S, hS, hend⟩ := exists_genericOff (H := H) hτ'
    have hm : x ∈ S ∧ y ∈ S := by_contra fun hn => by
      have := (linearIndependent_iff rfl hr).1 (hS.transversal x y hn h.ne h.pos_eq)
      exact this (by simp [Link.planeCross]; ring)
    refine ⟨he.2 ⟨Fin.forall_fin_two.2 ⟨hend x hm.1 a hx, hend y hm.2 b hy⟩, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, h1 ▸ h.tangent_ne_zero x, h2 ▸ h.tangent_ne_zero y, ⟨r⁻¹, ?_, (h3 r hr0 hr').1 hs⟩,
      (h4 r hr0 hr').1 h.passes⟩
    · intro l l' hl
      fin_cases l <;> fin_cases l'
      exacts [rfl, absurd hl h.ne, absurd hl h.ne.symm, rfl]
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, h.pos_eq⟩,
        Fin.forall_fin_two.2 ⟨h.pos_eq.symm, rfl⟩⟩
    · have key : ∀ z, (curves H).pos τ z = (curves H).pos τ x → z ∈ ({x, y} : Set _) := fun z hz =>
        (h.hasNoTriplePoint z x y hz h.pos_eq).imp_right fun h' => h'.resolve_left h.ne
      exact Fin.forall_fin_two.2 ⟨key, fun z hz => key z (hz.trans h.pos_eq.symm)⟩
    · exact fun z _ => h.tangent_ne_zero z
    · refine fun z w hn hzw hp => h.transversal z w hzw hp fun hs => hn ?_
      rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · exact fun z w v _ => h.hasNoTriplePoint z w v
    · rw [hr', inv_smul_smul₀ hr0]
  · intro h
    obtain ⟨-, hinj, hp, -, hg⟩ := he.1 h.event
    have hxy : x ≠ y := fun e => absurd (@hinj 0 1 e) (by decide)
    obtain ⟨c, hc, hs⟩ := h.curvature_ne
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h.left_ne (by rw [hc, zero_smul])
    have hc' : partialParam (H.plane b.1) (τ, b.2) = c⁻¹ • partialParam (H.plane a.1) (τ, a.2) := by
      rw [hc, inv_smul_smul₀ hc0]
    refine ⟨hxy, hp 0 1, ⟨c⁻¹, ?_, (h3 _ (inv_ne_zero hc0) hc').2 (by rwa [inv_inv])⟩,
      (h4 _ (inv_ne_zero hc0) hc').2 h.speed_ne, fun z => ?_, fun z w hzw hzp hn => ?_,
      fun z w v hz hw => ?_⟩
    · rw [h1, h2, hc']
    · by_cases hz : z ∈ ({x, y} : Set _)
      · rcases hz with rfl | rfl
        exacts [h1.symm ▸ h.left_ne, h2.symm ▸ h.right_ne]
      · exact hg.tangent_ne_zero z hz
    · refine hg.transversal z w (fun hm => hn ?_) hzw hzp
      rcases hm with ⟨rfl | rfl, rfl | rfl⟩
      exacts [absurd rfl hzw, rfl, Sym2.eq_swap, absurd rfl hzw]
    · by_cases hm : z ∈ ({x, y} : Set _) ∧ w ∈ ({x, y} : Set _) ∧ v ∈ ({x, y} : Set _)
      · rcases hm with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp
      · exact hg.double z w v hm hz hw

/-- The branches through a triple point belong to different points with the same position. -/
theorem injective_of_isTripleAt {x : Fin 3 → (curves H).Point}
    (h : (curves H).IsTripleAt τ (x 0) (x 1) (x 2)) :
    Function.Injective x ∧ ∀ l l', (curves H).pos τ (x l) = (curves H).pos τ (x l') := by
  have hp : ∀ l, (curves H).pos τ (x l) = (curves H).pos τ (x 1) := by
    simp [Fin.forall_fin_succ, h.pos_eq]
  refine ⟨fun l l' hl => ?_, fun l l' => (hp l).trans (hp l').symm⟩
  by_contra hne
  fin_cases l <;> fin_cases l' <;> simp_all [h.ne, h.ne.1.symm, h.ne.2.1.symm, h.ne.2.2.symm]

/-- **Triple points** agree: a triple point of a moving tangle is a triple point of its projection,
with the three branches numbered from the eye. -/
theorem isTripleAt_iff {a : Fin 3 → T.Component × ℝ} {x : Fin 3 → (curves H).Point}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (ha : ∀ l, (a l).2 ∈ Icc (0 : ℝ) 1) (hx : ∀ l, IsAt (x l) (a l)) :
    (curves H).IsTripleAt τ (x 0) (x 1) (x 2) ∧
      StrictMono (fun l => H.curve (a l).1 (τ, (a l).2) 1) ↔ H.IsTripleAt τ a := by
  have hτ' := Ioo_subset_Icc_self hτ
  have he := isEventAt_iff hτ ha hx
  have h1 : ∀ l, (curves H).partialDeriv 0 1 τ (x l) =
      partialParam (H.plane (a l).1) (τ, (a l).2) := fun l => partialDeriv_param (hx l) hτ' 1
  have h2 : ∀ l, (curves H).partialDeriv 1 0 τ (x l) = partialTime (H.plane (a l).1) (τ, (a l).2) :=
    fun l => partialDeriv_mixed (hx l) hτ 0
  have hr : range x = {x 0, x 1, x 2} := by
    ext y
    simp [Fin.exists_fin_succ, eq_comm]
  constructor
  · rintro ⟨h, hm⟩
    obtain ⟨hinj, hp⟩ := injective_of_isTripleAt h
    obtain ⟨S, hS, hend⟩ := exists_genericOff (H := H) hτ'
    have hall : x 0 ∈ S ∧ x 1 ∈ S ∧ x 2 ∈ S := by_contra fun hn =>
      (hS.double _ _ _ hn h.pos_eq.1 h.pos_eq.2).elim h.ne.1 (Or.elim · h.ne.2.1 h.ne.2.2)
    have hmem : ∀ l, x l ∈ S := by simpa [Fin.forall_fin_succ] using hall
    refine ⟨he.2 ⟨fun l => hend _ (hmem l) _ (hx l), hinj, hp,
      fun l y hy => ?_, fun y _ => h.tangent_ne_zero y, fun y z _ => h.transversal y z,
      fun y z w hn h3 h4 => ?_⟩, fun l l' hl => ?_, fun l l' hl => hm hl, ?_⟩
    · rw [hr]
      by_contra hn
      have h3 := h.unique y (x 0) (x 1) (fun e => hn (by simp [e])) h.ne.1
        (fun e => hn (by simp [e])) (hy.trans (hp l 0)) h.pos_eq.1
      exact hn (h3 ▸ mem_insert _ _)
    · by_contra! hne
      refine hn ?_
      rw [hr, ← h.unique y z w hne.1 hne.2.1 hne.2.2 h3 h4]
      simp
    · exact (linearIndependent_iff (h1 l) (h1 l')).1
        (h.transversal _ _ (hinj.ne hl) (hp l l'))
    · rintro ⟨α, hα⟩
      obtain ⟨w, hw, hi⟩ := h.passes (partialTime (H.plane (a 0).1) (τ, (a 0).2) +
        α 0 • partialParam (H.plane (a 0).1) (τ, (a 0).2))
      rw [← hr] at hw
      obtain ⟨l, rfl⟩ := hw
      rw [← hα l, h1, h2] at hi
      have := LinearIndependent.pair_iff.1 hi (α l) 1 (by module)
      exact one_ne_zero this.2
  · intro h
    obtain ⟨-, hinj, hp, -, hg⟩ := he.1 h.event
    have hne : ∀ l, partialParam (H.plane (a l).1) (τ, (a l).2) ≠ 0 := fun l h0 => by
      obtain ⟨l', hl⟩ := exists_ne l
      exact h.cross_ne l l' hl.symm (by simp [h0, Link.planeCross])
    refine ⟨⟨⟨hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide)⟩, ⟨hp 0 1, hp 1 2⟩,
      fun u => ?_, fun w => ?_, fun v w hvw hpos => ?_, fun x' y' z' h12 h23 h13 p1 p2 => ?_⟩,
      fun l l' hl => h.over l l' hl⟩
    · by_contra! hn
      rw [← hr, forall_mem_range] at hn
      have h3 : ∀ l, ∃ r : ℝ, r • partialParam (H.plane (a l).1) (τ, (a l).2) =
          partialTime (H.plane (a l).1) (τ, (a l).2) - u := fun l => by
        have := hn l
        rw [h1, h2, LinearIndependent.pair_iff' (hne l)] at this
        push Not at this
        exact this
      choose r hr using h3
      have h4 : ∀ l, partialTime (H.plane (a l).1) (τ, (a l).2) +
          -r l • partialParam (H.plane (a l).1) (τ, (a l).2) = u := fun l => by
        rw [neg_smul, hr]
        abel
      exact h.speed_ne ⟨fun l => -r l, fun l => (h4 l).trans (h4 0).symm⟩
    · by_cases hw : w ∈ range x
      · obtain ⟨l, rfl⟩ := hw
        rw [h1]
        exact hne l
      · exact hg.tangent_ne_zero w hw
    · by_cases hm : v ∈ range x ∧ w ∈ range x
      · obtain ⟨⟨l, rfl⟩, l', rfl⟩ := hm
        exact (linearIndependent_iff (h1 l) (h1 l')).2 (h.cross_ne l l' fun e => hvw (by rw [e]))
      · exact hg.transversal v w hm hvw hpos
    · have hall : x' ∈ range x ∧ y' ∈ range x ∧ z' ∈ range x := by_contra fun hn =>
        (hg.double _ _ _ hn p1 p2).elim h12 (Or.elim · h23 h13)
      rw [← hr]
      refine eq_of_subset_of_ncard_le ?_ ?_ (finite_range x)
      · rintro w (rfl | rfl | rfl)
        exacts [hall.1, hall.2.1, hall.2.2]
      · rw [ncard_eq_three.2 ⟨x', y', z', h12, h13, h23, rfl⟩, ← image_univ,
          ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A triple point does not depend on the order of its branches. -/
theorem isTripleAt_perm {x : Fin 3 → (curves H).Point}
    (h : (curves H).IsTripleAt τ (x 0) (x 1) (x 2)) (σ : Equiv.Perm (Fin 3)) :
    (curves H).IsTripleAt τ (x (σ 0)) (x (σ 1)) (x (σ 2)) := by
  obtain ⟨hinj, hp⟩ := injective_of_isTripleAt h
  have hne : ∀ {l l'}, l ≠ l' → x (σ l) ≠ x (σ l') := fun h' => hinj.ne (σ.injective.ne h')
  have hset := h.unique _ _ _ (hne (by decide : (0 : Fin 3) ≠ 1))
    (hne (by decide : (1 : Fin 3) ≠ 2)) (hne (by decide)) (hp _ _) (hp _ _)
  exact ⟨⟨hne (by decide), hne (by decide), hne (by decide)⟩, ⟨hp _ _, hp _ _⟩, hset ▸ h.passes,
    h.tangent_ne_zero, h.transversal, hset ▸ h.unique⟩

/-- **Generic times** agree: a moving tangle is generic at a time exactly when its projection is. -/
theorem isGenericAt_iff (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (curves H).IsGenericAt τ ↔ (H.member hτ).IsGeneric := by
  rw [H.isGeneric_member_iff hτ, isGenericOff_iff hτ (S := ∅) (by simp)]
  exact ⟨fun h => ⟨fun y _ => h.tangent_ne_zero y, fun y z _ => h.transversal y z,
    fun y z w _ => h.hasNoTriplePoint y z w⟩, fun h => ⟨fun y => h.tangent_ne_zero y id,
      fun y z => h.transversal y z (·.1), fun y z w => h.double y z w (·.1)⟩⟩

/-- **General position** agrees: a moving tangle is in general position exactly when its projection
is. -/
theorem isInGeneralPosition_iff : (curves H).IsInGeneralPosition ↔ H.IsInGeneralPosition := by
  refine forall₂_congr fun τ hτ => or_congr (isGenericAt_iff hτ) ?_
  constructor
  · rintro ⟨h0, ⟨x, h⟩ | ⟨x, y, h⟩ | ⟨x, y, z, h⟩⟩
    · exact .inl ⟨_, (isCuspAt_iff h0 (mem_Icc x) (isAt_self x)).1 h⟩
    · exact .inr (.inl ⟨_, _, (isTangencyAt_iff h0 (mem_Icc x) (mem_Icc y) (isAt_self x)
        (isAt_self y)).1 h⟩)
    · -- number the branches from the eye
      let p : Fin 3 → (curves H).Point := ![x, y, z]
      let f : Fin 3 → ℝ := fun l => H.curve (p l).1 (τ, (p l).2) 1
      have hs := isTripleAt_perm (x := p) h (Tuple.sort f)
      refine .inr (.inr ⟨fun l => ((p (Tuple.sort f l)).1, ((p (Tuple.sort f l)).2 : ℝ)),
        (isTripleAt_iff (x := fun l => p (Tuple.sort f l)) h0 (fun l => mem_Icc _)
          fun l => isAt_self _).1 ⟨hs, (Tuple.monotone_sort f).strictMono_of_injective
            (Function.Injective.comp (fun l l' hl => ?_) (Tuple.sort f).injective)⟩⟩)
      obtain ⟨hinj, hp⟩ := injective_of_isTripleAt (x := p) h
      refine hinj ((eq_iff (isAt_self _) (isAt_self _) (mem_Icc _) (mem_Icc _) hτ).2 ?_)
      have h1 := Prod.ext_iff.1 (hp l l')
      ext i
      fin_cases i
      exacts [h1.1, hl, h1.2]
  · rintro (⟨a, h⟩ | ⟨a, b, h⟩ | ⟨a, h⟩)
    · obtain ⟨x, hx⟩ := exists_isAt (H := H) a (h.event.mem 0)
      exact ⟨h.event.time_mem, .inl ⟨x, (isCuspAt_iff h.event.time_mem (h.event.mem 0) hx).2 h⟩⟩
    · obtain ⟨x, hx⟩ := exists_isAt (H := H) a (h.event.mem 0)
      obtain ⟨y, hy⟩ := exists_isAt (H := H) b (h.event.mem 1)
      exact ⟨h.event.time_mem, .inr (.inl ⟨x, y, (isTangencyAt_iff h.event.time_mem (h.event.mem 0)
        (h.event.mem 1) hx hy).2 h⟩)⟩
    · choose x hx using fun l => exists_isAt (H := H) (a l) (h.event.mem l)
      exact ⟨h.event.time_mem, .inr (.inr ⟨_, _, _,
        ((isTripleAt_iff h.event.time_mem h.event.mem hx).2 h).1⟩)⟩

/-- The translation of the plane by `R` in the first direction. -/
def shift (R : ℝ) : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toEquiv := Equiv.addRight (R, 0)
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

section Shadow

variable {F : ℝ → TangleB T.numArcs T.numCircles} {R : ℝ} (hF : IsTangleIsotopy F)
  (h : ∀ c s t, Slab.boxMap R (H.curve c (s, t)) = (F s).curve c t)

include h in
/-- The official projection of the copy of a moving tangle in a box is a translate of its
projection. -/
theorem tangleShadow_eq_map :
    tangleShadow hF = (curves H).map (by simp) (shift R).isLocalDiffeomorph := by
  have h1 : (tangleShadow hF).toFun = fun t c s => shift R ((curves H).toFun t c s) := by
    funext t c s
    rcases c with i | j
    exacts [(congrArg TangleB.proj (h (.inl i) t s)).symm.trans (Prod.ext rfl (add_zero _).symm),
      (congrArg TangleB.proj (h (.inr j) t s)).symm.trans (Prod.ext rfl (add_zero _).symm)]
  unfold tangleShadow MovingCurves.map
  congr 1

include h in
/-- A moving tangle is in general position exactly when the official projection of its copy in a box
is. -/
theorem isInGeneralPosition_tangleShadow_iff :
    (tangleShadow hF).IsInGeneralPosition ↔ H.IsInGeneralPosition := by
  rw [tangleShadow_eq_map hF h, MovingCurves.isInGeneralPosition_map_iff (shift R).injective,
    isInGeneralPosition_iff]

end Shadow

end Published3.Links.MovingShadow
