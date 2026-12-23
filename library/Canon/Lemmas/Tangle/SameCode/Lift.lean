/-
Projections with heights that are held outside a rectangle lift to tangles.
-/
import Canon.Lemmas.Analysis.EuclideanDeriv
import Canon.Lemmas.Diagram.Layout.Held.Basic
import Canon.Lemmas.Tangle.Isotopy

/-!
# Tangles from projections with heights

The arcs of a tangle are closed to circles outside the box.  A projection of these circles with a
height is lifted to a tangle in the box: the part that is not held is squeezed into the box, and the
end pieces are those of the given tangle.  Joined data lift to isotopic tangles.

## Main definitions and results

* `TangleB.boxMap`: space squeezed into the box.
* `TangleB.HeldEnds`: the end pieces of the tangle lie over the outside, at the height zero.
* `TangleB.IsLift`: the tangle over a projection with a height.
* `TangleB.HeldEnds.fixedEndIsotopic`: joined data lift to isotopic tangles.
-/

open Set Filter Topology Diagram
open scoped ContDiff

noncomputable section

namespace TangleB

variable {k l : ℕ}

/-- Space squeezed by three functions of one variable; the height is counted towards negative
`y`. -/
def boxMap (θ : Fin 3 → ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) (h : ℝ) : ℝ × ℝ × ℝ :=
  (θ 0 (v 0), θ 1 (-h), θ 2 (v 1))

/-- The circle on which the component `x` of a tangle runs. -/
abbrev circleOf (x : Fin k ⊕ Fin l) : Fin (k + l) := finSumFinEquiv x

/-- The tangle `S` fits the part `K` of the circles that is held over the region `O`: the part is
met by the arcs `[δ, 1 - δ]` just at their ends and not by the circles, the functions `θ` squeeze
space into the box, and the end pieces of `S` lie over `O` at the height zero. -/
structure HeldEnds (S : TangleB k l) (δ : ℝ) (θ : Fin 3 → ℝ → ℝ) (K : Set (CirclePoint (k + l)))
    (O : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- The end pieces have a positive length. -/
  pos : 0 < δ
  /-- They are shorter than half of the arc. -/
  lt_half : δ < 1 / 2
  /-- The squeezing functions are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (θ i)
  /-- The squeezing functions increase. -/
  deriv_pos : ∀ i t, 0 < deriv (θ i) t
  /-- Space is squeezed into the open box. -/
  mem_openBox : ∀ v h, boxMap θ v h ∈ openBox S.width S.height
  /-- The middle of an arc is not held. -/
  arc_free : ∀ i, ∀ t ∈ Ioo δ (1 - δ), (circleOf (Sum.inl i), 2 * Real.pi * t) ∉ K
  /-- The ends of the middle part of an arc are held. -/
  arc_held : ∀ i t, t = δ ∨ t = 1 - δ → (circleOf (Sum.inl i), 2 * Real.pi * t) ∈ K
  /-- The closed components are not held. -/
  circle_free : ∀ j t, (circleOf (Sum.inr j), 2 * Real.pi * t) ∉ K
  /-- The end pieces lie over the region, at the height zero. -/
  over_outside : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo δ (1 - δ) → ∀ v h, boxMap θ v h = S.arc i t →
    v ∈ O ∧ h = 0

variable {S : TangleB k l} {δ : ℝ} {θ : Fin 3 → ℝ → ℝ} {K : Set (CirclePoint (k + l))}
  {O : Set (EuclideanSpace ℝ (Fin 2))} {p q : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)}
  {z w : Fin (k + l) → ℝ → ℝ}

/-- The component `x` of the lift, where it is not an end piece. -/
def liftCurve (θ : Fin 3 → ℝ → ℝ) (p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2))
    (z : Fin (k + l) → ℝ → ℝ) (x : Fin k ⊕ Fin l) (t : ℝ) : ℝ × ℝ × ℝ :=
  boxMap θ (p (circleOf x) (2 * Real.pi * t)) (z (circleOf x) (2 * Real.pi * t))

open Classical in
/-- The arc of the lift: the end pieces are those of `S`. -/
def liftArc (S : TangleB k l) (δ : ℝ) (θ : Fin 3 → ℝ → ℝ)
    (p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin (k + l) → ℝ → ℝ) (i : Fin k) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  if t ∈ Ioo δ (1 - δ) then liftCurve θ p z (Sum.inl i) t else S.arc i t

/-- The tangle `T` lies over the projection `p` with the height `z`, and has the end pieces of
`S`. -/
def IsLift (S : TangleB k l) (δ : ℝ) (θ : Fin 3 → ℝ → ℝ)
    (p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin (k + l) → ℝ → ℝ)
    (T : TangleB k l) : Prop :=
  T.width = S.width ∧ T.height = S.height ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = S.liftArc δ θ p z i t) ∧
      ∀ j t, T.circle j t = liftCurve θ p z (Sum.inr j) t

/-- Near the ends of the middle part of each arc the lifted curve is the arc of `S`. -/
def LiftsEnds (S : TangleB k l) (δ : ℝ) (θ : Fin 3 → ℝ → ℝ)
    (p : Fin (k + l) → ℝ → EuclideanSpace ℝ (Fin 2)) (z : Fin (k + l) → ℝ → ℝ) : Prop :=
  ∀ i t, t = δ ∨ t = 1 - δ → ∀ᶠ u in 𝓝 t, liftCurve θ p z (Sum.inl i) u = S.arc i u

namespace HeldEnds

/-- Space is squeezed smoothly. -/
theorem contDiff_boxMap (hS : S.HeldEnds δ θ K O) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E → EuclideanSpace ℝ (Fin 2)} {Z : E → ℝ} (hP : ContDiff ℝ ∞ P)
    (hZ : ContDiff ℝ ∞ Z) : ContDiff ℝ ∞ fun x => boxMap θ (P x) (Z x) :=
  ((hS.contDiff 0).comp (contDiff_euclidean.1 hP 0)).prodMk
    (((hS.contDiff 1).comp hZ.neg).prodMk ((hS.contDiff 2).comp (contDiff_euclidean.1 hP 1)))

/-- Space is squeezed injectively. -/
theorem boxMap_injective (hS : S.HeldEnds δ θ K O) {v v' : EuclideanSpace ℝ (Fin 2)} {h h' : ℝ}
    (e : boxMap θ v h = boxMap θ v' h') : v = v' ∧ h = h' := by
  have hi : ∀ i, Function.Injective (θ i) :=
    fun i => (strictMono_of_deriv_pos (hS.deriv_pos i)).injective
  simp only [boxMap, Prod.mk.injEq] at e
  refine ⟨?_, neg_injective (hi 1 e.2.1)⟩
  ext i
  fin_cases i
  · exact hi 0 e.1
  · exact hi 2 e.2.2

/-- A lifted curve stops only where the projection and the height stop. -/
theorem deriv_boxMap_ne_zero (hS : S.HeldEnds δ θ K O) {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    {Z : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P) (hZ : ContDiff ℝ ∞ Z) {t : ℝ} (h : deriv P t = 0 → deriv Z t ≠ 0) :
    deriv (fun u => boxMap θ (P u) (Z u)) t ≠ 0 := by
  have hθ : ∀ i x, HasDerivAt (θ i) (deriv (θ i) x) x := fun i x =>
    ((hS.contDiff i).differentiable (by simp) x).hasDerivAt
  have hPi : ∀ i, HasDerivAt (fun u => P u i) (deriv P t i) t := fun i => by
    rw [deriv_euclidean_apply (hP.differentiable (by simp) t)]
    exact ((contDiff_euclidean.1 hP i).differentiable (by simp) t).hasDerivAt
  have hZ' := (hZ.differentiable (by simp) t).hasDerivAt
  have hd := ((hθ 0 _).comp t (hPi 0)).prodMk (((hθ 1 _).comp t hZ'.neg).prodMk
    ((hθ 2 _).comp t (hPi 1)))
  have e : deriv (fun u => boxMap θ (P u) (Z u)) t = _ := hd.deriv
  rw [e]
  intro h0
  simp only [Prod.mk_eq_zero, mul_eq_zero, (hS.deriv_pos _ _).ne', false_or, neg_eq_zero] at h0
  refine h ?_ h0.2.1
  ext i
  fin_cases i
  · exact h0.1
  · exact h0.2.2

/-- The component of the lift off the end pieces is smooth. -/
theorem contDiff_liftCurve (hS : S.HeldEnds δ θ K O) (h : IsSpatialOff K O p z)
    (x : Fin k ⊕ Fin l) : ContDiff ℝ ∞ (liftCurve θ p z x) :=
  hS.contDiff_boxMap ((h.contDiff_proj _).comp (contDiff_const.mul contDiff_id))
    ((h.contDiff_height _).comp (contDiff_const.mul contDiff_id))

/-- The component of the lift off the end pieces is regular. -/
theorem deriv_liftCurve_ne_zero (hS : S.HeldEnds δ θ K O) (h : IsSpatialOff K O p z)
    {x : Fin k ⊕ Fin l} {t : ℝ} (hx : (circleOf x, 2 * Real.pi * t) ∉ K) :
    deriv (liftCurve θ p z x) t ≠ 0 := by
  have hmul : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  refine hS.deriv_boxMap_ne_zero ((h.contDiff_proj _).comp (contDiff_const.mul contDiff_id))
    ((h.contDiff_height _).comp (contDiff_const.mul contDiff_id)) fun hP hZ => ?_
  have e1 : deriv (fun t => p (circleOf x) (2 * Real.pi * t)) t =
      (2 * Real.pi) • deriv (p (circleOf x)) (2 * Real.pi * t) :=
    ((((h.contDiff_proj _).differentiable (by simp) _).hasDerivAt).scomp t hmul).deriv
  have e2 : deriv (fun t => z (circleOf x) (2 * Real.pi * t)) t =
      deriv (z (circleOf x)) (2 * Real.pi * t) * (2 * Real.pi) :=
    ((((h.contDiff_height _).differentiable (by simp) _).hasDerivAt).comp t hmul).deriv
  refine h.immersed _ hx ?_ ?_
  · exact (smul_eq_zero.1 (e1.symm.trans hP)).resolve_left Real.two_pi_pos.ne'
  · exact (mul_eq_zero.1 (e2.symm.trans hZ)).resolve_right Real.two_pi_pos.ne'

/-- Points of the lift off the end pieces are equal only at equal parameters. -/
theorem liftCurve_injective (hS : S.HeldEnds δ θ K O) (h : IsSpatialOff K O p z)
    {x y : Fin k ⊕ Fin l} {s t : ℝ} (hx : (circleOf x, 2 * Real.pi * s) ∉ K)
    (hy : (circleOf y, 2 * Real.pi * t) ∉ K) (e : liftCurve θ p z x s = liftCurve θ p z y t) :
    x = y ∧ ∃ n : ℤ, s - t = n := by
  obtain ⟨e1, e2⟩ := hS.boxMap_injective e
  obtain ⟨hc, n, hn⟩ := h.injective _ hx _ hy e1 e2
  refine ⟨finSumFinEquiv.injective hc, n, ?_⟩
  have : 2 * Real.pi * (s - t - n) = 0 := by
    simp only at hn
    linarith
  linarith [(mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne']

/-- A point of the lift off the end pieces is no point of an end piece. -/
theorem liftCurve_ne_arc (hS : S.HeldEnds δ θ K O) (h : IsSpatialOff K O p z) {x : Fin k ⊕ Fin l}
    {s : ℝ} (hx : (circleOf x, 2 * Real.pi * s) ∉ K) {i : Fin k} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t ∉ Ioo δ (1 - δ)) : liftCurve θ p z x s ≠ S.arc i t := fun e => by
  obtain ⟨hO, h0⟩ := hS.over_outside i t ht ht' _ _ e
  exact (h.above _ hx hO).ne' h0

/-- Near a parameter the arc of the lift is the lifted curve or the arc of `S`. -/
theorem liftArc_eventuallyEq (hn : S.LiftsEnds δ θ p z) (i : Fin k) (t : ℝ) :
    (t ∈ Ioo δ (1 - δ) ∧ S.liftArc δ θ p z i =ᶠ[𝓝 t] liftCurve θ p z (Sum.inl i)) ∨
      t ∉ Ioo δ (1 - δ) ∧ S.liftArc δ θ p z i =ᶠ[𝓝 t] S.arc i := by
  by_cases ht : t ∈ Ioo δ (1 - δ)
  · refine Or.inl ⟨ht, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu using if_pos hu
  refine Or.inr ⟨ht, ?_⟩
  by_cases ht' : t = δ ∨ t = 1 - δ
  · filter_upwards [hn i t ht'] with u hu
    rw [liftArc]
    split_ifs
    · exact hu
    · rfl
  · have : t ∉ Icc δ (1 - δ) := fun h => by
      push Not at ht'
      exact ht ⟨lt_of_le_of_ne h.1 ht'.1.symm, lt_of_le_of_ne h.2 ht'.2⟩
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds this] with u hu
    exact if_neg fun h => hu ⟨h.1.le, h.2.le⟩

/-- **Lifting.**  A projection with a height that is spatial off the held part, and lifts to the
arcs of `S` near the ends, lifts to a tangle. -/
theorem exists_lift (hS : S.HeldEnds δ θ K O) (h : IsSpatialOff K O p z)
    (hn : S.LiftsEnds δ θ p z) : ∃ T : TangleB k l, T.width = S.width ∧ T.height = S.height ∧
      (∀ i, T.arc i = S.liftArc δ θ p z i) ∧ ∀ j, T.circle j = liftCurve θ p z (Sum.inr j) := by
  have hpos := hS.pos
  have hhalf := hS.lt_half
  have h0 : ∀ i t, t = 0 ∨ t = 1 → S.liftArc δ θ p z i t = S.arc i t := fun i t ht =>
    if_neg fun hm => by
      rcases ht with rfl | rfl
      · linarith [hm.1]
      · linarith [hm.2]
  exact
    ⟨{ width := S.width
       height := S.height
       width_pos := S.width_pos
       height_pos := S.height_pos
       arc := S.liftArc δ θ p z
       circle := fun j => liftCurve θ p z (Sum.inr j)
       arc_contDiff := fun i => contDiff_iff_contDiffAt.2 fun t => by
         rcases liftArc_eventuallyEq hn i t with ⟨-, he⟩ | ⟨-, he⟩
         · exact (hS.contDiff_liftCurve h _).contDiffAt.congr_of_eventuallyEq he
         · exact (S.arc_contDiff i).contDiffAt.congr_of_eventuallyEq he
       circle_contDiff := fun j => hS.contDiff_liftCurve h _
       circle_periodic := fun j t => by
         rw [liftCurve, liftCurve,
           show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, h.periodic_proj,
           h.periodic_height]
       arc_deriv_ne_zero := fun i t ht => by
         rcases liftArc_eventuallyEq hn i t with ⟨hm, he⟩ | ⟨-, he⟩
         · rw [he.deriv_eq]
           exact hS.deriv_liftCurve_ne_zero h (hS.arc_free i t hm)
         · rw [he.deriv_eq]
           exact S.arc_deriv_ne_zero i t ht
       circle_deriv_ne_zero := fun j t => hS.deriv_liftCurve_ne_zero h (hS.circle_free j t)
       arc_injective := fun i i' t ht t' ht' e => by
         rw [liftArc, liftArc] at e
         split_ifs at e with h1 h2 h2
         · obtain ⟨hi, n, hn⟩ := hS.liftCurve_injective h (hS.arc_free i t h1)
             (hS.arc_free i' t' h2) e
           refine ⟨Sum.inl_injective hi, ?_⟩
           have h3 : (n : ℝ) < 1 := by linarith [h1.2, h2.1]
           have h4 : (-1 : ℝ) < n := by linarith [h1.1, h2.2]
           have h5 : n = 0 := by
             have h3' : n < 1 := by exact_mod_cast h3
             have h4' : -1 < n := by exact_mod_cast h4
             omega
           rw [h5, Int.cast_zero] at hn
           linarith
         · exact absurd e (hS.liftCurve_ne_arc h (hS.arc_free i t h1) ht' h2)
         · exact absurd e.symm (hS.liftCurve_ne_arc h (hS.arc_free i' t' h2) ht h1)
         · exact S.arc_injective i i' t ht t' ht' e
       circle_injective := fun j j' t ht t' ht' e => by
         obtain ⟨hj, n, hn⟩ :=
           hS.liftCurve_injective h (hS.circle_free j t) (hS.circle_free j' t') e
         refine ⟨Sum.inr_injective hj, ?_⟩
         have h3 : (n : ℝ) < 1 := by linarith [ht.2, ht'.1]
         have h4 : (-1 : ℝ) < n := by linarith [ht.1, ht'.2]
         have h5 : n = 0 := by
           have h3' : n < 1 := by exact_mod_cast h3
           have h4' : -1 < n := by exact_mod_cast h4
           omega
         rw [h5, Int.cast_zero] at hn
         linarith
       arc_ne_circle := fun i j t ht t' e => by
         rw [liftArc] at e
         split_ifs at e with h1
         · have := (hS.liftCurve_injective h (hS.arc_free i t h1) (hS.circle_free j t') e).1
           cases this
         · exact hS.liftCurve_ne_arc h (hS.circle_free j t') ht h1 e.symm
       arc_mem_openBox := fun i t ht => by
         rw [liftArc]
         split_ifs
         · exact hS.mem_openBox _ _
         · exact S.arc_mem_openBox i t ht
       circle_mem_openBox := fun j t => hS.mem_openBox _ _
       arc_zero_mem := fun i => by
         rw [h0 i 0 (Or.inl rfl)]
         exact S.arc_zero_mem i
       arc_one_mem := fun i => by
         rw [h0 i 1 (Or.inr rfl)]
         exact S.arc_one_mem i }, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- Two tangles over the same data are isotopic. -/
theorem fixedEndIsotopic_of_isLift {T T' : TangleB k l} (h : S.IsLift δ θ p z T)
    (h' : S.IsLift δ θ p z T') : T.FixedEndIsotopic T' :=
  (isReparam_of_eqOn (h.1.trans h'.1.symm) (h.2.1.trans h'.2.1.symm)
    (fun i t ht => (h'.2.2.1 i t ht).trans (h.2.2.1 i t ht).symm)
    fun j t => (h'.2.2.2 j t).trans (h.2.2.2 j t).symm).fixedEndIsotopic

/-- Data that agree near the held part lift to the same curves near the ends. -/
theorem liftsEnds_congr (hS : S.HeldEnds δ θ K O) (hn : S.LiftsEnds δ θ p z)
    (h : ∀ x ∈ K, ∀ᶠ t in 𝓝 x.2, q x.1 t = p x.1 t ∧ w x.1 t = z x.1 t) : S.LiftsEnds δ θ q w := by
  intro i t ht
  have h1 := h _ (hS.arc_held i t ht)
  have h2 : Tendsto (fun u : ℝ => 2 * Real.pi * u) (𝓝 t) (𝓝 (2 * Real.pi * t)) :=
    (continuous_const.mul continuous_id).tendsto t
  filter_upwards [hn i t ht, h2.eventually h1] with u hu hu'
  rw [← hu, liftCurve, liftCurve, hu'.1, hu'.2]

/-- **Joined data lift to isotopic tangles.** -/
theorem fixedEndIsotopic (hS : S.HeldEnds δ θ K O) (h : JoinedOff K O p z q w)
    (hn : S.LiftsEnds δ θ p z) {T T' : TangleB k l} (hT : S.IsLift δ θ p z T)
    (hT' : S.IsLift δ θ q w T') : T.FixedEndIsotopic T' := by
  induction h generalizing T T' with
  | refl h => exact fixedEndIsotopic_of_isLift hT hT'
  | symm h ih =>
    exact (ih (hS.liftsEnds_congr hn fun x hx => (h.eventually_eq hx).mono fun _ h =>
      ⟨h.1.symm, h.2.symm⟩) hT' hT).symm
  | trans h h' ih ih' =>
    have hn' := hS.liftsEnds_congr hn fun x hx => h.eventually_eq hx
    obtain ⟨U, hU1, hU2, hU3, hU4⟩ := hS.exists_lift h.isSpatialOff.2 hn'
    have hU := (⟨hU1, hU2, fun i t _ => congrFun (hU3 i) t, fun j t => congrFun (hU4 j) t⟩ :
      S.IsLift δ θ _ _ U)
    exact (ih hn hT hU).trans (ih' hn' hU hT')
  | @family P Z hP hZ h hK =>
    have hnear : ∀ i t, t = δ ∨ t = 1 - δ → ∀ᶠ u in 𝓝 t, ∀ s,
        liftCurve θ (P s) (Z s) (Sum.inl i) u = S.arc i u := by
      intro i t ht
      have h2 : Tendsto (fun u : ℝ => 2 * Real.pi * u) (𝓝 t) (𝓝 (2 * Real.pi * t)) :=
        (continuous_const.mul continuous_id).tendsto t
      filter_upwards [hn i t ht, h2.eventually (hK _ (hS.arc_held i t ht))] with u hu hu' s
      rw [← hu, liftCurve, liftCurve, (hu' s).1, (hu' s).2]
    have hns : ∀ s, S.LiftsEnds δ θ (P s) (Z s) := fun s i t ht =>
      (hnear i t ht).mono fun _ h => h s
    choose F hF1 hF2 hF3 hF4 using fun s => hS.exists_lift (h s) (hns s)
    have hF : ∀ s, S.IsLift δ θ (P s) (Z s) (F s) := fun s =>
      ⟨hF1 s, hF2 s, fun i t _ => congrFun (hF3 s i) t, fun j t => congrFun (hF4 s j) t⟩
    have hc : ∀ x : Fin k ⊕ Fin l,
        ContDiff ℝ ∞ fun y : ℝ × ℝ => liftCurve θ (P y.1) (Z y.1) x y.2 :=
      fun x => hS.contDiff_boxMap
        ((hP (circleOf x)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
        ((hZ (circleOf x)).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))
    have hfam : IsSmoothFamily F := by
      refine ⟨fun s => (hF1 s).trans (hF1 0).symm, fun s => (hF2 s).trans (hF2 0).symm, fun i => ?_,
        fun j => ?_⟩
      · simp only [hF3]
        refine contDiff_iff_contDiffAt.2 fun y => ?_
        have hsnd : Tendsto (fun y : ℝ × ℝ => y.2) (𝓝 y) (𝓝 y.2) := continuous_snd.tendsto y
        by_cases hy : y.2 ∈ Ioo δ (1 - δ)
        · refine (hc (Sum.inl i)).contDiffAt.congr_of_eventuallyEq ?_
          filter_upwards [hsnd.eventually (isOpen_Ioo.mem_nhds hy)] with u hu using if_pos hu
        refine ((S.arc_contDiff i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
        by_cases hy' : y.2 = δ ∨ y.2 = 1 - δ
        · filter_upwards [hsnd.eventually (hnear i y.2 hy')] with u hu
          show S.liftArc δ θ (P u.1) (Z u.1) i u.2 = S.arc i u.2
          rw [liftArc]
          split_ifs
          · exact hu u.1
          · rfl
        · have : y.2 ∉ Icc δ (1 - δ) := fun h => by
            push Not at hy'
            exact hy ⟨lt_of_le_of_ne h.1 hy'.1.symm, lt_of_le_of_ne h.2 hy'.2⟩
          filter_upwards [hsnd.eventually (isClosed_Icc.isOpen_compl.mem_nhds this)] with u hu
          exact if_neg fun h => hu ⟨h.1.le, h.2.le⟩
      · simp only [hF4]
        exact hc (Sum.inr j)
    have hends : HasFixedEnds F := by
      have key : ∀ s i t, t = 0 ∨ t = 1 → (F s).arc i t = S.arc i t := fun s i t ht => by
        rw [hF3]
        refine if_neg fun hm => ?_
        have h1 := hS.pos
        have h2 := hS.lt_half
        rcases ht with rfl | rfl
        · linarith [hm.1]
        · linarith [hm.2]
      exact fun s i => ⟨(key s i 0 (Or.inl rfl)).trans (key 0 i 0 (Or.inl rfl)).symm,
        (key s i 1 (Or.inr rfl)).trans (key 0 i 1 (Or.inr rfl)).symm⟩
    have h01 : (F 0).FixedEndIsotopic (F 1) := ⟨F, hfam, hends, IsReparam.refl _, IsReparam.refl _⟩
    exact ((fixedEndIsotopic_of_isLift hT (hF 0)).trans h01).trans
      (fixedEndIsotopic_of_isLift (hF 1) hT')

end HeldEnds

end TangleB
