/-
Functions to the circle that are one off a tube of a knot have a continuous angle.
-/
import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# The angle of a function that is one off a tube

A function to the circle which is one off a tube of a knot has a continuous angle that is zero off
the tube.  If it is continuous only off the knot, so is the angle.

## Main results

* `RefinedNotions.ClosedTwist.exists_angle_of_eq_one`: functions that are continuous off the knot.
* `RefinedNotions.ClosedTwist.exists_continuous_angle_of_eq_one`: continuous functions.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- A function to the circle lifts along an open map of a space of three dimensions, if the
translations that the open map does not see lead some point of a connected set `W` to `W`, where the
function is one. -/
theorem exists_angle_of_isOpenMap {M : Type*} [TopologicalSpace M] {p : ℝ × ℂ → M}
    (hp : Continuous p) (ho : IsOpenMap p) {q : M → ℂ} (hq : ContinuousOn q (range p))
    (h1 : ∀ a, ‖q (p a)‖ = 1) {W : Set (ℝ × ℂ)} (hW : IsConnected W) (h : ∀ a ∈ W, q (p a) = 1)
    (hτ : ∀ a b, p a = p b →
      ∃ c : ℝ × ℂ, b = a + c ∧ (∀ x, p (x + c) = p x) ∧ ∃ x ∈ W, x + c ∈ W) :
    ∃ v : M → ℝ, ContinuousOn v (range p) ∧ (∀ a ∈ W, v (p a) = 0) ∧ (∀ x ∉ range p, v x = 0) ∧
      ∀ a, q (p a) = Complex.exp (v (p a) * Complex.I) := by
  obtain ⟨w, hw⟩ := hW.nonempty
  let φ : C(ℝ × ℂ, Circle) := ⟨fun a => ⟨q (p a), mem_sphere_zero_iff_norm.2 (h1 a)⟩,
    .subtype_mk (hq.comp_continuous hp fun a => mem_range_self a) _⟩
  have hφ (a) (ha : a ∈ W) : φ a = 1 := Subtype.ext (h a ha)
  obtain ⟨V, ⟨hV0, hV⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts φ w 0
    (by rw [hφ w hw, Circle.exp_zero])
  have hV (a) : Circle.exp (V a) = φ a := congrFun hV a
  have hVW (a) (ha : a ∈ W) : V a = 0 := hV0 ▸ Circle.isCoveringMap_exp.constOn_of_comp
    hW.isPreconnected V.continuous.continuousOn
    (fun a ha b hb => by rw [hV, hV, hφ a ha, hφ b hb]) ha hw
  have hf : FactorsThrough V p := fun a b hab => by
    obtain ⟨c, rfl, hc, x, hx, hxc⟩ := hτ a b hab
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₂ := fun y => V (y + c)) V.continuous
      (by fun_prop) (funext fun y => ?_) x (by rw [hVW x hx, hVW _ hxc])) a
    rw [comp_apply, comp_apply, hV, hV]
    exact Subtype.ext (congrArg q (hc y).symm)
  refine ⟨extend p V 0, ?_, fun a ha => by rw [hf.extend_apply, hVW a ha],
    fun x hx => extend_apply' _ _ _ hx, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ContinuousAt.continuousWithinAt (Filter.Tendsto.mono_left ?_ (ho.nhds_le a))
    rw [Filter.tendsto_map'_iff, hf.extend_apply]
    simpa only [comp_def, hf.extend_apply] using V.continuous.tendsto a
  · rw [hf.extend_apply, ← Circle.coe_exp, hV]
    rfl

/-- The part of the space that lies over the complement of the unit disc is connected. -/
theorem isConnected_re_pos : IsConnected {a : ℝ × ℂ | 0 < a.2.re} :=
  ⟨⟨(0, 1), by simp⟩, ((convex_Ioi (0 : ℝ)).linear_preimage
    (Complex.reLm ∘ₗ LinearMap.snd ℝ ℝ ℂ)).isPreconnected⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1}

/-- A function which is zero off the tube is continuous there. -/
theorem continuousAt_of_eq_zero (T : Knot.Tube K) {v : M → ℝ} (hv : ∀ x ∉ T.closedTube, v x = 0)
    {x : M} (hx : x ∉ T.closedTube) : ContinuousAt v x :=
  (continuousAt_const (y := (0 : ℝ))).congr <|
    (T.isCompact_closedTube.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => (hv y hy).symm

omit [T2Space M] in
/-- The points of the closed tube of a knot. -/
theorem apply_mem_closedTube_iff (T : Knot.Tube K) {t : ℝ} {w : ℂ} :
    T 0 (t, w) ∈ T.closedTube ↔ ‖w‖ ≤ 1 := by
  refine ⟨fun hx => ?_, fun hw => mem_iUnion.2 ⟨0, _, ⟨mem_univ _, by simpa using hw⟩, rfl⟩⟩
  obtain ⟨i, ⟨s, w'⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 hx
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := T.disc_eq_of_apply_eq h
  simpa using hw

/-- **The angle off the knot**: a function to the circle that is continuous off the knot and one off
a tube has an angle that is continuous off the knot and zero off the tube. -/
theorem exists_angle_of_eq_one (T : Knot.Tube K) {q : M → ℂ}
    (hq : ContinuousOn q (range (K 0))ᶜ) (h1 : ∀ x ∉ range (K 0), ‖q x‖ = 1)
    (h : ∀ x ∉ T.closedTube, q x = 1) :
    ∃ v : M → ℝ, ContinuousOn v (range (K 0))ᶜ ∧ (∀ x ∉ T.closedTube, v x = 0) ∧
      ∀ x ∉ range (K 0), q x = Complex.exp (v x * Complex.I) := by
  let p (a : ℝ × ℂ) : M := T 0 (a.1, Complex.exp a.2)
  have hp : Continuous p := by
    have := T.continuous 0
    fun_prop
  have ho : IsOpenMap p := (T.isOpenMap 0).comp (IsOpenMap.id.prodMap Complex.isOpenMap_exp)
  have hK (a) : p a ∉ range (K 0) := by
    rintro ⟨s, hs⟩
    exact Complex.exp_ne_zero a.2 (T.disc_eq_of_apply_eq ((T.core 0 s).trans hs)).symm
  have hW {a : ℝ × ℂ} : p a ∈ T.closedTube ↔ ¬ 0 < a.2.re := by
    rw [apply_mem_closedTube_iff, Complex.norm_exp, Real.exp_le_one_iff, not_lt]
  obtain ⟨v, hv, hv0, hv1, hvq⟩ := exists_angle_of_isOpenMap hp ho
    (hq.mono (range_subset_iff.2 hK)) (fun a => h1 _ (hK _)) isConnected_re_pos
    (fun a ha => h _ fun hx => hW.1 hx ha) fun a b hab => by
      obtain ⟨-, hw, k, hk⟩ := T.injective hab
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
      refine ⟨b - a, (add_sub_cancel a b).symm, fun x => (T.apply_eq_iff).2 ⟨rfl, ?_, -k, ?_⟩,
        (0, 1), by simp, ?_⟩
      · rw [Prod.snd_add, Prod.snd_sub, Complex.exp_add, Complex.exp_sub, hw,
          div_self (Complex.exp_ne_zero _), mul_one]
      · rw [Prod.fst_add, Prod.fst_sub]
        push_cast
        linear_combination -hk
      · simp [hm]
  have h0 (x) (hx : x ∉ T.closedTube) : v x = 0 := by
    by_cases hr : x ∈ range p
    · obtain ⟨a, rfl⟩ := hr
      exact hv0 a (not_not.1 fun ha => hx (hW.2 ha))
    · exact hv1 x hr
  have hr (x) (hx : x ∈ T.closedTube) (hxK : x ∉ range (K 0)) : x ∈ range p := by
    obtain ⟨i, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    have hw : w ≠ 0 := by
      rintro rfl
      exact hxK ⟨t, (T.core 0 t).symm⟩
    exact ⟨(t, Complex.log w), congrArg (fun u => T 0 (t, u)) (Complex.exp_log hw)⟩
  refine ⟨v, fun x hx => ContinuousAt.continuousWithinAt ?_, h0, fun x hx => ?_⟩
  · by_cases hxT : x ∈ T.closedTube
    · exact hv.continuousAt (ho.isOpen_range.mem_nhds (hr x hxT hx))
    · exact continuousAt_of_eq_zero T h0 hxT
  · by_cases hxT : x ∈ T.closedTube
    · obtain ⟨a, rfl⟩ := hr x hxT hx
      exact hvq a
    · rw [h x hxT, h0 x hxT, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- **The angle**: a continuous function to the circle that is one off a tube has a continuous angle
that is zero off the tube. -/
theorem exists_continuous_angle_of_eq_one (T : Knot.Tube K) {q : M → ℂ} (hq : Continuous q)
    (h1 : ∀ x, ‖q x‖ = 1) (h : ∀ x ∉ T.closedTube, q x = 1) :
    ∃ v : M → ℝ, Continuous v ∧ (∀ x ∉ T.closedTube, v x = 0) ∧
      ∀ x, q x = Complex.exp (v x * Complex.I) := by
  have hW {a : ℝ × ℂ} (ha : T 0 a ∉ T.closedTube) :
      a ∈ (fun b : ℝ × ℂ => (b.1, Complex.exp b.2)) '' {b | 0 < b.2.re} := by
    rw [apply_mem_closedTube_iff, not_le] at ha
    refine ⟨(a.1, Complex.log a.2), ?_, Prod.ext rfl <|
      Complex.exp_log (norm_pos_iff.1 (one_pos.trans ha))⟩
    rw [mem_ofPred_eq, Complex.log_re]
    exact Real.log_pos ha
  obtain ⟨v, hv, hv0, hv1, hvq⟩ := exists_angle_of_isOpenMap (T.continuous 0) (T.isOpenMap 0)
    hq.continuousOn (fun a => h1 _)
    (isConnected_re_pos.image (fun b => (b.1, Complex.exp b.2)) (by fun_prop)) (by
      rintro _ ⟨a, ha, rfl⟩
      refine h _ fun hx => ?_
      rw [apply_mem_closedTube_iff, Complex.norm_exp, Real.exp_le_one_iff] at hx
      exact hx.not_gt ha) fun a b hab => by
      obtain ⟨-, hw, k, hk⟩ := T.injective hab
      refine ⟨b - a, (add_sub_cancel a b).symm, fun x => (T.apply_eq_iff).2 ⟨rfl, ?_, -k, ?_⟩,
        _, ⟨(0, 1), by simp, rfl⟩, (b.1 - a.1, 1), by simp, Prod.ext ?_ ?_⟩
      · rw [Prod.snd_sub, hw, sub_self, add_zero]
      · rw [Prod.fst_sub]
        push_cast
        linear_combination -hk
      · simp
      · simp [hw]
  have h0 (x) (hx : x ∉ T.closedTube) : v x = 0 := by
    by_cases hr : x ∈ range (T 0)
    · obtain ⟨a, rfl⟩ := hr
      exact hv0 a (hW hx)
    · exact hv1 x hr
  have hr (x) (hx : x ∈ T.closedTube) : x ∈ range (T 0) := by
    obtain ⟨i, a, -, rfl⟩ := mem_iUnion.1 hx
    exact ⟨a, by rw [Subsingleton.elim i 0]⟩
  refine ⟨v, continuous_iff_continuousAt.2 fun x => ?_, h0, fun x => ?_⟩
  · by_cases hxT : x ∈ T.closedTube
    · exact hv.continuousAt ((T.isOpenMap 0).isOpen_range.mem_nhds (hr x hxT))
    · exact continuousAt_of_eq_zero T h0 hxT
  · by_cases hxT : x ∈ T.closedTube
    · obtain ⟨a, rfl⟩ := hr x hxT
      exact hvq a
    · rw [h x hxT, h0 x hxT, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

end RefinedNotions.ClosedTwist
