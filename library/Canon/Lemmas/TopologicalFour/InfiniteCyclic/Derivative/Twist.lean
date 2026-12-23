/-
Twists of open annuli of a topological space and their action on maps to the circle.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The twist of an open annulus

An open embedding `e` of `Circle × ℝ` into a Hausdorff space gives a homeomorphism of the space,
the twist, which turns `e (z, s)` once as `s` runs from `0` to `1` and fixes everything else, and
a map to the circle, the dual map, which winds once across the annulus. No smooth structure is
used. Composition with the twist adds to the class of a map to the circle its degree on the core
times the class of the dual map.

## Main results

* `TopologicalFour.InfiniteCyclic.Derivative.twist`, `dual`: the homeomorphism and the map.
* `TopologicalFour.InfiniteCyclic.Derivative.cls_comp_twist`: the action on classes.
* `TopologicalFour.InfiniteCyclic.Derivative.degree_twist_comp`: the action on degrees along a
  closed curve.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace TopologicalFour.InfiniteCyclic.Derivative

/-- The ramp from `0` to `1` over the unit interval. -/
def ramp (s : ℝ) : ℝ := max 0 (min 1 s)

/-- The ramp is continuous. -/
theorem continuous_ramp : Continuous ramp := continuous_const.max (continuous_const.min continuous_id)

/-- The ramp vanishes below `0`. -/
theorem ramp_of_le {s : ℝ} (h : s ≤ 0) : ramp s = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

/-- The ramp is `1` above `1`. -/
theorem ramp_of_ge {s : ℝ} (h : 1 ≤ s) : ramp s = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

/-- The ramp is the identity on the unit interval. -/
theorem ramp_of_mem {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : ramp s = s := by
  rw [ramp, min_eq_right h.2, max_eq_right h.1]

/-- The twist of the standard annulus `n` times. -/
def turn (n : ℤ) (p : Circle × ℝ) : Circle × ℝ :=
  (p.1 * Circle.exp (2 * Real.pi * (n * ramp p.2)), p.2)

/-- The twist of the standard annulus is continuous. -/
theorem continuous_turn (n : ℤ) : Continuous (turn n) :=
  (continuous_fst.mul (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.mul
    (continuous_ramp.comp continuous_snd))))).prodMk continuous_snd

/-- Twists add up. -/
theorem turn_turn (m n : ℤ) (p : Circle × ℝ) : turn m (turn n p) = turn (n + m) p := by
  simp only [turn, mul_assoc, ← Circle.exp_add, Int.cast_add, add_mul, mul_add]

/-- The twist by no turns is the identity. -/
theorem turn_zero (p : Circle × ℝ) : turn 0 p = p := by simp [turn]

/-- The twist is the identity outside the band. -/
theorem turn_of_notMem {n : ℤ} {p : Circle × ℝ} (h : p.2 ∉ Icc (0 : ℝ) 1) : turn n p = p := by
  obtain ⟨z, s⟩ := p
  simp only [turn]
  rcases not_and_or.1 h with h | h
  · rw [ramp_of_le (not_le.1 h).le]
    simp
  · rw [ramp_of_ge (not_le.1 h).le]
    simp [mul_comm (2 * Real.pi) ((n : ℤ) : ℝ)]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {e : Circle × ℝ → X}
  (he : IsOpenEmbedding e)

include he in
/-- A map is continuous if it is continuous in the annulus and constant off the band. -/
theorem continuous_of_band {Z : Type*} [TopologicalSpace Z] {F : X → Z}
    (hin : Continuous (F ∘ e)) {g : X → Z} (hg : Continuous g)
    (hout : ∀ x, x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1) → F x = g x) : Continuous F := by
  have hK : IsClosed (e '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image he.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range e
  · obtain ⟨p, rfl⟩ := hx
    exact (he.continuousAt_iff (g := F)).1 hin.continuousAt
  · have hx' : x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1) := fun h => hx (image_subset_range _ _ h)
    exact hg.continuousAt.congr (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hx')
      fun y hy => (hout y hy).symm)

/-- The twist of the annulus `n` times, as a map. -/
def twistFun (e : Circle × ℝ → X) (n : ℤ) : X → X := extend e (e ∘ turn n) id

include he

omit [T2Space X] in
/-- The twist in the annulus. -/
theorem twistFun_apply (n : ℤ) (p : Circle × ℝ) : twistFun e n (e p) = e (turn n p) :=
  he.injective.extend_apply _ _ p

omit [T2Space X] in
/-- The twist off the band. -/
theorem twistFun_of_notMem (n : ℤ) {x : X} (hx : x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    twistFun e n x = x := by
  by_cases h : x ∈ range e
  · obtain ⟨p, rfl⟩ := h
    rw [twistFun_apply he, turn_of_notMem fun h' => hx ⟨p, ⟨mem_univ _, h'⟩, rfl⟩]
  · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => h ⟨p, hp⟩

omit [T2Space X] in
/-- Opposite twists are inverse. -/
theorem twistFun_neg (n : ℤ) (x : X) : twistFun e (-n) (twistFun e n x) = x := by
  by_cases h : x ∈ range e
  · obtain ⟨p, rfl⟩ := h
    rw [twistFun_apply he, twistFun_apply he, turn_turn, add_neg_cancel, turn_zero]
  · have h' : x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1) := fun hx => h (image_subset_range _ _ hx)
    rw [twistFun_of_notMem he n h', twistFun_of_notMem he (-n) h']

/-- The twist is continuous. -/
theorem continuous_twistFun (n : ℤ) : Continuous (twistFun e n) :=
  continuous_of_band he (by
      simpa only [comp_def, twistFun_apply he] using he.continuous.comp (continuous_turn n))
    continuous_id fun _ hx => twistFun_of_notMem he n hx

/-- **The twist** of the annulus `n` times, a homeomorphism. -/
def twist (n : ℤ) : X ≃ₜ X where
  toFun := twistFun e n
  invFun := twistFun e (-n)
  left_inv := twistFun_neg he n
  right_inv x := by simpa using twistFun_neg he (-n) x
  continuous_toFun := continuous_twistFun he n
  continuous_invFun := continuous_twistFun he (-n)

/-- The twist in the annulus. -/
theorem twist_apply (n : ℤ) (p : Circle × ℝ) : twist he n (e p) = e (turn n p) :=
  twistFun_apply he n p

/-- The twist off the band. -/
theorem twist_of_notMem (n : ℤ) {x : X} (hx : x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1)) :
    twist he n x = x :=
  twistFun_of_notMem he n hx

/-- The dual map of the annulus: it winds once across the band. -/
def dual : C(X, Circle) where
  toFun := extend e (fun p => Circle.exp (2 * Real.pi * ramp p.2)) fun _ => 1
  continuous_toFun := by
    refine continuous_of_band he (g := fun _ => 1) ?_ continuous_const fun x hx => ?_
    · simp only [comp_def, he.injective.extend_apply]
      exact Circle.exp.continuous.comp (continuous_const.mul (continuous_ramp.comp continuous_snd))
    · by_cases h : x ∈ range e
      · obtain ⟨p, rfl⟩ := h
        rw [he.injective.extend_apply]
        rcases not_and_or.1 fun h' => hx ⟨p, ⟨mem_univ _, h'⟩, rfl⟩ with h | h
        · simp [ramp_of_le (not_le.1 h).le]
        · simp [ramp_of_ge (not_le.1 h).le]
      · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => h ⟨p, hp⟩

/-- The dual map in the annulus. -/
theorem dual_apply (p : Circle × ℝ) : dual he (e p) = Circle.exp (2 * Real.pi * ramp p.2) :=
  he.injective.extend_apply (fun p => Circle.exp (2 * Real.pi * ramp p.2)) (fun _ => 1) p

/-- The dual map off the annulus. -/
theorem dual_of_notMem {x : X} (hx : x ∉ range e) : dual he x = 1 :=
  extend_apply' (fun p => Circle.exp (2 * Real.pi * ramp p.2)) (fun _ => 1) x
    fun ⟨p, hp⟩ => hx ⟨p, hp⟩

/-- The core of the annulus. -/
def core : C(Circle, X) := ⟨fun z => e (z, 0), he.continuous.comp (by fun_prop)⟩

/-- **The action of a twist on the classes of maps to the circle.** -/
theorem cls_comp_twist (n : ℤ) (u : C(X, Circle)) :
    Bruschlinsky.cls (u.comp (twist he n : C(X, X))) = Bruschlinsky.cls u +
      (n * Bruschlinsky.degree (core he) (Bruschlinsky.cls u)) •
        Bruschlinsky.cls (dual he) := by
  set m : ℤ := Bruschlinsky.degree (core he) (Bruschlinsky.cls u) with hm
  rw [Bruschlinsky.degree_cls] at hm
  -- a logarithm of the change of `u` in the annulus
  let w : C(Circle × ℝ, Circle) :=
    ⟨fun p => u (e (turn n p)) / u (e p),
      (u.continuous.comp (he.continuous.comp (continuous_turn n))).div'
        (u.continuous.comp he.continuous)⟩
  obtain ⟨L₀, hL₀⟩ : Bruschlinsky.IsNull w := by
    refine Bruschlinsky.IsNull.of_homotopy (u := 1)
      ⟨fun q : I × (Circle × ℝ) => w (q.2.1, q.1 * q.2.2), by fun_prop⟩ (fun p => ?_)
      (fun p => ?_) Bruschlinsky.isNull_one
    · simp [w, turn, ramp_of_le le_rfl]
    · simp
  let L : C(Circle × ℝ, ℝ) := L₀ - ContinuousMap.const _ (L₀ (1, 0))
  have hL : ∀ p, Circle.exp (L p) = w p := fun p => by
    have h0 : w (1, 0) = 1 := by simp [w, turn, ramp_of_le le_rfl]
    simp [L, Circle.exp_sub, ← hL₀, h0]
  have hlow : ∀ p : Circle × ℝ, p.2 ≤ 0 → L p = 0 := by
    intro p hp
    have : PreconnectedSpace (univ ×ˢ Iic (0 : ℝ) : Set (Circle × ℝ)) :=
      Subtype.preconnectedSpace (isPreconnected_univ.prod isPreconnected_Iic)
    refine congrFun (Circle.eq_of_exp_eq (A := (univ ×ˢ Iic (0 : ℝ) : Set (Circle × ℝ)))
      (F := fun a => L a) (G := fun _ => 0) (by fun_prop) continuous_const (fun a => ?_)
      ⟨(1, 0), mem_univ _, mem_Iic.2 le_rfl⟩ (by simp [L])) ⟨p, mem_univ _, hp⟩
    obtain ⟨⟨z, s⟩, -, hs⟩ := a
    simp [hL, w, turn, ramp_of_le (mem_Iic.1 hs)]
  -- the value above the band, found on one fibre
  have htop : L (1, 1) = 2 * Real.pi * (n * m) := by
    let w' : C(ℝ × ℝ, Circle) :=
      ⟨fun q => u (e (Circle.exp (2 * Real.pi * (n * q.2)), q.1 * q.2)) / u (e (1, q.1 * q.2)),
        (u.continuous.comp (he.continuous.comp (by fun_prop))).div'
          (u.continuous.comp (he.continuous.comp (by fun_prop)))⟩
    obtain ⟨M₀, hM₀⟩ := Bruschlinsky.isNull_of_contractibleSpace w'
    have hzero : ∀ r : ℝ, M₀ (r, 0) = M₀ (0, 0) := fun r => by
      refine congrFun (Circle.eq_of_exp_eq (F := fun r => M₀ (r, 0)) (G := fun _ => M₀ (0, 0))
        (by fun_prop) continuous_const (fun r => ?_) 0 rfl) r
      simp [← hM₀, w']
    have hone : ∀ r : ℝ, M₀ (r, 1) = M₀ (0, 1) := fun r => by
      refine congrFun (Circle.eq_of_exp_eq (F := fun r => M₀ (r, 1)) (G := fun _ => M₀ (0, 1))
        (by fun_prop) continuous_const (fun r => ?_) 0 rfl) r
      simp [← hM₀, w', mul_comm (2 * Real.pi) ((n : ℤ) : ℝ)]
    have hbase : M₀ (0, 1) - M₀ (0, 0) = 2 * Real.pi * (n * m) := by
      obtain ⟨c, hc⟩ := Circle.exp_surjective (u (e (1, 0)))
      let q : C(Circle, Circle) := ⟨fun z => z ^ n, continuous_zpow n⟩
      have key := Circle.lift_add_two_pi (f := (u.comp (core he)).comp q)
        (F := fun t => M₀ (0, t / (2 * Real.pi)) - M₀ (0, 0) + c) (by fun_prop) (fun t => ?_) 0
      · have hq : Circle.degree q = n := Circle.degree_zpow n
        have hπ : (2 * Real.pi) ≠ 0 := by positivity
        rw [Circle.degree_comp, hq, ← hm] at key
        simp only [zero_div, zero_add, div_self hπ, Int.cast_mul, sub_self] at key
        linear_combination key
      · rw [Circle.exp_add, Circle.exp_sub, hc, ← hM₀, ← hM₀]
        have harg : 2 * Real.pi * (↑n * (t / (2 * Real.pi))) = (n : ℝ) * t := by field_simp
        simp [w', q, core, harg, Circle.exp_intCast_mul]
    have hfib : ∀ t ∈ Icc (0 : ℝ) 1, L (1, t) = M₀ (1, t) - M₀ (1, 0) := by
      intro t ht
      have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
      refine congrFun (Circle.eq_of_exp_eq (A := Icc (0 : ℝ) 1) (F := fun t => L (1, (t : ℝ)))
        (G := fun t => M₀ (1, (t : ℝ)) - M₀ (1, 0)) (by fun_prop) (by fun_prop) (fun t => ?_)
        ⟨0, left_mem_Icc.2 zero_le_one⟩ (by simp [hlow])) ⟨t, ht⟩
      rw [Circle.exp_sub, ← hM₀, ← hM₀, hL]
      simp [w, w', turn, ramp_of_mem t.2]
    rw [hfib 1 (right_mem_Icc.2 zero_le_one), hone, hzero, hbase]
  have hhigh : ∀ p : Circle × ℝ, 1 ≤ p.2 → L p = 2 * Real.pi * (n * m) := by
    intro p hp
    have : PreconnectedSpace (univ ×ˢ Ici (1 : ℝ) : Set (Circle × ℝ)) :=
      Subtype.preconnectedSpace (isPreconnected_univ.prod isPreconnected_Ici)
    refine congrFun (Circle.eq_of_exp_eq (A := (univ ×ˢ Ici (1 : ℝ) : Set (Circle × ℝ)))
      (F := fun a => L a) (G := fun _ => 2 * Real.pi * (n * m)) (by fun_prop) continuous_const
      (fun a => ?_) ⟨(1, 1), mem_univ _, mem_Ici.2 le_rfl⟩ htop) ⟨p, mem_univ _, hp⟩
    obtain ⟨⟨z, s⟩, -, hs⟩ := a
    have h2 : Circle.exp (2 * Real.pi * (n * m)) = 1 := by
      rw [← Int.cast_mul, mul_comm, Circle.exp_int_mul_two_pi]
    simp [hL, w, turn, ramp_of_ge (mem_Ici.1 hs), h2, mul_comm (2 * Real.pi) ((n : ℤ) : ℝ)]
  -- the global logarithm
  let G : X → ℝ :=
    extend e (fun p => L p - 2 * Real.pi * (n * m) * ramp p.2) fun _ => 0
  have hGe : ∀ p, G (e p) = L p - 2 * Real.pi * (n * m) * ramp p.2 := fun p =>
    he.injective.extend_apply _ _ p
  have hG : Continuous G := by
    refine continuous_of_band he (g := fun _ => 0) ?_ continuous_const fun x hx => ?_
    · simp only [comp_def, hGe]
      exact L.continuous.sub (continuous_const.mul (continuous_ramp.comp continuous_snd))
    · by_cases h : x ∈ range e
      · obtain ⟨p, rfl⟩ := h
        rw [hGe]
        rcases not_and_or.1 fun h' => hx ⟨p, ⟨mem_univ _, h'⟩, rfl⟩ with h | h
        · rw [hlow p (not_le.1 h).le, ramp_of_le (not_le.1 h).le, mul_zero, sub_zero]
        · rw [hhigh p (not_le.1 h).le, ramp_of_ge (not_le.1 h).le, mul_one, sub_self]
      · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => h ⟨p, hp⟩
  rw [← Bruschlinsky.cls_zsmul, ← Bruschlinsky.cls_mul, Bruschlinsky.cls_eq_cls_iff]
  refine ⟨⟨G, hG⟩, fun x => ?_⟩
  change u (twist he n x) / (u x * dual he x ^ (n * m)) = Circle.exp (G x)
  by_cases h : x ∈ range e
  · obtain ⟨p, rfl⟩ := h
    rw [twist_apply, hGe, Circle.exp_sub, hL, dual_apply, ← Circle.exp_intCast_mul]
    simp only [w, ContinuousMap.coe_mk, Int.cast_mul]
    rw [show (n : ℝ) * m * (2 * Real.pi * ramp p.2) = 2 * Real.pi * (n * m) * ramp p.2 by ring,
      div_mul_eq_div_div]
  · have h' : x ∉ e '' (univ ×ˢ Icc (0 : ℝ) 1) := fun hx => h (image_subset_range _ _ hx)
    rw [twist_of_notMem he n h', dual_of_notMem he h,
      show G x = 0 from extend_apply' _ _ _ fun ⟨p, hp⟩ => h ⟨p, hp⟩]
    simp

/-- The action of a twist on the degrees along a closed curve. -/
theorem degree_twist_comp (n : ℤ) (γ : C(Circle, X)) (u : C(X, Circle)) :
    Bruschlinsky.degree ((twist he n : C(X, X)).comp γ) (Bruschlinsky.cls u) =
      Bruschlinsky.degree γ (Bruschlinsky.cls u) +
        n * Bruschlinsky.degree (core he) (Bruschlinsky.cls u) *
          Bruschlinsky.degree γ (Bruschlinsky.cls (dual he)) := by
  rw [Bruschlinsky.degree_cls, ← ContinuousMap.comp_assoc, ← Bruschlinsky.degree_cls,
    cls_comp_twist, map_add, map_zsmul, smul_eq_mul]

end TopologicalFour.InfiniteCyclic.Derivative
