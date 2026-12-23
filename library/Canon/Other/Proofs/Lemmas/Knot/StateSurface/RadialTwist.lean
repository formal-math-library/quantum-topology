import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Radial twists

In each fibre of `A × ℂ` a set through the zero section that meets every sphere of a gauge in
exactly one point is straightened to the positive real ray by turning each sphere of the gauge by
its own angle. Turning spheres fixes the zero section and is continuous there whatever the angles
do as the radius tends to zero.
-/

noncomputable section

open Set Filter Topology

namespace Canon.StateSurface

/-- A gauge on the plane: continuous, positive off the origin and positively homogeneous. -/
structure Gauge where
  /-- The value of the gauge. -/
  toFun : ℂ → ℝ
  continuous : Continuous toFun
  pos : ∀ x, x ≠ 0 → 0 < toFun x
  smul : ∀ (r : ℝ) x, 0 ≤ r → toFun ((r : ℂ) * x) = r * toFun x

namespace Gauge

instance : CoeFun Gauge fun _ => ℂ → ℝ := ⟨toFun⟩

variable (N : Gauge)

/-- A gauge vanishes at the origin. -/
lemma map_zero : N 0 = 0 := by simpa using N.smul 0 1 le_rfl

/-- A gauge is non-negative. -/
lemma nonneg (x : ℂ) : 0 ≤ N x := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [N.map_zero]
  · exact (N.pos x h).le

/-- A gauge is bounded below by a positive multiple of the norm. -/
lemma exists_mul_norm_le : ∃ m > 0, ∀ x, m * ‖x‖ ≤ N x := by
  obtain ⟨u, -, hu⟩ := isCompact_univ.exists_isMinOn
    (univ_nonempty (α := Circle)) (f := fun v : Circle => N (v : ℂ))
    (N.continuous.comp continuous_subtype_val).continuousOn
  refine ⟨N (u : ℂ), N.pos _ (Circle.coe_ne_zero u), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [N.map_zero]
  have hn : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
  let v : Circle := ⟨x / (‖x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hn.ne'])⟩
  have h : N (u : ℂ) ≤ N (v : ℂ) := hu (mem_univ v)
  have he : x = ((‖x‖ : ℝ) : ℂ) * (v : ℂ) := by
    simp only [v]; rw [mul_div_cancel₀ _ (by simpa using hn.ne')]
  calc N (u : ℂ) * ‖x‖ ≤ N (v : ℂ) * ‖x‖ := mul_le_mul_of_nonneg_right h hn.le
    _ = N x := by rw [mul_comm, ← N.smul _ _ hn.le, ← he]

/-- The point of gauge `r` in the direction `u`. -/
def point (r : ℝ) (u : Circle) : ℂ := ((r / N (u : ℂ) : ℝ) : ℂ) * (u : ℂ)

/-- The point of gauge `r` has gauge `r`. -/
lemma map_point {r : ℝ} (hr : 0 ≤ r) (u : Circle) : N (N.point r u) = r := by
  have hu := N.pos _ (Circle.coe_ne_zero u)
  rw [point, N.smul _ _ (div_nonneg hr hu.le), div_mul_cancel₀ r hu.ne']

/-- The point depends continuously on gauge and direction. -/
lemma continuous_point : Continuous fun p : ℝ × Circle => N.point p.1 p.2 := by
  unfold point
  exact (Complex.continuous_ofReal.comp (continuous_fst.div
    (N.continuous.comp (continuous_subtype_val.comp continuous_snd))
    fun p => (N.pos _ (Circle.coe_ne_zero p.2)).ne')).mul
      (continuous_subtype_val.comp continuous_snd)

/-- The direction of a point; at the origin the first axis. -/
def direction (x : ℂ) : Circle :=
  if h : x = 0 then 1 else ⟨x / (‖x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [h])⟩

/-- Off the origin the direction is the point over its norm. -/
lemma coe_direction {x : ℂ} (hx : x ≠ 0) : ((direction x : Circle) : ℂ) = x / (‖x‖ : ℂ) := by
  simp [direction, hx]

/-- The direction is continuous off the origin. -/
lemma continuousAt_direction {x : ℂ} (hx : x ≠ 0) : ContinuousAt direction x := by
  refine (Topology.IsInducing.subtypeVal (t := (Metric.sphere (0 : ℂ) 1))).continuousAt_iff.2 ?_
  refine (continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (by simpa using hx)).congr ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (coe_direction hy).symm

/-- A point of positive gauge is the point of that gauge in its direction. -/
lemma point_direction {x : ℂ} (hx : x ≠ 0) : N.point (N x) (direction x) = x := by
  have hn : (0 : ℝ) < ‖x‖ := norm_pos_iff.2 hx
  have hu := N.pos _ (Circle.coe_ne_zero (direction x))
  have hN : N x = ‖x‖ * N (direction x : ℂ) := by
    rw [← N.smul _ _ hn.le, coe_direction hx, mul_div_cancel₀ _ (by simpa using hn.ne')]
  rw [point, hN, mul_div_assoc, div_self hu.ne', mul_one, coe_direction hx,
    mul_div_cancel₀ _ (by simpa using hn.ne')]

/-- The direction of a point of positive gauge is the one it was made from. -/
lemma direction_point {r : ℝ} (hr : 0 < r) (u : Circle) : direction (N.point r u) = u := by
  have hu := N.pos _ (Circle.coe_ne_zero u)
  have hd : 0 < r / N (u : ℂ) := div_pos hr hu
  have hne : N.point r u ≠ 0 := mul_ne_zero (by simpa using hd.ne') (Circle.coe_ne_zero u)
  refine Subtype.ext ?_
  rw [coe_direction hne, point, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg hd.le, mul_div_cancel_left₀ _ (by simpa using hd.ne')]

variable {A : Type*}

/-- Turn the sphere of gauge `r` over `a` by `e (a, r)`. -/
def twistFun (e : A × ℝ → Circle) (p : A × ℂ) : A × ℂ :=
  (p.1, if p.2 = 0 then 0 else N.point (N p.2) (e (p.1, N p.2) * direction p.2))

/-- Turning keeps the gauge. -/
lemma map_twistFun (e : A × ℝ → Circle) (p : A × ℂ) : N (N.twistFun e p).2 = N p.2 := by
  by_cases h : p.2 = 0
  · simp [twistFun, h, N.map_zero]
  · simp [twistFun, h, N.map_point (N.nonneg _)]

/-- Inverse angles turn back. -/
lemma twistFun_twistFun {e e' : A × ℝ → Circle} (h : ∀ q, 0 < q.2 → e' q * e q = 1)
    (p : A × ℂ) : N.twistFun e' (N.twistFun e p) = p := by
  obtain ⟨a, x⟩ := p
  by_cases hx : x = 0
  · simp [twistFun, hx]
  have hr := N.pos x hx
  have hne : N.point (N x) (e (a, N x) * direction x) ≠ 0 := fun h0 => by
    have := N.map_point hr.le (e (a, N x) * direction x)
    rw [h0, N.map_zero] at this
    exact hr.ne this
  simp only [twistFun, if_neg hx, if_neg hne, N.map_point hr.le, N.direction_point hr]
  rw [← mul_assoc, h (a, N x) hr, one_mul, N.point_direction hx]

variable [TopologicalSpace A]

/-- Turning is continuous when the angles are, on positive radii. -/
lemma continuous_twistFun {e : A × ℝ → Circle}
    (he : ∀ q : A × ℝ, 0 < q.2 → ContinuousAt e q) : Continuous (N.twistFun e) := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p => ?_)
  by_cases hx : p.2 = 0
  · obtain ⟨m, hm, hle⟩ := N.exists_mul_norm_le
    rw [ContinuousAt, if_pos hx]
    refine squeeze_zero_norm (a := fun q : A × ℂ => N q.2 / m) (fun q => ?_) ?_
    · rw [le_div_iff₀ hm, mul_comm]
      exact (hle _).trans_eq (by simpa [twistFun] using N.map_twistFun e q)
    · have : Continuous fun q : A × ℂ => N q.2 / m := (N.continuous.comp continuous_snd).div_const m
      simpa [hx, N.map_zero] using this.tendsto p
  · have hc : ContinuousAt (fun q : A × ℂ => (N q.2, e (q.1, N q.2) * direction q.2)) p := by
      have hN : Continuous fun q : A × ℂ => (q.1, N q.2) :=
        continuous_fst.prodMk (N.continuous.comp continuous_snd)
      exact (N.continuous.comp continuous_snd).continuousAt.prodMk
        (((he _ (N.pos _ hx)).comp hN.continuousAt).mul
          ((continuousAt_direction hx).comp continuousAt_snd))
    refine (N.continuous_point.continuousAt.comp hc).congr ?_
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with q hq
    simp [Function.comp, if_neg hq]

/-- The homeomorphism that turns each sphere of the gauge by its angle. -/
def twist (e : A × ℝ → Circle) (he : ∀ q : A × ℝ, 0 < q.2 → ContinuousAt e q) :
    A × ℂ ≃ₜ A × ℂ where
  toFun := N.twistFun e
  invFun := N.twistFun fun q => (e q)⁻¹
  left_inv := N.twistFun_twistFun fun _ _ => inv_mul_cancel _
  right_inv := N.twistFun_twistFun fun _ _ => mul_inv_cancel _
  continuous_toFun := N.continuous_twistFun he
  continuous_invFun := N.continuous_twistFun fun q hq => (he q hq).inv

/-- The directions in which a closed set meets each sphere of a gauge exactly once vary
continuously. -/
lemma exists_continuous_sweep {S : Set (A × ℂ)} (hS : IsClosed S)
    (huniq : ∀ a r, 0 < r → ∃! u : Circle, (a, N.point r u) ∈ S) :
    ∃ e : A × ℝ → Circle, (∀ q : A × ℝ, 0 < q.2 → ContinuousAt e q) ∧
      ∀ a r u, 0 < r → ((a, N.point r u) ∈ S ↔ u = e (a, r)) := by
  classical
  let e : A × ℝ → Circle := fun q => if h : 0 < q.2 then (huniq q.1 q.2 h).choose else 1
  have he : ∀ a r u, 0 < r → ((a, N.point r u) ∈ S ↔ u = e (a, r)) := fun a r u hr => by
    simp only [e, dif_pos hr]
    exact ⟨fun h => (huniq a r hr).choose_spec.2 u h, fun h => h ▸ (huniq a r hr).choose_spec.1⟩
  refine ⟨e, ?_, he⟩
  intro q hq
  have hopen : IsOpen {q : A × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro C hC
  have hmap : Continuous fun p : {q : A × ℝ | 0 < q.2} × Circle =>
      (p.1.1.1, N.point p.1.1.2 p.2) := by
    refine Continuous.prodMk (by fun_prop) ?_
    exact N.continuous_point.comp (f := fun p : {q : A × ℝ | 0 < q.2} × Circle => (p.1.1.2, p.2))
      (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ ((hS.preimage hmap).inter (hC.preimage continuous_snd))
    using 1
  ext ⟨⟨a, r⟩, hr⟩
  simp only [Set.mem_preimage, Set.domRestrict_apply, Set.mem_image, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨(⟨(a, r), hr⟩, e (a, r)), ⟨(he a r _ hr).2 rfl, h⟩, rfl⟩
  · rintro ⟨⟨x, u⟩, ⟨hu, huC⟩, rfl⟩
    simp only at hu huC
    rwa [← (he a r u hr).1 hu]

end Gauge

end Canon.StateSurface
