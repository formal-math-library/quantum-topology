/-
Fibre preserving extensions of maps of the boundary of the solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusLift
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fibre preserving maps from the boundary of the solid torus

A homeomorphism of the solid torus that carries the model fibres on the boundary to model fibres
agrees there with one that carries all model fibres to model fibres.  In the plane over the
boundary the straight segment from the lift to its linear part runs through equivariant bijections
preserving the lines of the fibres, and a collar runs along the segment.

## Main results

* `Manifold3.exists_fibrewise_eq_on_boundary`: the fibre preserving homeomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology Real Function

noncomputable section

namespace Manifold3

/-- A continuous real function that moves a period by the period takes all values. -/
theorem surjective_of_add_two_pi {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x, f (x + 2 * π) = f x + 2 * π) : Surjective f := by
  intro y
  have hper : Periodic (fun x => f x - x) (2 * π) := fun x => by simp [h]
  have hn : ∀ n : ℤ, f (n * (2 * π)) = f 0 + n * (2 * π) := fun n => by
    have := hper.int_mul n 0
    simp only [zero_add, sub_zero] at this
    linarith
  set n : ℤ := ⌊(y - f 0) / (2 * π)⌋
  have h1 : (n : ℝ) * (2 * π) ≤ y - f 0 := (le_div_iff₀ two_pi_pos).1 (Int.floor_le _)
  have h2 : y - f 0 < ((n : ℝ) + 1) * (2 * π) := (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one _)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := (n : ℝ) * (2 * π))
    (b := ((n + 1 : ℤ) : ℝ) * (2 * π)) (by push_cast; linarith [two_pi_pos]) hf.continuousOn
    (show y ∈ Icc _ _ by rw [hn, hn]; push_cast; constructor <;> linarith)
  exact ⟨x, hx⟩

/-- A continuous injective real function that moves a period by the period increases. -/
theorem strictMono_of_add_two_pi {f : ℝ → ℝ} (hf : Continuous f) (hi : Injective f)
    (h : ∀ x, f (x + 2 * π) = f x + 2 * π) : StrictMono f :=
  (hf.strictMono_of_inj hi).resolve_right fun hm => by
    have := hm (lt_add_of_pos_right (0 : ℝ) two_pi_pos)
    linarith [h 0, two_pi_pos]

/-- A convex combination of an increasing real function and the identity increases and keeps
periods. -/
theorem lineCombination_spec {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f)
    (h : ∀ x, f (x + 2 * π) = f x + 2 * π) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    StrictMono (fun x => (1 - r) * x + r * f x) ∧ Surjective fun x => (1 - r) * x + r * f x := by
  refine ⟨fun x y hxy => ?_, surjective_of_add_two_pi (by fun_prop) fun x => by rw [h]; ring⟩
  have hd : 0 < f y - f x := sub_pos.2 (hm hxy)
  rcases h0.eq_or_lt with rfl | hr
  · simpa using hxy
  · nlinarith [mul_pos hr hd, mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hxy.le)]

/-- The point of the solid torus with a given radius, cut off to the unit interval, and two
given angles. -/
def polarPoint (ρ : ℝ) (x : ℝ × ℝ) : closedBall (0 : ℂ) 1 × Circle :=
  (⟨((projIcc (0 : ℝ) 1 zero_le_one ρ : ℝ) : ℂ) * Circle.exp x.1, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (projIcc (0 : ℝ) 1 zero_le_one ρ).2.1]
    exact (projIcc (0 : ℝ) 1 zero_le_one ρ).2.2⟩, Circle.exp x.2)

/-- The norm of a polar point is its radius. -/
theorem norm_polarPoint {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (x : ℝ × ℝ) :
    ‖((polarPoint ρ x).1 : ℂ)‖ = ρ := by
  simp [polarPoint, projIcc_of_mem _ hρ, abs_of_nonneg hρ.1]

/-- The polar points of radius one are the boundary points. -/
theorem polarPoint_one (x : ℝ × ℝ) : polarPoint 1 x = boundaryCoord x := by
  simp [polarPoint, boundaryCoord]

/-- Every point of the solid torus is a polar point. -/
theorem exists_polarPoint_eq (a : closedBall (0 : ℂ) 1 × Circle) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, ∃ x, polarPoint ρ x = a := by
  have hρ : ‖(a.1 : ℂ)‖ ∈ Icc (0 : ℝ) 1 := ⟨norm_nonneg _, mem_closedBall_zero_iff.1 a.1.2⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective a.2
  refine ⟨_, hρ, (Complex.arg a.1, t), Prod.ext (Subtype.ext ?_) ht⟩
  simp [polarPoint, projIcc_of_mem _ hρ, Complex.norm_mul_exp_arg_mul_I]

/-- Polar points of one positive radius agree when their boundary points do. -/
theorem polarPoint_eq_iff {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (h0 : ρ ≠ 0) {x y : ℝ × ℝ} :
    polarPoint ρ x = polarPoint ρ y ↔ boundaryCoord x = boundaryCoord y := by
  simp [polarPoint, boundaryCoord, projIcc_of_mem _ hρ, Prod.ext_iff, Subtype.ext_iff, h0]

/-- Two polar points lie on one fibre when the radii agree and, off the core, their boundary
points lie on one fibre. -/
theorem fibredSolidTorus_polarPoint_iff {p α : ℤ} (hα : α ≠ 0) {ρ ρ' : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hρ' : ρ' ∈ Icc (0 : ℝ) 1) {x y : ℝ × ℝ} :
    (fibredSolidTorus p α).r (polarPoint ρ x) (polarPoint ρ' y) ↔
      ρ = ρ' ∧ (ρ = 0 ∨ (fibredSolidTorus p α).r (boundaryCoord x) (boundaryCoord y)) := by
  constructor
  · rintro ⟨θ, h1, h2⟩
    obtain rfl : ρ = ρ' := by
      have := congrArg norm h1
      rw [norm_mul, Circle.norm_coe, one_mul, norm_polarPoint hρ, norm_polarPoint hρ'] at this
      exact this.symm
    refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => ⟨θ, ?_, h2⟩⟩
    have h0' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
    simp only [polarPoint, projIcc_of_mem _ hρ] at h1
    rw [mul_left_comm] at h1
    exact mul_left_cancel₀ h0' h1
  · rintro ⟨rfl, h⟩
    rcases h with rfl | ⟨θ, h1, h2⟩
    · obtain ⟨s, hs⟩ := Circle.exp_surjective ((polarPoint 0 y).2 / (polarPoint 0 x).2)
      refine ⟨Circle.exp (s / α), by simp [polarPoint], ?_⟩
      rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 hα), hs,
        div_mul_cancel]
    · refine ⟨θ, ?_, h2⟩
      simp only [polarPoint, projIcc_of_mem _ hρ]
      rw [mul_left_comm]
      exact congrArg _ h1

/-- The linear part of a map of the boundary: a triangular integral change of angles, with the
first angle kept or reversed. -/
def linearPart (a b d : ℤ) (x : ℝ × ℝ) : ℝ × ℝ := (a * x.1 + b * x.2, d * x.2)

/-- The map of the solid torus given by a triangular change of angles. -/
theorem exists_linearMap {a : ℤ} (ha : a = 1 ∨ a = -1) (b d : ℤ) :
    ∃ L : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle, Continuous L ∧
      ∀ ρ x, L (polarPoint ρ x) = polarPoint ρ (linearPart a b d x) := by
  obtain ⟨c, hc, hcn, hce⟩ : ∃ c : ℂ → ℂ, Continuous c ∧ (∀ z, ‖c z‖ = ‖z‖) ∧
      ∀ r s : ℝ, c ((r : ℂ) * Circle.exp s) = (r : ℂ) * Circle.exp ((a : ℝ) * s) := by
    rcases ha with rfl | rfl
    · exact ⟨id, continuous_id, fun _ => rfl, fun r s => by simp⟩
    · exact ⟨starRingEnd ℂ, Complex.continuous_conj, Complex.norm_conj, fun r s => by
        simp [← Complex.exp_conj, Complex.exp_neg]⟩
  refine ⟨fun z => (⟨(z.2 ^ b : Circle) * c z.1, ?_⟩, z.2 ^ d), ?_, fun ρ x => ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul, hcn]
    exact mem_closedBall_zero_iff.1 z.1.2
  · exact (Continuous.subtype_mk ((continuous_subtype_val.comp
      ((continuous_zpow b : Continuous fun w : Circle => w ^ b).comp continuous_snd)).mul
        (hc.comp (continuous_subtype_val.comp continuous_fst))) _).prodMk
      ((continuous_zpow d : Continuous fun w : Circle => w ^ d).comp continuous_snd)
  · refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [polarPoint, linearPart, hce, Circle.exp_add, Circle.coe_mul,
        Circle.exp_intCast_mul]
      ring
    · simp [polarPoint, linearPart, Circle.exp_intCast_mul]

/-- A doubly periodic displacement, switched on along a collar, gives a continuous map of the
solid torus over a given one. -/
theorem exists_collarDisplacement {L : closedBall (0 : ℂ) 1 × Circle →
      closedBall (0 : ℂ) 1 × Circle} (hL : Continuous L) {A D : ℝ × ℝ → ℝ × ℝ}
    (hLA : ∀ ρ x, L (polarPoint ρ x) = polarPoint ρ (A x)) (hD : Continuous D)
    (hper : ∀ x (i j : ℤ), D (x.1 + i * (2 * π), x.2 + j * (2 * π)) = D x) :
    ∃ Φ : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1 × Circle, Continuous Φ ∧
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x,
        Φ (polarPoint ρ x) = polarPoint ρ (A x + max 0 (2 * ρ - 1) • D x) := by
  let e : ℝ × ℝ → Circle × Circle := fun x => (Circle.exp x.1, Circle.exp x.2)
  have he : IsOpenQuotientMap e :=
    ⟨fun u => ⟨((Circle.exp_surjective u.1).choose, (Circle.exp_surjective u.2).choose),
        Prod.ext (Circle.exp_surjective u.1).choose_spec (Circle.exp_surjective u.2).choose_spec⟩,
      (Circle.exp.continuous.comp continuous_fst).prodMk
        (Circle.exp.continuous.comp continuous_snd),
      isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap⟩
  let D' : Circle × Circle → ℝ × ℝ := fun u => D (surjInv he.surjective u)
  have hD' : ∀ x, D' (e x) = D x := fun x => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (surjInv_eq he.surjective (e x))
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h2
    show D (surjInv he.surjective (e x)) = D x
    rw [← hper x i j, ← hi, ← hj]
  have hD'c : Continuous D' :=
    he.isQuotientMap.continuous_iff.2 (hD.congr fun x => (hD' x).symm)
  let E : ℂ × Circle → ℝ × ℝ := fun z =>
    max 0 (2 * ‖z.1‖ - 1) • D' (Circle.exp (Complex.arg z.1), z.2)
  have hE : Continuous E := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z.1 = 0
    · have : E =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds
          (show ‖z.1‖ < 1 / 2 by simp [hz])] with w hw
        have hw' : ‖w.1‖ < 1 / 2 := hw
        simp [E, max_eq_left (show 2 * ‖w.1‖ - 1 ≤ 0 by linarith)]
      exact continuousAt_const.congr this.symm
    · refine (continuous_const.max ((continuous_const.mul
        (continuous_norm.comp continuous_fst)).sub continuous_const)).continuousAt.smul
        (hD'c.continuousAt.comp ?_)
      refine ContinuousAt.prodMk ?_ continuousAt_snd
      refine (IsInducing.continuousAt_iff (g := fun w : Circle => (w : ℂ)) ⟨rfl⟩).2 ?_
      have : ((fun w : Circle => (w : ℂ)) ∘ fun z : ℂ × Circle =>
          Circle.exp (Complex.arg z.1)) =ᶠ[𝓝 z] fun w => w.1 / (‖w.1‖ : ℂ) := by
        filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hz] with w hw
        rw [comp_apply, Circle.coe_exp, eq_div_iff (by simpa using hw)]
        rw [mul_comm]
        exact Complex.norm_mul_exp_arg_mul_I _
      refine ContinuousAt.congr ?_ this.symm
      exact continuousAt_fst.div (Complex.continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.comp continuousAt_fst)) (by simpa using hz)
  refine ⟨fun z => (⟨(Circle.exp (E (z.1.1, z.2)).1 : ℂ) * (L z).1, ?_⟩,
    Circle.exp (E (z.1.1, z.2)).2 * (L z).2), ?_, fun ρ hρ x => ?_⟩
  · rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 (L z).1.2
  · exact (Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)
  · have hEx : E ((polarPoint ρ x).1, (polarPoint ρ x).2) = max 0 (2 * ρ - 1) • D x := by
      simp only [E, norm_polarPoint hρ]
      rcases le_or_gt (2 * ρ - 1) 0 with h | h
      · simp [max_eq_left h]
      · congr 1
        rw [← hD' x]
        congr 1
        refine Prod.ext (Subtype.ext ?_) rfl
        have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast (show ρ ≠ 0 by linarith)
        have harg := Complex.norm_mul_exp_arg_mul_I ((polarPoint ρ x).1 : ℂ)
        rw [norm_polarPoint hρ] at harg
        simp only [e, Circle.coe_exp]
        simp only [polarPoint, projIcc_of_mem _ hρ, Circle.coe_exp] at harg
        simp only [polarPoint, projIcc_of_mem _ hρ, Circle.coe_exp]
        exact mul_left_cancel₀ h0 harg
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [hEx, hLA]
      simp only [polarPoint, Prod.fst_add, Circle.exp_add, Circle.coe_mul]
      ring
    · simp only [hEx, hLA]
      simp [polarPoint, Circle.exp_add, mul_comm]

/-- **Straightening.**  A homeomorphism of the solid torus that carries the boundary to itself
and the model fibres there to model fibres agrees there with a homeomorphism that carries all
model fibres to model fibres. -/
theorem exists_fibrewise_eq_on_boundary {p α p₁ α₁ : ℤ} (hpα : IsCoprime p α)
    (hpα₁ : IsCoprime p₁ α₁) (hα : α ≠ 0) (hα₁ : α₁ ≠ 0)
    (ψ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle)
    (hbd : ∀ z, ‖((ψ z).1 : ℂ)‖ = 1 ↔ ‖(z.1 : ℂ)‖ = 1)
    (hfib : ∀ y z, ‖(y.1 : ℂ)‖ = 1 → ‖(z.1 : ℂ)‖ = 1 →
      ((fibredSolidTorus p₁ α₁).r y z ↔ (fibredSolidTorus p α).r (ψ y) (ψ z))) :
    ∃ Φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ z, ‖(z.1 : ℂ)‖ = 1 → Φ z = ψ z) ∧
        ∀ y z, (fibredSolidTorus p₁ α₁).r y z ↔ (fibredSolidTorus p α).r (Φ y) (Φ z) := by
  obtain ⟨H, a, b, d, hH, hψ, h1, h2⟩ := exists_boundaryLift ψ.continuous fun z => (hbd z).2
  obtain ⟨H', a', b', d', hH', hψ', h1', h2'⟩ := exists_boundaryLift ψ.symm.continuous
    fun z hz => (hbd _).1 (by rwa [ψ.apply_symm_apply])
  have hsh := boundaryLift_zmul h1 h2
  have hsh' := boundaryLift_zmul h1' h2'
  -- the inverse matrix
  have hid : ∀ x, boundaryCoord (H' (H x)) = boundaryCoord x := fun x => by
    rw [← hψ', ← hψ, ψ.symm_apply_apply]
  have hper1 := sub_eq_sub_of_exp_eq (f := fun x => (H' (H x)).1) (g := Prod.fst)
    (continuous_fst.comp (hH'.comp hH)) continuous_fst fun x =>
      Circle.ext (congrArg (fun z => (z.1 : ℂ)) (hid x))
  have hper2 := sub_eq_sub_of_exp_eq (f := fun x => (H' (H x)).2) (g := Prod.snd)
    (continuous_snd.comp (hH'.comp hH)) continuous_snd fun x => congrArg Prod.snd (hid x)
  have haa : a' * a = 1 := by
    have h := hper1 (0 + 2 * π, 0) (0, 0)
    rw [show ((0 + 2 * π, 0) : ℝ × ℝ) = (0 + ((1 : ℤ) : ℝ) * (2 * π), 0 + ((0 : ℤ) : ℝ) * (2 * π))
      by simp, hsh 1 0 (0, 0), hsh'] at h
    simp at h
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' (show ((a' : ℝ) * a) * (2 * π) = 1 * (2 * π) by
      linarith)
  have hdd : d' * d = 1 := by
    have h := hper2 (0, 0 + 2 * π) (0, 0)
    rw [show ((0, 0 + 2 * π) : ℝ × ℝ) = (0 + ((0 : ℤ) : ℝ) * (2 * π), 0 + ((1 : ℤ) : ℝ) * (2 * π))
      by simp, hsh 0 1 (0, 0), hsh'] at h
    simp at h
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' (show ((d' : ℝ) * d) * (2 * π) = 1 * (2 * π) by
      linarith)
  have ha : a = 1 ∨ a = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm a a' ▸ haa)
  have hd : d = 1 ∨ d = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm d d' ▸ hdd)
  have hHinj : ∀ x y, boundaryCoord (H x) = boundaryCoord (H y) →
      boundaryCoord x = boundaryCoord y :=
    fun x y h => ψ.injective (by rw [hψ, hψ, h])
  have hHfib : ∀ x y, (fibredSolidTorus p₁ α₁).r (boundaryCoord x) (boundaryCoord y) ↔
      (fibredSolidTorus p α).r (boundaryCoord (H x)) (boundaryCoord (H y)) := fun x y => by
    rw [← hψ, ← hψ]
    exact hfib _ _ (norm_boundaryCoord x) (norm_boundaryCoord y)
  -- coordinates along and across the fibres
  obtain ⟨n, m, hnm⟩ := id hpα
  obtain ⟨n₁, m₁, hnm₁⟩ := id hpα₁
  have hnm' : (n : ℝ) * p + m * α = 1 := by exact_mod_cast hnm
  have hnm₁' : (n₁ : ℝ) * p₁ + m₁ * α₁ = 1 := by exact_mod_cast hnm₁
  let q : ℝ × ℝ → ℝ := fun x => α * x.1 - p * x.2
  let s : ℝ × ℝ → ℝ := fun x => n * x.1 + m * x.2
  let P : ℝ → ℝ → ℝ × ℝ := fun c t => (c * m₁ + t * p₁, -(c * n₁) + t * α₁)
  have hq₁ : ∀ c t, (α₁ : ℝ) * (P c t).1 - p₁ * (P c t).2 = c := fun c t => by
    simp only [P]; linear_combination c * hnm₁'
  have hPsurj : ∀ x : ℝ × ℝ, P (α₁ * x.1 - p₁ * x.2) (n₁ * x.1 + m₁ * x.2) = x := fun x => by
    refine Prod.ext ?_ ?_ <;> simp only [P]
    · linear_combination x.1 * hnm₁'
    · linear_combination x.2 * hnm₁'
  have hline : ∀ c t, q (H (P c t)) = q (H (P c 0)) := fun c t => by
    have hc : Continuous fun t => q (H (P c t)) - q (H (P c 0)) := by
      simp only [q, P]; fun_prop
    have h := eq_of_continuous_of_exp_eq_one hc (fun u => ?_) t 0
    · linarith
    · obtain ⟨k, hk⟩ := (fibredSolidTorus_boundaryCoord_iff hpα).1 ((hHfib (P c 0) (P c u)).1
        ((fibredSolidTorus_boundaryCoord_iff hpα₁).2 ⟨0, by
          have := hq₁ c u
          have := hq₁ c 0
          simp only [Int.cast_zero, zero_mul, mul_sub]
          linarith⟩))
      refine Circle.exp_eq_one.2 ⟨k, ?_⟩
      simp only [q]
      linarith
  -- the linear part carries fibres to fibres
  set X : ℤ := a * p₁ + b * α₁ with hX
  set Y : ℤ := d * α₁ with hY
  have hXY : α * X = p * Y := by
    have h := hline 0 (2 * π)
    have h0 : P 0 (2 * π) = (0 + (p₁ : ℝ) * (2 * π), 0 + (α₁ : ℝ) * (2 * π)) := by
      simp [P, mul_comm]
    have h00 : P 0 0 = (0, 0) := by simp [P]
    rw [h0, h00, hsh p₁ α₁ (0, 0)] at h
    simp only [q] at h
    have : ((α * X : ℤ) : ℝ) * (2 * π) = ((p * Y : ℤ) : ℝ) * (2 * π) := by
      rw [hX, hY]; push_cast at h ⊢; linarith
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' this
  set σ : ℤ := n * X + m * Y with hσdef
  have hXσ : X = p * σ := by rw [hσdef]; linear_combination (-X) * hnm + m * hXY
  have hYσ : Y = α * σ := by rw [hσdef]; linear_combination (-Y) * hnm - n * hXY
  have ha2 : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have ep : p₁ = σ * (a * (p - b * d * α)) := by
    linear_combination a * hXσ - a * b * d * hYσ - a * hX + a * b * d * hY - p₁ * ha2 +
      a * b * α₁ * hd2
  have eα : α₁ = σ * (d * α) := by linear_combination d * hYσ - d * hY - α₁ * hd2
  have hσ : σ = 1 ∨ σ = -1 := Int.eq_one_or_neg_one_of_mul_eq_one
    (v := n₁ * (a * (p - b * d * α)) + m₁ * (d * α)) (by
      linear_combination hnm₁ - n₁ * ep - m₁ * eα)
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  set τ : ℤ := σ * a * d with hτdef
  have hτ2 : (τ : ℝ) * τ = 1 := by
    rw [hτdef]; exact_mod_cast (by linear_combination hσ2 * (a * a * d * d) + ha2 * (d * d) + hd2 :
      σ * a * d * (σ * a * d) = 1)
  have hqA : ∀ c t, q (linearPart a b d (P c t)) = τ * c := fun c t => by
    have eX : (a : ℝ) * p₁ + b * α₁ = p * σ := by exact_mod_cast hXσ
    have eY : (d : ℝ) * α₁ = α * σ := by exact_mod_cast hYσ
    have eσ : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
    simp only [q, linearPart, P, hτdef]
    push_cast
    linear_combination (t * α - c * σ * d * n₁) * eX - (t * p + c * σ * (a * m₁ - b * n₁)) * eY +
      (c * σ * a * d) * hnm₁' - c * (α * a * m₁ - α * b * n₁ + p * d * n₁) * eσ
  have hsA : ∀ c t, s (linearPart a b d (P c t)) = s (linearPart a b d (P c 0)) + σ * t :=
    fun c t => by
      simp only [s, linearPart, P, hσdef, hX, hY]
      push_cast
      ring
  -- along the segment
  let D : ℝ × ℝ → ℝ × ℝ := fun x => H x - linearPart a b d x
  obtain ⟨L, hLc, hL⟩ := exists_linearMap ha b d
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_collarDisplacement (D := D) hLc hL
    (hH.sub (by unfold linearPart; fun_prop)) fun x i j => by
      simp only [D, hsh i j x, linearPart]
      refine Prod.ext ?_ ?_ <;> simp <;> ring
  let g : ℝ → ℝ := fun c => τ * q (H (P c 0))
  let k : ℝ → ℝ → ℝ := fun c t => σ * (s (H (P c t)) - s (linearPart a b d (P c 0)))
  have hgc : Continuous g := by simp only [g, q, P]; fun_prop
  have hkc : ∀ c, Continuous (k c) := fun c => by simp only [k, s, P]; fun_prop
  have hgper : ∀ c (i : ℤ), g (c + i * (2 * π)) = g c + i * (2 * π) := fun c i => by
    have he : P (c + i * (2 * π)) 0 =
        ((P c 0).1 + ((i * m₁ : ℤ) : ℝ) * (2 * π),
          (P c 0).2 + ((-(i * n₁) : ℤ) : ℝ) * (2 * π)) := by
      simp only [P]; push_cast; refine Prod.ext ?_ ?_ <;> simp <;> ring
    have hq := hqA (i : ℝ) 0
    simp only [g, he, hsh]
    simp only [q, P, linearPart] at hq ⊢
    push_cast
    linear_combination (τ : ℝ) * (2 * π) * hq + (i : ℝ) * (2 * π) * hτ2
  have hσr : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ2
  have hkper : ∀ c t, k c (t + 2 * π) = k c t + 2 * π := fun c t => by
    have he : P c (t + 2 * π) =
        ((P c t).1 + (p₁ : ℝ) * (2 * π), (P c t).2 + (α₁ : ℝ) * (2 * π)) := by
      simp only [P]; refine Prod.ext ?_ ?_ <;> simp <;> ring
    simp only [k, he, hsh, s]
    rw [hσdef, hX, hY] at hσr ⊢
    push_cast at hσr ⊢
    linear_combination (2 * π) * hσr
  have hgi : Injective g := fun c c' he => by
    have hq : q (H (P c 0)) = q (H (P c' 0)) :=
      mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hτ2) he
    obtain ⟨i, hi⟩ := (fibredSolidTorus_boundaryCoord_iff hpα₁).1 ((hHfib (P c 0) (P c' 0)).2
      ((fibredSolidTorus_boundaryCoord_iff hpα).2 ⟨0, by
        simp only [q] at hq; simp only [Int.cast_zero, zero_mul]; linarith⟩))
    have hci : c' = c + i * (2 * π) := by linarith [hq₁ c 0, hq₁ c' 0]
    rw [hci, hgper] at he
    linarith
  have hkinj : ∀ c, Injective (k c) := fun c t t' he => by
    have hs : s (H (P c t)) = s (H (P c t')) := by
      have := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσr) he
      linarith
    have hq : q (H (P c t)) = q (H (P c t')) := by rw [hline, hline c t']
    have hHe : H (P c t) = H (P c t') := by
      simp only [q, s] at hs hq
      refine Prod.ext ?_ ?_
      · linear_combination (m : ℝ) * hq + (p : ℝ) * hs -
          ((H (P c t)).1 - (H (P c t')).1) * hnm'
      · linear_combination (α : ℝ) * hs - (n : ℝ) * hq -
          ((H (P c t)).2 - (H (P c t')).2) * hnm'
    obtain ⟨i, j, hij⟩ := boundaryCoord_eq_iff.1 (hHinj _ _ (congrArg boundaryCoord hHe))
    have he' := hHe
    rw [hij, hsh i j (P c t')] at he'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he'
    simp only at e1 e2
    have hj : (d * j : ℤ) = 0 := by
      have : ((d * j : ℤ) : ℝ) * (2 * π) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right two_pi_pos.ne'
    have hi' : (a * i + b * j : ℤ) = 0 := by
      have : ((a * i + b * j : ℤ) : ℝ) * (2 * π) = 0 := by linarith
      exact_mod_cast (mul_eq_zero.1 this).resolve_right two_pi_pos.ne'
    obtain rfl : j = 0 := by rcases hd with rfl | rfl <;> simpa using hj
    obtain rfl : i = 0 := by rcases ha with rfl | rfl <;> simpa using hi'
    have e3 := congrArg (fun x : ℝ × ℝ => (n₁ : ℝ) * x.1 + m₁ * x.2) hij
    simp [P] at e3
    linear_combination e3 - (t - t') * hnm₁'
  have hgm := strictMono_of_add_two_pi hgc hgi fun c => by simpa using hgper c 1
  have hkm := fun c => strictMono_of_add_two_pi (hkc c) (hkinj c) (hkper c)
  let K : ℝ → ℝ × ℝ → ℝ × ℝ := fun r x => linearPart a b d x + r • D x
  have hqK : ∀ r c t, (τ : ℝ) * q (K r (P c t)) = (1 - r) * c + r * g c := fun r c t => by
    have h3 := hqA c t
    simp only [g, ← hline c t, K, D, q, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h3 ⊢
    linear_combination (τ : ℝ) * (1 - r) * h3 + (1 - r) * c * hτ2
  have hsK : ∀ r c t, (σ : ℝ) * (s (K r (P c t)) - s (linearPart a b d (P c 0))) =
      (1 - r) * t + r * k c t := fun r c t => by
    have h3 := hsA c t
    simp only [k, K, D, s, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h3 ⊢
    linear_combination (σ : ℝ) * (1 - r) * h3 + (1 - r) * t * hσr
  have hKsh : ∀ r x (i j : ℤ), K r (x.1 + i * (2 * π), x.2 + j * (2 * π)) =
      ((K r x).1 + (a * i + b * j : ℤ) * (2 * π), (K r x).2 + (d * j : ℤ) * (2 * π)) := by
    intro r x i j
    simp only [K, D, hsh i j x, linearPart]
    refine Prod.ext ?_ ?_ <;> simp <;> ring
  have hmain : ∀ r, 0 ≤ r → r ≤ 1 → Surjective (K r) ∧ Injective (K r) ∧
      ∀ x y, (fibredSolidTorus p₁ α₁).r (boundaryCoord x) (boundaryCoord y) ↔
        (fibredSolidTorus p α).r (boundaryCoord (K r x)) (boundaryCoord (K r y)) := by
    intro r hr0 hr1
    have hgr := lineCombination_spec hgc hgm (fun c => by simpa using hgper c 1) hr0 hr1
    have hkr := fun c => lineCombination_spec (hkc c) (hkm c) (hkper c) hr0 hr1
    refine ⟨fun y => ?_, fun x y he => ?_, fun x y => ?_⟩
    · obtain ⟨c, hc⟩ := hgr.2 (τ * q y)
      obtain ⟨t, ht⟩ := (hkr c).2 (σ * (s y - s (linearPart a b d (P c 0))))
      refine ⟨P c t, ?_⟩
      have e1 : q (K r (P c t)) = q y :=
        mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hτ2) ((hqK r c t).trans hc)
      have e2 : s (K r (P c t)) = s y := by
        have := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσr) ((hsK r c t).trans ht)
        linarith
      simp only [q, s] at e1 e2
      refine Prod.ext ?_ ?_
      · linear_combination (m : ℝ) * e1 + (p : ℝ) * e2 - ((K r (P c t)).1 - y.1) * hnm'
      · linear_combination (α : ℝ) * e2 - (n : ℝ) * e1 - ((K r (P c t)).2 - y.2) * hnm'
    · rw [← hPsurj x, ← hPsurj y] at he
      have e1 := hgr.1.injective ((hqK r _ _).symm.trans (he ▸ hqK r _ _))
      rw [e1] at he
      have e2 := (hkr _).1.injective ((hsK r _ _).symm.trans (he ▸ hsK r _ _))
      rw [← hPsurj x, ← hPsurj y, e1, e2]
    · rw [fibredSolidTorus_boundaryCoord_iff hpα, fibredSolidTorus_boundaryCoord_iff hpα₁]
      obtain ⟨c, t, rfl⟩ : ∃ c t, P c t = x := ⟨_, _, hPsurj x⟩
      obtain ⟨c', t', rfl⟩ : ∃ c t, P c t = y := ⟨_, _, hPsurj y⟩
      have e : ∀ u v u' v', (α₁ : ℝ) * ((P u v).1 - (P u' v').1) - p₁ * ((P u v).2 - (P u' v').2) =
          u - u' := fun u v u' v' => by linarith [hq₁ u v, hq₁ u' v']
      have hτi : τ = 1 ∨ τ = -1 := by
        rw [hτdef]; rcases hσ with h | h <;> rcases ha with h' | h' <;> rcases hd with h'' | h'' <;>
          rw [h, h', h''] <;> norm_num
      have e' : (α : ℝ) * ((K r (P c' t')).1 - (K r (P c t)).1) -
          p * ((K r (P c' t')).2 - (K r (P c t)).2) =
          τ * (((1 - r) * c' + r * g c') - ((1 - r) * c + r * g c)) := by
        rw [← hqK r c t, ← hqK r c' t']
        simp only [q]
        linear_combination (((K r (P c t)).1 * α - (K r (P c t)).2 * p) -
          ((K r (P c' t')).1 * α - (K r (P c' t')).2 * p)) * hτ2
      simp only [e, e']
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨τ * i, ?_⟩
        rw [show c' = c + i * (2 * π) by linarith, hgper]
        push_cast
        ring
      · rintro ⟨i, hi⟩
        refine ⟨τ * i, ?_⟩
        have hgg : (1 - r) * c' + r * g c' =
            (1 - r) * (c + (τ * i : ℤ) * (2 * π)) + r * g (c + (τ * i : ℤ) * (2 * π)) := by
          rw [hgper]
          push_cast
          linear_combination (τ : ℝ) * hi -
            (((1 - r) * c' + r * g c') - ((1 - r) * c + r * g c)) * hτ2
        linarith [hgr.1.injective hgg]
  have hKrefl : ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y,
      boundaryCoord (K r x) = boundaryCoord (K r y) → boundaryCoord x = boundaryCoord y := by
    intro r hr0 hr1 x y he
    obtain ⟨i, j, hij⟩ := boundaryCoord_eq_iff.1 he
    obtain ⟨j', rfl⟩ : ∃ j', d * j' = j := ⟨d * j, by rw [← mul_assoc, hd2, one_mul]⟩
    obtain ⟨i', rfl⟩ : ∃ i', a * i' + b * j' = i :=
      ⟨a * (i - b * j'), by linear_combination (i - b * j') * ha2⟩
    rw [← hKsh r y i' j'] at hij
    exact boundaryCoord_eq_iff.2 ⟨i', j', (hmain r hr0 hr1).2.1 hij⟩
  have hr : ∀ {ρ : ℝ}, ρ ∈ Icc (0 : ℝ) 1 → 0 ≤ max 0 (2 * ρ - 1) ∧ max 0 (2 * ρ - 1) ≤ 1 :=
    fun hρ => ⟨le_max_left _ _, max_le zero_le_one (by linarith [hρ.2])⟩
  have hΦi : Injective Φ := fun y z he => by
    obtain ⟨ρ, hρ, x, rfl⟩ := exists_polarPoint_eq y
    obtain ⟨ρ', hρ', x', rfl⟩ := exists_polarPoint_eq z
    rw [hΦ ρ hρ, hΦ ρ' hρ'] at he
    obtain rfl : ρ = ρ' := by
      rw [← norm_polarPoint hρ (linearPart a b d x + max 0 (2 * ρ - 1) • D x), he,
        norm_polarPoint hρ']
    rcases eq_or_ne ρ 0 with rfl | h0
    · have h := congrArg Prod.snd he
      simp [polarPoint, linearPart, Circle.exp_intCast_mul] at h
      refine Prod.ext (by simp [polarPoint]) ?_
      have := congrArg (· ^ d) h
      simpa [polarPoint, ← zpow_mul, hd2] using this
    · rw [polarPoint_eq_iff hρ h0] at he ⊢
      exact hKrefl _ (hr hρ).1 (hr hρ).2 x x' he
  have hΦs : Surjective Φ := fun z => by
    obtain ⟨ρ, hρ, x, rfl⟩ := exists_polarPoint_eq z
    obtain ⟨y, hy⟩ := (hmain _ (hr hρ).1 (hr hρ).2).1 x
    exact ⟨polarPoint ρ y, (hΦ ρ hρ y).trans (congrArg _ hy)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦi, hΦs⟩) hΦc,
    fun z hz => ?_, fun y z => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_boundaryCoord_eq hz
    show Φ _ = _
    rw [hψ, ← polarPoint_one, hΦ 1 ⟨zero_le_one, le_rfl⟩, ← polarPoint_one]
    norm_num [D]
  · obtain ⟨ρ, hρ, x, rfl⟩ := exists_polarPoint_eq y
    obtain ⟨ρ', hρ', x', rfl⟩ := exists_polarPoint_eq z
    show _ ↔ (fibredSolidTorus p α).r (Φ _) (Φ _)
    rw [hΦ ρ hρ, hΦ ρ' hρ', fibredSolidTorus_polarPoint_iff hα₁ hρ hρ',
      fibredSolidTorus_polarPoint_iff hα hρ hρ']
    refine and_congr_right fun h => or_congr_right ?_
    subst h
    exact (hmain _ (hr hρ).1 (hr hρ).2).2.2 x x'

end Manifold3
