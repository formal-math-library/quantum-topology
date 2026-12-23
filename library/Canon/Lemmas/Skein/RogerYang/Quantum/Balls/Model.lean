/-
Balls around the line over a puncture read in a chart, with an angle for every height.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Squash
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball

/-!
# Chart balls around the axis over a puncture

A base ball is a puncture ball which is the product of a chart and the identity of heights.  A
chart ball is a base ball after a radial squash and a turn: it has the line over the puncture as
axis, the segments of the horizontal planes through the axis are straight in the chart, and the
full turns of its upper part change the upper angle by multiples of `2 π`.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsBaseBall`, `exists_isBaseBall`.
* `Skein.RogerYang.Quantum.chartBall`, `IsBaseBall.isAxisBall_chartBall`.
* `Skein.RogerYang.Quantum.IsBaseBall.chartBall_segment`: the segments through the axis.
* `Skein.RogerYang.Quantum.chartBall_comp_twist`: full turns.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

/-- The middle value `a` below the height `1 / 2`, turning into `b` from the height `3 / 4` on. -/
def blend (a b z : ℝ) : ℝ :=
  a + (b - a) * Real.smoothTransition (4 * z - 2)

theorem blend_of_le (a b : ℝ) {z : ℝ} (hz : z ≤ 1 / 2) : blend a b z = a := by
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem blend_of_ge (a b : ℝ) {z : ℝ} (hz : 3 / 4 ≤ z) : blend a b z = b := by
  rw [blend, Real.smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

theorem contDiff_blend (a b : ℝ) : ContDiff ℝ ∞ (blend a b) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem blend_mem_Icc {a b lo hi : ℝ} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (z : ℝ) :
    blend a b z ∈ Icc lo hi := by
  have h0 := Real.smoothTransition.nonneg (4 * z - 2)
  have h1 := Real.smoothTransition.le_one (4 * z - 2)
  rw [blend]
  constructor <;>
    nlinarith [ha.1, ha.2, hb.1, hb.2,
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.1), mul_nonneg h0 (sub_nonneg.2 hb.1),
      mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.2), mul_nonneg h0 (sub_nonneg.2 hb.2)]

/-- The full turn adds a multiple of `2 π` to the upper value. -/
theorem blend_add_twistAngle (a b : ℝ) (n : ℤ) (z : ℝ) :
    blend a b z + n * twistAngle z = blend a (b + 2 * Real.pi * n) z := by
  simp only [blend, twistAngle]
  ring

/-- A scale and an angle which are blends, with an increasing change of heights, are data of a
turn. -/
theorem isTurnData_blend {k₂ k₁ : ℝ} (θ₂ θ₁ : ℝ) {H : ℝ → ℝ} (h₂ : k₂ ∈ Ioc 0 (3 / 8))
    (h₁ : k₁ ∈ Ioc 0 (3 / 8)) (hH : ContDiff ℝ ∞ H) (hd : ∀ z, 0 < deriv H z) :
    IsTurnData (blend k₂ k₁) (blend θ₂ θ₁) H where
  contDiff_scale := contDiff_blend _ _
  contDiff_angle := contDiff_blend _ _
  contDiff_height := hH
  scale_pos z := by
    rcases le_total k₂ k₁ with h | h
    · exact h₂.1.trans_le (blend_mem_Icc (lo := k₂) (hi := k₁) ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ z).1
    · exact h₁.1.trans_le (blend_mem_Icc (lo := k₁) (hi := k₂) ⟨h, le_rfl⟩ ⟨le_rfl, h⟩ z).1
  scale_le z := (blend_mem_Icc (lo := 0) ⟨h₂.1.le, h₂.2⟩ ⟨h₁.1.le, h₁.2⟩ z).2
  deriv_height_pos := hd
  eq_of_abs_le z hz := by
    have h := (abs_le.1 hz).2
    constructor <;> rw [blend_of_le _ _ h, blend_of_le _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {v : Sbar} {χ : OpenPartialHomeomorph Sbar ℂ}
  {o : Manifold.Orientation (𝓡 2) Sbar} {σ r : ℝ}
  {φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- The oriented ball `φ₀` is, over the square of half-side `3`, the product of the chart `χ`
read in the coordinates `r σ x`, `r y` and the identity of heights. -/
structure IsBaseBall (o : Manifold.Orientation (𝓡 2) Sbar) (χ : OpenPartialHomeomorph Sbar ℂ)
    (σ r : ℝ) (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) : Prop where
  isOrientedBall : IsOrientedBall (thickenedOrientation o) φ₀
  abs_sign : |σ| = 1
  radius_pos : 0 < r
  apply_eq : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0| ≤ 3 → |p 1| ≤ 3 →
    (⟨r * σ * p 0, r * p 1⟩ : ℂ) ∈ χ.target ∧
      φ₀ p = (χ.symm ⟨r * σ * p 0, r * p 1⟩, p 2)

/-- Base balls exist, with one sign and every small enough radius. -/
theorem exists_isBaseBall (o : Manifold.Orientation (𝓡 2) Sbar) (hχ : IsEndChart V χ v)
    (hv : v ∈ V) :
    ∃ σ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc 0 r₀, ∃ φ₀, IsBaseBall o χ σ r φ₀ := by
  obtain ⟨σ, r₀, hσ, hr₀, hb⟩ := exists_isPunctureBall o hχ hv
  refine ⟨σ, r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨φ, hball, hsnd, hφ⟩ := hb r hr id contDiff_id fun t => by simp
  refine ⟨φ, hball.1, hσ, hr.1, fun p h0 h1 => ?_⟩
  obtain ⟨ψ, h, -, -, hval, -⟩ := hball.2
  set q : EuclideanSpace ℝ (Fin 3) := !₂[p 0, p 1, 0]
  have hq : q ∈ standardBall := fun k => by fin_cases k <;> simp [q, h0, h1]
  obtain ⟨ht, he⟩ := hφ q hq
  simp [q] at ht he
  refine ⟨ht, Prod.ext ?_ (by simpa using hsnd p)⟩
  have e1 : (φ p).1 = (φ q).1 := by rw [hval p, hval q]; simp [q]
  rw [e1]
  simpa [q] using congrArg Prod.fst he

/-- The chart ball with scale `k`, angle `θ` and heights `H`. -/
def chartBall (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (k θ H : ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : Sbar × ℝ :=
  φ₀ (axisTurn k θ H (axisSquash p))

/-- The direction of the first axis of a chart ball turned by the angle `θ`. -/
def turnDir (σ r θ : ℝ) : ℂ :=
  ⟨r * σ * Real.cos θ, r * Real.sin θ⟩

omit [IsManifold (𝓡 2) ∞ Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [TopologicalSpace Sbar] in
/-- Full turns of the upper part of a chart ball change its angle. -/
theorem chartBall_comp_twist (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (k : ℝ → ℝ)
    (θ₂ θ₁ : ℝ) (H : ℝ → ℝ) (n : ℤ) :
    chartBall φ₀ k (blend θ₂ θ₁) H ∘ twist n =
      chartBall φ₀ k (blend θ₂ (θ₁ + 2 * Real.pi * n)) H := by
  funext p
  simp only [Function.comp_apply, chartBall, axisTurn_axisSquash_twist,
    blend_add_twistAngle]

omit [IsManifold (𝓡 2) ∞ Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [TopologicalSpace Sbar] in
/-- Adding one multiple of `2 π` to both angles does not change a chart ball. -/
theorem chartBall_add_two_pi (φ₀ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (k θ H : ℝ → ℝ)
    (n : ℤ) : chartBall φ₀ k (fun z => θ z + n * (2 * Real.pi)) H = chartBall φ₀ k θ H := by
  funext p
  simp [chartBall, axisTurn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

namespace IsBaseBall

variable (hb : IsBaseBall o χ σ r φ₀)
include hb

theorem sign_ne_zero : σ ≠ 0 := fun h => by simpa [h] using hb.abs_sign

theorem eq_of_apply_eq {p q : EuclideanSpace ℝ (Fin 3)} (hp : |p 0| ≤ 3 ∧ |p 1| ≤ 3)
    (hq : |q 0| ≤ 3 ∧ |q 1| ≤ 3) (h : φ₀ p = φ₀ q) : p = q := by
  obtain ⟨tp, ep⟩ := hb.apply_eq p hp.1 hp.2
  obtain ⟨tq, eq⟩ := hb.apply_eq q hq.1 hq.2
  rw [ep, eq, Prod.mk.injEq] at h
  have h' := χ.symm.injOn tp tq h.1
  simp only [Complex.mk.injEq, mul_eq_mul_left_iff, hb.radius_pos.ne', mul_eq_zero,
    hb.sign_ne_zero, or_false] at h'
  ext k
  fin_cases k
  exacts [h'.1, h'.2, h.2]

theorem fst_mem_iff (hχ : IsEndChart V χ v) (hv : v ∈ V) {p : EuclideanSpace ℝ (Fin 3)}
    (h0 : |p 0| ≤ 3) (h1 : |p 1| ≤ 3) : (φ₀ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0 := by
  obtain ⟨ht, he⟩ := hb.apply_eq p h0 h1
  rw [he]
  have h00 : (⟨0, 0⟩ : ℂ) = 0 := rfl
  constructor
  · intro hV
    have h := mem_singleton_iff.1 (hχ.inter_subset ⟨χ.map_target ht, hV⟩)
    have h2 := χ.right_inv ht
    rw [h, hχ.map_self] at h2
    simpa [Complex.ext_iff, hb.radius_pos.ne', hb.sign_ne_zero, eq_comm] using h2
  · rintro ⟨e0, e1⟩
    rw [e0, e1, mul_zero, mul_zero, h00, ← hχ.map_self, χ.left_inv hχ.mem_source]
    exact hv

section
variable {k θ H : ℝ → ℝ} (hd : IsTurnData k θ H)
include hd

theorem snd_chartBall (p : EuclideanSpace ℝ (Fin 3)) : (chartBall φ₀ k θ H p).2 = H (p 2) := by
  obtain ⟨h0, h1⟩ := hd.abs_apply_le p
  rw [chartBall, (hb.apply_eq _ h0 h1).2]
  simp [axisTurn, axisSquash]

/-- A point of a segment through the axis lies straight in the chart. -/
theorem chartBall_segment {x z : ℝ} (hx : x ^ 2 ≤ 36) :
    (x * k z : ℝ) * turnDir σ r (θ z) ∈ χ.target ∧
      chartBall φ₀ k θ H !₂[x, 0, z] =
        (χ.symm ((x * k z : ℝ) * turnDir σ r (θ z)), H z) := by
  obtain ⟨h0, h1⟩ := hd.abs_apply_le !₂[x, 0, z]
  obtain ⟨ht, he⟩ := hb.apply_eq _ h0 h1
  have e : (⟨r * σ * axisTurn k θ H (axisSquash !₂[x, 0, z]) 0,
      r * axisTurn k θ H (axisSquash !₂[x, 0, z]) 1⟩ : ℂ) =
      (x * k z : ℝ) * turnDir σ r (θ z) := by
    rw [axisSquash_of_le (by simpa using hx)]
    apply Complex.ext <;> simp [axisTurn, turnDir] <;> ring
  rw [e] at ht he
  refine ⟨ht, ?_⟩
  rw [chartBall, he]
  simp [axisTurn, axisSquash]

/-- **A chart ball is a ball with the line over the puncture as axis.** -/
theorem isAxisBall_chartBall (hχ : IsEndChart V χ v) (hv : v ∈ V) :
    IsAxisBall o V v (chartBall φ₀ k θ H) := by
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (axisTurn k θ H ∘ axisSquash) := (hd.contDiff.comp contDiff_axisSquash).contMDiff
  have hinj : Function.Injective (chartBall φ₀ k θ H) := fun p q h =>
    axisSquash_injective (hd.injective (hb.eq_of_apply_eq (hd.abs_apply_le p) (hd.abs_apply_le q) h))
  refine ⟨⟨hb.isOrientedBall.1.comp hsm, fun p => ?_, hinj.injOn⟩, hinj, fun p => ?_, fun z => ?_,
    fun z z' hz => ?_, fun q => (chartBall φ₀ k θ H !₂[q.1, q.2, 0]).1, H, fun p hp => ?_⟩
  · exact (hb.isOrientedBall.2.1 _).comp ((hd.preserves _).comp (preserves_axisSquash p)
      (hd.contDiff.contMDiff.mdifferentiableAt (by simp))
      (contDiff_axisSquash.contMDiff.mdifferentiableAt (by simp)))
      (hb.isOrientedBall.1.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))
  · obtain ⟨h0, h1⟩ := hd.abs_apply_le p
    rw [chartBall, hb.fst_mem_iff hχ hv h0 h1]
    have h2 := sq_axisTurn (k := k) (θ := θ) (H := H) (axisSquash p)
    have hf := squashFactor_pos (p 0 ^ 2 + p 1 ^ 2)
    constructor
    · rintro ⟨e0, e1⟩
      have hk := hd.scale_pos (axisSquash p 2)
      simp [e0, e1, hk.ne'] at h2
      have h3 : axisSquash p 0 ^ 2 + axisSquash p 1 ^ 2 = 0 := by
        linarith [h2]
      obtain ⟨e0', e1'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h3
      simp [axisSquash, hf.ne'] at e0' e1'
      exact ⟨e0', e1'⟩
    · rintro ⟨e0, e1⟩
      simp [axisTurn, axisSquash, e0, e1]
  · obtain ⟨ht, he⟩ := hb.chartBall_segment hd (x := 0) (z := z) (by norm_num)
    rw [he]
    simp only [zero_mul, Complex.ofReal_zero]
    rw [← hχ.map_self, χ.left_inv hχ.mem_source]
  · simpa only [hb.snd_chartBall hd] using
      (strictMono_of_deriv_pos hd.deriv_height_pos) (show (!₂[(0 : ℝ), 0, z] :
        EuclideanSpace ℝ (Fin 3)) 2 < (!₂[(0 : ℝ), 0, z'] : EuclideanSpace ℝ (Fin 3)) 2 by
          simpa using hz)
  · refine Prod.ext ?_ (hb.snd_chartBall hd p)
    obtain ⟨h0, h1⟩ := hd.abs_apply_le p
    obtain ⟨h0', h1'⟩ := hd.abs_apply_le !₂[p 0, p 1, 0]
    simp only [chartBall]
    rw [(hb.apply_eq _ h0 h1).2, (hb.apply_eq _ h0' h1').2]
    obtain ⟨ek, eθ⟩ := hd.eq_of_abs_le _ hp
    simp [axisTurn, axisSquash, ek, eθ]

end

/-- A family of chart balls depends smoothly on the parameter. -/
theorem contMDiff_chartBall_family {K Θ Η : ℝ → ℝ → ℝ}
    (hK : ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 q.2) (hΘ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Θ q.1 q.2)
    (hΗ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Η q.1 q.2) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => chartBall φ₀ (K q.1) (Θ q.1) (Η q.1) q.2 := by
  refine hb.isOrientedBall.1.comp (ContDiff.contMDiff ?_)
  have hs := contDiff_axisSquash.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ)
    (F := EuclideanSpace ℝ (Fin 3)))
  have hk : ∀ j, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => axisSquash q.2 j :=
    fun j => contDiff_euclidean.1 hs j
  have hz : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (q.1, axisSquash q.2 2) :=
    contDiff_fst.prodMk (hk 2)
  have hc := ContDiff.cos (hΘ.comp hz)
  have hn := ContDiff.sin (hΘ.comp hz)
  refine (contDiff_piLp 2).2 fun j => ?_
  fin_cases j
  · simpa [axisTurn, Function.comp_def] using
      (hK.comp hz).mul ((hc.mul (hk 0)).sub (hn.mul (hk 1)))
  · simpa [axisTurn, Function.comp_def] using
      (hK.comp hz).mul ((hn.mul (hk 0)).add (hc.mul (hk 1)))
  · simpa [axisTurn, Function.comp_def] using hΗ.comp hz

end IsBaseBall

end Skein.RogerYang.Quantum
