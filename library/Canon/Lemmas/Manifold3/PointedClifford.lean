/-
The standard diagram of genus one of the three-sphere as a pointed Heegaard diagram: its one
region is a square.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Canon.Lemmas.HeegaardFloer.CliffordTorus

/-!
# The standard pointed diagram of genus one of the three-sphere

On the Clifford torus of the unit sphere of `ℂ × ℂ` the lower circle `u ↦ (u / √2, 1 / √2)` and
the upper circle `u ↦ (1 / √2, u / √2)` cross once. Their complement in the torus is one
region, an open disc all four corners of which lie at the crossing: a square.

## Main results

* `Manifold3.isCrossingChart_cliffordChart`: the angle coordinates are a crossing chart.
* `Manifold3.nonempty_homeomorph_clifford_diff`: the complement of the two circles is an open
  disc.
* `Manifold3.isPolygonRegion_clifford_iff`: it is a polygon with `n` corners exactly for `n = 4`.
* `Manifold3.isPointedHeegaardDiagram_clifford`: with a basepoint off the circles, the diagram is
  a pointed Heegaard diagram of genus one with one basepoint.
* `Manifold3.isNiceDiagram_clifford`, `Manifold3.isAdmissibleDiagram_clifford`,
  `Manifold3.not_isAdmissibleDiagram_clifford_empty`: it is nice, admissible with a basepoint,
  and not admissible without basepoints.
-/

open Set Topology Metric Complex HeegaardFloer

namespace Manifold3

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- In angle coordinates the lower circle is the line `z.im = 0`. -/
theorem cliffordPoint_mem_circleSet_lower
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2)) {z : ℂ}
    (hz : |z.im| < 2 * Real.pi) : cliffordPoint z ∈ circleSet α ↔ z.im = 0 := by
  rw [circleSet_eq_range_uncurry]
  exact cliffordPoint_mem_range_lower hα hz

/-- In angle coordinates the upper circle is the line `z.re = 0`. -/
theorem cliffordPoint_mem_circleSet_upper
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {z : ℂ}
    (hz : |z.re| < 2 * Real.pi) : cliffordPoint z ∈ circleSet β ↔ z.re = 0 := by
  rw [circleSet_eq_range_uncurry]
  exact cliffordPoint_mem_range_upper hβ hz

/-- The angle coordinates around the crossing point are a crossing chart of the two circles. -/
theorem isCrossingChart_cliffordChart
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    IsCrossingChart
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (circleSet α) (circleSet β) (cliffordPoint 0) cliffordChart := by
  have hpi := Real.two_le_pi
  refine ⟨cliffordChart_target, cliffordChart_symm_apply 0, fun z hz => ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [cliffordChart_symm_apply]
  exact ⟨cliffordPoint_mem_circleSet_lower hα (by linarith [abs_im_le_norm z]),
    cliffordPoint_mem_circleSet_upper hβ (by linarith [abs_re_le_norm z])⟩

/-- The two circles meet exactly in the point of angles zero. -/
theorem circleSet_inter_circleSet_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    circleSet α ∩ circleSet β = {cliffordPoint 0} := by
  have hpi := Real.pi_pos
  ext p
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hA, hB⟩
    obtain ⟨i, u, rfl⟩ := mem_circleSet.1 hA
    obtain ⟨j, v, hv⟩ := mem_circleSet.1 hB
    obtain ⟨rfl, -⟩ := (clifford_lower_eq_upper_iff 1 1 hα hβ i j u v).1 hv.symm
    refine Subtype.ext ?_
    rw [hα]
    refine Prod.ext ?_ ?_
    · rw [cliffordPoint_fst]
      simp
    · rw [cliffordPoint_snd]
      simp
  · rintro rfl
    exact ⟨(cliffordPoint_mem_circleSet_lower hα (by simp [hpi])).2 rfl,
      (cliffordPoint_mem_circleSet_upper hβ (by simp [hpi])).2 rfl⟩

/-! ### The complement of the two circles -/

/-- Every point of the torus off the two circles has angles in the open interval `(0, 2π)`. -/
theorem exists_cliffordPoint_eq_of_notMem
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hp : p ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) :
    ∃ x ∈ Ioo 0 (2 * Real.pi), ∃ y ∈ Ioo 0 (2 * Real.pi), cliffordPoint ⟨x, y⟩ = p := by
  have hpi := Real.pi_pos
  obtain ⟨z, hx, hy, rfl⟩ := exists_cliffordPoint_eq hp.1
  refine ⟨z.re, ⟨hx.1, lt_of_le_of_ne hx.2 fun h => hp.2 (Or.inr ?_)⟩, z.im,
    ⟨hy.1, lt_of_le_of_ne hy.2 fun h => hp.2 (Or.inl ?_)⟩, by rw [Complex.eta]⟩
  · rw [cliffordPoint_eq_of (z := ⟨0, z.im⟩) (z' := z) ⟨1, by simp [h]⟩ ⟨0, by simp⟩]
    exact (cliffordPoint_mem_circleSet_upper hβ (by simp [hpi])).2 rfl
  · rw [cliffordPoint_eq_of (z := ⟨z.re, 0⟩) (z' := z) ⟨0, by simp⟩ ⟨1, by simp [h]⟩]
    exact (cliffordPoint_mem_circleSet_lower hα (by simp [hpi])).2 rfl

/-- The points with angles in the open interval `(0, 2π)` lie on the torus off the circles. -/
theorem cliffordPoint_mem_diff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {x y : ℝ}
    (hx : x ∈ Ioo 0 (2 * Real.pi)) (hy : y ∈ Ioo 0 (2 * Real.pi)) :
    cliffordPoint ⟨x, y⟩ ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β) := by
  refine ⟨cliffordPoint_mem _, ?_⟩
  rintro (h | h)
  · exact hy.1.ne' ((cliffordPoint_mem_circleSet_lower hα
      (by simpa [abs_of_pos hy.1] using hy.2)).1 h)
  · exact hx.1.ne' ((cliffordPoint_mem_circleSet_upper hβ
      (by simpa [abs_of_pos hx.1] using hx.2)).1 h)

/-- The complement of the two circles in the torus is connected. -/
theorem isPreconnected_clifford_diff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    IsPreconnected
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) := by
  rw [circleSet_eq_range_uncurry, circleSet_eq_range_uncurry]
  exact isPreconnected_cliffordTorus_diff hα hβ

/-- The argument of `-(exp (i x) / √2)` is `x - π`, for `x` in `(0, 2π]`. -/
theorem arg_neg_exp_div_sqrt_two {x : ℝ} (hx : x ∈ Ioc 0 (2 * Real.pi)) :
    arg (-(exp (x * I) / (√2 : ℝ))) = x - Real.pi := by
  have h : -(exp (x * I) / (√2 : ℝ)) = exp (((x - Real.pi : ℝ) : ℂ) * I) / (√2 : ℝ) := by
    rw [ofReal_sub, sub_mul, Complex.exp_sub, exp_pi_mul_I]
    ring
  rw [h]
  exact arg_exp_div_sqrt_two ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The angle `π + 2 arctan s` lies in the open interval `(0, 2π)`. -/
theorem pi_add_two_arctan_mem (s : ℝ) : Real.pi + 2 * Real.arctan s ∈ Ioo 0 (2 * Real.pi) :=
  ⟨by linarith [Real.neg_pi_div_two_lt_arctan s], by linarith [Real.arctan_lt_pi_div_two s]⟩

/-- The complement of the two circles in the torus is homeomorphic to the plane: the point with
the angles `x` and `y` in `(0, 2π)` has the coordinates `tan ((x - π) / 2)` and
`tan ((y - π) / 2)`. -/
noncomputable def cliffordDiffHomeomorph
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    ↥(({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) ≃ₜ ℝ × ℝ where
  toFun p :=
    (Real.tan (arg (-((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1) / 2),
      Real.tan (arg (-((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2) / 2))
  invFun q := ⟨cliffordPoint ⟨Real.pi + 2 * Real.arctan q.1, Real.pi + 2 * Real.arctan q.2⟩,
    cliffordPoint_mem_diff hα hβ (pi_add_two_arctan_mem q.1) (pi_add_two_arctan_mem q.2)⟩
  left_inv p := by
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_cliffordPoint_eq_of_notMem hα hβ p.2
    have h1 : arg (-((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1) = x - Real.pi := by
      rw [← hxy]
      exact arg_neg_exp_div_sqrt_two ⟨hx.1, hx.2.le⟩
    have h2 : arg (-((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2) = y - Real.pi := by
      rw [← hxy]
      exact arg_neg_exp_div_sqrt_two ⟨hy.1, hy.2.le⟩
    refine Subtype.ext ?_
    change cliffordPoint
      ⟨Real.pi + 2 * Real.arctan (Real.tan
          (arg (-((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).1) / 2)),
        Real.pi + 2 * Real.arctan (Real.tan
          (arg (-((p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) : ℂ × ℂ).2) / 2))⟩ =
      (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
    rw [h1, h2, Real.arctan_tan (by linarith [hx.1]) (by linarith [hx.2]),
      Real.arctan_tan (by linarith [hy.1]) (by linarith [hy.2]), ← hxy]
    congr 1
    exact Complex.ext (by change Real.pi + 2 * ((x - Real.pi) / 2) = x; ring)
      (by change Real.pi + 2 * ((y - Real.pi) / 2) = y; ring)
  right_inv q := by
    have h1 := pi_add_two_arctan_mem q.1
    have h2 := pi_add_two_arctan_mem q.2
    refine Prod.ext ?_ ?_
    · change Real.tan (arg (-(exp (((Real.pi + 2 * Real.arctan q.1 : ℝ) : ℂ) * I) /
        ((√2 : ℝ) : ℂ))) / 2) = q.1
      rw [arg_neg_exp_div_sqrt_two ⟨h1.1, h1.2.le⟩,
        show (Real.pi + 2 * Real.arctan q.1 - Real.pi) / 2 = Real.arctan q.1 by ring,
        Real.tan_arctan]
    · change Real.tan (arg (-(exp (((Real.pi + 2 * Real.arctan q.2 : ℝ) : ℂ) * I) /
        ((√2 : ℝ) : ℂ))) / 2) = q.2
      rw [arg_neg_exp_div_sqrt_two ⟨h2.1, h2.2.le⟩,
        show (Real.pi + 2 * Real.arctan q.2 - Real.pi) / 2 = Real.arctan q.2 by ring,
        Real.tan_arctan]
  continuous_toFun := by
    have hpi := Real.pi_pos
    have key : ∀ {X : Type} [TopologicalSpace X] (f : X → ℂ), Continuous f →
        (∀ p, ∃ x ∈ Ioo 0 (2 * Real.pi), f p ≠ 0 ∧ arg (f p) = x - Real.pi) →
        Continuous fun p => Real.tan (arg (f p) / 2) := by
      intro X _ f hf h
      refine continuous_iff_continuousAt.2 fun p => ?_
      obtain ⟨x, hx, h0, harg⟩ := h p
      have hs : f p ∈ slitPlane :=
        mem_slitPlane_iff_arg.2 ⟨by rw [harg]; linarith [hx.2], h0⟩
      have hc : Real.cos (arg (f p) / 2) ≠ 0 := by
        rw [harg]
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
      exact ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.2 hc)
        (((continuousAt_arg hs).comp hf.continuousAt).div_const 2)
    have hne : ∀ x : ℝ, -(exp (x * I) / ((√2 : ℝ) : ℂ)) ≠ 0 := fun x =>
      neg_ne_zero.2 (div_ne_zero (exp_ne_zero _)
        (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'))
    refine Continuous.prodMk (key _ ?_ fun p => ?_) (key _ ?_ fun p => ?_)
    · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).neg
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_cliffordPoint_eq_of_notMem hα hβ p.2
      rw [← hxy]
      exact ⟨x, hx, hne x, arg_neg_exp_div_sqrt_two ⟨hx.1, hx.2.le⟩⟩
    · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).neg
    · obtain ⟨x, hx, y, hy, hxy⟩ := exists_cliffordPoint_eq_of_notMem hα hβ p.2
      rw [← hxy]
      exact ⟨y, hy, hne y, arg_neg_exp_div_sqrt_two ⟨hy.1, hy.2.le⟩⟩
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_cliffordPoint.comp ?_) _
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_arctan.comp continuous_fst))).prodMk
      (continuous_const.add (continuous_const.mul (Real.continuous_arctan.comp continuous_snd))))

/-- The complement of the two circles in the torus is an open disc. -/
theorem nonempty_homeomorph_clifford_diff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    Nonempty
      (↥(({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) ≃ₜ ball (0 : ℂ) 1) :=
  ⟨((cliffordDiffHomeomorph hα hβ).trans Complex.equivRealProdCLM.symm.toHomeomorph).trans
    Homeomorph.unitBall⟩

/-! ### The region, the pointed diagram, nice and admissible -/

/-- The complement of the two circles in the torus is a polygon with `n` corners exactly for
`n = 4`: it is a square, all four quarters at the crossing point lie in it. -/
theorem isPolygonRegion_clifford_iff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) {n : ℕ} :
    IsPolygonRegion
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (circleSet α) (circleSet β) n
      (({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) ↔ n = 4 := by
  have hI := circleSet_inter_circleSet_clifford hα hβ
  have hmem : ∀ p : (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) = cliffordPoint 0 := fun p => by
    have h : (p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) ∈
        ({cliffordPoint 0} : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) := by
      rw [← hI]
      exact p.2
    exact h
  have hcount : ∀ c : (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) →
      OpenPartialHomeomorph
        ↥({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
          {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) ℂ,
      (∀ p : (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
        IsCrossingChart
          ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
            {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
          (circleSet α) (circleSet β) p (c p)) →
      {d : (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) × ZMod 4 |
        cornerSet (c d.1) d.2 ⊆
          ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
            {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
            (circleSet α ∪ circleSet β)}.encard = 4 := by
    intro c hc
    have hU : Unique (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :=
      ⟨⟨⟨cliffordPoint 0, by rw [hI]; rfl⟩⟩, fun p => Subtype.ext (hmem p)⟩
    have hall :
        {d : (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) × ZMod 4 |
          cornerSet (c d.1) d.2 ⊆
            ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
              {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
              (circleSet α ∪ circleSet β)} = univ :=
      eq_univ_of_forall fun d => (hc d.1).cornerSet_subset d.2
    rw [hall, encard_univ, ENat.card_congr (Equiv.uniqueProd (ZMod 4) _),
      ENat.card_eq_coe_fintype_card, ZMod.card]
    rfl
  constructor
  · rintro ⟨-, -, c, hc, hn⟩
    rw [hcount c hc] at hn
    exact_mod_cast hn.symm
  · rintro rfl
    have hy := cliffordPoint_mem_diff hα hβ (pi_add_two_arctan_mem 0) (pi_add_two_arctan_mem 0)
    have hchart : ∀ p : (circleSet α ∩ circleSet β : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
        IsCrossingChart
          ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
            {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
          (circleSet α) (circleSet β) p cliffordChart := fun p => by
      rw [hmem p]
      exact isCrossingChart_cliffordChart hα hβ
    exact ⟨⟨_, hy, ((isPreconnected_clifford_diff hα hβ).connectedComponentIn hy).symm⟩,
      nonempty_homeomorph_clifford_diff hα hβ, fun _ => cliffordChart, hchart,
      hcount (fun _ => cliffordChart) hchart⟩

/-- The standard diagram of genus one of the three-sphere, with a basepoint on the torus off the
two circles, is a pointed Heegaard diagram of genus one with one basepoint. -/
theorem isPointedHeegaardDiagram_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : Fin 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : w 0 ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β)) :
    IsPointedHeegaardDiagram 1 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} α β w := by
  refine isPointedHeegaardDiagram_one_iff.2
    ⟨isHeegaardDiagram_clifford 1 1 hα hβ, fun p hp => ⟨cliffordChart, ?_⟩, hw⟩
  rw [circleSet_inter_circleSet_clifford hα hβ] at hp
  rw [mem_singleton_iff.1 hp]
  exact isCrossingChart_cliffordChart hα hβ

/-- The standard diagram of genus one of the three-sphere is nice, for any set of basepoints:
its one region is a square. -/
theorem isNiceDiagram_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    (b : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}) :
    IsNiceDiagram
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      α β b := by
  intro y hy _
  rw [(isPreconnected_clifford_diff hα hβ).connectedComponentIn hy]
  exact Or.inr ((isPolygonRegion_clifford_iff hα hβ).2 rfl)

/-- The standard diagram of genus one of the three-sphere is admissible as soon as one
basepoint lies on the torus off the circles. -/
theorem isAdmissibleDiagram_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {b : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} {y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hy : y ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (circleSet α ∪ circleSet β))
    (hb : y ∈ b) :
    IsAdmissibleDiagram
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      α β b := by
  refine isAdmissibleDiagram_of_forall_not_disjoint fun z hz => not_disjoint_iff.2 ⟨y, ?_, hb⟩
  rw [(isPreconnected_clifford_diff hα hβ).connectedComponentIn hz]
  exact hy

/-- Without basepoints the standard diagram of genus one of the three-sphere is not admissible:
the whole torus is a periodic domain. -/
theorem not_isAdmissibleDiagram_clifford_empty
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2)) :
    ¬ IsAdmissibleDiagram
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      α β ∅ :=
  not_isAdmissibleDiagram_empty
    (cliffordPoint_mem_diff hα hβ (pi_add_two_arctan_mem 0) (pi_add_two_arctan_mem 0))

end Manifold3
