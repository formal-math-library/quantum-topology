/-
Double cones over discs in the 2-sphere inside the 3-sphere.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Suspension
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Complex.Norm

/-!
# Columns over discs of the diagram

A disc `φ : ℂ → S³` in the equator `x₂ = 0` has over it a column, the image of the double cone
`{(Z, v) | |Z| + ‖v‖ ≤ 1}`.  A tetrahedron with an edge between the tips of a column is the cone
from the middle of this edge over its two triangles that avoid one tip.

## Main definitions

* `QuantumHyperbolic.BraidComplex.columnPoint φ`: the column over a disc.
* `QuantumHyperbolic.BraidComplex.coneMap`: a map of a tetrahedron from maps of its two triangles.

## Main results

* `QuantumHyperbolic.BraidComplex.continuousOn_columnPoint`: the column is continuous.
* `QuantumHyperbolic.BraidComplex.columnPoint_eq_iff`: when two points of columns are equal.
* `QuantumHyperbolic.BraidComplex.continuousOn_coneMap`: the cone is continuous.
-/

noncomputable section

open Metric Set Filter
open scoped Topology

namespace QuantumHyperbolic.BraidComplex

/-- The double cone over the unit disc. -/
def biconeSet : Set (ℝ × ℂ) := {p | |p.1| + ‖p.2‖ ≤ 1}

/-- The vector at height `h` over a point of the equator. -/
def joinVec (h : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  √(1 - h ^ 2) • q + h • EuclideanSpace.single 2 1

/-- It is on the sphere. -/
theorem norm_joinVec {h : ℝ} (hh : |h| ≤ 1) {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (hq2 : q 2 = 0) : ‖joinVec h q‖ = 1 := by
  have hh' : h ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one h).2 hh
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hq
  simp [Fin.sum_univ_four, hq2] at hq
  simp [joinVec, Fin.sum_univ_four, hq2, mul_pow, Real.sq_sqrt (sub_nonneg.2 hh')]
  linear_combination (1 - h ^ 2) * hq

/-- The point of a column, for a disc in the equator. -/
def columnPoint (φ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hφ : ∀ v, (φ v).1 2 = 0) (p : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨joinVec (max (-1) (min p.1 1)) (φ ((1 - |p.1|)⁻¹ • p.2)).1, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_joinVec (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩)
      (mem_sphere_zero_iff_norm.1 (φ _).2) (hφ _)⟩

variable {φ ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {hφ : ∀ v, (φ v).1 2 = 0} {hψ : ∀ v, (ψ v).1 2 = 0}

/-- The height of a point of the double cone is at most one. -/
theorem abs_fst_le_one {p : ℝ × ℂ} (hp : p ∈ biconeSet) : |p.1| ≤ 1 := by
  have h : |p.1| + ‖p.2‖ ≤ 1 := hp
  linarith [norm_nonneg p.2]

/-- Off the tips the disc coordinate is in the unit disc. -/
theorem disc_mem {p : ℝ × ℂ} (hp : p ∈ biconeSet) :
    (1 - |p.1|)⁻¹ • p.2 ∈ closedBall (0 : ℂ) 1 := by
  have h : |p.1| + ‖p.2‖ ≤ 1 := hp
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (abs_fst_le_one hp))]
  exact inv_mul_le_one_of_le₀ (by linarith) (sub_nonneg.2 (abs_fst_le_one hp))

/-- The third coordinate is the height. -/
theorem columnPoint_apply_two {p : ℝ × ℂ} (hp : p ∈ biconeSet) :
    (columnPoint φ hφ p).1 2 = p.1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_fst_le_one hp)
  simp [columnPoint, joinVec, hφ, min_eq_left h2, max_eq_right h1]

/-- **Equality of points of columns.** -/
theorem columnPoint_eq_iff {p p' : ℝ × ℂ} (hp : p ∈ biconeSet) (hp' : p' ∈ biconeSet) :
    columnPoint φ hφ p = columnPoint ψ hψ p' ↔
      p.1 = p'.1 ∧ (|p.1| = 1 ∨ φ ((1 - |p.1|)⁻¹ • p.2) = ψ ((1 - |p'.1|)⁻¹ • p'.2)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_fst_le_one hp)
  constructor
  · intro h
    have he : p.1 = p'.1 := by
      rw [← columnPoint_apply_two (φ := φ) (hφ := hφ) hp, h, columnPoint_apply_two hp']
    refine ⟨he, ?_⟩
    by_cases h0 : |p.1| = 1
    · exact Or.inl h0
    · refine Or.inr (Subtype.ext ?_)
      have h' := congrArg Subtype.val h
      simp only [columnPoint, joinVec, ← he, add_left_inj, min_eq_left h2, max_eq_right h1] at h'
      rw [← he]
      exact smul_right_injective _ (Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2
        (lt_of_le_of_ne (abs_fst_le_one hp) h0)))).ne' h'
  · rintro ⟨he, h | h⟩
    · refine Subtype.ext ?_
      have : p.1 ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
      simp [columnPoint, joinVec, ← he, min_eq_left h2, max_eq_right h1, this]
    · refine Subtype.ext ?_
      simp only [columnPoint]
      rw [← he] at h ⊢
      rw [h]

/-- A function tending to zero at a point in norm times a bounded one. -/
theorem continuousWithinAt_of_norm_le {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {f : X → E} {g : X → ℝ} {s : Set X} {x : X} (hg : ContinuousWithinAt g s x) (hgx : g x = 0)
    (hfx : f x = 0) (h : ∀ y ∈ s, ‖f y‖ ≤ g y) : ContinuousWithinAt f s x := by
  rw [ContinuousWithinAt, hfx]
  exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall h) (hgx ▸ hg)

/-- **The column is continuous** on the double cone. -/
theorem continuousOn_columnPoint (hc : ContinuousOn φ (closedBall 0 1)) :
    ContinuousOn (columnPoint φ hφ) biconeSet := by
  have hk : ContinuousOn (fun p : ℝ × ℂ => √(1 - p.1 ^ 2) • (φ ((1 - |p.1|)⁻¹ • p.2)).1) biconeSet := by
    intro p hp
    by_cases h0 : |p.1| = 1
    · have hz : √(1 - p.1 ^ 2) = 0 := by rw [← sq_abs, h0]; simp
      refine continuousWithinAt_of_norm_le (g := fun p : ℝ × ℂ => √(1 - p.1 ^ 2))
        (show Continuous fun p : ℝ × ℂ => √(1 - p.1 ^ 2) by fun_prop).continuousWithinAt hz
        (by simp [hz]) fun q _ => ?_
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (φ _).2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · refine ContinuousWithinAt.smul
        (show Continuous fun p : ℝ × ℂ => √(1 - p.1 ^ 2) by fun_prop).continuousWithinAt ?_
      have hf : ContinuousWithinAt (fun p : ℝ × ℂ => (1 - |p.1|)⁻¹ • p.2) biconeSet p :=
        ((show Continuous fun p : ℝ × ℂ => 1 - |p.1| by fun_prop).continuousWithinAt.inv₀
          (sub_ne_zero.2 (Ne.symm h0))).smul continuous_snd.continuousWithinAt
      exact continuous_subtype_val.continuousAt.comp_continuousWithinAt
        (ContinuousWithinAt.comp (x := p) (f := fun p : ℝ × ℂ => (1 - |p.1|)⁻¹ • p.2)
          (hc _ (disc_mem hp)) hf fun q hq => disc_mem hq)
  have h := hk.add (show ContinuousOn
    (fun p : ℝ × ℂ => p.1 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) biconeSet from
      (continuous_fst.smul continuous_const).continuousOn)
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 (h.congr fun p hp => ?_)
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_fst_le_one hp)
  simp [columnPoint, joinVec, min_eq_left h2, max_eq_right h1]

/-! ### The cone over two triangles -/

/-- Twice the smaller of the first two coordinates, away from `1`. -/
def coneRadius (x : Fin 4 → ℝ) : ℝ := 1 - 2 * min (x 0) (x 1)

/-- The point of the two triangles on the ray from the middle of the first edge: the coordinate
at the tip, and the other two. -/
def coneBase (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![|x 0 - x 1| / coneRadius x, x 2 / coneRadius x, x 3 / coneRadius x]

/-- The map of a tetrahedron from maps of the triangles with the tips `0` and `1`. -/
def coneMap (U D : (Fin 3 → ℝ) → ℝ × ℂ) (x : Fin 4 → ℝ) : ℝ × ℂ :=
  coneRadius x • if x 1 ≤ x 0 then U (coneBase x) else D (coneBase x)

/-- The radius is in `[0, 1]`. -/
theorem coneRadius_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    0 ≤ coneRadius x ∧ coneRadius x ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  rw [Fin.sum_univ_four] at h1
  have := h0 0; have := h0 1; have := h0 2; have := h0 3
  unfold coneRadius
  constructor <;> rcases min_cases (x 0) (x 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith

/-- The base point is a point of a triangle. -/
theorem coneBase_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) (h : coneRadius x ≠ 0) :
    coneBase x ∈ stdSimplex ℝ (Fin 3) := by
  obtain ⟨hr, -⟩ := coneRadius_mem hx
  obtain ⟨h0, h1⟩ := hx
  rw [Fin.sum_univ_four] at h1
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [coneBase] <;> first
      | exact div_nonneg (abs_nonneg _) hr
      | exact div_nonneg (h0 _) hr
  · simp [coneBase, Fin.sum_univ_three]
    rw [← add_div, ← add_div, div_eq_one_iff_eq h]
    unfold coneRadius at *
    rcases le_total (x 0) (x 1) with e | e
    · rw [min_eq_left e, abs_of_nonpos (sub_nonpos.2 e)]; linarith
    · rw [min_eq_right e, abs_of_nonneg (sub_nonneg.2 e)]; linarith

/-- The cone stays in the double cone. -/
theorem coneMap_mem {U D : (Fin 3 → ℝ) → ℝ × ℂ}
    (hU : MapsTo U (stdSimplex ℝ (Fin 3)) biconeSet)
    (hD : MapsTo D (stdSimplex ℝ (Fin 3)) biconeSet) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) : coneMap U D x ∈ biconeSet := by
  obtain ⟨hr, hr1⟩ := coneRadius_mem hx
  show |(coneMap U D x).1| + ‖(coneMap U D x).2‖ ≤ 1
  rcases eq_or_ne (coneRadius x) 0 with h | h
  · simp [coneMap, h]
  · have hw : ∀ p ∈ biconeSet, |(coneRadius x • p).1| + ‖(coneRadius x • p).2‖ ≤ 1 := by
      intro p hp
      have hp' : |p.1| + ‖p.2‖ ≤ 1 := hp
      simp [abs_mul, abs_of_nonneg hr]
      nlinarith [abs_nonneg p.1, norm_nonneg p.2]
    simp only [coneMap]
    split_ifs
    · exact hw _ (hU (coneBase_mem hx h))
    · exact hw _ (hD (coneBase_mem hx h))

/-- **The cone is continuous** when the two maps agree on the common edge. -/
theorem continuousOn_coneMap {U D : (Fin 3 → ℝ) → ℝ × ℂ}
    (hU : ContinuousOn U (stdSimplex ℝ (Fin 3))) (hD : ContinuousOn D (stdSimplex ℝ (Fin 3)))
    (hUm : MapsTo U (stdSimplex ℝ (Fin 3)) biconeSet)
    (hDm : MapsTo D (stdSimplex ℝ (Fin 3)) biconeSet)
    (h : ∀ y ∈ stdSimplex ℝ (Fin 3), y 0 = 0 → U y = D y) :
    ContinuousOn (coneMap U D) (stdSimplex ℝ (Fin 4)) := by
  intro x hx
  have hρ : Continuous coneRadius := by unfold coneRadius; fun_prop
  rcases eq_or_ne (coneRadius x) 0 with h0 | h0
  · refine continuousWithinAt_of_norm_le hρ.continuousWithinAt h0 (by simp [coneMap, h0])
      fun y hy => ?_
    obtain ⟨hr, -⟩ := coneRadius_mem hy
    rcases eq_or_ne (coneRadius y) 0 with e | e
    · simp [coneMap, e]
    · have hb : ∀ p ∈ biconeSet, ‖p‖ ≤ 1 := fun p hp => by
        have hp' : |p.1| + ‖p.2‖ ≤ 1 := hp
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact max_le (by linarith [norm_nonneg p.2]) (by linarith [abs_nonneg p.1])
      rw [coneMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      refine mul_le_of_le_one_right hr ?_
      split_ifs
      · exact hb _ (hUm (coneBase_mem hy e))
      · exact hb _ (hDm (coneBase_mem hy e))
  · set s := {y | y ∈ stdSimplex ℝ (Fin 4) ∧ coneRadius y ≠ 0}
    have hs : s ∈ 𝓝[stdSimplex ℝ (Fin 4)] x := inter_mem_nhdsWithin _
      ((isOpen_ne.preimage hρ).mem_nhds h0)
    refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hs
    have hb : ContinuousOn coneBase s := continuousOn_pi.2 fun i => by
      fin_cases i <;> simp [coneBase] <;>
        exact ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hρ.continuousOn fun y hy => hy.2
    refine (hρ.continuousOn.smul (ContinuousOn.if ?_ ?_ ?_)) x ⟨hx, h0⟩
    · rintro y ⟨hy, hfr⟩
      refine h _ (coneBase_mem hy.1 hy.2) ?_
      have : y 1 = y 0 := frontier_le_subset_eq (continuous_apply 1) (continuous_apply 0) hfr
      simp [coneBase, this]
    · exact (hU.comp hb fun y hy => coneBase_mem hy.1 hy.2).mono inter_subset_left
    · exact (hD.comp hb fun y hy => coneBase_mem hy.1 hy.2).mono inter_subset_left

end QuantumHyperbolic.BraidComplex

end
