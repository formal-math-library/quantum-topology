/-
Charts of the double of a manifold with boundary, with a collar.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.CollarDouble.Pieces
import Canon.Lemmas.TopManifold.HalfSpaceChart

/-!
# Charts of the double of a manifold with boundary, with a collar

For a space `X`, seen as a manifold of dimension `n` with boundary, and `Y` its boundary, the
double of `X` along `Y` with a collar, `TopManifold.collarDouble Y`, is the subspace
`X × {-1, 1} ∪ Y × [-1, 1]` of `X × ℝ`: two copies of `X` joined by a cylinder on the boundary.
It is the boundary of `X × [-1, 1]`.

This file gives its charts.  A chart of `X` with values in the closed half-space gives a chart of
the double on the part over its domain at the heights `s > -1`, and one on the part at the
heights `s < 1`: the half-space coordinate `u ≥ 0` of a point `(x, 1)` of the upper copy and the
height `s ≤ 1` of a point `(x, s)` of the cylinder are unfolded to the single real coordinate
`u + s - 1`.  So the double of a manifold with boundary is locally Euclidean, with no collar of
the boundary in `X` needed; and the points over a proper submanifold `S` of `X` form a subset of
the double with charts of type (α) at all its points.

The statements take the boundary as a set `Y` with a proof of `Y = TopManifold.boundary n X`, so
that they apply to the double along the boundary in Mathlib's sense as well
(`TopManifold.boundary_eq_modelBoundary`).

## Main results

* `TopManifold.exists_chart_collarDouble_of_halfSpace`: the chart of the double given by a chart
  of `X` with values in the closed half-space, with its domain, its image and its inverse.
* `TopManifold.exists_chart_collarDouble_of_euclidean`: the chart of the double given by a chart
  of `X` with values in `ℝⁿ`.
* `TopManifold.exists_chart_collarDouble`: the double of a manifold with boundary is locally
  Euclidean.
* `TopManifold.IsProperSubmanifold.hasFlatChartAt_lift`: the points of the double over a proper
  submanifold have charts of type (α).
-/

open Set Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {Y : Set X}

/-- **The chart of the double given by a chart with values in the closed half-space.**  Let `Φ`
be a chart of `X` with values in the closed half-space and `ε = ± 1`.  On the part of the double
over the domain of `Φ` at the heights `s` with `ε s > -1`, replacing the half-space coordinate
`u` of `Φ x` by `u + ε s - 1` is a chart of the double with values in `ℝⁿ`.  Its image is the
set of the points `y` with `y₀ > -2` whose clamped point lies in the image of `Φ`, and its
inverse sends `y` to the point over `Φ⁻¹` of the clamped point at the height `ε (1 + min y₀ 0)`.
(The point `z₀` of the double serves only as the value of the inverse outside the image.) -/
theorem exists_chart_collarDouble_of_halfSpace (hY : Y = boundary n X)
    (Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (z₀ : collarDouble Y) :
    ∃ Θ : OpenPartialHomeomorph (collarDouble Y) (EuclideanSpace ℝ (Fin n)),
      Θ.source = {z | z.1.1 ∈ Φ.source ∧ -1 < ε * z.1.2} ∧
        Θ.target = {y | -2 < y 0 ∧ clampZeroth y ∈ Φ.target} ∧
          (∀ z, Θ z = setZeroth (Φ z.1.1).1 ((Φ z.1.1).1 0 + ε * z.1.2 - 1)) ∧
            ∀ y ∈ Θ.target,
              (Θ.symm y : X × ℝ) = (Φ.symm (clampZeroth y), ε * (1 + min (y 0) 0)) := by
  subst hY
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h0 : Continuous fun y : EuclideanSpace ℝ (Fin n) => y 0 := by fun_prop
  -- the two maps of the ambient spaces and the open sets on which they are inverse to each other
  let f : X × ℝ → EuclideanSpace ℝ (Fin n) := fun q =>
    setZeroth (Φ q.1).1 ((Φ q.1).1 0 + ε * q.2 - 1)
  let g : EuclideanSpace ℝ (Fin n) → X × ℝ := fun y =>
    (Φ.symm (clampZeroth y), ε * (1 + min (y 0) 0))
  let U : Set (X × ℝ) := {q | q.1 ∈ Φ.source ∧ -1 < ε * q.2}
  let V : Set (EuclideanSpace ℝ (Fin n)) := {y | -2 < y 0 ∧ clampZeroth y ∈ Φ.target}
  have hU : IsOpen U :=
    (Φ.open_source.preimage continuous_fst).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hV : IsOpen V :=
    (isOpen_lt continuous_const h0).inter (Φ.open_target.preimage continuous_clampZeroth)
  -- the unfolded coordinate of a point of the double
  have key : ∀ q : X × ℝ, q ∈ collarDouble (boundary n X) → q ∈ U →
      max ((Φ q.1).1 0 + ε * q.2 - 1) 0 = (Φ q.1).1 0 ∧
        ε * (1 + min ((Φ q.1).1 0 + ε * q.2 - 1) 0) = q.2 ∧
          -2 < (Φ q.1).1 0 + ε * q.2 - 1 := by
    rintro q hq ⟨hqs, hq1⟩
    have hu : 0 ≤ (Φ q.1).1 0 := (Φ q.1).2
    rcases hq with h | ⟨hb, h⟩
    · have hs : ε * q.2 = 1 := by
        rcases (abs_eq zero_le_one).1 h with h' | h' <;> rcases hε with rfl | rfl <;>
          rw [h'] at hq1 ⊢ <;> linarith
      have hq2 : q.2 = ε := by
        have := congrArg (fun t => ε * t) hs
        simp only [← mul_assoc, hεε, one_mul, mul_one] at this
        exact this
      rw [hs, add_sub_cancel_right, max_eq_left hu, min_eq_right hu, add_zero, mul_one]
      exact ⟨rfl, hq2.symm, by linarith⟩
    · have hu0 : (Φ q.1).1 0 = 0 := (mem_boundary_iff_of_mem_source Φ hqs).1 hb
      have hle : ε * q.2 ≤ 1 := by
        have h' := abs_le.1 h
        rcases hε with rfl | rfl <;> linarith [h'.1, h'.2]
      rw [hu0, zero_add, max_eq_right (by linarith), min_eq_left (by linarith)]
      refine ⟨rfl, ?_, by linarith⟩
      rw [add_sub_cancel, ← mul_assoc, hεε, one_mul]
  have hclamp : ∀ q : X × ℝ, q ∈ collarDouble (boundary n X) → q ∈ U →
      clampZeroth (f q) = Φ q.1 := by
    intro q hq hqU
    refine Subtype.ext ?_
    change setZeroth (f q) (max (f q 0) 0) = (Φ q.1).1
    have hf0 : f q 0 = (Φ q.1).1 0 + ε * q.2 - 1 := setZeroth_apply_zero _ _
    rw [hf0, (key q hq hqU).1]
    change setZeroth (setZeroth (Φ q.1).1 _) _ = _
    rw [setZeroth_setZeroth, setZeroth_self]
  have hf : ∀ q : X × ℝ, q ∈ collarDouble (boundary n X) → q ∈ U → f q ∈ V := by
    intro q hq hqU
    refine ⟨?_, ?_⟩
    · have hf0 : f q 0 = (Φ q.1).1 0 + ε * q.2 - 1 := setZeroth_apply_zero _ _
      rw [hf0]
      exact (key q hq hqU).2.2
    · rw [hclamp q hq hqU]
      exact Φ.map_source hqU.1
  have hg : ∀ y ∈ V, g y ∈ collarDouble (boundary n X) ∧ g y ∈ U := by
    rintro y ⟨hy2, hyt⟩
    have hmin : -2 < min (y 0) 0 := lt_min hy2 (by norm_num)
    refine ⟨?_, Φ.map_target hyt, ?_⟩
    · by_cases hy0 : 0 ≤ y 0
      · refine Or.inl ?_
        change |ε * (1 + min (y 0) 0)| = 1
        rw [min_eq_right hy0, add_zero, mul_one]
        rcases hε with rfl | rfl <;> norm_num
      · have hy0' : y 0 < 0 := not_le.1 hy0
        refine Or.inr ⟨(mem_boundary_iff_of_mem_source Φ (Φ.map_target hyt)).2 ?_, ?_⟩
        · rw [Φ.right_inv hyt, clampZeroth_apply_zero, max_eq_right hy0'.le]
        · change |ε * (1 + min (y 0) 0)| ≤ 1
          rw [min_eq_left hy0'.le, abs_mul]
          have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
          rw [hε1, one_mul, abs_le]
          constructor <;> linarith
    · change -1 < ε * (ε * (1 + min (y 0) 0))
      rw [← mul_assoc, hεε, one_mul]
      linarith
  have hgf : ∀ q : X × ℝ, q ∈ collarDouble (boundary n X) → q ∈ U → g (f q) = q := by
    intro q hq hqU
    refine Prod.ext ?_ ?_
    · change Φ.symm (clampZeroth (f q)) = q.1
      rw [hclamp q hq hqU, Φ.left_inv hqU.1]
    · change ε * (1 + min (f q 0) 0) = q.2
      have hf0 : f q 0 = (Φ q.1).1 0 + ε * q.2 - 1 := setZeroth_apply_zero _ _
      rw [hf0]
      exact (key q hq hqU).2.1
  have hfg : ∀ y ∈ V, f (g y) = y := by
    rintro y ⟨-, hyt⟩
    change setZeroth (Φ (Φ.symm (clampZeroth y))).1
      ((Φ (Φ.symm (clampZeroth y))).1 0 + ε * (ε * (1 + min (y 0) 0)) - 1) = y
    rw [Φ.right_inv hyt, clampZeroth_apply_zero, ← mul_assoc, hεε, one_mul]
    change setZeroth (setZeroth y (max (y 0) 0)) _ = y
    rw [setZeroth_setZeroth]
    have : max (y 0) 0 + (1 + min (y 0) 0) - 1 = y 0 := by
      have := max_add_min (y 0) 0
      linarith
    rw [this, setZeroth_self]
  have hΦc : ContinuousOn (fun q : X × ℝ => (Φ q.1).1) U :=
    continuous_subtype_val.comp_continuousOn
      (Φ.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)
  have hfc : ContinuousOn f ({q | q ∈ collarDouble (boundary n X)} ∩ U) := by
    refine ContinuousOn.mono ?_ inter_subset_right
    exact continuous_setZeroth.comp_continuousOn
      (hΦc.prodMk (((h0.comp_continuousOn hΦc).add
        (continuous_const.mul continuous_snd).continuousOn).sub continuousOn_const))
  have hgc : ContinuousOn g V :=
    (Φ.continuousOn_symm.comp continuous_clampZeroth.continuousOn fun y hy => hy.2).prodMk
      (continuous_const.mul (continuous_const.add (h0.min continuous_const))).continuousOn
  refine ⟨subtypeChartTo (p := fun q : X × ℝ => q ∈ collarDouble (boundary n X)) f g U V z₀ hU hV
    hf hg hgf hfg hfc hgc, rfl, rfl, fun _ => rfl, fun y hy => ?_⟩
  have h : (subtypeChartTo (p := fun q : X × ℝ => q ∈ collarDouble (boundary n X)) f g U V z₀ hU
      hV hf hg hgf hfg hfc hgc).symm y = ⟨g y, (hg y hy).1⟩ := dif_pos hy
  rw [h]

/-- **The chart of the double given by a chart with values in `ℝⁿ`.**  Let `Ψ` be a chart of `X`
with values in `ℝⁿ` and `ε = ± 1`.  The points of the double over the domain of `Ψ` at the
heights `s` with `ε s > 0` are the points `(x, ε)`, and `(x, ε) ↦ Ψ x` is a chart of the
double, with the image of `Ψ` and with inverse `y ↦ (Ψ⁻¹ y, ε)`.  (The point `z₀` of the double
serves only as the value of the inverse outside the image.) -/
theorem exists_chart_collarDouble_of_euclidean (hY : Y = boundary n X)
    (Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (z₀ : collarDouble Y) :
    ∃ Θ : OpenPartialHomeomorph (collarDouble Y) (EuclideanSpace ℝ (Fin n)),
      Θ.source = {z | z.1.1 ∈ Ψ.source ∧ 0 < ε * z.1.2} ∧ Θ.target = Ψ.target ∧
        (∀ z, Θ z = Ψ z.1.1) ∧ ∀ y ∈ Θ.target, (Θ.symm y : X × ℝ) = (Ψ.symm y, ε) := by
  subst hY
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let U : Set (X × ℝ) := {q | q.1 ∈ Ψ.source ∧ 0 < ε * q.2}
  have hU : IsOpen U :=
    (Ψ.open_source.preimage continuous_fst).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
  have hg : ∀ y ∈ Ψ.target, (Ψ.symm y, ε) ∈ collarDouble (boundary n X) ∧ (Ψ.symm y, ε) ∈ U :=
    fun y hy => ⟨Or.inl hε1, Ψ.map_target hy, by
      change 0 < ε * ε
      rw [hεε]
      exact one_pos⟩
  have hgf : ∀ q : X × ℝ, q ∈ collarDouble (boundary n X) → q ∈ U → (Ψ.symm (Ψ q.1), ε) = q := by
    rintro q hq ⟨hqs, hq0⟩
    refine Prod.ext (Ψ.left_inv hqs) ?_
    rcases hq with h | ⟨hb, -⟩
    · change ε = q.2
      rcases (abs_eq zero_le_one).1 h with h' | h' <;> rcases hε with rfl | rfl <;>
        rw [h'] at hq0 ⊢ <;> linarith
    · exact absurd hb (notMem_boundary_of_mem_source Ψ hqs)
  have hfc : ContinuousOn (fun q : X × ℝ => Ψ q.1) ({q | q ∈ collarDouble (boundary n X)} ∩ U) :=
    (Ψ.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1).mono inter_subset_right
  have hgc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) => (Ψ.symm y, ε)) Ψ.target :=
    Ψ.continuousOn_symm.prodMk continuousOn_const
  refine ⟨subtypeChartTo (p := fun q : X × ℝ => q ∈ collarDouble (boundary n X)) (fun q => Ψ q.1)
    (fun y => (Ψ.symm y, ε)) U Ψ.target z₀ hU Ψ.open_target (fun q _ hq => Ψ.map_source hq.1) hg
    hgf (fun y hy => Ψ.right_inv hy) hfc hgc, rfl, rfl, fun _ => rfl, fun y hy => ?_⟩
  have h : (subtypeChartTo (p := fun q : X × ℝ => q ∈ collarDouble (boundary n X))
      (fun q => Ψ q.1) (fun y => (Ψ.symm y, ε)) U Ψ.target z₀ hU Ψ.open_target
      (fun q _ hq => Ψ.map_source hq.1) hg hgf (fun y hy => Ψ.right_inv hy) hfc hgc).symm y =
        ⟨(Ψ.symm y, ε), (hg y hy).1⟩ := dif_pos hy
  rw [h]

/-- **The double of a manifold with boundary is locally Euclidean**: if every point of `X` lies
in the domain of a chart with values in the closed half-space, then every point of the double of
`X` along its boundary lies in the domain of a chart with values in `ℝⁿ`. -/
theorem exists_chart_collarDouble (hY : Y = boundary n X)
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace n), x ∈ Φ.source)
    (z : collarDouble Y) :
    ∃ Θ : OpenPartialHomeomorph (collarDouble Y) (EuclideanSpace ℝ (Fin n)), z ∈ Θ.source := by
  have hz := abs_le.1 (abs_snd_le_one z.2)
  obtain ⟨Φ, hΦ⟩ := hX z.1.1
  by_cases h : -1 < z.1.2
  · obtain ⟨Θ, hΘ, -⟩ := exists_chart_collarDouble_of_halfSpace hY Φ (Or.inl rfl) z
    refine ⟨Θ, ?_⟩
    rw [hΘ]
    exact ⟨hΦ, by rwa [one_mul]⟩
  · obtain ⟨Θ, hΘ, -⟩ := exists_chart_collarDouble_of_halfSpace hY Φ (Or.inr rfl) z
    refine ⟨Θ, ?_⟩
    rw [hΘ]
    refine ⟨hΦ, ?_⟩
    have : z.1.2 = -1 := le_antisymm (not_lt.1 h) hz.1
    rw [this]
    norm_num

/-- **The points of the double over a proper submanifold have charts of type (α).**  Let `S` be
a proper `k`-dimensional submanifold of `X`.  The lift of `S` to the double of `X` along its
boundary `Y`, which is `S × {-1, 1} ∪ (S ∩ Y) × [-1, 1]`, has a chart of type (α) of dimension
`k` at each of its points. -/
theorem IsProperSubmanifold.hasFlatChartAt_lift (hY : Y = boundary n X) {k : ℕ} {S : Set X}
    (hS : IsProperSubmanifold n k S) {z : collarDouble Y} (hz : z ∈ CollarDouble.lift Y S) :
    HasFlatChartAt n k (CollarDouble.lift Y S) z := by
  have hz1 := abs_le.1 (abs_snd_le_one z.2)
  rcases hS.2.2 z.1.1 hz with ⟨Ψ, hx, hΨ⟩ | ⟨hk, Φ, hx, -, hΦ⟩
  · -- a chart of type (α): the point lies on one of the two copies of `X`
    have hs : z.1.2 = 1 ∨ z.1.2 = -1 := by
      rcases z.2 with h | ⟨hb, -⟩
      · exact (abs_eq zero_le_one).1 h
      · exact absurd (hY ▸ hb) (notMem_boundary_of_mem_source Ψ hx)
    obtain ⟨Θ, hΘs, -, hΘ, -⟩ := exists_chart_collarDouble_of_euclidean hY Ψ hs z
    refine ⟨Θ, ?_, image_source_inter_eq_of_mem_iff Θ _ _ fun z' hz' => ?_⟩
    · rw [hΘs]
      exact ⟨hx, by rcases hs with h | h <;> rw [h] <;> norm_num⟩
    · rw [hΘs] at hz'
      rw [hΘ z']
      exact mem_iff_of_image_source_inter_eq Ψ hΨ hz'.1
  · -- a chart of type (β): the point lies over the boundary
    have key : ∀ {ε : ℝ}, ε = 1 ∨ ε = -1 → -1 < ε * z.1.2 →
        HasFlatChartAt n k (CollarDouble.lift Y S) z := by
      intro ε hε hεz
      obtain ⟨Θ, hΘs, -, hΘ, -⟩ := exists_chart_collarDouble_of_halfSpace hY Φ hε z
      refine ⟨Θ, ?_, image_source_inter_eq_of_mem_iff Θ _ _ fun z' hz' => ?_⟩
      · rw [hΘs]
        exact ⟨hx, hεz⟩
      · rw [hΘs] at hz'
        rw [hΘ z', setZeroth_mem_coordPlane_iff hk]
        exact mem_iff_of_image_source_inter_eq Φ hΦ hz'.1
    by_cases h : -1 < z.1.2
    · exact key (Or.inl rfl) (by rwa [one_mul])
    · refine key (Or.inr rfl) ?_
      have : z.1.2 = -1 := le_antisymm (not_lt.1 h) hz1.1
      rw [this]
      norm_num

end TopManifold
