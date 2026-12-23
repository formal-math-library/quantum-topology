/-
Homotopy facts about subsets of the standard simplex: the simplex, a horn, the boundary minus a
point, and the boundary inside the simplex minus an interior point.
-/
import Canon.Lemmas.SingularHomology.SphereTopology
import Canon.Lemmas.Topology.SolidSimplex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Pieces of the standard simplex

The boundary of the standard simplex `stdSimplex ℝ (Fin (n + 1))` is the set of its points with
a vanishing barycentric coordinate.  This file collects the homotopy facts about the simplex and
its boundary that the computation of the relative homology of the pair (simplex, boundary)
consumes.

## Main results

* `Metric.exists_homotopyEquiv_sphere_closedBall_diff_zero`: in a real normed space the
  inclusion of the unit sphere in the closed unit ball with the origin removed is a homotopy
  equivalence, with the radial projection as an inverse.
* `Metric.exists_homotopyEquiv_sphere_annulus`: the inclusion of the sphere of radius `1/2` in
  the half-open annulus `1/2 ≤ ‖x‖ < 1` is a homotopy equivalence.
* `Metric.exists_expansion_closedBall`: a deformation of the closed unit ball, fixing the unit
  sphere, that stretches the ball of radius `1/2` onto the whole ball.
* `stdSimplex.contractibleSpace`: the standard simplex is contractible.
* `stdSimplex.contractibleSpace_horn`: the union of the faces of the simplex through the vertex
  `0` is contractible, being star-shaped about that vertex.
* `stdSimplex.contractibleSpace_boundary_diff_singleton`: the boundary of the simplex with one
  point removed is contractible, as a sphere with one point removed is.
* `stdSimplex.exists_homotopyEquiv_boundary_compl_singleton`: for some interior point `b` of the
  simplex, the inclusion of the boundary in the simplex with `b` removed is a homotopy
  equivalence.
-/

open Set Metric

namespace Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space the inclusion of the unit sphere in the closed unit ball with the
origin removed is a homotopy equivalence: the radial projection `y ↦ ‖y‖⁻¹ • y` is an inverse,
and the segments from `‖y‖⁻¹ • y` to `y` stay in the punctured ball. -/
theorem exists_homotopyEquiv_sphere_closedBall_diff_zero :
    ∃ e : ContinuousMap.HomotopyEquiv (sphere (0 : E) 1) ↥(closedBall (0 : E) 1 \ {0}),
      ∀ x, (e x : E) = x := by
  have hn : ∀ y : ↥(closedBall (0 : E) 1 \ {0}), ‖(y : E)‖ ≠ 0 := fun y =>
    norm_ne_zero_iff.2 y.2.2
  have hle : ∀ y : ↥(closedBall (0 : E) 1 \ {0}), ‖(y : E)‖ ≤ 1 := fun y => by
    simpa using y.2.1
  let i : C(sphere (0 : E) 1, ↥(closedBall (0 : E) 1 \ {0})) :=
    ⟨fun x => ⟨x.1, sphere_subset_closedBall x.2, ne_zero_of_mem_unit_sphere x⟩, by fun_prop⟩
  have hrm : ∀ y : ↥(closedBall (0 : E) 1 \ {0}), ‖(y : E)‖⁻¹ • (y : E) ∈ sphere (0 : E) 1 :=
    fun y => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn y)]
  have hrc : Continuous fun y : ↥(closedBall (0 : E) 1 \ {0}) => ‖(y : E)‖⁻¹ • (y : E) :=
    ((continuous_norm.comp continuous_subtype_val).inv₀ hn).smul continuous_subtype_val
  let r : C(↥(closedBall (0 : E) 1 \ {0}), sphere (0 : E) 1) :=
    ⟨fun y => ⟨‖(y : E)‖⁻¹ • (y : E), hrm y⟩, hrc.subtype_mk hrm⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext x
    simp [i, r]
  have hHm : ∀ p : unitInterval × ↥(closedBall (0 : E) 1 \ {0}),
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖) • (p.2 : E) ∈ closedBall (0 : E) 1 \ {0} := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hy0 : 0 < ‖(p.2 : E)‖ := lt_of_le_of_ne (norm_nonneg _) (hn p.2).symm
    have hc : 0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖ := by
      rcases eq_or_lt_of_le h1 with h | h
      · rw [h]
        simp
      · have : 0 < (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖ := div_pos (by linarith) hy0
        linarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc.le, add_mul,
        div_mul_cancel₀ _ (hn p.2)]
      nlinarith [hle p.2]
    · rw [mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hc.ne', p.2.2.2⟩
  have hHc : Continuous fun p : unitInterval × ↥(closedBall (0 : E) 1 \ {0}) =>
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖) • (p.2 : E) :=
    ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        fun p => hn p.2)).smul (continuous_subtype_val.comp continuous_snd)
  let H : C(unitInterval × ↥(closedBall (0 : E) 1 \ {0}), ↥(closedBall (0 : E) 1 \ {0})) :=
    ⟨fun p => ⟨_, hHm p⟩, hHc.subtype_mk hHm⟩
  refine ⟨⟨i, r, ?_, ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩⟩, fun x => rfl⟩
  · rw [hri]
  · apply Subtype.ext
    simp [H, i, r]
  · apply Subtype.ext
    simp [H]

/-- In a real normed space the inclusion of the sphere of radius `1/2` in the half-open annulus
`1/2 ≤ ‖x‖ < 1` is a homotopy equivalence: the radial projection `y ↦ (2 ‖y‖)⁻¹ • y` is an
inverse, and the segments from `(2 ‖y‖)⁻¹ • y` to `y` stay in the annulus. -/
theorem exists_homotopyEquiv_sphere_annulus :
    ∃ e : ContinuousMap.HomotopyEquiv (sphere (0 : E) 2⁻¹) ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1},
      ∀ x, (e x : E) = x := by
  have hge : ∀ y : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, (2 : ℝ)⁻¹ ≤ ‖(y : E)‖ := fun y => y.2.1
  have hlt : ∀ y : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, ‖(y : E)‖ < 1 := fun y => y.2.2
  have hpos : ∀ y : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, 0 < ‖(y : E)‖ := fun y =>
    lt_of_lt_of_le (by norm_num) (hge y)
  have hn : ∀ y : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, 2 * ‖(y : E)‖ ≠ 0 := fun y =>
    (mul_pos two_pos (hpos y)).ne'
  have him : ∀ x : sphere (0 : E) 2⁻¹, (x : E) ∈ {x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1} := fun x => by
    have h := mem_sphere_zero_iff_norm.1 x.2
    refine ⟨h.ge, ?_⟩
    rw [h]
    norm_num
  let i : C(sphere (0 : E) 2⁻¹, ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}) :=
    ⟨fun x => ⟨x.1, him x⟩, continuous_subtype_val.subtype_mk him⟩
  have hrm : ∀ y : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1},
      (2 * ‖(y : E)‖)⁻¹ • (y : E) ∈ sphere (0 : E) 2⁻¹ := fun y => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg
      (mul_pos two_pos (hpos y)).le, mul_inv, mul_assoc, inv_mul_cancel₀ (hpos y).ne', mul_one]
  have hrc : Continuous fun y : ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1} =>
      (2 * ‖(y : E)‖)⁻¹ • (y : E) :=
    ((continuous_const.mul (continuous_norm.comp continuous_subtype_val)).inv₀ hn).smul
      continuous_subtype_val
  let r : C(↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}, sphere (0 : E) 2⁻¹) :=
    ⟨fun y => ⟨(2 * ‖(y : E)‖)⁻¹ • (y : E), hrm y⟩, hrc.subtype_mk hrm⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext x
    have h := mem_sphere_zero_iff_norm.1 x.2
    simp [i, r, h]
  have hHm : ∀ p : unitInterval × ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1},
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / (2 * ‖(p.2 : E)‖)) • (p.2 : E) ∈
        {x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1} := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hy0 := hpos p.2
    have hc : 0 ≤ (p.1 : ℝ) + (1 - (p.1 : ℝ)) / (2 * ‖(p.2 : E)‖) :=
      add_nonneg h0 (div_nonneg (by linarith) (mul_pos two_pos hy0).le)
    have hnorm : ‖((p.1 : ℝ) + (1 - (p.1 : ℝ)) / (2 * ‖(p.2 : E)‖)) • (p.2 : E)‖ =
        (p.1 : ℝ) * ‖(p.2 : E)‖ + (1 - (p.1 : ℝ)) / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc]
      field_simp
    change (2 : ℝ)⁻¹ ≤ ‖_‖ ∧ ‖_‖ < 1
    rw [hnorm]
    have hg := hge p.2
    have hl := hlt p.2
    constructor
    · nlinarith
    · nlinarith
  have hHc : Continuous fun p : unitInterval × ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1} =>
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / (2 * ‖(p.2 : E)‖)) • (p.2 : E) :=
    ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))
        fun p => hn p.2)).smul (continuous_subtype_val.comp continuous_snd)
  let H : C(unitInterval × ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1},
      ↥{x : E | 2⁻¹ ≤ ‖x‖ ∧ ‖x‖ < 1}) :=
    ⟨fun p => ⟨_, hHm p⟩, hHc.subtype_mk hHm⟩
  refine ⟨⟨i, r, ?_, ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩⟩, fun x => rfl⟩
  · rw [hri]
  · apply Subtype.ext
    simp [H, i, r]
  · apply Subtype.ext
    simp [H]

/-- In a real normed space the closed unit ball has a deformation that fixes the unit sphere,
never moves a point of norm at least `1/2` to a point of smaller norm than `1/2`, and at time
one stretches the ball of radius `1/2` onto the whole ball by `x ↦ 2 x` while it pushes the
points of norm at least `1/2` radially onto the unit sphere. -/
theorem exists_expansion_closedBall :
    ∃ γ : C(closedBall (0 : E) 1 × unitInterval, closedBall (0 : E) 1),
      (∀ x, γ (x, 0) = x) ∧
      (∀ (x : closedBall (0 : E) 1) (s : unitInterval), ‖(x : E)‖ = 1 → γ (x, s) = x) ∧
      (∀ (x : closedBall (0 : E) 1) (s : unitInterval), 2⁻¹ ≤ ‖(x : E)‖ →
        2⁻¹ ≤ ‖(γ (x, s) : E)‖) ∧
      (∀ x : closedBall (0 : E) 1, 2⁻¹ ≤ ‖(x : E)‖ → ‖(γ (x, 1) : E)‖ = 1) ∧
      ∀ x y : closedBall (0 : E) 1, (y : E) = (2 : ℝ)⁻¹ • (x : E) → γ (y, 1) = x := by
  have hle : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  have hm : ∀ x : closedBall (0 : E) 1, (0 : ℝ) < max 2⁻¹ ‖(x : E)‖ := fun x =>
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc : ∀ p : closedBall (0 : E) 1 × unitInterval,
      0 ≤ (1 - (p.2 : ℝ)) + (p.2 : ℝ) / max 2⁻¹ ‖(p.1 : E)‖ := fun p =>
    add_nonneg (by linarith [p.2.2.2]) (div_nonneg p.2.2.1 (hm p.1).le)
  have hnorm : ∀ p : closedBall (0 : E) 1 × unitInterval,
      ‖((1 - (p.2 : ℝ)) + (p.2 : ℝ) / max 2⁻¹ ‖(p.1 : E)‖) • (p.1 : E)‖ =
        (1 - (p.2 : ℝ)) * ‖(p.1 : E)‖ + (p.2 : ℝ) * (‖(p.1 : E)‖ / max 2⁻¹ ‖(p.1 : E)‖) := by
    intro p
    rw [norm_smul, Real.norm_of_nonneg (hc p)]
    ring
  have hγm : ∀ p : closedBall (0 : E) 1 × unitInterval,
      ((1 - (p.2 : ℝ)) + (p.2 : ℝ) / max 2⁻¹ ‖(p.1 : E)‖) • (p.1 : E) ∈ closedBall (0 : E) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, hnorm p]
    have h1 : ‖(p.1 : E)‖ / max 2⁻¹ ‖(p.1 : E)‖ ≤ 1 :=
      (div_le_one (hm p.1)).2 (le_max_right _ _)
    have h2 := hle p.1
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    nlinarith
  have hγc : Continuous fun p : closedBall (0 : E) 1 × unitInterval =>
      ((1 - (p.2 : ℝ)) + (p.2 : ℝ) / max 2⁻¹ ‖(p.1 : E)‖) • (p.1 : E) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_snd).div
        (continuous_const.max (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)))
        fun p => (hm p.1).ne')).smul (continuous_subtype_val.comp continuous_fst)
  refine ⟨⟨fun p => ⟨_, hγm p⟩, hγc.subtype_mk hγm⟩, fun x => ?_, fun x s hx => ?_,
    fun x s hx => ?_, fun x hx => ?_, fun x y hxy => ?_⟩
  · apply Subtype.ext
    simp
  · apply Subtype.ext
    change ((1 - (s : ℝ)) + (s : ℝ) / max 2⁻¹ ‖(x : E)‖) • (x : E) = x
    rw [hx, max_eq_right (by norm_num), div_one, sub_add_cancel, one_smul]
  · change (2 : ℝ)⁻¹ ≤ ‖((1 - (s : ℝ)) + (s : ℝ) / max 2⁻¹ ‖(x : E)‖) • (x : E)‖
    rw [hnorm (x, s)]
    change (2 : ℝ)⁻¹ ≤ (1 - (s : ℝ)) * ‖(x : E)‖ + (s : ℝ) * (‖(x : E)‖ / max 2⁻¹ ‖(x : E)‖)
    rw [max_eq_right hx, div_self (lt_of_lt_of_le (by norm_num) hx).ne']
    have h3 := s.2.1
    have h4 := s.2.2
    nlinarith
  · change ‖((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) /
      max 2⁻¹ ‖(x : E)‖) • (x : E)‖ = 1
    rw [hnorm (x, 1)]
    change (1 - ((1 : unitInterval) : ℝ)) * ‖(x : E)‖ +
      ((1 : unitInterval) : ℝ) * (‖(x : E)‖ / max 2⁻¹ ‖(x : E)‖) = 1
    rw [max_eq_right hx, div_self (lt_of_lt_of_le (by norm_num) hx).ne']
    simp
  · apply Subtype.ext
    change ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) /
      max 2⁻¹ ‖(y : E)‖) • (y : E) = x
    have hy : ‖(y : E)‖ ≤ 2⁻¹ := by
      rw [hxy, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have := hle x
      linarith
    rw [max_eq_left hy, hxy, smul_smul]
    simp

end Metric

namespace stdSimplex

/-- The standard simplex is contractible. -/
theorem contractibleSpace (n : ℕ) : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩

/-- The union of the faces of the standard simplex other than the face opposite the vertex `0`,
that is, the set of points with a vanishing coordinate of index `i ≠ 0`, is contractible: it is
star-shaped about the vertex `0`. -/
theorem contractibleSpace_horn (m : ℕ) :
    ContractibleSpace ↥{x : stdSimplex ℝ (Fin (m + 2)) | ∃ i, i ≠ 0 ∧ x.1 i = 0} := by
  let S : Set (Fin (m + 2) → ℝ) := {x | x ∈ stdSimplex ℝ (Fin (m + 2)) ∧ ∃ i, i ≠ 0 ∧ x i = 0}
  have hstar : StarConvex ℝ (Pi.single 0 1 : Fin (m + 2) → ℝ) S := by
    rintro y ⟨hy, i, hi, hyi⟩ a b ha hb hab
    refine ⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ 0) hy ha hb hab, i, hi, ?_⟩
    simp [hyi, Pi.single_eq_of_ne hi]
  have hne : S.Nonempty :=
    ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0, 1, by simp, by simp⟩
  have := hstar.contractibleSpace hne
  have hS : Subtype.val '' {x : stdSimplex ℝ (Fin (m + 2)) | ∃ i, i ≠ 0 ∧ x.1 i = 0} = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  exact ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
    (Homeomorph.setCongr hS)).contractibleSpace

/-- The boundary of the standard simplex with one point removed is contractible: the boundary
is a sphere, and a sphere with one point removed is contractible. -/
theorem contractibleSpace_boundary_diff_singleton (m : ℕ) (c : stdSimplex ℝ (Fin (m + 2)))
    (hc : ∃ i, c.1 i = 0) :
    ContractibleSpace ↥({x : stdSimplex ℝ (Fin (m + 2)) | ∃ i, x.1 i = 0} \ {c}) := by
  obtain ⟨φ, hφc, hφi, hφr, hφb⟩ := SimplexBall.exists_map_closedBall (m + 1)
  have : CompactSpace (stdSimplex ℝ (Fin (m + 2))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hφ : Topology.IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  let v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨φ c, mem_sphere_zero_iff_norm.2 ((hφb c).2 hc)⟩
  have himg : φ '' ({x : stdSimplex ℝ (Fin (m + 2)) | ∃ i, x.1 i = 0} \ {c}) =
      Subtype.val '' ({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
      refine ⟨⟨φ x, mem_sphere_zero_iff_norm.2 ((hφb x).2 hx)⟩, fun h => hxc ?_, rfl⟩
      exact hφi (congrArg Subtype.val (mem_singleton_iff.1 h))
    · rintro ⟨w, hw, rfl⟩
      have hw' : (w : EuclideanSpace ℝ (Fin (m + 1))) ∈ range φ := by
        rw [hφr]
        exact sphere_subset_closedBall w.2
      obtain ⟨x, hx⟩ := hw'
      refine ⟨x, ⟨(hφb x).1 ?_, fun h => hw ?_⟩, hx⟩
      · rw [hx]
        exact mem_sphere_zero_iff_norm.1 w.2
      · apply Subtype.ext
        rw [← hx, mem_singleton_iff.1 h]
  have := contractibleSpace_sphere_compl_singleton v
  exact ((hφ.homeomorphImage _).trans ((Homeomorph.setCongr himg).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm)).contractibleSpace

/-- For some interior point `b` of the standard simplex, the inclusion of the boundary of the
simplex in the simplex with `b` removed is a homotopy equivalence: under a homeomorphism of the
simplex with the closed unit ball that sends `b` to the centre, it is the inclusion of the unit
sphere in the punctured ball. -/
theorem exists_homotopyEquiv_boundary_compl_singleton (m : ℕ) :
    ∃ b : stdSimplex ℝ (Fin (m + 1)), (∀ i, b.1 i ≠ 0) ∧
      ∃ e : ContinuousMap.HomotopyEquiv ↥{x : stdSimplex ℝ (Fin (m + 1)) | ∃ i, x.1 i = 0}
          ↥({b}ᶜ : Set (stdSimplex ℝ (Fin (m + 1)))),
        ∀ x, (e x : stdSimplex ℝ (Fin (m + 1))) = x.1 := by
  obtain ⟨φ, hφc, hφi, hφr, hφb⟩ := SimplexBall.exists_map_closedBall m
  have : CompactSpace (stdSimplex ℝ (Fin (m + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hφ : Topology.IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ range φ := by
    rw [hφr]
    simp
  obtain ⟨b, hb⟩ := h0
  have hbi : ∀ i, b.1 i ≠ 0 := fun i hi => by
    have := (hφb b).2 ⟨i, hi⟩
    rw [hb, norm_zero] at this
    exact zero_ne_one this
  have hA : φ '' {x : stdSimplex ℝ (Fin (m + 1)) | ∃ i, x.1 i = 0} =
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((hφb x).2 hx)
    · intro hy
      have hy' : y ∈ range φ := by
        rw [hφr]
        exact sphere_subset_closedBall hy
      obtain ⟨x, rfl⟩ := hy'
      exact ⟨x, (hφb x).1 (mem_sphere_zero_iff_norm.1 hy), rfl⟩
  have hB : φ '' ({b}ᶜ : Set (stdSimplex ℝ (Fin (m + 1)))) =
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ {0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hφr ▸ mem_range_self x, fun h => hx ?_⟩
      exact hφi ((mem_singleton_iff.1 h).trans hb.symm)
    · rintro ⟨hy, hy0⟩
      rw [← hφr] at hy
      obtain ⟨x, rfl⟩ := hy
      refine ⟨x, fun h => hy0 ?_, rfl⟩
      rw [mem_singleton_iff.1 h, hb]
      exact mem_singleton _
  let eA := (hφ.homeomorphImage {x : stdSimplex ℝ (Fin (m + 1)) | ∃ i, x.1 i = 0}).trans
    (Homeomorph.setCongr hA)
  let eB := (hφ.homeomorphImage ({b}ᶜ : Set (stdSimplex ℝ (Fin (m + 1))))).trans
    (Homeomorph.setCongr hB)
  have heA : ∀ x, (eA x : EuclideanSpace ℝ (Fin m)) = φ x.1 := fun x => rfl
  have heB : ∀ x, (eB x : EuclideanSpace ℝ (Fin m)) = φ x.1 := fun x => rfl
  obtain ⟨e, he⟩ := exists_homotopyEquiv_sphere_closedBall_diff_zero
    (E := EuclideanSpace ℝ (Fin m))
  refine ⟨b, hbi, eA.toHomotopyEquiv.trans (e.trans eB.symm.toHomotopyEquiv), fun x => ?_⟩
  apply hφi
  have h1 : (eA.toHomotopyEquiv.trans (e.trans eB.symm.toHomotopyEquiv)) x =
      eB.symm (e (eA x)) := rfl
  rw [h1, ← heB, Homeomorph.apply_symm_apply, he, heA]

end stdSimplex
