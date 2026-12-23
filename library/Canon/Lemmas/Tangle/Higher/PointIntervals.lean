import Canon.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Bordism.Higher.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The framed point over other intervals

The framed point `HigherTangle.Tang.point` is the point at the origin with the standard intervals
`[-3, -1] ≤ [1, 3]` in the delooping directions and `[-3, -1]` in the others.  This file shows
that the choice of these intervals is harmless: the framed point over any other intervals, with
the origin between the two intervals in each delooping direction, is joined to `Tang.point` by an
edge of the same level of the space of framed tangles.

## Main definitions

* `HigherBord.IntSimplex.segment I₀ I₁`: the smooth family of intervals over the extended
  `1`-simplex that moves the intervals `I₀` to the intervals `I₁`.
* `HigherTangle.TangSimplex.pointOver r I hI`: the family of framed points with intervals `I`.

## Main statements

* `HigherTangle.Tang.exists_edge_point_pointOver`: the edge from `Tang.point` to the framed point
  over other intervals.
-/

open CategoryTheory Simplicial Opposite

open scoped ContDiff

namespace HigherBord

variable {k : ℕ}

/-- A combination `(1 - φ) x₀ + φ x₁` with `0 ≤ φ ≤ 1` is strictly monotone in `(x₀, x₁)`. -/
theorem lerp_lt_lerp {φ x₀ x₁ y₀ y₁ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) (hx : x₀ < y₀)
    (hy : x₁ < y₁) : (1 - φ) * x₀ + φ * x₁ < (1 - φ) * y₀ + φ * y₁ := by
  have e1 : 0 ≤ (1 - φ) * (y₀ - x₀) := mul_nonneg (by linarith) (by linarith)
  rcases eq_or_lt_of_le h0 with h | h
  · subst h
    simpa using hx
  · have e3 : 0 < φ * (y₁ - x₁) := mul_pos h (by linarith)
    nlinarith

/-- The family of intervals over the extended `1`-simplex that moves the intervals `I₀`, at the
vertex `0`, to the intervals `I₁`, at the vertex `1`: the end points are the combinations
`(1 - φ) a₀ + φ a₁` with `φ` a smooth step function of the second barycentric coordinate. -/
noncomputable def IntSimplex.segment (I₀ I₁ : IntSimplex k 0) : IntSimplex k 1 where
  a j s := (1 - Real.smoothTransition (s.1 1)) * I₀.a j (ExtSimplex.vertex 0) +
    Real.smoothTransition (s.1 1) * I₁.a j (ExtSimplex.vertex 0)
  b j s := (1 - Real.smoothTransition (s.1 1)) * I₀.b j (ExtSimplex.vertex 0) +
    Real.smoothTransition (s.1 1) * I₁.b j (ExtSimplex.vertex 0)
  smooth_a j := ⟨fun x => (1 - Real.smoothTransition (x 1)) * I₀.a j (ExtSimplex.vertex 0) +
      Real.smoothTransition (x 1) * I₁.a j (ExtSimplex.vertex 0), by
    have h : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => Real.smoothTransition (x 1) :=
      Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
    exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const), fun _ => rfl⟩
  smooth_b j := ⟨fun x => (1 - Real.smoothTransition (x 1)) * I₀.b j (ExtSimplex.vertex 0) +
      Real.smoothTransition (x 1) * I₁.b j (ExtSimplex.vertex 0), by
    have h : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => Real.smoothTransition (x 1) :=
      Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
    exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_const), fun _ => rfl⟩
  lt j s := lerp_lt_lerp (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    (I₀.lt j (ExtSimplex.vertex 0)) (I₁.lt j (ExtSimplex.vertex 0))
  a_mono i j h s := by
    have h0 := I₀.a_mono i j h (ExtSimplex.vertex 0)
    have h1 := I₁.a_mono i j h (ExtSimplex.vertex 0)
    have hφ0 := Real.smoothTransition.nonneg (s.1 1)
    have hφ1 := Real.smoothTransition.le_one (s.1 1)
    nlinarith
  b_mono i j h s := by
    have h0 := I₀.b_mono i j h (ExtSimplex.vertex 0)
    have h1 := I₁.b_mono i j h (ExtSimplex.vertex 0)
    have hφ0 := Real.smoothTransition.nonneg (s.1 1)
    have hφ1 := Real.smoothTransition.le_one (s.1 1)
    nlinarith

/-- The family `segment I₀ I₁` restricts to `I₀` at the vertex `0`. -/
theorem IntSimplex.segment_spatial_zero (I₀ I₁ : IntSimplex k 0) :
    (IntSimplex.segment I₀ I₁).spatial (fun _ => 0) = I₀ := by
  have h : ∀ s : ExtSimplex 0, (ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s).1 1 = 0 := by
    intro s
    simp [ExtSimplex.map, ExtSimplex.pushforward]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · change (1 - Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s).1 1)) *
      I₀.a j (ExtSimplex.vertex 0) + Real.smoothTransition
        ((ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s).1 1) * I₁.a j (ExtSimplex.vertex 0) = _
    rw [h, Real.smoothTransition.zero, Subsingleton.elim s (ExtSimplex.vertex 0)]
    ring
  · change (1 - Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s).1 1)) *
      I₀.b j (ExtSimplex.vertex 0) + Real.smoothTransition
        ((ExtSimplex.map (fun _ : Fin 1 => (0 : Fin 2)) s).1 1) * I₁.b j (ExtSimplex.vertex 0) = _
    rw [h, Real.smoothTransition.zero, Subsingleton.elim s (ExtSimplex.vertex 0)]
    ring

/-- The family `segment I₀ I₁` restricts to `I₁` at the vertex `1`. -/
theorem IntSimplex.segment_spatial_one (I₀ I₁ : IntSimplex k 0) :
    (IntSimplex.segment I₀ I₁).spatial (fun _ => 1) = I₁ := by
  have h : ∀ s : ExtSimplex 0, (ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s).1 1 = 1 := by
    intro s
    have hs : s.1 0 = 1 := by simpa [Fin.sum_univ_succ] using s.2
    simp [ExtSimplex.map, ExtSimplex.pushforward, hs]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · change (1 - Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s).1 1)) *
      I₀.a j (ExtSimplex.vertex 0) + Real.smoothTransition
        ((ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s).1 1) * I₁.a j (ExtSimplex.vertex 0) = _
    rw [h, Real.smoothTransition.one, Subsingleton.elim s (ExtSimplex.vertex 0)]
    ring
  · change (1 - Real.smoothTransition ((ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s).1 1)) *
      I₀.b j (ExtSimplex.vertex 0) + Real.smoothTransition
        ((ExtSimplex.map (fun _ : Fin 1 => (1 : Fin 2)) s).1 1) * I₁.b j (ExtSimplex.vertex 0) = _
    rw [h, Real.smoothTransition.one, Subsingleton.elim s (ExtSimplex.vertex 0)]
    ring

/-- Right end points that are negative at both ends stay negative along the segment. -/
theorem IntSimplex.segment_b_neg {I₀ I₁ : IntSimplex k 0} {j : Fin (k + 1)}
    (h₀ : I₀.b j (ExtSimplex.vertex 0) < 0) (h₁ : I₁.b j (ExtSimplex.vertex 0) < 0)
    (s : ExtSimplex 1) : (IntSimplex.segment I₀ I₁).b j s < 0 := by
  have h := lerp_lt_lerp (Real.smoothTransition.nonneg (s.1 1))
    (Real.smoothTransition.le_one (s.1 1)) h₀ h₁
  simp only [mul_zero, add_zero] at h
  exact h

/-- Left end points that are positive at both ends stay positive along the segment. -/
theorem IntSimplex.segment_a_pos {I₀ I₁ : IntSimplex k 0} {j : Fin (k + 1)}
    (h₀ : 0 < I₀.a j (ExtSimplex.vertex 0)) (h₁ : 0 < I₁.a j (ExtSimplex.vertex 0))
    (s : ExtSimplex 1) : 0 < (IntSimplex.segment I₀ I₁).a j s := by
  have h := lerp_lt_lerp (Real.smoothTransition.nonneg (s.1 1))
    (Real.smoothTransition.le_one (s.1 1)) h₀ h₁
  simp only [mul_zero, add_zero] at h
  exact h

end HigherBord

namespace HigherTangle

open HigherBord

variable {r e n l m : ℕ} {k : Fin (e + n) → ℕ}

/-- The family of framed points with intervals `I`, none of which contains `0` in the first `e`
directions: the part of the plane `0 × 0 × ℝ^n` in the box spanned by the intervals, in every
fibre, with the constant framing at the base plane.  For the standard intervals this is
`TangSimplex.point`. -/
noncomputable def TangSimplex.pointOver (r : ℕ) (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (hI : ∀ i : Fin (e + n), (i : ℕ) < e → ∀ j s, ¬ ((I i).a j s ≤ 0 ∧ 0 ≤ (I i).b j s)) :
    TangSimplex r e n k l where
  I := I
  M := pointSet r I
  subset_box _ hx := hx.2.2
  isBounded := pointSet_isBounded _
  isClosed := pointSet_isClosed _
  proper := pointSet_proper _
  submersion := pointSet_submersion _
  cut_submersive := pointSet_cut_submersive _ hI
  framing s :=
    Framing.ofEuclidean
      (isSubmanifold := exists_isLocalEquation_fibre_pointSet _ s)
      (toFun := fun _ _ => basePoint r e n)
      (continuous_toFun := continuous_const)
      (map_zero := fun x => (Submodule.range_starProjection _).trans
        ((congrArg Submodule.orthogonal (tangentSpace_fibre_pointSet _ s x.1 x.2)).trans
          orthogonal_ker_fibrePointMap).symm)
      (map_one := fun _ => Submodule.range_starProjection _)
  continuous_framing := continuous_const

/-- The family of framed points only depends on its intervals. -/
theorem TangSimplex.pointOver_congr {I I' : ∀ i : Fin (e + n), IntSimplex (k i) l} (h : I = I')
    (hI : ∀ i : Fin (e + n), (i : ℕ) < e → ∀ j s, ¬ ((I i).a j s ≤ 0 ∧ 0 ≤ (I i).b j s))
    (hI' : ∀ i : Fin (e + n), (i : ℕ) < e → ∀ j s, ¬ ((I' i).a j s ≤ 0 ∧ 0 ≤ (I' i).b j s)) :
    TangSimplex.pointOver r I hI = TangSimplex.pointOver r I' hI' := by
  subst h
  rfl

/-- Pulling back the family of framed points along a map of extended simplices gives the family
of framed points over the pulled back intervals. -/
theorem TangSimplex.pointOver_spatial (f : Fin (m + 1) → Fin (l + 1))
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (hI : ∀ i : Fin (e + n), (i : ℕ) < e → ∀ j s, ¬ ((I i).a j s ≤ 0 ∧ 0 ≤ (I i).b j s)) :
    (TangSimplex.pointOver r I hI).spatial f =
      TangSimplex.pointOver r (fun i => (I i).spatial f)
        fun i hi j s => hI i hi j (ExtSimplex.map f s) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ => rfl

/-- In one of the first `e` directions the level `(1, …, 1, 0, …, 0)` has two intervals: the
index of an interval is the first or the last. -/
theorem cellIndex_eq_zero_or_last {i : Fin (e + n)} (hi : (i : ℕ) < e)
    (j : Fin ((HigherCat.cellIndex (e + n) e i).len + 1)) : j = 0 ∨ j = Fin.last _ := by
  have hlen : (HigherCat.cellIndex (e + n) e i).len = 1 := by simp [HigherCat.cellIndex, hi]
  rcases Nat.lt_or_ge (j : ℕ) 1 with h | h
  · left
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  · right
    have hj := j.2
    exact Fin.ext (by simp only [Fin.val_last]; omega)

/-- At the level `(1, …, 1, 0, …, 0)`, if `0` lies between the two intervals in each of the
first `e` directions then no interval of these directions contains `0`. -/
theorem Tang.not_zero_mem_of_between
    (J : ∀ i : Fin (e + n), IntSimplex (HigherCat.cellIndex (e + n) e i).len l)
    (hJ : ∀ i : Fin (e + n), (i : ℕ) < e →
      ∀ s, (J i).b 0 s < 0 ∧ 0 < (J i).a (Fin.last _) s) :
    ∀ i : Fin (e + n), (i : ℕ) < e → ∀ j s, ¬ ((J i).a j s ≤ 0 ∧ 0 ≤ (J i).b j s) := by
  rintro i hi j s ⟨h1, h2⟩
  rcases cellIndex_eq_zero_or_last hi j with rfl | rfl
  · exact absurd h2 (not_le.2 (hJ i hi s).1)
  · exact absurd h1 (not_le.2 (hJ i hi s).2)

/-- **The choice of the intervals of the framed point is harmless.**  Let `J` be intervals at
the level `(1, …, 1, 0, …, 0)` such that `0` lies between the two intervals in each of the first
`e` directions.  Then the framed point over `J` is joined to `Tang.point` by an edge of this
level of the space of framed tangles: the family of framed points over the intervals moving from
the standard ones to `J`, the point itself staying fixed. -/
theorem Tang.exists_edge_point_pointOver (r e n : ℕ)
    (J : ∀ i : Fin (e + n), IntSimplex (HigherCat.cellIndex (e + n) e i).len 0)
    (hJ : ∀ i : Fin (e + n), (i : ℕ) < e →
      ∀ s, (J i).b 0 s < 0 ∧ 0 < (J i).a (Fin.last _) s) :
    ∃ σ : ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))) _⦋1⦌,
      ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))).map (SimplexCategory.δ 1).op σ =
          Tang.point r e n ∧
        ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))).map (SimplexCategory.δ 0).op σ =
          TangSimplex.pointOver r J (Tang.not_zero_mem_of_between J hJ) := by
  let K : ∀ i : Fin (e + n), IntSimplex (HigherCat.cellIndex (e + n) e i).len 1 := fun i =>
    IntSimplex.segment (standardIntervals _ 0) (J i)
  have hK : ∀ i : Fin (e + n), (i : ℕ) < e →
      ∀ s, (K i).b 0 s < 0 ∧ 0 < (K i).a (Fin.last _) s := by
    intro i hi s
    have hlen : (HigherCat.cellIndex (e + n) e i).len = 1 := by simp [HigherCat.cellIndex, hi]
    refine ⟨IntSimplex.segment_b_neg ?_ (hJ i hi _).1 s,
      IntSimplex.segment_a_pos ?_ (hJ i hi _).2 s⟩
    · simp [standardIntervals]
    · simp [standardIntervals, hlen]
      norm_num
  have h1 : ((SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom : Fin 1 → Fin 2) = fun _ => 0 := by
    funext x
    fin_cases x
    rfl
  have h0 : ((SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom : Fin 1 → Fin 2) = fun _ => 1 := by
    funext x
    fin_cases x
    rfl
  refine ⟨TangSimplex.pointOver r K (Tang.not_zero_mem_of_between K hK), ?_, ?_⟩
  · change TangSimplex.spatial (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom
      (TangSimplex.pointOver r K (Tang.not_zero_mem_of_between K hK)) =
        TangSimplex.pointOver r (fun _ => standardIntervals _ 0)
          fun _ _ j s => not_zero_mem_standardIntervals j s
    rw [TangSimplex.pointOver_spatial]
    refine TangSimplex.pointOver_congr (funext fun i => ?_) _ _
    rw [h1]
    exact IntSimplex.segment_spatial_zero _ _
  · change TangSimplex.spatial (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom
      (TangSimplex.pointOver r K (Tang.not_zero_mem_of_between K hK)) = _
    rw [TangSimplex.pointOver_spatial]
    refine TangSimplex.pointOver_congr (funext fun i => ?_) _ _
    rw [h0]
    exact IntSimplex.segment_spatial_one _ _

end HigherTangle
