/-
Passing a triple point event of a family of tangles, with the parametrisations kept: the earlier
member of the family and the hybrid that has passed the event near the triple point are the two
sides of a triangle of three strands.
-/
import Canon.Lemmas.Tangle.EventTriangle
import Canon.Lemmas.Tangle.LocalChange

/-!
# Passing a triple point event, with parameters

At a triple point event of a smooth family of tangles three branches of the projection pass
through one point of the plane.  `TangleB.IsTripleEvent.exists_isTriplePointMove` compares the
images of the member of the family shortly before the event and of the hybrid that has passed the
event near the point.  Here the two tangles are compared as parametrised curves: they differ by a
local change in three windows of parameters (`TangleB.IsTriangleChange`), the crossings of the
windows being listed by their parameters.

## Main definitions and results

* `TangleB.IsTripleWindows`: a hybrid of the family crosses a rectangle round the triple point in
  three windows, every two of which cross once.
* `TangleB.isTriangleChange_of_isTripleWindows`: the local change from the windows of the member
  and of the hybrid.
* `TangleB.IsTripleEvent.exists_isTripleWindows_of_lt`: the windows near a triple point event.
* `TangleB.IsTripleEvent.exists_isTriangleChange`: passing a triple point event is a change of a
  triangle of three strands.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ} {F : ℝ → TangleB a c} {e : ℝ} {χ : ℝ × ℝ → ℝ}

/-! ### Three plane curves that cross pairwise -/

/-- The mean value theorem for the increment of a differentiable function between two points in
either order. -/
theorem exists_mem_uIcc_sub_eq_mul_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x y : ℝ) :
    ∃ ξ ∈ uIcc x y, f y - f x = (y - x) * deriv f ξ := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨ξ, hξ, h1⟩ :=
      exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    refine ⟨ξ, ?_, ?_⟩
    · rw [uIcc_of_le h.le]
      exact Ioo_subset_Icc_self hξ
    · rw [h1]
      field_simp [sub_ne_zero.2 h.ne']
  · subst h
    exact ⟨x, left_mem_uIcc, by simp⟩
  · obtain ⟨ξ, hξ, h1⟩ :=
      exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    refine ⟨ξ, ?_, ?_⟩
    · rw [uIcc_of_ge h.le]
      exact Ioo_subset_Icc_self hξ
    · rw [h1]
      have h2 : x - y ≠ 0 := sub_ne_zero.2 h.ne'
      field_simp
      ring

/-- The determinant of the increments of two differentiable plane curves is the product of the
increments of the parameters and of the determinant of two velocities, taken at parameters
between the given ones. -/
theorem exists_det2_sub_sub_eq {γ γ' : ℝ → ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (hγ' : Differentiable ℝ γ') (x y x' y' : ℝ) :
    ∃ ξ ∈ uIcc x y, ∃ ξ' ∈ uIcc x' y',
      det2 (γ y - γ x) (γ' y' - γ' x') = (y - x) * (y' - x') * det2 (deriv γ ξ) (deriv γ' ξ') := by
  have h1 : ∀ τ, HasDerivAt (fun τ => det2L (γ y - γ x) (γ' τ))
      (det2L (γ y - γ x) (deriv γ' τ)) τ := fun τ =>
    (det2L (γ y - γ x)).hasFDerivAt.comp_hasDerivAt τ (hγ' τ).hasDerivAt
  obtain ⟨ξ', hξ', e1⟩ := exists_mem_uIcc_sub_eq_mul_deriv
    (f := fun τ => det2L (γ y - γ x) (γ' τ)) (fun τ => (h1 τ).differentiableAt) x' y'
  rw [(h1 ξ').deriv, ← map_sub] at e1
  have h2 : ∀ τ, HasDerivAt (fun τ => det2L.flip (deriv γ' ξ') (γ τ))
      (det2L.flip (deriv γ' ξ') (deriv γ τ)) τ := fun τ =>
    (det2L.flip (deriv γ' ξ')).hasFDerivAt.comp_hasDerivAt τ (hγ τ).hasDerivAt
  obtain ⟨ξ, hξ, e2⟩ := exists_mem_uIcc_sub_eq_mul_deriv
    (f := fun τ => det2L.flip (deriv γ' ξ') (γ τ)) (fun τ => (h2 τ).differentiableAt) x y
  rw [(h2 ξ).deriv, ← map_sub] at e2
  simp only [ContinuousLinearMap.flip_apply, det2L_apply] at e1 e2
  refine ⟨ξ, hξ, ξ', hξ', ?_⟩
  rw [e1, e2]
  ring

/-- Two real numbers that have the sign of a third one have a positive product. -/
theorem mul_pos_of_mul_pos_of_mul_pos {x y D : ℝ} (hx : 0 < x * D) (hy : 0 < y * D) :
    0 < x * y := by
  have hD : D ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : 0 < x * y * D ^ 2 := by nlinarith [mul_pos hx hy]
  exact (mul_pos_iff_of_pos_right (by positivity)).1 h1

/-- Three plane curves cross pairwise, the curves `i` and `j` at the parameters `p i j` and
`p j i`, in three different points, and the determinant of the velocities of two of the curves
has a constant sign on the intervals `I i`.  Then the three arcs between the crossings bound a
triangle: the three corners turn the same way. -/
theorem triangle_turn {γ : Fin 3 → ℝ → ℝ × ℝ} (hγ : ∀ i, Differentiable ℝ (γ i))
    {I : Fin 3 → Set ℝ} (hI : ∀ i, (I i).OrdConnected) {p D : Fin 3 → Fin 3 → ℝ}
    (hp : ∀ i j, i ≠ j → p i j ∈ I i) (hcross : ∀ i j, i ≠ j → γ i (p i j) = γ j (p j i))
    (hne : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → p i j ≠ p i m)
    (hdet : ∀ i j, i < j → ∀ τ ∈ I i, ∀ τ' ∈ I j,
      0 < det2 (deriv (γ i) τ) (deriv (γ j) τ') * D i j) :
    0 < ((p 0 2 - p 0 1) * (p 1 2 - p 1 0) * det2 (deriv (γ 0) (p 0 1)) (deriv (γ 1) (p 1 0))) *
        ((p 0 2 - p 0 1) * (p 2 1 - p 2 0) *
          det2 (deriv (γ 0) (p 0 2)) (deriv (γ 2) (p 2 0))) ∧
      0 < ((p 0 2 - p 0 1) * (p 1 2 - p 1 0) *
          det2 (deriv (γ 0) (p 0 1)) (deriv (γ 1) (p 1 0))) *
        ((p 1 2 - p 1 0) * (p 2 1 - p 2 0) *
          det2 (deriv (γ 1) (p 1 2)) (deriv (γ 2) (p 2 1))) := by
  have ha0 : p 0 2 - p 0 1 ≠ 0 :=
    sub_ne_zero.2 (hne 0 2 1 (by decide) (by decide) (by decide))
  have hb0 : p 1 2 - p 1 0 ≠ 0 :=
    sub_ne_zero.2 (hne 1 2 0 (by decide) (by decide) (by decide))
  have hc0 : p 2 1 - p 2 0 ≠ 0 :=
    sub_ne_zero.2 (hne 2 1 0 (by decide) (by decide) (by decide))
  have hsub : ∀ i j m, i ≠ j → i ≠ m → uIcc (p i j) (p i m) ⊆ I i := fun i j m hij him =>
    (hI i).uIcc_subset (hp i j hij) (hp i m him)
  -- the three chords of the triangle
  have hΔ : (γ 0 (p 0 2) - γ 0 (p 0 1)) + (γ 2 (p 2 1) - γ 2 (p 2 0)) =
      γ 1 (p 1 2) - γ 1 (p 1 0) := by
    rw [hcross 0 2 (by decide), hcross 0 1 (by decide), hcross 1 2 (by decide)]
    abel
  obtain ⟨ξ, hξ, ξ', hξ', h01⟩ :=
    exists_det2_sub_sub_eq (hγ 0) (hγ 1) (p 0 1) (p 0 2) (p 1 0) (p 1 2)
  obtain ⟨η, hη, η', hη', h02⟩ :=
    exists_det2_sub_sub_eq (hγ 0) (hγ 2) (p 0 1) (p 0 2) (p 2 0) (p 2 1)
  obtain ⟨ζ, hζ, ζ', hζ', h12⟩ :=
    exists_det2_sub_sub_eq (hγ 1) (hγ 2) (p 1 0) (p 1 2) (p 2 0) (p 2 1)
  have r1 : det2 (γ 0 (p 0 2) - γ 0 (p 0 1)) (γ 1 (p 1 2) - γ 1 (p 1 0)) =
      det2 (γ 0 (p 0 2) - γ 0 (p 0 1)) (γ 2 (p 2 1) - γ 2 (p 2 0)) := by
    rw [← hΔ]
    simp only [det2, Prod.fst_add, Prod.snd_add]
    ring
  have r2 : det2 (γ 1 (p 1 2) - γ 1 (p 1 0)) (γ 2 (p 2 1) - γ 2 (p 2 0)) =
      det2 (γ 0 (p 0 2) - γ 0 (p 0 1)) (γ 2 (p 2 1) - γ 2 (p 2 0)) := by
    rw [← hΔ]
    simp only [det2, Prod.fst_add, Prod.snd_add]
    ring
  rw [h01, h02] at r1
  rw [h12, h02] at r2
  -- the signs
  have s01 := mul_pos_of_mul_pos_of_mul_pos
    (hdet 0 1 (by decide) ξ (hsub 0 1 2 (by decide) (by decide) hξ) ξ'
      (hsub 1 0 2 (by decide) (by decide) hξ'))
    (hdet 0 1 (by decide) (p 0 1) (hp 0 1 (by decide)) (p 1 0) (hp 1 0 (by decide)))
  have s02 := mul_pos_of_mul_pos_of_mul_pos
    (hdet 0 2 (by decide) η (hsub 0 1 2 (by decide) (by decide) hη) η'
      (hsub 2 0 1 (by decide) (by decide) hη'))
    (hdet 0 2 (by decide) (p 0 2) (hp 0 2 (by decide)) (p 2 0) (hp 2 0 (by decide)))
  have s12 := mul_pos_of_mul_pos_of_mul_pos
    (hdet 1 2 (by decide) ζ (hsub 1 0 2 (by decide) (by decide) hζ) ζ'
      (hsub 2 0 1 (by decide) (by decide) hζ'))
    (hdet 1 2 (by decide) (p 1 2) (hp 1 2 (by decide)) (p 2 1) (hp 2 1 (by decide)))
  generalize det2 (deriv (γ 0) ξ) (deriv (γ 1) ξ') = E01 at r1 s01
  generalize det2 (deriv (γ 0) η) (deriv (γ 2) η') = E02 at r1 r2 s02
  generalize det2 (deriv (γ 1) ζ) (deriv (γ 2) ζ') = E12 at r2 s12
  generalize det2 (deriv (γ 0) (p 0 1)) (deriv (γ 1) (p 1 0)) = G01 at s01 ⊢
  generalize det2 (deriv (γ 0) (p 0 2)) (deriv (γ 2) (p 2 0)) = G02 at s02 ⊢
  generalize det2 (deriv (γ 1) (p 1 2)) (deriv (γ 2) (p 2 1)) = G12 at s12 ⊢
  generalize p 0 2 - p 0 1 = a at ha0 r1 r2 ⊢
  generalize p 1 2 - p 1 0 = b at hb0 r1 r2 ⊢
  generalize p 2 1 - p 2 0 = c at hc0 r1 r2 ⊢
  have k1 : b * E01 = c * E02 := mul_left_cancel₀ ha0 (by linarith)
  have k2 : b * E12 = a * E02 := mul_left_cancel₀ hc0 (by linarith)
  have hE01 : E01 ≠ 0 := by
    rintro rfl
    simp at s01
  have hE02 : E02 ≠ 0 := by
    rintro rfl
    simp at s02
  have hE12 : E12 ≠ 0 := by
    rintro rfl
    simp at s12
  constructor
  · have h1 : (a * b * G01) * (a * c * G02) * (E01 * E02) ^ 2 =
        a ^ 2 * (c * E02) ^ 2 * ((E01 * G01) * (E02 * G02)) := by
      calc (a * b * G01) * (a * c * G02) * (E01 * E02) ^ 2
          = a ^ 2 * (b * E01) * (c * E02) * ((E01 * G01) * (E02 * G02)) := by ring
        _ = a ^ 2 * (c * E02) ^ 2 * ((E01 * G01) * (E02 * G02)) := by rw [k1]; ring
    have h2 : 0 < a ^ 2 * (c * E02) ^ 2 * ((E01 * G01) * (E02 * G02)) := by
      have := mul_pos s01 s02
      positivity
    rw [← h1] at h2
    exact (mul_pos_iff_of_pos_right (by positivity)).1 h2
  · have h1 : (a * b * G01) * (b * c * G12) * (E01 * E12) ^ 2 =
        (a * c * E02) ^ 2 * ((E01 * G01) * (E12 * G12)) := by
      calc (a * b * G01) * (b * c * G12) * (E01 * E12) ^ 2
          = a * c * ((b * E01) * (b * E12)) * ((E01 * G01) * (E12 * G12)) := by ring
        _ = (a * c * E02) ^ 2 * ((E01 * G01) * (E12 * G12)) := by rw [k1, k2]; ring
    have h2 : 0 < (a * c * E02) ^ 2 * ((E01 * G01) * (E12 * G12)) := by
      have := mul_pos s01 s12
      positivity
    rw [← h1] at h2
    exact (mul_pos_iff_of_pos_right (by positivity)).1 h2

/-! ### Three windows of a hybrid -/

/-- The hybrid of the family `F` for the cut-off function `χ` and the pair of times `q` crosses
the rectangle with corners `lo`, `hi` round the point `x₀` along three windows.  The branches
`k l` are listed from front to back; the window of the branch `k l` is the interval from `τm l`
to `τp l` inside the interval of radius `w` round the parameter `t l`; `P l l'` is the parameter
on the branch `k l` of its crossing with the branch `k l'` at the time `q.2`.  The conditions, in
the order of the fields: the intervals of radius `w` lie in the parameter sets and are short; on
each of them the projection of the hybrid curve is injective, and it lies over the closed
rectangle exactly on the window, over the open rectangle inside the window and not at its ends;
the cut-off function vanishes at the points of `F e` whose parameters give points of the hybrid
outside the open rectangle; all parameters over the rectangle lie in the intervals; the branches
are ordered by depth; the parameters at which `F e` is near `x₀` give points of the hybrid over
the open rectangle, where the hybrid follows the family at the time `q.2`; the hybrid has no
double point on two of the intervals at a parameter whose point of `F e` is not near `x₀`; every
two branches of the family at the time `q.2` meet exactly once over the intervals, at parameters
at which `F e` is near `x₀`; and the determinant of the velocities of two branches at the time
`q.2` has on the intervals the sign that it has at the triple point. -/
structure IsTripleWindows (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ)
    (k : Fin 3 → Fin a ⊕ Fin c) (t : Fin 3 → ℝ) (w : ℝ) (x₀ : ℝ × ℝ) (ρ : ℝ) (lo hi : ℝ × ℝ)
    (q : ℝ × ℝ) (τm τp : Fin 3 → ℝ) (P : Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The intervals round the parameters of the triple point lie in the parameter sets. -/
  dom : ∀ l, Icc (t l - w) (t l + w) ⊆ familyDomain (k l)
  /-- The intervals are shorter than the period. -/
  le : w ≤ 1 / 4
  /-- The projections of the hybrid curves are injective on the intervals. -/
  injOn : ∀ l, InjOn (fun τ => proj (hybridCurve F e χ (k l) q τ)) (Icc (t l - w) (t l + w))
  /-- The windows lie inside the intervals. -/
  lt_lo : ∀ l, t l - w < τm l
  /-- The windows are nondegenerate. -/
  lo_lt_hi : ∀ l, τm l < τp l
  /-- The windows lie inside the intervals. -/
  hi_lt : ∀ l, τp l < t l + w
  /-- A hybrid curve lies over the rectangle exactly on its window. -/
  mem_rect_iff : ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w),
    proj (hybridCurve F e χ (k l) q τ) ∈ rect lo hi ↔ τ ∈ Icc (τm l) (τp l)
  /-- Inside its window a hybrid curve lies over the open rectangle. -/
  mem_openRect : ∀ l, ∀ τ ∈ Ioo (τm l) (τp l),
    proj (hybridCurve F e χ (k l) q τ) ∈ openRect lo hi
  /-- The lower end of a window does not lie over the open rectangle. -/
  lo_notMem : ∀ l, proj (hybridCurve F e χ (k l) q (τm l)) ∉ openRect lo hi
  /-- The upper end of a window does not lie over the open rectangle. -/
  hi_notMem : ∀ l, proj (hybridCurve F e χ (k l) q (τp l)) ∉ openRect lo hi
  /-- The cut-off function vanishes where the hybrid is not over the open rectangle. -/
  out : ∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' q τ') ∉ openRect lo hi →
    χ (projCurve F k' e τ') = 0
  /-- All parameters over the rectangle lie in the intervals. -/
  loc : ∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' q τ') ∈ rect lo hi →
    ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t l| < w
  /-- The branches are ordered by depth. -/
  depth : ∀ l l', l < l' → ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
    (hybridCurve F e χ (k l) q τ).2.1 < (hybridCurve F e χ (k l') q τ').2.1
  /-- Parameters at which `F e` is near the point give points over the open rectangle. -/
  near : ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w), projCurve F (k l) e τ ∈ Metric.ball x₀ ρ →
    proj (hybridCurve F e χ (k l) q τ) ∈ openRect lo hi
  /-- Where `F e` is near the point the hybrid follows the family at the second time. -/
  eq_snd : ∀ k' τ, projCurve F k' e τ ∈ Metric.ball x₀ ρ →
    hybridCurve F e χ k' q τ = familyCurve F k' q.2 τ
  /-- The hybrid has no double point at a parameter at which `F e` is not near the point. -/
  excl : ∀ l l', l ≠ l' → ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
    (projCurve F (k l) e τ ∉ Metric.ball x₀ ρ ∨ projCurve F (k l') e τ' ∉ Metric.ball x₀ ρ) →
    proj (hybridCurve F e χ (k l) q τ) ≠ proj (hybridCurve F e χ (k l') q τ')
  /-- The parameters of the crossings lie in the intervals. -/
  cross_mem : ∀ l l', l ≠ l' → P l l' ∈ Icc (t l - w) (t l + w)
  /-- At the parameters of the crossings `F e` is near the point. -/
  cross_near : ∀ l l', l ≠ l' → projCurve F (k l) e (P l l') ∈ Metric.ball x₀ ρ
  /-- Two branches of the family at the second time cross at the listed parameters. -/
  cross_eq : ∀ l l', l ≠ l' → projCurve F (k l) q.2 (P l l') = projCurve F (k l') q.2 (P l' l)
  /-- Two branches of the family at the second time cross nowhere else over the intervals. -/
  cross_unique : ∀ l l', l ≠ l' → ∀ τ ∈ Icc (t l - w) (t l + w),
    ∀ τ' ∈ Icc (t l' - w) (t l' + w), projCurve F (k l) q.2 τ = projCurve F (k l') q.2 τ' →
    τ = P l l' ∧ τ' = P l' l
  /-- The determinant of the velocities of two branches has a constant sign. -/
  det : ∀ l l', l ≠ l' → ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
    0 < det2 (deriv (projCurve F (k l) q.2) τ) (deriv (projCurve F (k l') q.2) τ') *
      det2 (deriv (projCurve F (k l) e) (t l)) (deriv (projCurve F (k l') e) (t l'))

/-- The curves of a hybrid tangle are the hybrid curves. -/
theorem IsHybrid.curve_eq {q : ℝ × ℝ} {T : TangleB a c} (hT : IsHybrid F e χ q T)
    (y : Fin a ⊕ Fin c) : T.curve y = hybridCurve F e χ y q := by
  cases y with
  | inl i => exact funext (hT.2.2.1 i)
  | inr j => exact funext (hT.2.2.2 j)

/-- A hybrid curve takes the same value at two parameters of one point of the component. -/
theorem hybridCurve_eq_of_sameParam (F : ℝ → TangleB a c) (e : ℝ) (χ : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
    {y : Fin a ⊕ Fin c} {σ τ : ℝ} (h : SameParam y σ τ) :
    hybridCurve F e χ y q σ = hybridCurve F e χ y q τ := by
  cases y with
  | inl i =>
    have h1 : σ = τ := h
    rw [h1]
  | inr j =>
    obtain ⟨z, hz⟩ := h
    have h1 : σ = τ + z := by linarith
    rw [h1, hybridCurve_inr_add_int]

namespace IsTripleWindows

variable {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ} {w ρ : ℝ} {x₀ lo hi : ℝ × ℝ} {q : ℝ × ℝ}
  {τm τp : Fin 3 → ℝ} {P : Fin 3 → Fin 3 → ℝ}

/-- A window lies in the interval round the parameter of the triple point. -/
theorem Icc_subset (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) (l : Fin 3) :
    Icc (τm l) (τp l) ⊆ Icc (t l - w) (t l + w) := fun τ hτ =>
  ⟨by linarith [hτ.1, hW.lt_lo l], by linarith [hτ.2, hW.hi_lt l]⟩

/-- A parameter of the hybrid over the rectangle gives a point of one of the windows. -/
theorem exists_sameParam_of_mem_rect (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P)
    {y : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hmem : proj (hybridCurve F e χ y q τ) ∈ rect lo hi) :
    ∃ l, y = k l ∧ ∃ σ ∈ Icc (τm l) (τp l), SameParam y σ τ := by
  obtain ⟨l, hl, m, hm, hlt⟩ := hW.loc y τ hτ hmem
  have hsp : SameParam y (τ - m) τ := by
    cases y with
    | inl i =>
      have hm0 : m = 0 := hm rfl
      show τ - m = τ
      simp [hm0]
    | inr j => exact ⟨-m, by push_cast; ring⟩
  have h2 : τ - m ∈ Icc (t l - w) (t l + w) := by
    rw [abs_lt] at hlt
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  refine ⟨l, hl, τ - m, (hW.mem_rect_iff l _ h2).1 ?_, hsp⟩
  rw [← hl, hybridCurve_eq_of_sameParam F e χ q hsp]
  exact hmem

/-- A parameter of the hybrid over the open rectangle gives an interior point of one of the
windows. -/
theorem exists_inWindow_of_mem_openRect
    (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) {y : Fin a ⊕ Fin c} {τ : ℝ}
    (hτ : τ ∈ familyDomain y) (hmem : proj (hybridCurve F e χ y q τ) ∈ openRect lo hi) :
    ∃ l, k l = y ∧ InWindow y (τm l) (τp l) τ := by
  obtain ⟨l, hl, σ, hσ, hsp⟩ :=
    hW.exists_sameParam_of_mem_rect hτ (openRect_subset_rect _ _ hmem)
  have h1 := hybridCurve_eq_of_sameParam F e χ q hsp
  refine ⟨l, hl.symm, σ, ⟨lt_of_le_of_ne hσ.1 ?_, lt_of_le_of_ne hσ.2 ?_⟩, hsp⟩
  · rintro rfl
    apply hW.lo_notMem l
    rw [← hl, h1]
    exact hmem
  · rintro rfl
    apply hW.hi_notMem l
    rw [← hl, h1]
    exact hmem

/-- Two different branches of the hybrid cross over the intervals only at the listed
parameters. -/
theorem eq_of_proj_eq (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) {l l' : Fin 3}
    (hll : l ≠ l') {τ τ' : ℝ} (hτ : τ ∈ Icc (t l - w) (t l + w))
    (hτ' : τ' ∈ Icc (t l' - w) (t l' + w))
    (h : proj (hybridCurve F e χ (k l) q τ) = proj (hybridCurve F e χ (k l') q τ')) :
    τ = P l l' ∧ τ' = P l' l := by
  by_cases hb : projCurve F (k l) e τ ∉ Metric.ball x₀ ρ ∨
      projCurve F (k l') e τ' ∉ Metric.ball x₀ ρ
  · exact absurd h (hW.excl l l' hll τ hτ τ' hτ' hb)
  · push Not at hb
    rw [hW.eq_snd _ _ hb.1, hW.eq_snd _ _ hb.2] at h
    exact hW.cross_unique l l' hll τ hτ τ' hτ' h

/-- Two different branches of the hybrid cross at the listed parameters. -/
theorem proj_eq (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) {l l' : Fin 3}
    (hll : l ≠ l') :
    proj (hybridCurve F e χ (k l) q (P l l')) = proj (hybridCurve F e χ (k l') q (P l' l)) := by
  rw [hW.eq_snd _ _ (hW.cross_near l l' hll), hW.eq_snd _ _ (hW.cross_near l' l hll.symm)]
  exact hW.cross_eq l l' hll

/-- The parameters of the crossings lie inside the windows. -/
theorem cross_mem_Ioo (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) {l l' : Fin 3}
    (hll : l ≠ l') : P l l' ∈ Ioo (τm l) (τp l) := by
  have h1 := hW.near l _ (hW.cross_mem l l' hll) (hW.cross_near l l' hll)
  have h2 := (hW.mem_rect_iff l _ (hW.cross_mem l l' hll)).1 (openRect_subset_rect _ _ h1)
  refine ⟨lt_of_le_of_ne h2.1 fun h3 => hW.lo_notMem l ?_,
    lt_of_le_of_ne h2.2 fun h3 => hW.hi_notMem l ?_⟩
  · rw [h3]
    exact h1
  · rw [← h3]
    exact h1

/-- No point of a window of the hybrid lies over or under a point outside the open windows. -/
theorem separated (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) {T : TangleB a c}
    (hT : IsHybrid F e χ q T) (j : Fin 3) {σ : ℝ} (hσ : σ ∈ Icc (τm j) (τp j))
    (y : Fin a ⊕ Fin c) {τ : ℝ} (hτ : τ ∈ familyDomain y)
    (hout : ∀ j', k j' = y → ¬ InWindow y (τm j') (τp j') τ)
    (hne : T.curve (k j) σ ≠ T.curve y τ) : proj (T.curve (k j) σ) ≠ proj (T.curve y τ) := by
  rw [hT.curve_eq, hT.curve_eq] at hne ⊢
  intro heq
  have hσW := hW.Icc_subset j hσ
  have hσrect : proj (hybridCurve F e χ (k j) q σ) ∈ rect lo hi :=
    (hW.mem_rect_iff j σ hσW).2 hσ
  obtain ⟨l, hl, σ', hσ', hsp⟩ :=
    hW.exists_sameParam_of_mem_rect hτ (by rw [← heq]; exact hσrect)
  have h1 := hybridCurve_eq_of_sameParam F e χ q hsp
  subst hl
  have hσ'W := hW.Icc_subset l hσ'
  rw [← h1] at heq hne
  by_cases hjl : j = l
  · subst hjl
    exact hne (by rw [hW.injOn j hσW hσ'W heq])
  · obtain ⟨-, h2⟩ := hW.eq_of_proj_eq hjl hσW hσ'W heq
    have h3 := hW.cross_mem_Ioo (Ne.symm hjl)
    rw [← h2] at h3
    exact hout l rfl ⟨σ', h3, hsp⟩

/-- Two windows of one component have no common point. -/
theorem not_sameParam (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) {j j' : Fin 3}
    (hjj : j ≠ j') (hk : k j = k j') {σ τ : ℝ} (hσ : σ ∈ Icc (τm j) (τp j))
    (hτ : τ ∈ Icc (τm j') (τp j')) : ¬ SameParam (k j) σ τ := by
  intro hsp
  have h1 := hybridCurve_eq_of_sameParam F e χ q hsp
  rcases lt_or_gt_of_ne hjj with hlt | hlt
  · have h2 := hW.depth j j' hlt σ (hW.Icc_subset j hσ) τ (hW.Icc_subset j' hτ)
    rw [← hk, h1] at h2
    exact lt_irrefl _ h2
  · have h2 := hW.depth j' j hlt τ (hW.Icc_subset j' hτ) σ (hW.Icc_subset j hσ)
    rw [← hk, h1] at h2
    exact lt_irrefl _ h2

/-- A window of an arc lies between its end points, a window of a closed component is shorter
than the period. -/
theorem window_mem (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P) (j : Fin 3) :
    Sum.elim (fun _ => 0 < τm j ∧ τp j < 1) (fun _ => τp j - τm j < 1) (k j) := by
  have h1 := hW.lt_lo j
  have h2 := hW.lo_lt_hi j
  have h3 := hW.hi_lt j
  have h4 := hW.le
  have hd := hW.dom j
  rcases hk : k j with i | i
  · rw [hk] at hd
    have h5 : t j - w ∈ Icc (0 : ℝ) 1 := hd (left_mem_Icc.2 (by linarith))
    have h6 : t j + w ∈ Icc (0 : ℝ) 1 := hd (right_mem_Icc.2 (by linarith))
    exact ⟨by linarith [h5.1], by linarith [h6.2]⟩
  · show τp j - τm j < 1
    linarith

/-- At a crossing the projected velocity of the hybrid is that of the family at the second
time. -/
theorem proj_deriv_cross (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi q τm τp P)
    {T : TangleB a c} (hT : IsHybrid F e χ q T) {l l' : Fin 3} (hll : l ≠ l') :
    proj (deriv (T.curve (k l)) (P l l')) = deriv (projCurve F (k l) q.2) (P l l') := by
  rw [hT.curve_eq, deriv_projCurve]
  congr 1
  apply Filter.EventuallyEq.deriv_eq
  have h1 : ∀ᶠ τ in 𝓝 (P l l'), projCurve F (k l) e τ ∈ Metric.ball x₀ ρ :=
    (continuous_projCurve F (k l) e).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (hW.cross_near l l' hll))
  exact h1.mono fun τ hτ => hW.eq_snd _ _ hτ

end IsTripleWindows

/-- **The change of a triangle from three windows.**  If a member of a smooth family and a hybrid
with the same first time cross a rectangle along three windows each, every two of which cross
once, and on each branch the two crossings are met in opposite orders in the two tangles, then
the two tangles are the two sides of a triangle of three strands. -/
theorem isTriangleChange_of_isTripleWindows (hF : IsSmoothFamily F)
    {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ} {w ρ s u : ℝ} {x₀ lo hi : ℝ × ℝ}
    {τm τp τm' τp' : Fin 3 → ℝ} {P P' : Fin 3 → Fin 3 → ℝ} {H : TangleB a c}
    (hH : IsHybrid F e χ (s, u) H) (hg : (F s).HasGenericProjection)
    (hg' : H.HasGenericProjection)
    (hW : IsTripleWindows F e χ k t w x₀ ρ lo hi (s, s) τm τp P)
    (hW' : IsTripleWindows F e χ k t w x₀ ρ lo hi (s, u) τm' τp' P')
    (hflip : ∀ l l' l'', l ≠ l' → l ≠ l'' → l' ≠ l'' →
      (P l l' - P l l'') * (P' l l' - P' l l'') < 0) :
    IsTriangleChange (F s) H k τm τp P P' := by
  have hS : IsHybrid F e χ (s, s) (F s) := isHybrid_diag hF e χ s
  -- the windows of the two tangles have the same ends
  have hends := fun l => window_ends_eq (hW.lo_lt_hi l) (hW'.lo_lt_hi l)
    (W := Icc (t l - w) (t l + w)) (hW.Icc_subset l (left_mem_Icc.2 (hW.lo_lt_hi l).le))
    (hW.Icc_subset l (right_mem_Icc.2 (hW.lo_lt_hi l).le))
    ⟨(hW.mem_rect_iff l _ (hW.Icc_subset l (left_mem_Icc.2 (hW.lo_lt_hi l).le))).2
      (left_mem_Icc.2 (hW.lo_lt_hi l).le), hW.lo_notMem l⟩
    ⟨(hW.mem_rect_iff l _ (hW.Icc_subset l (right_mem_Icc.2 (hW.lo_lt_hi l).le))).2
      (right_mem_Icc.2 (hW.lo_lt_hi l).le), hW.hi_notMem l⟩
    (hW'.mem_rect_iff l) (hW'.mem_openRect l)
    (fun τ hτ hnot => hW.out (k l) τ (hW.dom l hτ) hnot)
  have hτm : τm' = τm := funext fun l => (hends l).1
  have hτp : τp' = τp := funext fun l => (hends l).2.1
  subst hτm hτp
  have hcF : ∀ y, (F s).curve y = hybridCurve F e χ y (s, s) := hS.curve_eq
  have hcH : ∀ y, H.curve y = hybridCurve F e χ y (s, u) := hH.curve_eq
  have hne : ∀ i j m, i ≠ j → i ≠ m → j ≠ m → P i j ≠ P i m := fun i j m hij him hjm h0 => by
    have h1 := hflip i j m hij him hjm
    rw [h0, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1
  have hturn := triangle_turn (γ := fun i => projCurve F (k i) s)
    (I := fun i => Icc (t i - w) (t i + w)) (p := P)
    (D := fun i j => det2 (deriv (projCurve F (k i) e) (t i)) (deriv (projCurve F (k j) e) (t j)))
    (fun i => projL.differentiable.comp (differentiable_familyCurve F (k i) s))
    (fun i => ordConnected_Icc) hW.cross_mem hW.cross_eq hne
    (fun i j hij => hW.det i j hij.ne)
  have hd : ∀ i τ, proj (deriv ((F s).curve (k i)) τ) = deriv (projCurve F (k i) s) τ :=
    fun i τ => by
      have e : (F s).curve (k i) = familyCurve F (k i) s := by
        cases k i <;> rfl
      rw [e, deriv_projCurve]
  exact
    { base :=
        { width_eq := hH.1.trans (hF.width_eq s e).symm
          height_eq := hH.2.1.trans (hF.height_eq s e).symm
          generic := hg
          generic' := hg'
          lt := hW.lo_lt_hi
          mem := hW.window_mem
          disjoint := fun j j' hjj hk σ hσ τ hτ => hW.not_sameParam hjj hk hσ hτ
          curve_eq := fun y τ hτ hout => by
            rw [hcH, hcF]
            have h1 : proj (hybridCurve F e χ y (s, s) τ) ∉ openRect lo hi := fun hmem => by
              obtain ⟨l, hl, hin⟩ := hW.exists_inWindow_of_mem_openRect hτ hmem
              exact hout l hl hin
            have h0 := hW.out y τ hτ h1
            rw [hybridCurve_of_eq_zero h0, hybridCurve_of_eq_zero h0]
          separated := fun j σ hσ y τ hτ hout hne' => hW.separated hS j hσ y hτ hout hne'
          separated' := fun j σ hσ y τ hτ hout hne' => hW'.separated hH j hσ y hτ hout hne' }
      injOn := fun j => by
        rw [hcF]
        exact (hW.injOn j).mono (hW.Icc_subset j)
      injOn' := fun j => by
        rw [hcH]
        exact (hW'.injOn j).mono (hW'.Icc_subset j)
      mem := fun i j hij => hW.cross_mem_Ioo hij
      mem' := fun i j hij => hW'.cross_mem_Ioo hij
      proj_eq := fun i j hij => by
        rw [hcF, hcF]
        exact hW.proj_eq hij
      proj_eq' := fun i j hij => by
        rw [hcH, hcH]
        exact hW'.proj_eq hij
      unique := fun i j hij σ hσ τ hτ h => by
        rw [hcF, hcF] at h
        exact hW.eq_of_proj_eq hij (hW.Icc_subset i hσ) (hW.Icc_subset j hτ) h
      unique' := fun i j hij σ hσ τ hτ h => by
        rw [hcH, hcH] at h
        exact hW'.eq_of_proj_eq hij (hW'.Icc_subset i hσ) (hW'.Icc_subset j hτ) h
      front := fun i j hij => by
        rw [hcF, hcF]
        exact hW.depth i j hij _ (hW.cross_mem i j hij.ne) _ (hW.cross_mem j i hij.ne')
      front' := fun i j hij => by
        rw [hcH, hcH]
        exact hW'.depth i j hij _ (hW'.cross_mem i j hij.ne) _ (hW'.cross_mem j i hij.ne')
      det_mul_pos := fun i j hij => by
        rw [hW.proj_deriv_cross hS hij.ne, hW.proj_deriv_cross hS hij.ne',
          hW'.proj_deriv_cross hH hij.ne, hW'.proj_deriv_cross hH hij.ne']
        exact mul_pos_of_mul_pos_of_mul_pos
          (hW.det i j hij.ne _ (hW.cross_mem i j hij.ne) _ (hW.cross_mem j i hij.ne'))
          (hW'.det i j hij.ne _ (hW'.cross_mem i j hij.ne) _ (hW'.cross_mem j i hij.ne'))
      flip := fun i j m hij him hjm => by
        rcases mul_neg_iff.1 (hflip i j m hij him hjm) with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · constructor <;> intro h4 <;> linarith
        · exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      turn₀ := by
        simp only [hd]
        exact hturn.1
      turn₁ := by
        simp only [hd]
        exact hturn.2 }

/-! ### The crossings and the windows near the event -/

/-- The crossings of the three branches near a triple point event.  Every two branches `l ≠ l'`
keep one crossing, at the parameters `Pf l l' v` and `Pf l' l v` at the time `v`, which is their
only common point with parameters near those of the triple point; and on each branch the two
crossings exchange their order at the time of the event: the sign of
`Pf l (l + 1) v - Pf l (l + 2) v` is that of `κ l * (v - e)` for a nonzero constant `κ l`. -/
theorem IsTripleEvent.exists_crossings {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ}
    (h : IsTripleEvent F e k t) (hF : IsSmoothFamily F) :
    ∃ (Pf : Fin 3 → Fin 3 → ℝ → ℝ) (κ : Fin 3 → ℝ), (∀ l, κ l ≠ 0) ∧
      ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ ε > 0, ∀ v, |v - e| < ε →
        (∀ l l', l ≠ l' → |Pf l l' v - t l| < δ ∧
          projCurve F (k l) v (Pf l l' v) = projCurve F (k l') v (Pf l' l v) ∧
          ∀ τ τ', |τ - t l| < δ → |τ' - t l'| < δ →
            projCurve F (k l) v τ = projCurve F (k l') v τ' → τ = Pf l l' v ∧ τ' = Pf l' l v) ∧
        (v ≠ e → ∀ l, 0 < (Pf l (l + 1) v - Pf l (l + 2) v) * (κ l * (v - e))) := by
  have hsucc : ∀ l : Fin 3, l ≠ l + 1 := by decide
  have hsucc2 : ∀ l : Fin 3, l ≠ l + 2 := by decide
  have hcases : ∀ l l' : Fin 3, l ≠ l' → l' = l + 1 ∨ l' = l + 2 := by decide
  have hpe : ∀ l l', projCurve F (k l) e (t l) = projCurve F (k l') e (t l') := fun l l' =>
    (h.proj_eq l).trans (h.proj_eq l').symm
  have hsm : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => projCurve F (k l) p.1 p.2 := fun l =>
    hF.contDiff_projCurve (k l)
  have hdet : ∀ l l', l ≠ l' → det2L (deriv (projCurve F (k l) e) (t l))
      (deriv (projCurve F (k l') e) (t l')) ≠ 0 := fun l l' hll => by
    rw [det2L_apply]
    exact h.det_ne_zero l l' hll
  have hnd : ∀ l : Fin 3, Function.Injective (fderiv ℝ (tripleMap (projCurve F (k l))
      (projCurve F (k (l + 1))) (projCurve F (k (l + 2)))) (e, t l, t (l + 1), t (l + 2))) := by
    intro l
    simpa using h.injective_fderiv (Equiv.addLeft l)
  choose a₂ b₂ a₃ b₃ κ hκ Hflip using fun l : Fin 3 => exists_triple_flip isAreaForm_det2L
    (γ₁ := projCurve F (k l)) (γ₂ := projCurve F (k (l + 1))) (γ₃ := projCurve F (k (l + 2)))
    (hsm l) (hsm (l + 1)) (hsm (l + 2)) (hpe l (l + 1)) (hpe l (l + 2))
    (hdet l (l + 1) (hsucc l)) (hdet l (l + 2) (hsucc2 l)) (hnd l)
  obtain ⟨Pf, hPf⟩ : ∃ Pf : Fin 3 → Fin 3 → ℝ → ℝ,
      ∀ l l' v, Pf l l' v = if l' = l + 1 then a₂ l v else a₃ l v := ⟨_, fun _ _ _ => rfl⟩
  have hP1 : ∀ l v, Pf l (l + 1) v = a₂ l v := fun l v => by rw [hPf, if_pos rfl]
  have hP2 : ∀ l v, Pf l (l + 2) v = a₃ l v := fun l v => by
    rw [hPf, if_neg]
    revert l
    decide
  refine ⟨Pf, κ, hκ, fun δ₀ hδ₀ => ?_⟩
  choose δ₁ hδ₁ hδ₁le ε₁ hε₁ H₁ using fun l => Hflip l δ₀ hδ₀
  obtain ⟨δ, hδ, hδle⟩ := NormalBand.exists_pos_forall_le δ₁ hδ₁
  choose δ₂ hδ₂ hδ₂le ε₂ hε₂ H₂ using fun l => Hflip l δ hδ
  obtain ⟨ε, hε, hεle⟩ := NormalBand.exists_pos_forall_le (fun l => min (ε₁ l) (ε₂ l))
    (fun l => lt_min (hε₁ l) (hε₂ l))
  refine ⟨δ, hδ, (hδle 0).trans (hδ₁le 0), ε, hε, fun v hv => ?_⟩
  have hv1 : ∀ l, |v - e| < ε₁ l := fun l => lt_of_lt_of_le hv ((hεle l).trans (min_le_left _ _))
  have hv2 : ∀ l, |v - e| < ε₂ l := fun l =>
    lt_of_lt_of_le hv ((hεle l).trans (min_le_right _ _))
  -- the crossing of the branch `l` with the branch `l'`, with some parameter on the latter
  have key : ∀ l l', l ≠ l' → ∃ bb : ℝ, |Pf l l' v - t l| < δ ∧ |bb - t l'| < δ ∧
      projCurve F (k l) v (Pf l l' v) = projCurve F (k l') v bb ∧
      ∀ τ τ', |τ - t l| < δ → |τ' - t l'| < δ →
        projCurve F (k l) v τ = projCurve F (k l') v τ' → τ = Pf l l' v ∧ τ' = bb := by
    intro l l' hll
    rcases hcases l l' hll with rfl | rfl
    · rw [hP1]
      obtain ⟨⟨-, -, -, h1d⟩, -, -⟩ := H₁ l v (hv1 l)
      obtain ⟨⟨h2a, h2b, h2c, -⟩, -, -⟩ := H₂ l v (hv2 l)
      exact ⟨b₂ l v, lt_of_lt_of_le h2a (hδ₂le l), lt_of_lt_of_le h2b (hδ₂le l), h2c,
        fun τ τ' hτ hτ' heq => h1d τ τ' (lt_of_lt_of_le hτ (hδle l))
          (lt_of_lt_of_le hτ' (hδle l)) heq⟩
    · rw [hP2]
      obtain ⟨-, ⟨-, -, -, h1d⟩, -⟩ := H₁ l v (hv1 l)
      obtain ⟨-, ⟨h2a, h2b, h2c, -⟩, -⟩ := H₂ l v (hv2 l)
      exact ⟨b₃ l v, lt_of_lt_of_le h2a (hδ₂le l), lt_of_lt_of_le h2b (hδ₂le l), h2c,
        fun τ τ' hτ hτ' heq => h1d τ τ' (lt_of_lt_of_le hτ (hδle l))
          (lt_of_lt_of_le hτ' (hδle l)) heq⟩
  choose! bb Hbb using key
  have hbb : ∀ l l', l ≠ l' → bb l l' = Pf l' l v := fun l l' hll => by
    obtain ⟨h1, h2, h3, -⟩ := Hbb l l' hll
    obtain ⟨-, -, -, h4⟩ := Hbb l' l hll.symm
    exact (h4 (bb l l') (Pf l l' v) h2 h1 h3.symm).1
  refine ⟨fun l l' hll => ?_, fun hve l => ?_⟩
  · obtain ⟨h1, -, h3, h4⟩ := Hbb l l' hll
    rw [hbb l l' hll] at h3 h4
    exact ⟨h1, h3, h4⟩
  · rw [hP1, hP2]
    exact (H₁ l v (hv1 l)).2.2 hve

/-- The windows near a triple point event whose branches are listed from front to back: for
every small radius `ρ`, every cut-off function that is `1` on the closed ball of radius `ρ`
round the triple point and vanishes outside the ball of radius `2 * ρ`, and all times `s` before
and `u` after the event, both close to it, the member `F s` and the hybrid for the pair of times
`(s, u)` cross a rectangle round the triple point in three windows each, and on each branch the
two crossings are met in opposite orders in the two tangles. -/
theorem IsTripleEvent.exists_isTripleWindows_of_lt {k : Fin 3 → Fin a ⊕ Fin c}
    {t : Fin 3 → ℝ} (h : IsTripleEvent F e k t) (hF : IsSmoothFamily F)
    (hx : projCurve F (k 0) e (t 0) ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height)
    (h01 : (familyCurve F (k 0) e (t 0)).2.1 < (familyCurve F (k 1) e (t 1)).2.1)
    (h12 : (familyCurve F (k 1) e (t 1)).2.1 < (familyCurve F (k 2) e (t 2)).2.1) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F (k 0) e (t 0)) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F (k 0) e (t 0)) (2 * ρ) → χ x = 0) →
      ∃ δ > 0, ∀ s u, e - δ < s → s < e → e < u → u < e + δ →
        ∃ (w : ℝ) (lo hi : ℝ × ℝ) (τm τp τm' τp' : Fin 3 → ℝ) (P P' : Fin 3 → Fin 3 → ℝ),
          IsTripleWindows F e χ k t w (projCurve F (k 0) e (t 0)) ρ lo hi (s, s) τm τp P ∧
          IsTripleWindows F e χ k t w (projCurve F (k 0) e (t 0)) ρ lo hi (s, u) τm' τp' P' ∧
          ∀ l l' l'', l ≠ l' → l ≠ l'' → l' ≠ l'' →
            (P l l' - P l l'') * (P' l l' - P' l l'') < 0 := by
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = projCurve F (k 0) e (t 0) := ⟨_, rfl⟩
  rw [← hx₀] at hx ⊢
  have hpe : ∀ l, projCurve F (k l) e (t l) = x₀ := fun l => (h.proj_eq l).trans hx₀.symm
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → ℝ, ∀ l, y l = (familyCurve F (k l) e (t l)).2.1 :=
    ⟨_, fun _ => rfl⟩
  rw [← hy 0, ← hy 1] at h01
  rw [← hy 1, ← hy 2] at h12
  obtain ⟨gap, hgap, hgap1, hgap2⟩ : ∃ gap > 0, y 0 + gap ≤ y 1 ∧ y 1 + gap ≤ y 2 :=
    ⟨min (y 1 - y 0) (y 2 - y 1), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (y 1 - y 0) (y 2 - y 1)],
      by linarith [min_le_right (y 1 - y 0) (y 2 - y 1)]⟩
  have hygap : ∀ l l', l < l' → y l + gap ≤ y l' := by
    intro l l' hll
    rcases fin_three_lt_cases l l' hll with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgap1
    · linarith
    · exact hgap2
  -- the velocities and the shape of the rectangles
  have hsucc : ∀ l : Fin 3, l ≠ l + 1 := by decide
  have hv : ∀ l, deriv (projCurve F (k l) e) (t l) ≠ 0 := fun l hl => by
    have h1 := h.det_ne_zero l (l + 1) (hsucc l)
    rw [hl] at h1
    exact h1 (by simp [det2])
  obtain ⟨lam, hlam1, hlam⟩ :=
    exists_one_le_forall_abs_ne (fun l => deriv (projCurve F (k l) e) (t l)) hv
  have hlam0 : 0 < lam := by linarith
  have hcl : ∀ l, Continuous (projCurve F (k l) e) := fun l => continuous_projCurve F (k l) e
  -- the three crossings near the event
  obtain ⟨Pf, κ, hκ, Hcr⟩ := h.exists_crossings hF
  -- the windows
  have hW1 : ∀ l, ∃ w₀ > 0, ∀ w, 0 < w → w ≤ w₀ → ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ → ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ),
        InjOn (fun τ => proj (hybridCurve F e χ (k l) p τ)) (Icc (t l - w) (t l + w)) ∧
        ∃ τm τp, t l - w < τm ∧ τm < τp ∧ τp < t l + w ∧
          (∀ τ ∈ Icc (t l - w) (t l + w), proj (hybridCurve F e χ (k l) p τ) ∈
            rect (x₀ - (r, lam * r)) (x₀ + (r, lam * r)) ↔ τ ∈ Icc τm τp) ∧
          (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ (k l) p τ) ∈
            openRect (x₀ - (r, lam * r)) (x₀ + (r, lam * r))) ∧
          proj (hybridCurve F e χ (k l) p τm) ∉
            openRect (x₀ - (r, lam * r)) (x₀ + (r, lam * r)) ∧
          proj (hybridCurve F e χ (k l) p τp) ∉
            openRect (x₀ - (r, lam * r)) (x₀ + (r, lam * r)) := by
    intro l
    have h1 := exists_forall_eventually_hybrid_clean_crossing hF e (k l) hlam0 (hlam l)
    rw [hpe l] at h1
    exact h1
  choose wcc hwcc Hcc using hW1
  have hW2 : ∀ l, ∃ wd > 0, ∀ τ, |τ - t l| < wd →
      |(familyCurve F (k l) e τ).2.1 - y l| < gap / 5 := by
    intro l
    have hc : Continuous fun τ => (familyCurve F (k l) e τ).2.1 :=
      (continuous_fst.comp continuous_snd).comp
        ((hF.contDiff_familyCurve (k l)).continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨wd, hwd, H⟩ := Metric.continuous_iff.1 hc (t l) (gap / 5) (by positivity)
    refine ⟨wd, hwd, fun τ hτ => ?_⟩
    have h1 : dist (familyCurve F (k l) e τ).2.1 (familyCurve F (k l) e (t l)).2.1 < gap / 5 :=
      H τ (by rwa [Real.dist_eq])
    rwa [Real.dist_eq, ← hy l] at h1
  choose wd hwd Hwd using hW2
  have hW3 : ∀ l, ∃ w₀ > 0, ∀ w, w ≤ w₀ → Icc (t l - w) (t l + w) ⊆ familyDomain (k l) :=
    fun l => exists_pos_forall_Icc_subset_familyDomain F e (h.mem l) (by rw [hpe l]; exact hx)
  choose wdom hwdom Hwdom using hW3
  -- the determinants of the velocities keep their signs near the triple point
  have hW4 : ∀ l l', ∃ r > 0, l ≠ l' → ∀ v τ τ', |v - e| < r → |τ - t l| < r →
      |τ' - t l'| < r →
      0 < det2 (deriv (projCurve F (k l) v) τ) (deriv (projCurve F (k l') v) τ') *
        det2 (deriv (projCurve F (k l) e) (t l)) (deriv (projCurve F (k l') e) (t l')) := by
    intro l l'
    by_cases hll : l = l'
    · exact ⟨1, one_pos, fun hne => absurd hll hne⟩
    · have hc : ∀ l, Continuous fun z : ℝ × ℝ => deriv (projCurve F (k l) z.1) z.2 := fun l =>
        Reidemeister.continuous_deriv_curve (h := fun z : ℝ × ℝ => projCurve F (k l) z.1 z.2)
          ((hF.contDiff_projCurve (k l)).of_le (by norm_num))
      have h1 : Continuous fun z : ℝ × ℝ × ℝ => deriv (projCurve F (k l) z.1) z.2.1 :=
        (hc l).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have h2 : Continuous fun z : ℝ × ℝ × ℝ => deriv (projCurve F (k l') z.1) z.2.2 :=
        (hc l').comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      have hG : Continuous fun z : ℝ × ℝ × ℝ =>
          det2 (deriv (projCurve F (k l) z.1) z.2.1) (deriv (projCurve F (k l') z.1) z.2.2) *
            det2 (deriv (projCurve F (k l) e) (t l)) (deriv (projCurve F (k l') e) (t l')) :=
        (((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
          ((continuous_snd.comp h1).mul (continuous_fst.comp h2))).mul continuous_const
      have h0 : 0 < det2 (deriv (projCurve F (k l) e) (t l))
          (deriv (projCurve F (k l') e) (t l')) *
            det2 (deriv (projCurve F (k l) e) (t l)) (deriv (projCurve F (k l') e) (t l')) :=
        mul_self_pos.2 (h.det_ne_zero l l' hll)
      have hev := hG.continuousAt (x := (e, t l, t l')) |>.eventually (lt_mem_nhds h0)
      obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 hev
      refine ⟨r, hr, fun _ v τ τ' hv hτ hτ' => H (y := (v, τ, τ')) ?_⟩
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨hv, hτ, hτ'⟩
  choose rdet hrdet Hdet using hW4
  obtain ⟨rd₀, hrd₀, hrd₀le⟩ := NormalBand.exists_pos_forall_le
    (fun p : Fin 3 × Fin 3 => rdet p.1 p.2) (fun p => hrdet p.1 p.2)
  obtain ⟨w₀, hw₀, hw₀le⟩ := NormalBand.exists_pos_forall_le
    (fun l => min (wcc l) (min (wd l) (wdom l)))
    (fun l => lt_min (hwcc l) (lt_min (hwd l) (hwdom l)))
  have hw₀cc : ∀ l, w₀ ≤ wcc l := fun l => (hw₀le l).trans (min_le_left _ _)
  have hw₀d : ∀ l, w₀ ≤ wd l := fun l =>
    (hw₀le l).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw₀dom : ∀ l, w₀ ≤ wdom l := fun l =>
    (hw₀le l).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δf, hδf, hδfle, εf, hεf, Hf⟩ :=
    Hcr (min w₀ (min rd₀ (1 / 4))) (lt_min hw₀ (lt_min hrd₀ (by norm_num)))
  obtain ⟨w, hw, hwδf⟩ : ∃ w > 0, w < δf := ⟨δf / 2, by positivity, by linarith⟩
  have hww₀ : w < w₀ := lt_of_lt_of_le hwδf (hδfle.trans (min_le_left _ _))
  have hwrd : w < rd₀ :=
    lt_of_lt_of_le hwδf (hδfle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hw4 : w ≤ 1 / 4 :=
    (lt_of_lt_of_le hwδf (hδfle.trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have habsW : ∀ l τ, τ ∈ Icc (t l - w) (t l + w) → |τ - t l| ≤ w := fun l τ hτ =>
    abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hdomW : ∀ l, Icc (t l - w) (t l + w) ⊆ familyDomain (k l) := fun l =>
    Hwdom l w (hww₀.le.trans (hw₀dom l))
  -- at the time of the event the branches meet on the windows at the triple point only
  have hstat : ∀ l l', l ≠ l' → ∀ τ ∈ Icc (t l - w) (t l + w),
      ∀ τ' ∈ Icc (t l' - w) (t l' + w),
      projCurve F (k l) e τ = projCurve F (k l') e τ' → τ = t l ∧ τ' = t l' := by
    intro l l' hll τ hτ τ' hτ' heq
    obtain ⟨-, -, hu⟩ := (Hf e (by simpa using hεf)).1 l l' hll
    have h1 := hu τ τ' (lt_of_le_of_lt (habsW l τ hτ) hwδf)
      (lt_of_le_of_lt (habsW l' τ' hτ') hwδf) heq
    have h2 := hu (t l) (t l') (by simpa using hw.trans hwδf) (by simpa using hw.trans hwδf)
      ((hpe l).trans (hpe l').symm)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  -- the radii
  choose rcc hrcc Hrcc using fun l => Hcc l w hw (hww₀.le.trans (hw₀cc l))
  obtain ⟨rmin, hrmin, hrminle⟩ := NormalBand.exists_pos_forall_le rcc hrcc
  have halone : ∀ k' τ', τ' ∈ familyDomain k' → projCurve F k' e τ' = x₀ →
      ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ τ' = t l + m := by
    intro k' τ' hτ' hp
    obtain ⟨l, hl⟩ := h.alone k' τ' hτ' (hp.trans hx₀)
    exact ⟨l, familyCurve_eq_imp F e hτ' (h.mem l) hl⟩
  obtain ⟨rloc, hrloc, Hloc⟩ := exists_pos_forall_mem_closedBall_imp hF e k t halone hw
  refine ⟨min (rmin / 3) (rloc / (4 * lam)), by positivity, ?_⟩
  intro ρ hρ hρle χ hχ hχ1 hχ0
  have hρ1 : 3 * ρ ≤ rmin := by
    have h1 := hρle.trans (min_le_left _ _)
    linarith
  have hρ2 : 4 * lam * ρ ≤ rloc := by
    have h1 := hρle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hlamρ : ρ ≤ lam * ρ := by nlinarith
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = x₀ - (3 * ρ, lam * (3 * ρ)) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = x₀ + (3 * ρ, lam * (3 * ρ)) := ⟨_, rfl⟩
  have hG1 : Metric.ball x₀ (3 * ρ) ⊆ openRect lo hi := by
    rw [hlo, hhi]
    exact ball_subset_openRect_sub_add le_rfl (by linarith)
  have hG2 : rect lo hi ⊆ Metric.closedBall x₀ (3 * lam * ρ) := by
    rw [hlo, hhi]
    exact rect_sub_add_subset_closedBall (by linarith) (by linarith)
  -- the crossings stay near the triple point
  have hnearw : ∀ l, ∃ wn > 0, ∀ τ, |τ - t l| < wn →
      projCurve F (k l) e τ ∈ Metric.ball x₀ ρ := by
    intro l
    obtain ⟨wn, hwn, H⟩ := Metric.continuous_iff.1 (hcl l) (t l) ρ hρ
    refine ⟨wn, hwn, fun τ hτ => ?_⟩
    have h1 : dist (projCurve F (k l) e τ) (projCurve F (k l) e (t l)) < ρ :=
      H τ (by rwa [Real.dist_eq])
    rw [hpe l] at h1
    exact Metric.mem_ball.2 h1
  choose wn hwn Hwn using hnearw
  obtain ⟨wn₀, hwn₀, hwn₀le⟩ := NormalBand.exists_pos_forall_le wn hwn
  obtain ⟨δf', hδf', hδf'le, εf', hεf', Hf'⟩ := Hcr (min w wn₀) (lt_min hw hwn₀)
  -- the hybrids for pairs of times near the event
  have hε₁ : 0 < min ρ (gap / 5) := lt_min hρ (by positivity)
  have E1 := eventually_forall_dist_hybridCurve_lt hF hχ e hε₁
  have E2 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ), ∀ l,
      InjOn (fun τ => proj (hybridCurve F e χ (k l) p τ)) (Icc (t l - w) (t l + w)) ∧
      ∃ τm τp, t l - w < τm ∧ τm < τp ∧ τp < t l + w ∧
        (∀ τ ∈ Icc (t l - w) (t l + w),
          proj (hybridCurve F e χ (k l) p τ) ∈ rect lo hi ↔ τ ∈ Icc τm τp) ∧
        (∀ τ ∈ Ioo τm τp, proj (hybridCurve F e χ (k l) p τ) ∈ openRect lo hi) ∧
        proj (hybridCurve F e χ (k l) p τm) ∉ openRect lo hi ∧
        proj (hybridCurve F e χ (k l) p τp) ∉ openRect lo hi := by
    rw [hlo, hhi]
    exact eventually_all.2 fun l =>
      Hrcc l (3 * ρ) (by positivity) (hρ1.trans (hrminle l)) χ hχ
  have E3 : ∀ᶠ p in 𝓝 ((e, e) : ℝ × ℝ), ∀ l l', l ≠ l' →
      ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
      (projCurve F (k l) e τ ∉ Metric.ball x₀ ρ ∨ projCurve F (k l') e τ' ∉ Metric.ball x₀ ρ) →
      proj (hybridCurve F e χ (k l) p τ) ≠ proj (hybridCurve F e χ (k l') p τ') := by
    refine eventually_all.2 fun l => eventually_all.2 fun l' =>
      eventually_imp_distrib_left.2 fun hll => ?_
    have hK : IsCompact ((Icc (t l - w) (t l + w) ×ˢ Icc (t l' - w) (t l' + w)) ∩
        ({z : ℝ × ℝ | projCurve F (k l) e z.1 ∉ Metric.ball x₀ ρ} ∪
          {z : ℝ × ℝ | projCurve F (k l') e z.2 ∉ Metric.ball x₀ ρ})) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right
        (((Metric.isOpen_ball.isClosed_compl).preimage ((hcl l).comp continuous_fst)).union
          ((Metric.isOpen_ball.isClosed_compl).preimage ((hcl l').comp continuous_snd)))
    have hh : ∀ l, Continuous fun q : (ℝ × ℝ) × ℝ => proj (hybridCurve F e χ (k l) q.1 q.2) :=
      fun l => projL.continuous.comp (contDiff_hybridCurve hF e hχ (k l)).continuous
    have hG : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        (proj (hybridCurve F e χ (k l) q.1 q.2.1), proj (hybridCurve F e χ (k l') q.1 q.2.2)) :=
      ((hh l).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((hh l').comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hU : IsOpen {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hst : ∀ z ∈ (Icc (t l - w) (t l + w) ×ˢ Icc (t l' - w) (t l' + w)) ∩
        ({z : ℝ × ℝ | projCurve F (k l) e z.1 ∉ Metric.ball x₀ ρ} ∪
          {z : ℝ × ℝ | projCurve F (k l') e z.2 ∉ Metric.ball x₀ ρ}),
        (proj (hybridCurve F e χ (k l) (e, e) z.1),
          proj (hybridCurve F e χ (k l') (e, e) z.2)) ∈
            {q : (ℝ × ℝ) × (ℝ × ℝ) | q.1 ≠ q.2} := by
      rintro z ⟨⟨hz1, hz2⟩, hz3⟩
      show proj (hybridCurve F e χ (k l) (e, e) z.1) ≠
        proj (hybridCurve F e χ (k l') (e, e) z.2)
      rw [hybridCurve_diag, hybridCurve_diag]
      intro heq
      obtain ⟨h1, h2⟩ := hstat l l' hll z.1 hz1 z.2 hz2 heq
      rcases hz3 with h3 | h3
      · have h4 : projCurve F (k l) e z.1 ∉ Metric.ball x₀ ρ := h3
        rw [h1, hpe l] at h4
        exact h4 (Metric.mem_ball_self hρ)
      · have h4 : projCurve F (k l') e z.2 ∉ Metric.ball x₀ ρ := h3
        rw [h2, hpe l'] at h4
        exact h4 (Metric.mem_ball_self hρ)
    have key := eventually_forall_mem_of_isOpen hG hU hK (p₀ := ((e, e) : ℝ × ℝ)) hst
    filter_upwards [key] with p hp τ hτ τ' hτ' hor
    exact hp (τ, τ') ⟨⟨hτ, hτ'⟩, hor⟩
  obtain ⟨δp, hδp, Hδp⟩ := Metric.eventually_nhds_iff.1 (E1.and (E2.and E3))
  have hfacts : ∀ p : ℝ × ℝ, dist p ((e, e) : ℝ × ℝ) < δp →
      (∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' p τ') ∉ openRect lo hi →
        χ (projCurve F k' e τ') = 0) ∧
      (∀ k' τ', τ' ∈ familyDomain k' → proj (hybridCurve F e χ k' p τ') ∈ rect lo hi →
        ∃ l, k' = k l ∧ ∃ m : ℤ, (k'.isLeft → m = 0) ∧ |τ' - m - t l| < w) ∧
      (∀ l l', l < l' → ∀ τ ∈ Icc (t l - w) (t l + w), ∀ τ' ∈ Icc (t l' - w) (t l' + w),
        (hybridCurve F e χ (k l) p τ).2.1 < (hybridCurve F e χ (k l') p τ').2.1) ∧
      ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w), projCurve F (k l) e τ ∈ Metric.ball x₀ ρ →
        proj (hybridCurve F e χ (k l) p τ) ∈ openRect lo hi := by
    intro p hp
    obtain ⟨hE1, -, -⟩ := Hδp hp
    have hpd : ∀ k' τ', τ' ∈ familyDomain k' →
        dist (proj (hybridCurve F e χ k' p τ')) (projCurve F k' e τ') < ρ := fun k' τ' hτ' =>
      lt_of_le_of_lt (dist_proj_le _ _) (lt_of_lt_of_le (hE1 k' τ' hτ').1 (min_le_left _ _))
    have hdep : ∀ l, ∀ τ ∈ Icc (t l - w) (t l + w),
        |(hybridCurve F e χ (k l) p τ).2.1 - y l| < 2 * gap / 5 := by
      intro l τ hτ
      have h1 : |(hybridCurve F e χ (k l) p τ).2.1 - (familyCurve F (k l) e τ).2.1| < gap / 5 :=
        lt_of_le_of_lt (abs_depth_sub_le _ _)
          (lt_of_lt_of_le (hE1 (k l) τ (hdomW l hτ)).1 (min_le_right _ _))
      have h2 := Hwd l τ (lt_of_le_of_lt (habsW l τ hτ) (hww₀.trans_le (hw₀d l)))
      rw [abs_lt] at h1 h2 ⊢
      constructor <;> linarith
    refine ⟨fun k' τ' hτ' hnot => ?_, fun k' τ' hτ' hmem => ?_,
      fun l l' hll τ hτ τ' hτ' => ?_, fun l τ hτ hball => ?_⟩
    · refine hχ0 _ fun hball => hnot (hG1 ?_)
      rw [Metric.mem_ball] at hball ⊢
      calc dist (proj (hybridCurve F e χ k' p τ')) x₀
          ≤ dist (proj (hybridCurve F e χ k' p τ')) (projCurve F k' e τ') +
            dist (projCurve F k' e τ') x₀ := dist_triangle _ _ _
        _ < ρ + 2 * ρ := add_lt_add (hpd k' τ' hτ') hball
        _ = 3 * ρ := by ring
    · refine Hloc k' τ' hτ' (Metric.closedBall_subset_closedBall hρ2 ?_)
      have h1 := Metric.mem_closedBall.1 (hG2 hmem)
      have h2 := hpd k' τ' hτ'
      rw [dist_comm] at h2
      rw [Metric.mem_closedBall]
      calc dist (projCurve F k' e τ') x₀
          ≤ dist (projCurve F k' e τ') (proj (hybridCurve F e χ k' p τ')) +
            dist (proj (hybridCurve F e χ k' p τ')) x₀ := dist_triangle _ _ _
        _ ≤ lam * ρ + 3 * lam * ρ := add_le_add (by linarith) h1
        _ = 4 * lam * ρ := by ring
    · have h1 := abs_lt.1 (hdep l τ hτ)
      have h2 := abs_lt.1 (hdep l' τ' hτ')
      have h3 := hygap l l' hll
      linarith
    · refine hG1 ?_
      rw [Metric.mem_ball] at hball ⊢
      calc dist (proj (hybridCurve F e χ (k l) p τ)) x₀
          ≤ dist (proj (hybridCurve F e χ (k l) p τ)) (projCurve F (k l) e τ) +
            dist (projCurve F (k l) e τ) x₀ := dist_triangle _ _ _
        _ < ρ + ρ := add_lt_add (hpd (k l) τ (hdomW l hτ)) hball
        _ ≤ 3 * ρ := by linarith
  -- the times
  refine ⟨min δp (min rd₀ (min εf εf')), lt_min hδp (lt_min hrd₀ (lt_min hεf hεf')), ?_⟩
  intro s u hs1 hs2 hu1 hu2
  have hsδ : |s - e| < min δp (min rd₀ (min εf εf')) := by
    rw [abs_lt]
    constructor <;> linarith
  have huδ : |u - e| < min δp (min rd₀ (min εf εf')) := by
    rw [abs_lt]
    constructor <;> linarith
  have hεs : ∀ v, |v - e| < min δp (min rd₀ (min εf εf')) →
      |v - e| < δp ∧ |v - e| < rd₀ ∧ |v - e| < εf ∧ |v - e| < εf' := fun v hv => by
    have h1 := lt_of_lt_of_le hv (min_le_right _ _)
    have h2 := lt_of_lt_of_le h1 (min_le_right _ _)
    exact ⟨lt_of_lt_of_le hv (min_le_left _ _), lt_of_lt_of_le h1 (min_le_left _ _),
      lt_of_lt_of_le h2 (min_le_left _ _), lt_of_lt_of_le h2 (min_le_right _ _)⟩
  -- the windows of the hybrid for the pair of times `(s, v)`
  have hwin : ∀ v, |v - e| < min δp (min rd₀ (min εf εf')) → ∃ τm τp : Fin 3 → ℝ,
      IsTripleWindows F e χ k t w x₀ ρ lo hi (s, v) τm τp fun l l' => Pf l l' v := by
    intro v hvδ
    obtain ⟨hvp, hvr, hvf, hvf'⟩ := hεs v hvδ
    have hp : dist ((s, v) : ℝ × ℝ) (e, e) < δp := by
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨(hεs s hsδ).1, hvp⟩
    obtain ⟨-, hE2, hE3⟩ := Hδp hp
    choose hinj τm τp hm1 hlt hp1 hiff hint hmo hpo using hE2
    obtain ⟨hout, hloc, hdepth, hnear⟩ := hfacts (s, v) hp
    obtain ⟨Hc, -⟩ := Hf v hvf
    obtain ⟨Hc', -⟩ := Hf' v hvf'
    exact ⟨τm, τp,
      { dom := hdomW
        le := hw4
        injOn := hinj
        lt_lo := hm1
        lo_lt_hi := hlt
        hi_lt := hp1
        mem_rect_iff := hiff
        mem_openRect := hint
        lo_notMem := hmo
        hi_notMem := hpo
        out := hout
        loc := hloc
        depth := hdepth
        near := hnear
        eq_snd := fun k' τ hτ => hybridCurve_of_eq_one (hχ1 _ (Metric.ball_subset_closedBall hτ))
        excl := hE3
        cross_mem := fun l l' hll => by
          have h1 := lt_of_lt_of_le (Hc' l l' hll).1 (hδf'le.trans (min_le_left _ _))
          rw [abs_lt] at h1
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        cross_near := fun l l' hll => Hwn l _ (lt_of_lt_of_le (Hc' l l' hll).1
          ((hδf'le.trans (min_le_right _ _)).trans (hwn₀le l)))
        cross_eq := fun l l' hll => (Hc l l' hll).2.1
        cross_unique := fun l l' hll τ hτ τ' hτ' heq => (Hc l l' hll).2.2 τ τ'
          (lt_of_le_of_lt (habsW l τ hτ) hwδf) (lt_of_le_of_lt (habsW l' τ' hτ') hwδf) heq
        det := fun l l' hll τ hτ τ' hτ' => Hdet l l' hll v τ τ'
          (lt_of_lt_of_le hvr (hrd₀le (l, l')))
          (lt_of_le_of_lt (habsW l τ hτ) (hwrd.trans_le (hrd₀le (l, l'))))
          (lt_of_le_of_lt (habsW l' τ' hτ') (hwrd.trans_le (hrd₀le (l, l')))) }⟩
  obtain ⟨τm, τp, hWs⟩ := hwin s hsδ
  obtain ⟨τm', τp', hWu⟩ := hwin u huδ
  refine ⟨w, lo, hi, τm, τp, τm', τp', fun l l' => Pf l l' s, fun l l' => Pf l l' u, hWs, hWu, ?_⟩
  -- the two crossings of a branch exchange their order
  intro l l' l'' hll hll' hl'l''
  show (Pf l l' s - Pf l l'' s) * (Pf l l' u - Pf l l'' u) < 0
  have hs' := (Hf s (hεs s hsδ).2.2.1).2 hs2.ne l
  have hu' := (Hf u (hεs u huδ).2.2.1).2 hu1.ne' l
  have key : (Pf l (l + 1) s - Pf l (l + 2) s) * (Pf l (l + 1) u - Pf l (l + 2) u) < 0 := by
    have h3 : κ l * (s - e) * (κ l * (u - e)) < 0 := by
      have h4 : κ l * (s - e) * (κ l * (u - e)) = κ l ^ 2 * ((s - e) * (u - e)) := by ring
      rw [h4]
      exact mul_neg_of_pos_of_neg (by positivity [hκ l])
        (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    have h5 := mul_pos hs' hu'
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hcon (neg_nonneg.2 h3.le)]
  have hcases : ∀ l l' l'' : Fin 3, l ≠ l' → l ≠ l'' → l' ≠ l'' →
      (l' = l + 1 ∧ l'' = l + 2) ∨ (l' = l + 2 ∧ l'' = l + 1) := by decide
  rcases hcases l l' l'' hll hll' hl'l'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · have h6 : (Pf l (l + 2) s - Pf l (l + 1) s) * (Pf l (l + 2) u - Pf l (l + 1) u) =
        (Pf l (l + 1) s - Pf l (l + 2) s) * (Pf l (l + 1) u - Pf l (l + 2) u) := by ring
    rw [h6]
    exact key

variable {k l : ℕ}

/-- **Passing a triple point event changes a triangle of three strands.**  At a triple point
event of a smooth family of tangles over a point of the open strip, for every small radius `ρ`
and every cut-off function that is `1` on the closed ball of radius `ρ` round the triple point
and vanishes outside the ball of radius `2 * ρ`, the members of the family shortly before the
event and the hybrids that follow the family to a time shortly after the event near the triple
point, whenever both are in generic position, differ by a local change in three windows of
parameters: the two tangles are the two sides of a triangle of three strands. -/
theorem IsTripleEvent.exists_isTriangleChange {F : ℝ → TangleB k l} (hF : IsSmoothFamily F)
    {e : ℝ} {c : Fin 3 → Fin k ⊕ Fin l} {t : Fin 3 → ℝ} (h : IsTripleEvent F e c t)
    (hx : projCurve F (c 0) e (t 0) ∈ Ioo 0 (F e).width ×ˢ Ioo 0 (F e).height) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ χ →
      (∀ x ∈ Metric.closedBall (projCurve F (c 0) e (t 0)) ρ, χ x = 1) →
      (∀ x, x ∉ Metric.ball (projCurve F (c 0) e (t 0)) (2 * ρ) → χ x = 0) →
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
      ∃ δ > 0, ∀ s u, e - δ < s → s < e → e < u → u < e + δ →
        (F s).HasGenericProjection → ∀ H : TangleB k l, IsHybrid F e χ (s, u) H →
          H.HasGenericProjection →
          ∃ x lo hi p p', IsTriangleChange (F s) H x lo hi p p' := by
  have hinj : Function.Injective fun i => (familyCurve F (c i) e (t i)).2.1 := by
    intro i i' hii
    by_contra hne
    have h1 : proj (familyCurve F (c i) e (t i)) = proj (familyCurve F (c i') e (t i')) :=
      (h.proj_eq i).trans (h.proj_eq i').symm
    have h2 : (proj (familyCurve F (c i) e (t i))).1 =
        (proj (familyCurve F (c i') e (t i'))).1 := by
      rw [h1]
    have h3 : (proj (familyCurve F (c i) e (t i))).2 =
        (proj (familyCurve F (c i') e (t i'))).2 := by
      rw [h1]
    exact h.ne i i' hne (Prod.ext h2 (Prod.ext hii h3))
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_lt_lt hinj
  have hx₀ : projCurve F ((c ∘ σ) 0) e ((t ∘ σ) 0) = projCurve F (c 0) e (t 0) :=
    h.proj_eq (σ 0)
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := (h.comp_perm σ).exists_isTripleWindows_of_lt hF
    (by rw [hx₀]; exact hx) hσ1 hσ2
  rw [hx₀] at Hρ
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρle χ hχ hχ1 hχ0 _ => ?_⟩
  obtain ⟨δ, hδ, Hδ⟩ := Hρ ρ hρ hρle χ hχ hχ1 hχ0
  refine ⟨δ, hδ, fun s u hs1 hs2 hu1 hu2 hgs H hH hgH => ?_⟩
  obtain ⟨w, lo, hi, τm, τp, τm', τp', P, P', hW, hW', hflip⟩ := Hδ s u hs1 hs2 hu1 hu2
  exact ⟨c ∘ σ, τm, τp, P, P', isTriangleChange_of_isTripleWindows hF hH hgs hgH hW hW' hflip⟩

end TangleB
