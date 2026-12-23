/-
A fan of pairwise disjoint corner arcs at two corners of a triangle.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcSystem
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Fans of corner arcs

For finitely many points of one side of a triangle, split into the points before a cut and the
points after it, there is a collared system of pairwise disjoint arcs of the triangle
(`Skein.IsArcSystem`) that start at the given points: the arcs from the points before the cut go
round the first vertex of the side, those from the points after it go round its second vertex
(`Skein.exists_isArcSystem_fan`).

All the arcs are pieces of one family of curves.  In the cyclic order of the vertices from `k`
the curve `Skein.fanCurve k ε c` has the barycentric coordinates `u`, `c - ρ u` and the rest,
where the bend `ρ = Skein.fanBend ε` vanishes up to `ε` and is `u - ε` from `2 ε` on; for `u`
from `0` to `c + ε` it runs from one side of the triangle to the next one round the vertex
`k + 2`, on a collar line near both ends.  Two curves with the same `k` and `ε` are level sets
of one function, and curves round different vertices are separated by one coordinate as soon as
`ε` is smaller than the distance of their starting points.

## Main definitions

* `Skein.fanBend ε`: the bend.
* `Skein.fanCurve k ε c`, `Skein.fanArc k ε c r`: the curve, and the curve run over `[0, 1]` at
  constant speed, forwards or backwards.

## Main results

* `Skein.isFaceArc_fanArc`: the arcs are regular arcs of a face.
* `Skein.exists_isArcSystem_fan`: the fan.
-/

open Set Surface Surface.IdealRealization
open scoped Topology ContDiff

noncomputable section

namespace Skein

/-! ### The bend -/

/-- The bend of the arcs of a fan: a smooth function that vanishes up to `ε` and is `x - ε` from
`2 ε` on. -/
def fanBend (ε x : ℝ) : ℝ :=
  (x - ε) * Real.smoothTransition ((x - ε) / ε)

/-- The bend is smooth. -/
theorem contDiff_fanBend (ε : ℝ) : ContDiff ℝ ∞ (fanBend ε) :=
  (contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε))

/-- The bend vanishes up to `ε`. -/
theorem fanBend_of_le {ε x : ℝ} (hε : 0 < ε) (h : x ≤ ε) : fanBend ε x = 0 := by
  rw [fanBend, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hε.le), mul_zero]

/-- From `2 ε` on the bend is `x - ε`. -/
theorem fanBend_of_ge {ε x : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ x) : fanBend ε x = x - ε := by
  rw [fanBend, Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith)), mul_one]

/-- The bend is nonnegative. -/
theorem fanBend_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 ≤ fanBend ε x := by
  rcases le_total x ε with h | h
  · rw [fanBend_of_le hε h]
  · exact mul_nonneg (sub_nonneg.2 h) (Real.smoothTransition.nonneg _)

/-- From `ε` on the bend is at most `x - ε`. -/
theorem fanBend_le {ε x : ℝ} (h : ε ≤ x) : fanBend ε x ≤ x - ε :=
  mul_le_of_le_one_right (sub_nonneg.2 h) (Real.smoothTransition.le_one _)

/-- The bend is at least `x - 2 ε`. -/
theorem sub_le_fanBend {ε : ℝ} (hε : 0 < ε) (x : ℝ) : x - 2 * ε ≤ fanBend ε x := by
  rcases le_total x (2 * ε) with h | h
  · linarith [fanBend_nonneg hε x]
  · rw [fanBend_of_ge hε h]
    linarith

/-- Up to `c + ε` the bend is at most `c`. -/
theorem fanBend_le_of_le_add {ε c x : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (h : x ≤ c + ε) :
    fanBend ε x ≤ c := by
  rcases le_total x ε with h' | h'
  · rw [fanBend_of_le hε h']
    exact hc
  · linarith [fanBend_le h']

/-- Up to `c + ε` the bend takes the value `c` at `c + ε` only. -/
theorem fanBend_eq_iff {ε c x : ℝ} (hε : 0 < ε) (hc : ε < c) (h : x ≤ c + ε) :
    fanBend ε x = c ↔ x = c + ε := by
  constructor
  · intro he
    rcases le_total x ε with h' | h'
    · rw [fanBend_of_le hε h'] at he
      linarith
    · linarith [fanBend_le h']
  · rintro rfl
    rw [fanBend_of_ge hε (by linarith)]
    ring

/-! ### The curves -/

/-- The curve of a fan, in barycentric coordinates: at the parameter `u` its coordinates at the
vertices `k`, `k + 1`, `k + 2` are `u`, `c - fanBend ε u` and the rest. -/
def fanCurve (k : Fin 3) (ε c u : ℝ) : Fin 3 → ℝ := fun i =>
  if i = k then u else if i = k + 1 then c - fanBend ε u else 1 - u - (c - fanBend ε u)

/-- The coordinate of the curve of a fan at the vertex `k`. -/
@[simp] theorem fanCurve_self (k : Fin 3) (ε c u : ℝ) : fanCurve k ε c u k = u := by
  simp [fanCurve]

/-- The coordinate of the curve of a fan at the vertex `k + 1`. -/
@[simp] theorem fanCurve_add_one (k : Fin 3) (ε c u : ℝ) :
    fanCurve k ε c u (k + 1) = c - fanBend ε u := by
  have h : k + 1 ≠ k := by revert k; decide
  simp [fanCurve, h]

/-- The coordinate of the curve of a fan at the vertex `k + 2`. -/
@[simp] theorem fanCurve_add_two (k : Fin 3) (ε c u : ℝ) :
    fanCurve k ε c u (k + 2) = 1 - u - (c - fanBend ε u) := by
  have h : k + 2 ≠ k := by revert k; decide
  have h' : k + 2 ≠ k + 1 := by revert k; decide
  simp [fanCurve, h, h']

/-- The curve of a fan is smooth. -/
theorem contDiff_fanCurve (k : Fin 3) (ε c : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ fun u => fanCurve k ε c u i := by
  have h := contDiff_fanBend ε
  unfold fanCurve
  split_ifs
  · exact contDiff_id
  · exact contDiff_const.sub h
  · exact (contDiff_const.sub contDiff_id).sub (contDiff_const.sub h)

/-- The barycentric coordinates of the curve of a fan add up to `1`. -/
theorem fanCurve_sum (k : Fin 3) (ε c u : ℝ) :
    fanCurve k ε c u 0 + fanCurve k ε c u 1 + fanCurve k ε c u 2 = 1 := by
  rw [sum_fin_three_cyclic _ k, fanCurve_self, fanCurve_add_one, fanCurve_add_two]
  ring

/-- Up to the parameter `ε` the curve of a fan is a collar line of the side `k + 1`. -/
theorem fanCurve_of_le (k : Fin 3) {ε c u : ℝ} (hε : 0 < ε) (h : u ≤ ε) :
    fanCurve k ε c u = collarPoint (k + 1) (1 - c) u := by
  have h1 : k ≠ k + 1 := by revert k; decide
  have h2 : k ≠ k + 1 + 1 := by revert k; decide
  have h3 : k + 2 ≠ k + 1 := by revert k; decide
  have h4 : k + 2 = k + 1 + 1 := by revert k; decide
  funext i
  rcases fin_three_cyclic k i with rfl | rfl | rfl
  · rw [fanCurve_self, collarPoint, if_neg h1, if_neg h2]
  · rw [fanCurve_add_one, collarPoint, if_pos rfl, fanBend_of_le hε h]
    ring
  · rw [fanCurve_add_two, collarPoint, if_neg h3, if_pos h4, fanBend_of_le hε h]
    ring

/-- From the parameter `2 ε` on the curve of a fan is a collar line of the side `k + 2`. -/
theorem fanCurve_of_ge (k : Fin 3) {ε c u : ℝ} (hε : 0 < ε) (h : 2 * ε ≤ u) :
    fanCurve k ε c u = collarPoint (k + 2) (c + ε) (c + ε - u) := by
  have h1 : k ≠ k + 2 := by revert k; decide
  have h2 : k = k + 2 + 1 := by revert k; decide
  have h3 : k + 1 ≠ k + 2 := by revert k; decide
  have h4 : k + 1 ≠ k + 2 + 1 := by revert k; decide
  funext i
  rcases fin_three_cyclic k i with rfl | rfl | rfl
  · rw [fanCurve_self, collarPoint, if_neg h1, if_pos h2]
    ring
  · rw [fanCurve_add_one, collarPoint, if_neg h3, if_neg h4, fanBend_of_ge hε h]
    ring
  · rw [fanCurve_add_two, collarPoint, if_pos rfl, fanBend_of_ge hε h]
    ring

/-- For the parameters from `0` to `c + ε` the curve of a fan stays in the ideal triangle. -/
theorem fanCurve_mem (k : Fin 3) {ε c u : ℝ} (hε : 0 < ε) (hc : ε < c) (h1 : c + 2 * ε < 1)
    (hu : u ∈ Icc 0 (c + ε)) : fanCurve k ε c u ∈ idealTriangle := by
  obtain ⟨h0, hu1⟩ := hu
  have hb1 := fanBend_le_of_le_add hε (hε.le.trans hc.le) hu1
  have hb2 := sub_le_fanBend hε u
  have hb3 := fanBend_nonneg hε u
  rw [mem_idealTriangle_iff, forall_fin_three_cyclic k, forall_fin_three_cyclic (P := fun i =>
    fanCurve k ε c u i ≠ 1) k]
  simp only [fanCurve_self, fanCurve_add_one, fanCurve_add_two]
  refine ⟨⟨h0, by linarith, by linarith⟩, fanCurve_sum k ε c u, ?_, ?_, ?_⟩
  · intro h
    linarith
  · intro h
    linarith
  · intro h
    rcases le_total u ε with hle | hle
    · rw [fanBend_of_le hε hle] at h
      linarith
    · linarith

/-- For the parameters up to `c + ε` a barycentric coordinate of the curve of a fan vanishes
exactly at the parameters `0` and `c + ε`. -/
theorem fanCurve_eq_zero_iff (k : Fin 3) {ε c u : ℝ} (hε : 0 < ε) (hc : ε < c)
    (h1 : c + 2 * ε < 1) (hu : u ≤ c + ε) :
    (∃ j, fanCurve k ε c u j = 0) ↔ u = 0 ∨ u = c + ε := by
  rw [exists_fin_three_cyclic k, fanCurve_self, fanCurve_add_one, fanCurve_add_two]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr ((fanBend_eq_iff hε hc hu).1 (by linarith))
    · linarith [sub_le_fanBend hε u]
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [(fanBend_eq_iff hε hc hu).2 h, sub_self]))

/-- Two curves of a fan with the same `k` and `ε` that meet have the same `c`. -/
theorem eq_of_fanCurve_eq {k : Fin 3} {ε c c' u u' : ℝ}
    (h : fanCurve k ε c u = fanCurve k ε c' u') : c = c' := by
  have h1 := congrFun h k
  have h2 := congrFun h (k + 1)
  rw [fanCurve_self, fanCurve_self] at h1
  rw [fanCurve_add_one, fanCurve_add_one, h1] at h2
  linarith

/-! ### The arcs -/

/-- The time of an arc of a fan, read forwards or backwards. -/
def fanTime (r : Bool) (τ : ℝ) : ℝ :=
  bif r then 1 - τ else τ

/-- On `[0, 1]` the time read from the end `r` is the distance to that end. -/
theorem fanTime_eq_abs (r : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    fanTime r τ = |τ - endParam r| := by
  obtain ⟨h0, h1⟩ := hτ
  cases r
  · simp [fanTime, endParam, abs_of_nonneg h0]
  · simp only [fanTime, endParam, cond_true]
    rw [abs_of_nonpos (by linarith)]
    ring

/-- On `[0, 1]` the time left is the distance to the other end. -/
theorem one_sub_fanTime_eq_abs (r : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    1 - fanTime r τ = |τ - endParam (!r)| := by
  obtain ⟨h0, h1⟩ := hτ
  cases r
  · simp only [fanTime, endParam, cond_false, Bool.not_false, cond_true]
    rw [abs_of_nonpos (by linarith)]
    ring
  · simp [fanTime, endParam, abs_of_nonneg h0]

/-- The time of an arc of a fan is smooth. -/
theorem contDiff_fanTime (r : Bool) : ContDiff ℝ ∞ (fanTime r) := by
  cases r
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

/-- The time of an arc of a fan maps `[0, 1]` to itself. -/
theorem fanTime_mem (r : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    fanTime r τ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hτ
  cases r
  · exact ⟨h0, h1⟩
  · exact ⟨by simp only [fanTime, cond_true]; linarith, by simp only [fanTime, cond_true]; linarith⟩

/-- The time of an arc of a fan is injective. -/
theorem fanTime_injective (r : Bool) : Function.Injective (fanTime r) := by
  intro τ τ' h
  cases r
  · exact h
  · simp only [fanTime, cond_true] at h
    linarith

/-- The time of an arc of a fan has the derivative `1`, or `-1` when it is read backwards. -/
theorem hasDerivAt_fanTime (r : Bool) (τ : ℝ) :
    HasDerivAt (fanTime r) (bif r then -1 else 1) τ := by
  cases r
  · exact hasDerivAt_id τ
  · exact (hasDerivAt_id τ).const_sub 1

/-- An arc of a fan: the curve `fanCurve k ε c` run over `[0, 1]` at constant speed from the
parameter `0` to the parameter `c + ε`, or backwards if `r` is true. -/
def fanArc (k : Fin 3) (ε c : ℝ) (r : Bool) (τ : ℝ) : Fin 3 → ℝ :=
  fanCurve k ε c ((c + ε) * fanTime r τ)

/-- The arcs of a fan are regular arcs of a face whose sides are glued to no other side. -/
theorem isFaceArc_fanArc {F E : Type*} {side : F → Fin 3 → E} {f : F}
    (hb : ∀ j, IsBoundarySide side f j) (k : Fin 3) {ε c : ℝ} (hε : 0 < ε) (hc : ε < c)
    (h1 : c + 2 * ε < 1) (r : Bool) : IsFaceArc side f (fanArc k ε c r) where
  contDiff := fun i => (contDiff_fanCurve k ε c i).comp (contDiff_const.mul (contDiff_fanTime r))
  sum_eq := fun τ => fanCurve_sum k ε c _
  mem := fun τ hτ => by
    obtain ⟨h0, h1'⟩ := fanTime_mem r hτ
    exact fanCurve_mem k hε hc h1 ⟨mul_nonneg (by linarith) h0,
      mul_le_of_le_one_right (by linarith) h1'⟩
  deriv_ne := fun τ _ => ⟨k, by
    have e : (fun s => fanArc k ε c r s k) = fun s => (c + ε) * fanTime r s :=
      funext fun s => fanCurve_self _ _ _ _
    rw [e, ((hasDerivAt_fanTime r τ).const_mul (c + ε)).deriv]
    cases r
    · simp only [cond_false, mul_one]
      linarith
    · simp only [cond_true, mul_neg, mul_one]
      linarith⟩
  injOn := fun τ _ τ' _ h => by
    have h' := congrFun h k
    simp only [fanArc, fanCurve_self] at h'
    exact fanTime_injective r (mul_left_cancel₀ (by linarith : c + ε ≠ 0) h')
  eq_zero_iff := fun τ hτ => by
    obtain ⟨h0, h1'⟩ := fanTime_mem r hτ
    have hce : c + ε ≠ 0 := by linarith
    rw [fanArc, fanCurve_eq_zero_iff k hε hc h1 (mul_le_of_le_one_right (by linarith) h1')]
    have e1 : (c + ε) * fanTime r τ = 0 ↔ fanTime r τ = 0 := by simp [hce]
    have e2 : (c + ε) * fanTime r τ = c + ε ↔ fanTime r τ = 1 :=
      ⟨fun h => mul_left_cancel₀ hce (by rw [h, mul_one]), fun h => by rw [h, mul_one]⟩
    rw [e1, e2]
    cases r
    · exact Iff.rfl
    · simp only [fanTime, cond_true]
      constructor
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
  boundary₀ := fun j _ => hb j
  boundary₁ := fun j _ => hb j

/-- Near each of its two ends an arc of a fan runs on a collar line, at constant speed. -/
theorem exists_fanArc_eq_collarPoint (k : Fin 3) {ε c : ℝ} (hε : 0 < ε) (hc : ε < c)
    (r b : Bool) :
    ∃ (k' : Fin 3) (t v δ : ℝ), 0 < v ∧ 0 < δ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      fanArc k ε c r τ = collarPoint k' t (v * |τ - endParam b|) := by
  have hce : 0 < c + ε := by linarith
  by_cases hbr : b = r
  · subst hbr
    refine ⟨k + 1, 1 - c, c + ε, ε / (c + ε), hce, div_pos hε hce, fun τ hτ hδ => ?_⟩
    rw [fanArc, fanTime_eq_abs b hτ]
    refine fanCurve_of_le k hε ?_
    calc (c + ε) * |τ - endParam b| ≤ (c + ε) * (ε / (c + ε)) :=
          mul_le_mul_of_nonneg_left hδ hce.le
      _ = ε := mul_div_cancel₀ ε hce.ne'
  · obtain rfl : b = !r := by
      cases b <;> cases r <;> simp_all
    refine ⟨k + 2, c + ε, c + ε, (c - ε) / (c + ε), hce, div_pos (by linarith) hce,
      fun τ hτ hδ => ?_⟩
    have h1 := one_sub_fanTime_eq_abs r hτ
    have h2 : (c + ε) * |τ - endParam (!r)| ≤ c - ε :=
      calc (c + ε) * |τ - endParam (!r)| ≤ (c + ε) * ((c - ε) / (c + ε)) :=
            mul_le_mul_of_nonneg_left hδ hce.le
        _ = c - ε := mul_div_cancel₀ (c - ε) hce.ne'
    rw [← h1] at h2 ⊢
    rw [fanArc, fanCurve_of_ge k hε (by linarith)]
    congr 1
    ring

/-! ### The fan -/

/-- **A fan.**  Let `p i`, `i < n`, be different points of the side `l` of a face `f₂` whose
sides are boundary sides, and let `κ` split them: the points with `κ i = false` come before the
points with `κ i = true`.  Then there is an arc system in the face `f₂` whose `i`-th arc starts
at the point `p i` of the side `l` and ends on the side `l + 2` if `κ i = false`, on the side
`l + 1` if `κ i = true`. -/
theorem exists_isArcSystem_fan {T : Type*} [TopologicalSpace T] {F₂ E₂ : Type*}
    (lam₂ : Surface.IdealTriangulation T F₂ E₂)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2) (f₂ : F₂) (l : Fin 3)
    {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective p)
    (κ : Fin n → Bool) (hκ : ∀ i i', κ i = false → κ i' = true → p i < p i') :
    ∃ y : Fin n → ℝ → Fin 3 → ℝ, IsArcSystem lam₂ (fun _ => f₂) y ∧
      (∀ i, y i 0 = Surface.collarPoint l (p i) 0) ∧
      ∀ i, y i 1 ((if κ i then l + 1 else l + 2) + 2) = 0 := by
  -- a bend smaller than all the distances in sight
  obtain ⟨ε, hε, h2, h3, h4⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ i, 2 * ε < p i) ∧ (∀ i, ε < 1 - p i) ∧
      ∀ i i', i ≠ i' → ε < |p i - p i'| := by
    have hlt : ∀ a : ℝ, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun a ha =>
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds ha)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i, 2 * ε < p i) ∧ (∀ i, ε < 1 - p i) ∧
        ∀ i i', i ≠ i' → ε < |p i - p i'| := by
      refine (Filter.eventually_all.2 fun i => ?_).and ((Filter.eventually_all.2 fun i =>
        hlt _ (by linarith [(hp i).2])).and (Filter.eventually_all.2 fun i =>
          Filter.eventually_all.2 fun i' => ?_))
      · exact (hlt (p i / 2) (by linarith [(hp i).1])).mono fun ε hε => by linarith
      · by_cases hii : i = i'
        · exact Filter.Eventually.of_forall fun ε h => absurd hii h
        · exact (hlt _ (abs_pos.2 (sub_ne_zero.2 fun h => hii (hinj h)))).mono fun ε hε _ => hε
    obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε0, hε⟩
  have hb : ∀ j, IsBoundarySide lam₂.side f₂ j := fun j q hq => hside₂ hq
  have hl1 : l + 1 + 2 = l := by revert l; decide
  have hl2 : l + 2 + 1 = l := by revert l; decide
  have hl3 : l + 2 + 2 = l + 1 := by revert l; decide
  have cT : ∀ i, ε < 1 - p i ∧ 1 - p i + 2 * ε < 1 := fun i => ⟨h3 i, by linarith [h2 i]⟩
  have cF : ∀ i, ε < p i - ε ∧ p i - ε + 2 * ε < 1 := fun i =>
    ⟨by linarith [h2 i], by linarith [h3 i]⟩
  -- the arcs
  set y : Fin n → ℝ → Fin 3 → ℝ := fun i =>
    if κ i then fanArc (l + 2) ε (1 - p i) false else fanArc (l + 1) ε (p i - ε) true with hy
  have hyt : ∀ i, κ i = true → y i = fanArc (l + 2) ε (1 - p i) false := fun i h => by
    simp only [hy, h, if_true]
  have hyf : ∀ i, κ i = false → y i = fanArc (l + 1) ε (p i - ε) true := fun i h => by
    simp only [hy, h, Bool.false_eq_true, if_false]
  -- arcs round different vertices are separated by the coordinate at the vertex `l`
  have hsep : ∀ i i' τ τ', κ i = false → κ i' = true → y i τ ≠ y i' τ' := by
    intro i i' τ τ' hi hi' he
    rw [hyf i hi, hyt i' hi'] at he
    have e := congrFun he l
    have eL : ∀ c u, fanCurve (l + 1) ε c u l = 1 - u - (c - fanBend ε u) := fun c u => by
      have := fanCurve_add_two (l + 1) ε c u
      rwa [hl1] at this
    have eR : ∀ c u, fanCurve (l + 2) ε c u l = c - fanBend ε u := fun c u => by
      have := fanCurve_add_one (l + 2) ε c u
      rwa [hl2] at this
    rw [fanArc, fanArc, eL, eR] at e
    have hlt := hκ i i' hi hi'
    have h5 := h4 i i' (fun h => hlt.ne (congrArg p h))
    rw [abs_of_neg (by linarith)] at h5
    linarith [sub_le_fanBend hε ((p i - ε + ε) * fanTime true τ),
      fanBend_nonneg hε ((1 - p i' + ε) * fanTime false τ')]
  refine ⟨y, ⟨fun i => ?_, fun i i' _ τ _ τ' _ he => ?_, fun i b => ?_⟩, fun i => ?_, fun i => ?_⟩
  · cases hk : κ i
    · rw [hyf i hk]
      exact isFaceArc_fanArc hb _ hε (cF i).1 (cF i).2 true
    · rw [hyt i hk]
      exact isFaceArc_fanArc hb _ hε (cT i).1 (cT i).2 false
  · cases hk : κ i <;> cases hk' : κ i'
    · rw [hyf i hk, hyf i' hk'] at he
      exact hinj (by linarith [eq_of_fanCurve_eq he])
    · exact absurd he (hsep i i' τ τ' hk hk')
    · exact absurd he.symm (hsep i' i τ' τ hk' hk)
    · rw [hyt i hk, hyt i' hk'] at he
      exact hinj (by linarith [eq_of_fanCurve_eq he])
  · cases hk : κ i
    · rw [hyf i hk]
      exact exists_fanArc_eq_collarPoint _ hε (cF i).1 true b
    · rw [hyt i hk]
      exact exists_fanArc_eq_collarPoint _ hε (cT i).1 false b
  · cases hk : κ i
    · rw [hyf i hk, fanArc, fanCurve_of_ge _ hε (by simp [fanTime]; linarith [h2 i]), hl1]
      simp [fanTime]
    · rw [hyt i hk, fanArc, fanCurve_of_le _ hε (by simp [fanTime]; exact hε.le), hl2]
      simp [fanTime]
  · cases hk : κ i
    · rw [hyf i hk]
      simp only [Bool.false_eq_true, if_false, hl3, fanArc, fanCurve_self]
      simp [fanTime]
    · rw [hyt i hk]
      simp only [if_true, hl1, fanArc]
      have e := fanCurve_add_one (l + 2) ε (1 - p i) ((1 - p i + ε) * fanTime false 1)
      rw [hl2] at e
      rw [e, (fanBend_eq_iff hε (cT i).1 (by simp [fanTime])).2 (by simp [fanTime]), sub_self]

end Skein
