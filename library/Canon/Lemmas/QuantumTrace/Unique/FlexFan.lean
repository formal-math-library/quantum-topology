/-
A fan of corner arcs at one corner of a triangle, with one more arc that ends at a prescribed
point of another side.
-/
import Canon.Lemmas.QuantumTrace.Unique.FanArc

/-!
# A fan with a flexible arc

For finitely many points of the side `l` of a triangle, the last of which is singled out, and a
point of the side `l + 1`, there is a collared system of pairwise disjoint arcs of the triangle
(`Skein.IsArcSystem`) that start at the given points: the arc from the last point ends at the
given point of the side `l + 1`, and all the other arcs go round the first vertex of the side
`l`, to the side `l + 2` (`Skein.exists_isArcSystem_flexFan`).

The arcs round the vertex are those of `Skein.exists_isArcSystem_fan`.  The arc to the
prescribed point is a graph: with `a` the barycentric coordinate at the vertex `l + 2` and `b`
the one at the vertex `l`, it is the curve `b = Skein.flexBend p q a₀ a₁ a`, `0 ≤ a ≤ q`, where
the bend is `1 - p` up to `a₀` (the collar line over the point `p` of the side `l`), is `q - a`
from `a₁` on (the collar line over the point `q` of the side `l + 1`), and in between is a mean
of the two.  The coordinate `b` of this arc is at most `1 - p`, which separates it from the arcs
of the fan.

## Main definitions

* `Skein.flexBend p q a₀ a₁`: the bend.
* `Skein.flexCurve l p q a₀ a₁`, `Skein.flexArc l p q a₀ a₁`: the curve, and the curve run over
  `[0, 1]` at constant speed.

## Main results

* `Skein.isFaceArc_flexArc`: the flexible arc is a regular arc of a face.
* `Skein.exists_isArcSystem_flexFan`: the fan with a flexible arc.
-/

open Set Surface Surface.IdealRealization
open scoped Topology ContDiff

noncomputable section

namespace Skein

/-! ### The bend -/

/-- The bend of the flexible arc: a smooth function that is `1 - p` up to `a₀` and `q - a` from
`a₁` on, and a mean of the two in between. -/
def flexBend (p q a₀ a₁ a : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((a - a₀) / (a₁ - a₀))) * (1 - p) +
    Real.smoothTransition ((a - a₀) / (a₁ - a₀)) * (q - a)

/-- The bend of the flexible arc is smooth. -/
theorem contDiff_flexBend (p q a₀ a₁ : ℝ) : ContDiff ℝ ∞ (flexBend p q a₀ a₁) := by
  have h : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition ((a - a₀) / (a₁ - a₀)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul (contDiff_const.sub contDiff_id))

/-- Up to `a₀` the bend of the flexible arc is `1 - p`. -/
theorem flexBend_of_le {p q a₀ a₁ a : ℝ} (h01 : a₀ < a₁) (h : a ≤ a₀) :
    flexBend p q a₀ a₁ a = 1 - p := by
  rw [flexBend, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_pos.2 h01).le)]
  ring

/-- From `a₁` on the bend of the flexible arc is `q - a`. -/
theorem flexBend_of_ge {p q a₀ a₁ a : ℝ} (h01 : a₀ < a₁) (h : a₁ ≤ a) :
    flexBend p q a₀ a₁ a = q - a := by
  rw [flexBend, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 h01)).2 (by linarith))]
  ring

/-- Before `q` the bend of the flexible arc is positive. -/
theorem flexBend_pos {p q a₀ a₁ a : ℝ} (hp : p < 1) (ha : a < q) : 0 < flexBend p q a₀ a₁ a := by
  have h0 := Real.smoothTransition.nonneg ((a - a₀) / (a₁ - a₀))
  have h1 := Real.smoothTransition.le_one ((a - a₀) / (a₁ - a₀))
  unfold flexBend
  rcases h1.eq_or_lt with h | h
  · rw [h]
    linarith
  · have h2 : 0 < (1 - Real.smoothTransition ((a - a₀) / (a₁ - a₀))) * (1 - p) :=
      mul_pos (by linarith) (by linarith)
    have h3 : 0 ≤ Real.smoothTransition ((a - a₀) / (a₁ - a₀)) * (q - a) :=
      mul_nonneg h0 (by linarith)
    linarith

/-- If the bend of the flexible arc has changed to `q - a` before `p`, it is less than
`1 - a`. -/
theorem flexBend_lt {p q a₀ a₁ : ℝ} (hq : q < 1) (h01 : a₀ < a₁) (h1 : a₁ < p) (a : ℝ) :
    flexBend p q a₀ a₁ a < 1 - a := by
  rcases le_or_gt a₁ a with h | h
  · rw [flexBend_of_ge h01 h]
    linarith
  · have h0 := Real.smoothTransition.nonneg ((a - a₀) / (a₁ - a₀))
    have h1' := Real.smoothTransition.le_one ((a - a₀) / (a₁ - a₀))
    have h2 : 0 ≤ (1 - Real.smoothTransition ((a - a₀) / (a₁ - a₀))) * (p - a) :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ Real.smoothTransition ((a - a₀) / (a₁ - a₀)) * (1 - q) :=
      mul_nonneg h0 (by linarith)
    unfold flexBend
    rcases h1'.eq_or_lt with h4 | h4
    · rw [h4] at h3 ⊢
      linarith
    · have h5 : 0 < (1 - Real.smoothTransition ((a - a₀) / (a₁ - a₀))) * (p - a) :=
        mul_pos (by linarith) (by linarith)
      linarith

/-- If the bend of the flexible arc starts to change after `p + q - 1`, it is at most
`1 - p`. -/
theorem flexBend_le {p q a₀ a₁ : ℝ} (h01 : a₀ < a₁) (h0 : p + q - 1 ≤ a₀) (a : ℝ) :
    flexBend p q a₀ a₁ a ≤ 1 - p := by
  rcases le_or_gt a a₀ with h | h
  · rw [flexBend_of_le h01 h]
  · have h2 : 0 ≤ Real.smoothTransition ((a - a₀) / (a₁ - a₀)) * (a - (p + q - 1)) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    unfold flexBend
    linarith

/-! ### The curve and the arc -/

/-- The flexible curve, in barycentric coordinates: at the parameter `a` its coordinates at the
vertices `l`, `l + 1`, `l + 2` are `flexBend p q a₀ a₁ a`, the rest and `a`. -/
def flexCurve (l : Fin 3) (p q a₀ a₁ a : ℝ) : Fin 3 → ℝ := fun i =>
  if i = l then flexBend p q a₀ a₁ a else if i = l + 1 then 1 - a - flexBend p q a₀ a₁ a else a

/-- The coordinate of the flexible curve at the vertex `l`. -/
@[simp] theorem flexCurve_self (l : Fin 3) (p q a₀ a₁ a : ℝ) :
    flexCurve l p q a₀ a₁ a l = flexBend p q a₀ a₁ a := by
  simp [flexCurve]

/-- The coordinate of the flexible curve at the vertex `l + 1`. -/
@[simp] theorem flexCurve_add_one (l : Fin 3) (p q a₀ a₁ a : ℝ) :
    flexCurve l p q a₀ a₁ a (l + 1) = 1 - a - flexBend p q a₀ a₁ a := by
  have h : l + 1 ≠ l := by revert l; decide
  simp [flexCurve, h]

/-- The coordinate of the flexible curve at the vertex `l + 2`. -/
@[simp] theorem flexCurve_add_two (l : Fin 3) (p q a₀ a₁ a : ℝ) :
    flexCurve l p q a₀ a₁ a (l + 2) = a := by
  have h : l + 2 ≠ l := by revert l; decide
  have h' : l + 2 ≠ l + 1 := by revert l; decide
  simp [flexCurve, h, h']

/-- The flexible curve is smooth. -/
theorem contDiff_flexCurve (l : Fin 3) (p q a₀ a₁ : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ fun a => flexCurve l p q a₀ a₁ a i := by
  have h := contDiff_flexBend p q a₀ a₁
  unfold flexCurve
  split_ifs
  · exact h
  · exact (contDiff_const.sub contDiff_id).sub h
  · exact contDiff_id

/-- The barycentric coordinates of the flexible curve add up to `1`. -/
theorem flexCurve_sum (l : Fin 3) (p q a₀ a₁ a : ℝ) :
    flexCurve l p q a₀ a₁ a 0 + flexCurve l p q a₀ a₁ a 1 + flexCurve l p q a₀ a₁ a 2 = 1 := by
  rw [sum_fin_three_cyclic _ l, flexCurve_self, flexCurve_add_one, flexCurve_add_two]
  ring

/-- Up to the parameter `a₀` the flexible curve is the collar line over the point `p` of the
side `l`. -/
theorem flexCurve_of_le (l : Fin 3) {p q a₀ a₁ a : ℝ} (h01 : a₀ < a₁) (h : a ≤ a₀) :
    flexCurve l p q a₀ a₁ a = collarPoint l p a := by
  have h1 : l + 1 ≠ l := by revert l; decide
  have h2 : l + 2 ≠ l := by revert l; decide
  have h3 : l + 2 ≠ l + 1 := by revert l; decide
  funext i
  rcases fin_three_cyclic l i with rfl | rfl | rfl
  · rw [flexCurve_self, collarPoint, if_pos rfl, flexBend_of_le h01 h]
  · rw [flexCurve_add_one, collarPoint, if_neg h1, if_pos rfl, flexBend_of_le h01 h]
    ring
  · rw [flexCurve_add_two, collarPoint, if_neg h2, if_neg h3]

/-- From the parameter `a₁` on the flexible curve is the collar line over the point `q` of the
side `l + 1`. -/
theorem flexCurve_of_ge (l : Fin 3) {p q a₀ a₁ a : ℝ} (h01 : a₀ < a₁) (h : a₁ ≤ a) :
    flexCurve l p q a₀ a₁ a = collarPoint (l + 1) q (q - a) := by
  have h1 : l ≠ l + 1 := by revert l; decide
  have h2 : l ≠ l + 1 + 1 := by revert l; decide
  have h3 : l + 2 ≠ l + 1 := by revert l; decide
  have h4 : l + 2 = l + 1 + 1 := by revert l; decide
  funext i
  rcases fin_three_cyclic l i with rfl | rfl | rfl
  · rw [flexCurve_self, collarPoint, if_neg h1, if_neg h2, flexBend_of_ge h01 h]
  · rw [flexCurve_add_one, collarPoint, if_pos rfl, flexBend_of_ge h01 h]
    ring
  · rw [flexCurve_add_two, collarPoint, if_neg h3, if_pos h4]
    ring

/-- For the parameters from `0` to `q` the flexible curve stays in the ideal triangle. -/
theorem flexCurve_mem (l : Fin 3) {p q a₀ a₁ a : ℝ} (hp : p < 1) (hq : q < 1) (h0 : 0 < a₀)
    (h01 : a₀ < a₁) (h1p : a₁ < p) (h1q : a₁ < q) (hpq : p + q - 1 ≤ a₀) (ha : a ∈ Icc 0 q) :
    flexCurve l p q a₀ a₁ a ∈ idealTriangle := by
  obtain ⟨ha0, haq⟩ := ha
  have hb1 := flexBend_lt hq h01 h1p a
  have hb2 := flexBend_le h01 hpq a
  have hb3 : 0 ≤ flexBend p q a₀ a₁ a := by
    rcases haq.eq_or_lt with h | h
    · rw [h, flexBend_of_ge h01 h1q.le, sub_self]
    · exact (flexBend_pos hp h).le
  rw [mem_idealTriangle_iff, forall_fin_three_cyclic l, forall_fin_three_cyclic (P := fun i =>
    flexCurve l p q a₀ a₁ a i ≠ 1) l]
  simp only [flexCurve_self, flexCurve_add_one, flexCurve_add_two]
  refine ⟨⟨hb3, by linarith, ha0⟩, flexCurve_sum l p q a₀ a₁ a, ?_, ?_, ?_⟩
  · intro h
    linarith
  · intro h
    rcases ha0.eq_or_lt with h' | h'
    · rw [← h', flexBend_of_le h01 h0.le] at h
      linarith
    · linarith
  · intro h
    linarith

/-- For the parameters from `0` to `q` a barycentric coordinate of the flexible curve vanishes
exactly at the parameters `0` and `q`. -/
theorem flexCurve_eq_zero_iff (l : Fin 3) {p q a₀ a₁ a : ℝ} (hp : p < 1) (hq : q < 1)
    (h01 : a₀ < a₁) (h1p : a₁ < p) (h1q : a₁ < q) (ha : a ≤ q) :
    (∃ j, flexCurve l p q a₀ a₁ a j = 0) ↔ a = 0 ∨ a = q := by
  rw [exists_fin_three_cyclic l, flexCurve_self, flexCurve_add_one, flexCurve_add_two]
  constructor
  · rintro (h | h | h)
    · rcases ha.eq_or_lt with h' | h'
      · exact Or.inr h'
      · linarith [flexBend_pos (a₀ := a₀) (a₁ := a₁) hp h']
    · linarith [flexBend_lt hq h01 h1p a]
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (by rw [h, flexBend_of_ge h01 h1q.le, sub_self])

/-- The flexible arc: the flexible curve run over `[0, 1]` at constant speed from the parameter
`0` to the parameter `q`. -/
def flexArc (l : Fin 3) (p q a₀ a₁ : ℝ) (τ : ℝ) : Fin 3 → ℝ :=
  flexCurve l p q a₀ a₁ (q * τ)

/-- The flexible arc is a regular arc of a face whose sides are glued to no other side. -/
theorem isFaceArc_flexArc {F E : Type*} {side : F → Fin 3 → E} {f : F}
    (hb : ∀ j, IsBoundarySide side f j) (l : Fin 3) {p q a₀ a₁ : ℝ} (hp : p < 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (h0 : 0 < a₀) (h01 : a₀ < a₁) (h1p : a₁ < p) (h1q : a₁ < q)
    (hpq : p + q - 1 ≤ a₀) : IsFaceArc side f (flexArc l p q a₀ a₁) where
  contDiff := fun i => (contDiff_flexCurve l p q a₀ a₁ i).comp (contDiff_const.mul contDiff_id)
  sum_eq := fun τ => flexCurve_sum l p q a₀ a₁ _
  mem := fun τ hτ => flexCurve_mem l hp hq.2 h0 h01 h1p h1q hpq
    ⟨mul_nonneg hq.1.le hτ.1, mul_le_of_le_one_right hq.1.le hτ.2⟩
  deriv_ne := fun τ _ => ⟨l + 2, by
    have e : (fun s => flexArc l p q a₀ a₁ s (l + 2)) = fun s => q * s :=
      funext fun s => flexCurve_add_two _ _ _ _ _ _
    have hd : HasDerivAt (fun s : ℝ => q * s) (q * 1) τ := (hasDerivAt_id τ).const_mul q
    rw [e, hd.deriv, mul_one]
    exact hq.1.ne'⟩
  injOn := fun τ _ τ' _ h => by
    have h' := congrFun h (l + 2)
    simp only [flexArc, flexCurve_add_two] at h'
    exact mul_left_cancel₀ hq.1.ne' h'
  eq_zero_iff := fun τ hτ => by
    rw [flexArc, flexCurve_eq_zero_iff l hp hq.2 h01 h1p h1q
      (mul_le_of_le_one_right hq.1.le hτ.2)]
    have e1 : q * τ = 0 ↔ τ = 0 := by simp [hq.1.ne']
    have e2 : q * τ = q ↔ τ = 1 :=
      ⟨fun h => mul_left_cancel₀ hq.1.ne' (by rw [h, mul_one]), fun h => by rw [h, mul_one]⟩
    rw [e1, e2]
  boundary₀ := fun j _ => hb j
  boundary₁ := fun j _ => hb j

/-- Near its start the flexible arc runs on the collar line over the point `p` of the side `l`,
near its end on the collar line over the point `q` of the side `l + 1`, at the speed `q`. -/
theorem flexArc_eq_collarPoint (l : Fin 3) {p q a₀ a₁ : ℝ} (hq : 0 < q) (h01 : a₀ < a₁) :
    (∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam false| ≤ a₀ / q →
      flexArc l p q a₀ a₁ τ = collarPoint l p (q * |τ - endParam false|)) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam true| ≤ (q - a₁) / q →
      flexArc l p q a₀ a₁ τ = collarPoint (l + 1) q (q * |τ - endParam true|) := by
  constructor
  · intro τ hτ hδ
    have e : |τ - endParam false| = τ := by simp [endParam, abs_of_nonneg hτ.1]
    rw [e] at hδ ⊢
    exact flexCurve_of_le l h01 ((le_div_iff₀' hq).1 hδ)
  · intro τ hτ hδ
    have e : |τ - endParam true| = 1 - τ := by
      simp only [endParam, cond_true]
      rw [abs_of_nonpos (by linarith [hτ.2])]
      ring
    rw [e] at hδ ⊢
    have h := (le_div_iff₀' hq).1 hδ
    rw [flexArc, flexCurve_of_ge l h01 (by linarith)]
    congr 1
    ring

/-! ### The fan -/

/-- **A fan with a flexible arc.**  Let `p i`, `i < n`, be different points of the side `l` of a
face `f₂` whose sides are boundary sides, the point `p i₀` coming after all the others, and let
`q` be a point of the side `l + 1`.  Then there is an arc system in the face `f₂` whose `i`-th
arc starts at the point `p i` of the side `l`, the arc `i₀` ending at the point `q` of the side
`l + 1` and all the others on the side `l + 2`. -/
theorem exists_isArcSystem_flexFan {T : Type*} [TopologicalSpace T] {F₂ E₂ : Type*}
    (lam₂ : Surface.IdealTriangulation T F₂ E₂)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2) (f₂ : F₂) (l : Fin 3)
    {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hinj : Function.Injective p)
    (i₀ : Fin n) (hi₀ : ∀ i, i ≠ i₀ → p i < p i₀) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∃ y : Fin n → ℝ → Fin 3 → ℝ, IsArcSystem lam₂ (fun _ => f₂) y ∧
      (∀ i, y i 0 = Surface.collarPoint l (p i) 0) ∧
      y i₀ 1 = Surface.collarPoint (l + 1) q 0 ∧
      ∀ i, i ≠ i₀ → y i 1 (l + 2 + 2) = 0 := by
  -- a bend of the arcs of the fan smaller than all the distances in sight
  have key : ∀ {ι : Type} [Finite ι] (a : ι → ℝ), (∀ i, 0 < a i) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < a i := by
    intro ι _ a ha
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min a
      exact ⟨a j / 2, half_pos (ha j), fun i => (half_lt_self (ha j)).trans_le (hj i)⟩
  obtain ⟨ε₁, hε₁, h2'⟩ := key (fun i => p i / 2) fun i => half_pos (hp i).1
  obtain ⟨ε₂, hε₂, h3'⟩ := key (fun i => 1 - p i) fun i => sub_pos.2 (hp i).2
  obtain ⟨ε₃, hε₃, h4'⟩ := key
    (fun u : Fin n × Fin n => if u.1 = u.2 then (1 : ℝ) else |p u.1 - p u.2|) fun u => by
      split_ifs with h
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 fun h' => h (hinj h'))
  obtain ⟨ε, hε, hle₁, hle₂, hle₃⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have h2 : ∀ i, 2 * ε < p i := fun i => by linarith [h2' i]
  have h3 : ∀ i, ε < 1 - p i := fun i => hle₂.trans_lt (h3' i)
  have h4 : ∀ i i', i ≠ i' → ε < |p i - p i'| := fun i i' h => by
    have := h4' (i, i')
    rw [if_neg h] at this
    exact hle₃.trans_lt this
  -- the two places where the flexible arc changes its direction
  obtain ⟨hp0, hp1⟩ := hp i₀
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨a₀, ha₀, ha₀'⟩ := exists_between (show max 0 (p i₀ + q - 1) < min (p i₀) q from
    max_lt (lt_min hp0 hq0) (lt_min (by linarith) (by linarith)))
  obtain ⟨a₁, h01, ha₁⟩ := exists_between ha₀'
  have h0 : 0 < a₀ := (le_max_left _ _).trans_lt ha₀
  have hpq : p i₀ + q - 1 ≤ a₀ := ((le_max_right _ _).trans_lt ha₀).le
  have h1p : a₁ < p i₀ := ha₁.trans_le (min_le_left _ _)
  have h1q : a₁ < q := ha₁.trans_le (min_le_right _ _)
  have hb : ∀ j, IsBoundarySide lam₂.side f₂ j := fun j u hu => hside₂ hu
  have hl1 : l + 1 + 2 = l := by revert l; decide
  have hl3 : l + 2 + 2 = l + 1 := by revert l; decide
  have cF : ∀ i, ε < p i - ε ∧ p i - ε + 2 * ε < 1 := fun i =>
    ⟨by linarith [h2 i], by linarith [h3 i]⟩
  -- the arcs
  set y : Fin n → ℝ → Fin 3 → ℝ := fun i =>
    if i = i₀ then flexArc l (p i₀) q a₀ a₁ else fanArc (l + 1) ε (p i - ε) true with hy
  have hy0 : y i₀ = flexArc l (p i₀) q a₀ a₁ := by simp only [hy, if_true]
  have hyf : ∀ i, i ≠ i₀ → y i = fanArc (l + 1) ε (p i - ε) true := fun i h => by
    simp only [hy, if_neg h]
  -- the flexible arc is separated from the arcs of the fan by the coordinate at the vertex `l`
  have hsep : ∀ i τ τ', i ≠ i₀ → y i τ ≠ y i₀ τ' := by
    intro i τ τ' hi he
    rw [hyf i hi, hy0] at he
    have e := congrFun he l
    have eL : ∀ c u, fanCurve (l + 1) ε c u l = 1 - u - (c - fanBend ε u) := fun c u => by
      have := fanCurve_add_two (l + 1) ε c u
      rwa [hl1] at this
    rw [fanArc, flexArc, eL, flexCurve_self] at e
    have h5 := h4 i i₀ hi
    rw [abs_of_neg (by linarith [hi₀ i hi])] at h5
    linarith [sub_le_fanBend hε ((p i - ε + ε) * fanTime true τ),
      flexBend_le (q := q) h01 hpq (q * τ')]
  refine ⟨y, ⟨fun i => ?_, fun i i' _ τ _ τ' _ he => ?_, fun i b => ?_⟩, fun i => ?_, ?_,
    fun i hi => ?_⟩
  · by_cases hi : i = i₀
    · rw [hi, hy0]
      exact isFaceArc_flexArc hb l hp1 ⟨hq0, hq1⟩ h0 h01 h1p h1q hpq
    · rw [hyf i hi]
      exact isFaceArc_fanArc hb _ hε (cF i).1 (cF i).2 true
  · by_cases hi : i = i₀ <;> by_cases hi' : i' = i₀
    · rw [hi, hi']
    · rw [hi] at he
      exact absurd he.symm (hsep i' τ' τ hi')
    · rw [hi'] at he
      exact absurd he (hsep i τ τ' hi)
    · rw [hyf i hi, hyf i' hi'] at he
      exact hinj (by linarith [eq_of_fanCurve_eq he])
  · by_cases hi : i = i₀
    · rw [hi, hy0]
      obtain ⟨hc0, hc1⟩ := flexArc_eq_collarPoint l (p := p i₀) hq0 h01
      cases b
      · exact ⟨l, p i₀, q, a₀ / q, hq0, div_pos h0 hq0, hc0⟩
      · exact ⟨l + 1, q, q, (q - a₁) / q, hq0, div_pos (by linarith) hq0, hc1⟩
    · rw [hyf i hi]
      exact exists_fanArc_eq_collarPoint _ hε (cF i).1 true b
  · by_cases hi : i = i₀
    · rw [hi, hy0, flexArc, mul_zero, flexCurve_of_le l h01 h0.le]
    · rw [hyf i hi, fanArc, fanCurve_of_ge _ hε (by simp [fanTime]; linarith [h2 i]), hl1]
      simp [fanTime]
  · rw [hy0, flexArc, mul_one, flexCurve_of_ge l h01 h1q.le, sub_self]
  · rw [hyf i hi]
    simp only [hl3, fanArc, fanCurve_self]
    simp [fanTime]

end Skein
