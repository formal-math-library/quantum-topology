/-
Collared families of tangles: an isotopy of tangles whose first and last members are vertical
near their end points is replaced by one all of whose members are.
-/
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Collared families of tangles

A family of tangles is collared (`TangleB.IsCollared`) when, for the parameters within a fixed
distance of the two ends, every arc of every member runs on the vertical line through its end
point, and all other points of the members stay at a fixed positive distance from the top and
bottom faces of the box.  This file proves that a smooth family with fixed end points whose
members at the times `0` and `1` have arcs vertical near their end points can be replaced by a
collared family with the same members at these two times
(`TangleB.exists_isCollared_family`).

The family is first made constant before the time `0` and after the time `1`, then its ends are
made transversal to the faces (`TangleB.exists_transversal_family`), and finally the ends are
straightened (`TangleB.exists_isCollared_of_transversal`): near an end the horizontal position of
an arc is pulled onto the vertical line through the end point by a cut-off function of the
parameter, the heights being unchanged.  Since the height is strictly monotone along the arcs
near the ends of a transversal family, the straightened arcs are still embedded, and they stay
away from the rest of the tangle because the end points are isolated, uniformly in the time.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}


/-! ### Straightening the ends of a transversal family -/

/-- A property that holds near `t₀` uniformly over a compact set of parameters holds on all
sufficiently small closed intervals around `t₀`. -/
private theorem straighten_eventually_tube {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {R : X → ℝ → Prop} {t₀ : ℝ}
    (h : ∀ x ∈ K, ∀ᶠ z : ℝ × X in 𝓝 (t₀, x), R z.2 z.1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ t, |t - t₀| ≤ 2 * δ → R x t := by
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, R x t := hK.eventually_forall_of_forall_eventually h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT (half_pos (half_pos hε))] with δ hδ x hx t ht
  refine hball ?_ x hx
  rw [Real.dist_eq]
  linarith [hδ.2]

/-- A continuous function which is positive on a compact set is bounded below there by all
sufficiently small positive numbers. -/
private theorem straighten_eventually_two_mul_le {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {d : X → ℝ} (hd : ContinuousOn d K) (hpos : ∀ p ∈ K, 0 < d p) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p ∈ K, 2 * ρ ≤ d p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun ρ p hp => absurd hp (notMem_empty p)
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hd
    filter_upwards [Ioo_mem_nhdsGT (half_pos (hpos p₀ hp₀))] with ρ hρ p hp
    have := isMinOn_iff.1 hmin p hp
    linarith [hρ.2]

/-- The `x`-coordinate of the velocity of a differentiable space curve is the derivative of its
`x`-coordinate. -/
private theorem straighten_deriv_x {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t).1 = deriv (fun s => (γ s).1) t := by
  have h := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h.deriv.symm

/-- The `y`-coordinate of the velocity of a differentiable space curve is the derivative of its
`y`-coordinate. -/
private theorem straighten_deriv_y {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t).2.1 = deriv (fun s => (γ s).2.1) t := by
  have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h.deriv.symm

/-- The height coordinate of the velocity of a differentiable space curve is the derivative of
its height coordinate. -/
private theorem straighten_deriv_z {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t).2.2 = deriv (fun s => (γ s).2.2) t := by
  have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  exact h.deriv.symm

/-- The cut-off function of the straightening: it vanishes on `[0, η]` and on `[1 - η, 1]`, and
it is `1` on `[2η, 1 - 2η]`. -/
private noncomputable def endCut (η t : ℝ) : ℝ :=
  Real.smoothTransition (t / η - 1) * Real.smoothTransition ((1 - t) / η - 1)

/-- The cut-off function is smooth. -/
private theorem endCut_contDiff (η : ℝ) : ContDiff ℝ ∞ (endCut η) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const η).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).div_const η).sub contDiff_const))

/-- The cut-off function is nonnegative. -/
private theorem endCut_nonneg (η t : ℝ) : 0 ≤ endCut η t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The cut-off function is at most `1`. -/
private theorem endCut_le_one (η t : ℝ) : endCut η t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The cut-off function vanishes within `η` of the two ends. -/
private theorem endCut_eq_zero {η t : ℝ} (hη : 0 < η) (ht : t ≤ η ∨ 1 - η ≤ t) :
    endCut η t = 0 := by
  rcases ht with ht | ht
  · have h : t / η - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hη]
      exact ht
    rw [endCut, Real.smoothTransition.zero_of_nonpos h, zero_mul]
  · have h : (1 - t) / η - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hη]
      linarith
    rw [endCut, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- The cut-off function is `1` at distance at least `2η` from the two ends. -/
private theorem endCut_eq_one {η t : ℝ} (hη : 0 < η) (h1 : 2 * η ≤ t) (h2 : t ≤ 1 - 2 * η) :
    endCut η t = 1 := by
  have e1 : 1 ≤ t / η - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hη]
    linarith
  have e2 : 1 ≤ (1 - t) / η - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hη]
    linarith
  rw [endCut, Real.smoothTransition.one_of_one_le e1, Real.smoothTransition.one_of_one_le e2,
    mul_one]

/-- The straightened arc: the height of the arc of `T` is kept, and near the two ends the
horizontal position is pulled to that of the reference curve, the combination with weights
`1 - u` and `u` of the arcs of `T0` and `T1`. -/
private noncomputable def collarArc (T T0 T1 : TangleB a c) (u η : ℝ) (i : Fin a) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  (endCut η t * (T.arc i t).1 +
      (1 - endCut η t) * ((1 - u) * (T0.arc i t).1 + u * (T1.arc i t).1),
    endCut η t * (T.arc i t).2.1 +
      (1 - endCut η t) * ((1 - u) * (T0.arc i t).2.1 + u * (T1.arc i t).2.1),
    (T.arc i t).2.2)

/-- Where the cut-off function is `1` the straightened arc is the arc. -/
private theorem collarArc_of_endCut_eq_one {T T0 T1 : TangleB a c} {u η : ℝ} {i : Fin a} {t : ℝ}
    (h : endCut η t = 1) : collarArc T T0 T1 u η i t = T.arc i t := by
  rw [collarArc, h]
  ext <;> simp

/-- The straightened arc is smooth. -/
private theorem collarArc_contDiff (T T0 T1 : TangleB a c) (u η : ℝ) (i : Fin a) :
    ContDiff ℝ ∞ (collarArc T T0 T1 u η i) := by
  have hx : ∀ S : TangleB a c, ContDiff ℝ ∞ fun t => (S.arc i t).1 := fun S =>
    contDiff_fst.comp (S.arc_contDiff i)
  have hy : ∀ S : TangleB a c, ContDiff ℝ ∞ fun t => (S.arc i t).2.1 := fun S =>
    contDiff_fst.comp (contDiff_snd.comp (S.arc_contDiff i))
  have hz : ContDiff ℝ ∞ fun t => (T.arc i t).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (T.arc_contDiff i))
  have hν := endCut_contDiff η
  exact ((hν.mul (hx T)).add ((contDiff_const.sub hν).mul
    ((contDiff_const.mul (hx T0)).add (contDiff_const.mul (hx T1))))).prodMk
    (((hν.mul (hy T)).add ((contDiff_const.sub hν).mul
      ((contDiff_const.mul (hy T0)).add (contDiff_const.mul (hy T1))))).prodMk hz)

/-- At an end point where the three tangles agree the straightened arc passes through the common
end point. -/
private theorem collarArc_end {T T0 T1 : TangleB a c} {u η : ℝ} (hη : 0 < η) (i : Fin a) {e : ℝ}
    (he : e = 0 ∨ e = 1) (h0 : T0.arc i e = T.arc i e) (h1 : T1.arc i e = T.arc i e) :
    collarArc T T0 T1 u η i e = T.arc i e := by
  have hν : endCut η e = 0 := by
    refine endCut_eq_zero hη ?_
    rcases he with rfl | rfl
    · exact Or.inl hη.le
    · exact Or.inr (by linarith)
  rw [collarArc, hν, h0, h1]
  ext <;> simp <;> ring

/-- Each point of the straightened arc is the point of the arc with the same parameter, or it
lies in one of the two end zones and then close to the end point. -/
private theorem collarArc_zone {T T0 T1 : TangleB a c} {u η ρ : ℝ} (hη : 0 < η)
    (hvert : ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η →
      ((T0.arc i t).1 = (T.arc i e).1 ∧ (T0.arc i t).2.1 = 0) ∧
        (T1.arc i t).1 = (T.arc i e).1 ∧ (T1.arc i t).2.1 = 0)
    (hF3 : ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η →
      dist (T.arc i t) (T.arc i e) < ρ)
    (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    collarArc T T0 T1 u η i t = T.arc i t ∨
      ∃ e, (e = 0 ∨ e = 1) ∧ |t - e| ≤ 2 * η ∧
        dist (collarArc T T0 T1 u η i t) (T.arc i e) < ρ := by
  by_cases h : 2 * η ≤ t ∧ t ≤ 1 - 2 * η
  · exact Or.inl (collarArc_of_endCut_eq_one (endCut_eq_one hη h.1 h.2))
  · right
    obtain ⟨e, he, hte⟩ : ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ |t - e| ≤ 2 * η := by
      rcases not_and_or.1 h with h | h
      · exact ⟨0, Or.inl rfl, by rw [sub_zero, abs_of_nonneg ht.1]; linarith⟩
      · exact ⟨1, Or.inr rfl, by rw [abs_le]; constructor <;> linarith [ht.2]⟩
    refine ⟨e, he, hte, ?_⟩
    obtain ⟨⟨hx0, hy0⟩, hx1, hy1⟩ := hvert i e he t ht hte
    have hE : (T.arc i e).2.1 = 0 := by
      rcases he with rfl | rfl
      · exact (T.arc_zero_mem i).2.2.1
      · exact (T.arc_one_mem i).2.2.1
    have hd := hF3 i e he t ht hte
    have hν0 := endCut_nonneg η t
    have hν1 := endCut_le_one η t
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff] at hd
    simp only [collarArc, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    refine ⟨?_, ?_, hd.2.2⟩
    · have e1 : endCut η t * (T.arc i t).1 +
          (1 - endCut η t) * ((1 - u) * (T0.arc i t).1 + u * (T1.arc i t).1) - (T.arc i e).1 =
          endCut η t * ((T.arc i t).1 - (T.arc i e).1) := by
        rw [hx0, hx1]
        ring
      rw [e1, abs_mul, abs_of_nonneg hν0]
      calc endCut η t * |(T.arc i t).1 - (T.arc i e).1|
          ≤ 1 * |(T.arc i t).1 - (T.arc i e).1| :=
            mul_le_mul_of_nonneg_right hν1 (abs_nonneg _)
        _ < ρ := by rw [one_mul]; exact hd.1
    · have e1 : endCut η t * (T.arc i t).2.1 +
          (1 - endCut η t) * ((1 - u) * (T0.arc i t).2.1 + u * (T1.arc i t).2.1) -
            (T.arc i e).2.1 = endCut η t * ((T.arc i t).2.1 - (T.arc i e).2.1) := by
        rw [hy0, hy1, hE]
        ring
      rw [e1, abs_mul, abs_of_nonneg hν0]
      calc endCut η t * |(T.arc i t).2.1 - (T.arc i e).2.1|
          ≤ 1 * |(T.arc i t).2.1 - (T.arc i e).2.1| :=
            mul_le_mul_of_nonneg_right hν1 (abs_nonneg _)
        _ < ρ := by rw [one_mul]; exact hd.2.1

/-- The height is injective along a piece of an arc on which the velocity is never
horizontal. -/
private theorem collar_height_injective {T : TangleB a c} {τ : ℝ} (i : Fin a) {e : ℝ}
    (hF1 : ∀ t, |t - e| ≤ τ → (deriv (T.arc i) t).2.2 ≠ 0) {t t' : ℝ} (ht : |t - e| ≤ τ)
    (ht' : |t' - e| ≤ τ) (h : (T.arc i t).2.2 = (T.arc i t').2.2) : t = t' := by
  by_contra hne
  wlog hlt : t < t' generalizing t t'
  · exact this ht' ht h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hcont : Continuous fun s => (T.arc i s).2.2 :=
    continuous_snd.comp (continuous_snd.comp (T.arc_contDiff i).continuous)
  obtain ⟨x, hx, hx0⟩ := exists_deriv_eq_zero hlt hcont.continuousOn h
  refine hF1 x ?_ ?_
  · rw [abs_le] at ht ht' ⊢
    constructor <;> linarith [hx.1, hx.2]
  · rw [straighten_deriv_z ((T.arc_contDiff i).differentiable (by simp)).differentiableAt]
    exact hx0


/-- The tangle whose arcs are the straightened arcs of `T`, the closed components being those of
`T`, under the conditions that make the straightened arcs embedded: a piece of length `τ` at each
end of each arc on which the velocity is never horizontal, an isolation radius `ρ` around the end
points, and end zones of length `2η` that stay within `ρ` of the end points and on which the
reference tangles `T0` and `T1` are vertical. -/
private theorem exists_collarTangle (T T0 T1 : TangleB a c) {u η τ ρ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hη : 0 < η) (hητ : 2 * η ≤ τ) (hτ : τ < 1 / 2)
    (hw0 : T0.width = T.width) (hw1 : T1.width = T.width)
    (hend : ∀ i e, e = 0 ∨ e = 1 → T0.arc i e = T.arc i e ∧ T1.arc i e = T.arc i e)
    (hvert : ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η →
      ((T0.arc i t).1 = (T.arc i e).1 ∧ (T0.arc i t).2.1 = 0) ∧
        (T1.arc i t).1 = (T.arc i e).1 ∧ (T1.arc i t).2.1 = 0)
    (hF1 : ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ τ → (deriv (T.arc i) t).2.2 ≠ 0)
    (hF2 : ∀ i i' e, e = 0 ∨ e = 1 → ∀ t' ∈ Icc (0 : ℝ) 1,
      dist (T.arc i' t') (T.arc i e) < 2 * ρ → i' = i ∧ |t' - e| < τ)
    (hF2c : ∀ i j e, e = 0 ∨ e = 1 → ∀ t', 2 * ρ ≤ dist (T.circle j t') (T.arc i e))
    (hF3 : ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * η →
      dist (T.arc i t) (T.arc i e) < ρ) :
    ∃ T' : TangleB a c, T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = collarArc T T0 T1 u η i t) ∧ ∀ j t, T'.circle j t = T.circle j t := by
  have zone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, collarArc T T0 T1 u η i t = T.arc i t ∨
      ∃ e, (e = 0 ∨ e = 1) ∧ |t - e| ≤ 2 * η ∧
        dist (collarArc T T0 T1 u η i t) (T.arc i e) < ρ :=
    fun i t ht => collarArc_zone hη hvert hF3 i ht
  have hz : ∀ i t, (collarArc T T0 T1 u η i t).2.2 = (T.arc i t).2.2 := fun _ _ => rfl
  have hinj : ∀ i e, e = 0 ∨ e = 1 → ∀ t t', |t - e| ≤ τ → |t' - e| ≤ τ →
      (T.arc i t).2.2 = (T.arc i t').2.2 → t = t' :=
    fun i e he t t' ht ht' h => collar_height_injective i (hF1 i e he) ht ht' h
  refine ⟨{ width := T.width
            height := T.height
            width_pos := T.width_pos
            height_pos := T.height_pos
            arc := collarArc T T0 T1 u η
            circle := T.circle
            arc_contDiff := collarArc_contDiff T T0 T1 u η
            circle_contDiff := T.circle_contDiff
            circle_periodic := T.circle_periodic
            arc_deriv_ne_zero := ?_
            circle_deriv_ne_zero := T.circle_deriv_ne_zero
            arc_injective := ?_
            circle_injective := T.circle_injective
            arc_ne_circle := ?_
            arc_mem_openBox := ?_
            circle_mem_openBox := T.circle_mem_openBox
            arc_zero_mem := ?_
            arc_one_mem := ?_ }, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · -- the velocity does not vanish
    intro i t ht h0
    have hd : DifferentiableAt ℝ (collarArc T T0 T1 u η i) t :=
      ((collarArc_contDiff T T0 T1 u η i).differentiable (by simp)).differentiableAt
    have hdT : DifferentiableAt ℝ (T.arc i) t :=
      ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
    have hzv : (deriv (collarArc T T0 T1 u η i) t).2.2 = (deriv (T.arc i) t).2.2 := by
      rw [straighten_deriv_z hd, straighten_deriv_z hdT]
      rfl
    by_cases h1 : t ≤ τ
    · refine hF1 i 0 (Or.inl rfl) t (by rw [sub_zero, abs_of_nonneg ht.1]; exact h1) ?_
      rw [← hzv, h0]
      rfl
    by_cases h2 : 1 - τ ≤ t
    · refine hF1 i 1 (Or.inr rfl) t (by rw [abs_le]; constructor <;> linarith [ht.2]) ?_
      rw [← hzv, h0]
      rfl
    · have hev : collarArc T T0 T1 u η i =ᶠ[𝓝 t] T.arc i := by
        have hmem : Ioo (2 * η) (1 - 2 * η) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
        filter_upwards [hmem] with x hx
        exact collarArc_of_endCut_eq_one (endCut_eq_one hη hx.1.le hx.2.le)
      rw [hev.deriv_eq] at h0
      exact T.arc_deriv_ne_zero i t ht h0
  · -- no double points
    intro i i' t ht t' ht' h
    have hzz : (T.arc i t).2.2 = (T.arc i' t').2.2 := by rw [← hz i t, ← hz i' t', h]
    rcases zone i t ht with hq | ⟨e, he, hte, hqe⟩ <;>
      rcases zone i' t' ht' with hq' | ⟨e', he', hte', hqe'⟩
    · exact T.arc_injective i i' t ht t' ht' (by rw [← hq, ← hq', h])
    · have hd : dist (T.arc i t) (T.arc i' e') < 2 * ρ := by
        rw [← hq, h]
        linarith [dist_nonneg.trans_lt hqe']
      obtain ⟨rfl, hte2⟩ := hF2 i' i e' he' t ht hd
      exact ⟨rfl, hinj _ e' he' t t' hte2.le (hte'.trans hητ) hzz⟩
    · have hd : dist (T.arc i' t') (T.arc i e) < 2 * ρ := by
        rw [← hq', ← h]
        linarith [dist_nonneg.trans_lt hqe]
      obtain ⟨rfl, hte2⟩ := hF2 i i' e he t' ht' hd
      exact ⟨rfl, hinj _ e he t t' (hte.trans hητ) hte2.le hzz⟩
    · have hd : dist (T.arc i' e') (T.arc i e) < 2 * ρ := by
        calc dist (T.arc i' e') (T.arc i e)
            ≤ dist (T.arc i' e') (collarArc T T0 T1 u η i' t') +
              dist (collarArc T T0 T1 u η i' t') (T.arc i e) := dist_triangle _ _ _
          _ < ρ + ρ := add_lt_add (by rw [dist_comm]; exact hqe') (by rw [← h]; exact hqe)
          _ = 2 * ρ := by ring
      have he'mem : e' ∈ Icc (0 : ℝ) 1 := by
        rcases he' with rfl | rfl <;> simp
      obtain ⟨rfl, hee⟩ := hF2 i i' e he e' he'mem hd
      have hee' : e' = e := by
        rcases he with rfl | rfl <;> rcases he' with rfl | rfl
        · rfl
        · exfalso
          norm_num at hee
          linarith
        · exfalso
          norm_num at hee
          linarith
        · rfl
      subst hee'
      exact ⟨rfl, hinj _ e' he' t t' (hte.trans hητ) (hte'.trans hητ) hzz⟩
  · -- arcs avoid the closed components
    intro i j t ht t' h
    rcases zone i t ht with hq | ⟨e, he, hte, hqe⟩
    · exact T.arc_ne_circle i j t ht t' (by rw [← hq, h])
    · have h2 := hF2c i j e he t'
      rw [← h] at h2
      linarith [dist_nonneg.trans_lt hqe]
  · -- the interior of each arc lies in the open box
    intro i t ht
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := T.arc_mem_openBox i t ht
    obtain ⟨q1, q2, q3, q4, -, -⟩ := T0.arc_mem_openBox i t ht
    obtain ⟨r1, r2, r3, r4, -, -⟩ := T1.arc_mem_openBox i t ht
    rw [hw0] at q2
    rw [hw1] at r2
    have hν0 := endCut_nonneg η t
    have hν1 := endCut_le_one η t
    have hu' : (0 : ℝ) ≤ 1 - u := by linarith [hu.2]
    have hν' : (0 : ℝ) ≤ 1 - endCut η t := by linarith
    have e1 : (1 - u) + u = 1 := by ring
    have e2 : endCut η t + (1 - endCut η t) = 1 := by ring
    have hxr := (convex_Ioo (0 : ℝ) T.width) (mem_Ioo.2 ⟨q1, q2⟩) (mem_Ioo.2 ⟨r1, r2⟩) hu' hu.1 e1
    have hyr := (convex_Ioo (-1 : ℝ) 1) (mem_Ioo.2 ⟨q3, q4⟩) (mem_Ioo.2 ⟨r3, r4⟩) hu' hu.1 e1
    have hx := (convex_Ioo (0 : ℝ) T.width) (mem_Ioo.2 ⟨p1, p2⟩) hxr hν0 hν' e2
    have hy := (convex_Ioo (-1 : ℝ) 1) (mem_Ioo.2 ⟨p3, p4⟩) hyr hν0 hν' e2
    simp only [smul_eq_mul, mem_Ioo] at hx hy
    exact ⟨hx.1, hx.2, hy.1, hy.2, p5, p6⟩
  · intro i
    have h := hend i 0 (Or.inl rfl)
    rw [collarArc_end hη i (Or.inl rfl) h.1 h.2]
    exact T.arc_zero_mem i
  · intro i
    have h := hend i 1 (Or.inr rfl)
    rw [collarArc_end hη i (Or.inr rfl) h.1 h.2]
    exact T.arc_one_mem i


/-- A tangle with vertical ends: near the two ends of each arc the horizontal position is that of
the end point. -/
private theorem straighten_eventually_vertical {T : TangleB a c} (hT : T.HasVerticalEnds) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i e, e = 0 ∨ e = 1 → ∀ t ∈ Icc (0 : ℝ) 1, |t - e| ≤ 2 * δ →
      (T.arc i t).1 = (T.arc i e).1 ∧ (T.arc i t).2.1 = 0 := by
  rw [eventually_all]
  intro i
  obtain ⟨ε, hε, hv⟩ := hT i
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ e he t ht hte
  have hdiff : ∀ x, DifferentiableAt ℝ (T.arc i) x := fun x =>
    ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
  have hdx : ∀ x, DifferentiableAt ℝ (fun s => (T.arc i s).1) x := fun x =>
    ((contDiff_fst.comp (T.arc_contDiff i)).differentiable (by simp)).differentiableAt
  have hdy : ∀ x, DifferentiableAt ℝ (fun s => (T.arc i s).2.1) x := fun x =>
    ((contDiff_fst.comp (contDiff_snd.comp (T.arc_contDiff i))).differentiable
      (by simp)).differentiableAt
  have hte' := abs_le.1 hte
  -- on an interval where the horizontal velocity vanishes the horizontal position is constant
  have key : ∀ S : Set ℝ, Convex ℝ S → S ⊆ Icc 0 ε ∪ Icc (1 - ε) 1 → e ∈ S → t ∈ S →
      (T.arc i t).1 = (T.arc i e).1 ∧ (T.arc i t).2.1 = (T.arc i e).2.1 := by
    intro S hS hsub heS htS
    have hx := hS.norm_image_sub_le_of_norm_deriv_le (f := fun s => (T.arc i s).1) (C := 0)
      (fun x _ => hdx x) (fun x hx => by
        rw [← straighten_deriv_x (hdiff x), (hv x (hsub hx)).1, norm_zero]) heS htS
    have hy := hS.norm_image_sub_le_of_norm_deriv_le (f := fun s => (T.arc i s).2.1) (C := 0)
      (fun x _ => hdy x) (fun x hx => by
        rw [← straighten_deriv_y (hdiff x), (hv x (hsub hx)).2, norm_zero]) heS htS
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hx hy
    exact ⟨hx, hy⟩
  rcases he with rfl | rfl
  · obtain ⟨hx, hy⟩ := key (Icc 0 ε) (convex_Icc 0 ε) subset_union_left ⟨le_rfl, hε.le⟩
      ⟨ht.1, by linarith [hδ.2]⟩
    exact ⟨hx, hy.trans (T.arc_zero_mem i).2.2.1⟩
  · obtain ⟨hx, hy⟩ := key (Icc (1 - ε) 1) (convex_Icc (1 - ε) 1) subset_union_right
      ⟨by linarith, le_rfl⟩ ⟨by linarith [hδ.2], ht.2⟩
    exact ⟨hx, hy.trans (T.arc_one_mem i).2.2.1⟩

/-- In a smooth family whose arcs leave the faces transversally, the velocity is not horizontal
on a piece at each end of each arc, uniformly in the parameter of the family. -/
private theorem straighten_eventually_transversal {P : ℝ → TangleB a c} (hP : IsSmoothFamily P)
    (ht : ∀ s i, (deriv ((P s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((P s).arc i) 1).2.2 ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ 2 * δ →
      (deriv ((P s).arc i) t).2.2 ≠ 0 := by
  have key : ∀ (i : Fin a) (e : ℝ), (∀ s, (deriv ((P s).arc i) e).2.2 ≠ 0) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t - e| ≤ 2 * δ →
        (deriv ((P s).arc i) t).2.2 ≠ 0 := by
    intro i e hne
    refine straighten_eventually_tube isCompact_Icc fun s _ => ?_
    have h := (Reidemeister.Smooth.contDiff_deriv_moving (γ := fun s => (P s).arc i)
      (hP.contDiff_arc i)).continuous
    have hc : Continuous fun z : ℝ × ℝ => (deriv ((P z.2).arc i) z.1).2.2 :=
      continuous_snd.comp (continuous_snd.comp (h.comp continuous_swap))
    exact hc.continuousAt.eventually_ne (hne s)
  have k0 := fun i => key i 0 fun s => (ht s i).1
  have k1 := fun i => key i 1 fun s => (ht s i).2
  filter_upwards [eventually_all.2 k0, eventually_all.2 k1] with δ hδ0 hδ1 s hs i e he t hte
  rcases he with rfl | rfl
  · exact hδ0 i s hs t hte
  · exact hδ1 i s hs t hte

/-- In a smooth family the arcs stay close to their end points near the ends, uniformly in the
parameter of the family. -/
private theorem straighten_eventually_near {P : ℝ → TangleB a c} (hP : IsSmoothFamily P) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i e, e = 0 ∨ e = 1 → ∀ t, |t - e| ≤ 2 * δ →
      dist ((P s).arc i t) ((P s).arc i e) < ρ := by
  have key : ∀ (i : Fin a) (e : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      |t - e| ≤ 2 * δ → dist ((P s).arc i t) ((P s).arc i e) < ρ := by
    intro i e
    refine straighten_eventually_tube isCompact_Icc fun s _ => ?_
    have hA : Continuous fun p : ℝ × ℝ => (P p.1).arc i p.2 := (hP.contDiff_arc i).continuous
    have hc : Continuous fun z : ℝ × ℝ => dist ((P z.2).arc i z.1) ((P z.2).arc i e) :=
      (hA.comp continuous_swap).dist (hA.comp (continuous_snd.prodMk continuous_const))
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hρ)
  filter_upwards [eventually_all.2 fun i => key i 0, eventually_all.2 fun i => key i 1]
    with δ hδ0 hδ1 s hs i e he t hte
  rcases he with rfl | rfl
  · exact hδ0 i s hs t hte
  · exact hδ1 i s hs t hte

/-- In a smooth family the end points of the arcs are isolated from the rest of the arcs,
uniformly in the parameter of the family: a point of an arc close to an end point lies on the
piece of length `τ` at that end of the same arc. -/
private theorem straighten_eventually_isolated {P : ℝ → TangleB a c} (hP : IsSmoothFamily P)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i i' e, e = 0 ∨ e = 1 →
      ∀ t' ∈ Icc (0 : ℝ) 1, dist ((P s).arc i' t') ((P s).arc i e) < 2 * ρ →
        i' = i ∧ |t' - e| < τ := by
  have key : ∀ (i i' : Fin a) (e : ℝ), e ∈ Icc (0 : ℝ) 1 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        dist ((P s).arc i' t') ((P s).arc i e) < 2 * ρ → i' = i ∧ |t' - e| < τ := by
    intro i i' e he
    have hA : ∀ k : Fin a, Continuous fun p : ℝ × ℝ => (P p.1).arc k p.2 := fun k =>
      (hP.contDiff_arc k).continuous
    have hd : Continuous fun p : ℝ × ℝ => dist ((P p.1).arc i' p.2) ((P p.1).arc i e) :=
      (hA i').dist ((hA i).comp (continuous_fst.prodMk continuous_const))
    have hclosed : IsClosed {p : ℝ × ℝ | i' = i → τ ≤ |p.2 - e|} := by
      by_cases hii : i' = i
      · have e1 : {p : ℝ × ℝ | i' = i → τ ≤ |p.2 - e|} = {p : ℝ × ℝ | τ ≤ |p.2 - e|} := by
          ext p
          exact ⟨fun h => h hii, fun h _ => h⟩
        rw [e1]
        exact isClosed_le continuous_const
          (continuous_abs.comp (continuous_snd.sub continuous_const))
      · have e1 : {p : ℝ × ℝ | i' = i → τ ≤ |p.2 - e|} = univ := by
          ext p
          exact ⟨fun _ => trivial, fun _ h => absurd h hii⟩
        rw [e1]
        exact isClosed_univ
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {p : ℝ × ℝ | i' = i → τ ≤ |p.2 - e|}) :=
      (isCompact_Icc.prod isCompact_Icc).inter_right hclosed
    have hpos : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p : ℝ × ℝ | i' = i → τ ≤ |p.2 - e|},
        0 < dist ((P p.1).arc i' p.2) ((P p.1).arc i e) := by
      rintro ⟨s, t'⟩ ⟨⟨hs, ht'⟩, hcond⟩
      refine dist_pos.2 fun heq => ?_
      obtain ⟨hii, hte⟩ := (P s).arc_injective i' i t' ht' e he heq
      have h2 : τ ≤ |t' - e| := hcond hii
      rw [hte, sub_self, abs_zero] at h2
      linarith
    filter_upwards [straighten_eventually_two_mul_le hK hd.continuousOn hpos]
      with ρ hρ s hs t' ht' hlt
    by_contra hcon
    have hmem : (s, t') ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {p : ℝ × ℝ | i' = i → τ ≤ |p.2 - e|} :=
      ⟨⟨hs, ht'⟩, fun hii => not_lt.1 fun hlt' => hcon ⟨hii, hlt'⟩⟩
    exact absurd (hρ _ hmem) (not_le.2 hlt)
  have k0 := fun i i' => key i i' 0 ⟨le_rfl, zero_le_one⟩
  have k1 := fun i i' => key i i' 1 ⟨zero_le_one, le_rfl⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (k0 i),
    eventually_all.2 fun i => eventually_all.2 (k1 i)] with ρ h0 h1 s hs i i' e he t' ht' hlt
  rcases he with rfl | rfl
  · exact h0 i i' s hs t' ht' hlt
  · exact h1 i i' s hs t' ht' hlt

/-- In a smooth family the end points of the arcs stay away from the closed components, uniformly
in the parameter of the family. -/
private theorem straighten_eventually_off_circles {P : ℝ → TangleB a c}
    (hP : IsSmoothFamily P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j e, e = 0 ∨ e = 1 → ∀ t',
      2 * ρ ≤ dist ((P s).circle j t') ((P s).arc i e) := by
  have key : ∀ (i : Fin a) (j : Fin c) (e : ℝ), e ∈ Icc (0 : ℝ) 1 → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t', 2 * ρ ≤ dist ((P s).circle j t') ((P s).arc i e) := by
    intro i j e he
    have hd : Continuous fun p : ℝ × ℝ => dist ((P p.1).circle j p.2) ((P p.1).arc i e) :=
      (hP.contDiff_circle j).continuous.dist
        ((hP.contDiff_arc i).continuous.comp (continuous_fst.prodMk continuous_const))
    have hpos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        0 < dist ((P p.1).circle j p.2) ((P p.1).arc i e) := by
      rintro ⟨s, t'⟩ -
      exact dist_pos.2 fun heq => (P s).arc_ne_circle i j e he t' heq.symm
    filter_upwards [straighten_eventually_two_mul_le (isCompact_Icc.prod isCompact_Icc)
      hd.continuousOn hpos] with ρ hρ s hs t'
    have hfr : (P s).circle j (Int.fract t') = (P s).circle j t' := by
      have h1 := ((P s).circle_periodic j).sub_int_mul_eq (x := t') ⌊t'⌋
      rw [mul_one] at h1
      exact h1
    rw [← hfr]
    exact hρ (s, Int.fract t') ⟨hs, Int.fract_nonneg t', (Int.fract_lt_one t').le⟩
  have k0 := fun i j => key i j 0 ⟨le_rfl, zero_le_one⟩
  have k1 := fun i j => key i j 1 ⟨zero_le_one, le_rfl⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (k0 i),
    eventually_all.2 fun i => eventually_all.2 (k1 i)] with ρ h0 h1 s hs i j e he t'
  rcases he with rfl | rfl
  · exact h0 i j s hs t'
  · exact h1 i j s hs t'

/-- In a smooth family the parts of the arcs away from the ends, and the closed components, stay
away from the top and bottom faces, uniformly in the parameter of the family. -/
private theorem straighten_eventually_heights {P : ℝ → TangleB a c} (hP : IsSmoothFamily P)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ t ∈ Icc η (1 - η), 2 * ζ ≤ ((P s).arc i t).2.2 ∧
        2 * ζ ≤ (P 0).height - ((P s).arc i t).2.2) ∧
      ∀ j t, 2 * ζ ≤ ((P s).circle j t).2.2 ∧ 2 * ζ ≤ (P 0).height - ((P s).circle j t).2.2 := by
  have hza : ∀ i : Fin a, Continuous fun p : ℝ × ℝ => ((P p.1).arc i p.2).2.2 := fun i =>
    continuous_snd.comp (continuous_snd.comp (hP.contDiff_arc i).continuous)
  have hzc : ∀ j : Fin c, Continuous fun p : ℝ × ℝ => ((P p.1).circle j p.2).2.2 := fun j =>
    continuous_snd.comp (continuous_snd.comp (hP.contDiff_circle j).continuous)
  have hKa : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η)) := isCompact_Icc.prod isCompact_Icc
  have hKc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have ha1 : ∀ i : Fin a, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
      2 * ζ ≤ ((P p.1).arc i p.2).2.2 := fun i =>
    straighten_eventually_two_mul_le hKa (hza i).continuousOn fun p hp =>
      ((P p.1).arc_mem_openBox i p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).2.2.2.2.1
  have ha2 : ∀ i : Fin a, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc η (1 - η),
      2 * ζ ≤ (P 0).height - ((P p.1).arc i p.2).2.2 := fun i =>
    straighten_eventually_two_mul_le hKa (continuous_const.sub (hza i)).continuousOn fun p hp => by
      have h := ((P p.1).arc_mem_openBox i p.2
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩).2.2.2.2.2
      rw [hP.height_eq p.1 0] at h
      linarith
  have hc1 : ∀ j : Fin c, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      2 * ζ ≤ ((P p.1).circle j p.2).2.2 := fun j =>
    straighten_eventually_two_mul_le hKc (hzc j).continuousOn fun p _ =>
      ((P p.1).circle_mem_openBox j p.2).2.2.2.2.1
  have hc2 : ∀ j : Fin c, ∀ᶠ ζ in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      2 * ζ ≤ (P 0).height - ((P p.1).circle j p.2).2.2 := fun j =>
    straighten_eventually_two_mul_le hKc (continuous_const.sub (hzc j)).continuousOn fun p _ => by
      have h := ((P p.1).circle_mem_openBox j p.2).2.2.2.2.2
      rw [hP.height_eq p.1 0] at h
      linarith
  filter_upwards [eventually_all.2 ha1, eventually_all.2 ha2, eventually_all.2 hc1,
    eventually_all.2 hc2] with ζ h1 h2 h3 h4 s hs
  refine ⟨fun i t ht => ⟨h1 i (s, t) ⟨hs, ht⟩, h2 i (s, t) ⟨hs, ht⟩⟩, fun j t => ?_⟩
  have hfr : (P s).circle j (Int.fract t) = (P s).circle j t := by
    have h := ((P s).circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at h
    exact h
  have hmem : (s, Int.fract t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hs, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rw [← hfr]
  exact ⟨h3 j _ hmem, h4 j _ hmem⟩


/-- **Straightening the ends.** A smooth family of tangles with fixed end points which is constant
before time `0` and after time `1`, whose first and last members have vertical ends, and whose arcs
leave the top and bottom faces transversally at all times, can be replaced by a collared family
with the same members before time `0` and after time `1`.

Near its two ends each arc keeps its height while its horizontal position is pulled, by a cut-off
function of the parameter of the arc, to that of the corresponding arc of the first and last
members, which is the vertical line through the end point. Transversality makes the height a
parameter along the end pieces, so the new arcs stay embedded. -/
theorem exists_isCollared_of_transversal {P : ℝ → TangleB a c} (hP : IsSmoothFamily P)
    (hE : HasFixedEnds P) (h0 : ∀ s ≤ 0, P s = P 0) (h1 : ∀ s, 1 ≤ s → P s = P 1)
    (hv0 : (P 0).HasVerticalEnds) (hv1 : (P 1).HasVerticalEnds)
    (ht : ∀ s i, (deriv ((P s).arc i) 0).2.2 ≠ 0 ∧ (deriv ((P s).arc i) 1).2.2 ≠ 0) :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ (∀ s ≤ 0, G s = P 0) ∧
      (∀ s, 1 ≤ s → G s = P 1) ∧ ∃ η ζ, IsCollared G η ζ := by
  -- every member of the family is a member with parameter in `[0, 1]`
  have hclamp : ∀ s : ℝ, ∃ s' ∈ Icc (0 : ℝ) 1, P s = P s' := by
    intro s
    rcases le_total s 0 with hs | hs
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0 s hs⟩
    rcases le_total 1 s with hs1 | hs1
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1 s hs1⟩
    · exact ⟨s, ⟨hs, hs1⟩, rfl⟩
  -- the length `2 * δ₁` of the end pieces on which the velocity is not horizontal
  obtain ⟨δ₁, ⟨hF1, hδ₁⟩, hδ₁pos⟩ := (((straighten_eventually_transversal hP ht).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).and self_mem_nhdsWithin).exists
  have hδ₁pos : 0 < δ₁ := hδ₁pos
  -- the isolation radius
  obtain ⟨ρ, ⟨hF2, hF2c⟩, hρ⟩ := (((straighten_eventually_isolated hP
    (show 0 < 2 * δ₁ by linarith)).and (straighten_eventually_off_circles hP)).and
    self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  -- the length of the collar
  obtain ⟨η, ⟨⟨⟨hF3, hV0⟩, hV1⟩, hηδ⟩, hη⟩ := (((((straighten_eventually_near hP hρ).and
    (straighten_eventually_vertical hv0)).and (straighten_eventually_vertical hv1)).and
    (Ioo_mem_nhdsGT hδ₁pos)).and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have hηδ : η < δ₁ := hηδ.2
  have hδ₁4 : δ₁ < 1 / 4 := hδ₁.2
  -- the distance of the rest from the faces
  obtain ⟨ζ, hZ, hζ⟩ := ((straighten_eventually_heights hP hη).and self_mem_nhdsWithin).exists
  have hζ : 0 < ζ := hζ
  -- the straightened tangles
  have hT : ∀ s, ∃ T' : TangleB a c, T'.width = (P s).width ∧ T'.height = (P s).height ∧
      (∀ i t, T'.arc i t = collarArc (P s) (P 0) (P 1) (Real.smoothTransition s) η i t) ∧
      ∀ j t, T'.circle j t = (P s).circle j t := by
    intro s
    obtain ⟨s', hs', hss'⟩ := hclamp s
    refine exists_collarTangle (P s) (P 0) (P 1) (τ := 2 * δ₁) (ρ := ρ)
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ hη (by linarith)
      (by linarith) (hP.width_eq 0 s) (hP.width_eq 1 s) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i e he
      rcases he with rfl | rfl
      · exact ⟨hE.arc_zero 0 s i, hE.arc_zero 1 s i⟩
      · exact ⟨hE.arc_one 0 s i, hE.arc_one 1 s i⟩
    · intro i e he t ht hte
      have hEe : ∀ r, (P r).arc i e = (P s).arc i e := by
        intro r
        rcases he with rfl | rfl
        · exact hE.arc_zero r s i
        · exact hE.arc_one r s i
      have a0 := hV0 i e he t ht hte
      have a1 := hV1 i e he t ht hte
      rw [hEe 0] at a0
      rw [hEe 1] at a1
      exact ⟨a0, a1⟩
    · rw [hss']
      exact hF1 s' hs'
    · rw [hss']
      exact hF2 s' hs'
    · rw [hss']
      exact hF2c s' hs'
    · rw [hss']
      exact fun i e he t _ hte => hF3 s' hs' i e he t hte
  choose G hGw hGh hGa hGc using hT
  refine ⟨G, ?_, ?_, ?_, ?_, η, ζ, hη, by linarith, hζ, ?_, ?_, ?_, ?_⟩
  · -- the family is smooth
    refine IsSmoothFamily.of_forall (fun s => by rw [hGw, hGw]; exact hP.width_eq s 0)
      (fun s => by rw [hGh, hGh]; exact hP.height_eq s 0) (fun i => ?_) (fun j => ?_)
    · have e : (fun p : ℝ × ℝ => (G p.1).arc i p.2) = fun p : ℝ × ℝ =>
          collarArc (P p.1) (P 0) (P 1) (Real.smoothTransition p.1) η i p.2 :=
        funext fun p => hGa _ _ _
      rw [e]
      have hν : ContDiff ℝ ∞ fun p : ℝ × ℝ => endCut η p.2 :=
        (endCut_contDiff η).comp contDiff_snd
      have hθ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have hA := hP.contDiff_arc i
      have hA0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (P 0).arc i p.2 :=
        ((P 0).arc_contDiff i).comp contDiff_snd
      have hA1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (P 1).arc i p.2 :=
        ((P 1).arc_contDiff i).comp contDiff_snd
      have hx : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).1 :=
        fun hf => contDiff_fst.comp hf
      have hy : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).2.1 :=
        fun hf => contDiff_fst.comp (contDiff_snd.comp hf)
      have hz : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p => (f p).2.2 :=
        fun hf => contDiff_snd.comp (contDiff_snd.comp hf)
      exact ((hν.mul (hx hA)).add ((contDiff_const.sub hν).mul
        (((contDiff_const.sub hθ).mul (hx hA0)).add (hθ.mul (hx hA1))))).prodMk
        (((hν.mul (hy hA)).add ((contDiff_const.sub hν).mul
          (((contDiff_const.sub hθ).mul (hy hA0)).add (hθ.mul (hy hA1))))).prodMk (hz hA))
    · have e : (fun p : ℝ × ℝ => (G p.1).circle j p.2) = fun p : ℝ × ℝ => (P p.1).circle j p.2 :=
        funext fun p => hGc _ _ _
      rw [e]
      exact hP.contDiff_circle j
  · -- the end points do not move
    refine HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_)
    · rw [hGa, hGa, collarArc_end hη i (Or.inl rfl) (hE.arc_zero 0 s i) (hE.arc_zero 1 s i),
        collarArc_end hη i (Or.inl rfl) (hE.arc_zero 0 0 i) (hE.arc_zero 1 0 i)]
      exact hE.arc_zero s 0 i
    · rw [hGa, hGa, collarArc_end hη i (Or.inr rfl) (hE.arc_one 0 s i) (hE.arc_one 1 s i),
        collarArc_end hη i (Or.inr rfl) (hE.arc_one 0 0 i) (hE.arc_one 1 0 i)]
      exact hE.arc_one s 0 i
  · -- before time `0` nothing is changed
    intro s hs
    refine ext_of (by rw [hGw, h0 s hs]) (by rw [hGh, h0 s hs]) (fun i t => ?_)
      (fun j t => by rw [hGc, h0 s hs])
    rw [hGa, h0 s hs, collarArc, Real.smoothTransition.zero_of_nonpos hs]
    ext <;> simp <;> ring
  · -- after time `1` nothing is changed
    intro s hs
    refine ext_of (by rw [hGw, h1 s hs]) (by rw [hGh, h1 s hs]) (fun i t => ?_)
      (fun j t => by rw [hGc, h1 s hs])
    rw [hGa, h1 s hs, collarArc, Real.smoothTransition.one_of_one_le hs]
    ext <;> simp <;> ring
  · -- the collar at the beginning of the arcs
    intro s i t ht
    have hν : endCut η t = 0 := endCut_eq_zero hη (Or.inl ht.2)
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
    have hte : |t - 0| ≤ 2 * η := by
      rw [sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    obtain ⟨a0x, a0y⟩ := hV0 i 0 (Or.inl rfl) t ht01 hte
    obtain ⟨a1x, a1y⟩ := hV1 i 0 (Or.inl rfl) t ht01 hte
    rw [hGa, hGa, collarArc_end hη i (Or.inl rfl) (hE.arc_zero 0 s i) (hE.arc_zero 1 s i)]
    simp only [collarArc, hν, a0x, a0y, a1x, a1y]
    rw [hE.arc_zero 1 0 i, hE.arc_zero s 0 i]
    constructor <;> ring
  · -- the collar at the end of the arcs
    intro s i t ht
    have hν : endCut η t = 0 := endCut_eq_zero hη (Or.inr ht.1)
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hte : |t - 1| ≤ 2 * η := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    obtain ⟨a0x, a0y⟩ := hV0 i 1 (Or.inr rfl) t ht01 hte
    obtain ⟨a1x, a1y⟩ := hV1 i 1 (Or.inr rfl) t ht01 hte
    rw [hGa, hGa, collarArc_end hη i (Or.inr rfl) (hE.arc_one 0 s i) (hE.arc_one 1 s i)]
    simp only [collarArc, hν, a0x, a0y, a1x, a1y]
    rw [hE.arc_one 1 0 i, hE.arc_one s 0 i]
    constructor <;> ring
  · -- the arcs away from their ends stay away from the faces
    intro s i t ht
    obtain ⟨s', hs', hss'⟩ := hclamp s
    have h := (hZ s' hs').1 i t ht
    rw [hGa, hGh, hP.height_eq s 0]
    show ζ ≤ ((P s).arc i t).2.2 ∧ ((P s).arc i t).2.2 ≤ (P 0).height - ζ
    rw [hss']
    constructor <;> linarith [h.1, h.2]
  · -- the closed components stay away from the faces
    intro s j t
    obtain ⟨s', hs', hss'⟩ := hclamp s
    have h := (hZ s' hs').2 j t
    rw [hGc, hGh, hP.height_eq s 0, hss']
    constructor <;> linarith [h.1, h.2]

/-- Normalisation of an isotopy of tangles near the faces of the box.  A smooth family of
tangles with fixed end points whose members at the times `0` and `1` have arcs vertical near
their end points can be replaced by a collared family with the same members at these times: it
is the member at time `0` before `0` and the member at time `1` after `1`, and at all times the
arcs run on the vertical lines through their end points near their ends while all other points
keep a fixed distance from the top and bottom faces. -/
theorem exists_isCollared_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) (h0 : (F 0).HasVerticalEnds) (h1 : (F 1).HasVerticalEnds) :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ (∀ u ≤ 0, G u = F 0) ∧
      (∀ u, 1 ≤ u → G u = F 1) ∧ ∃ η ζ, IsCollared G η ζ := by
  have e0 : ∀ s : ℝ, s ≤ 0 → Real.smoothTransition s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos hs
  have e1 : ∀ s : ℝ, 1 ≤ s → Real.smoothTransition s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le hs
  have hF' : IsSmoothFamily fun s => F (Real.smoothTransition s) :=
    hF.comp Real.smoothTransition.contDiff
  have hE' : HasFixedEnds fun s => F (Real.smoothTransition s) := hE.comp _
  have z0 : F (Real.smoothTransition 0) = F 0 := by rw [e0 0 le_rfl]
  have z1 : F (Real.smoothTransition 1) = F 1 := by rw [e1 1 le_rfl]
  obtain ⟨P, hP, hPE, hP0, hP1, hPt⟩ := exists_transversal_family hF' hE'
    (fun s hs => by simp only [e0 s hs, e0 0 le_rfl])
    (fun s hs => by simp only [e1 s hs, e1 1 le_rfl])
    (by simpa only [z0] using h0) (by simpa only [z1] using h1)
  have p0 : P 0 = F 0 := (hP0 0 le_rfl).trans z0
  have p1 : P 1 = F 1 := (hP1 1 le_rfl).trans z1
  obtain ⟨G, hG, hGE, hG0, hG1, hcol⟩ := exists_isCollared_of_transversal hP hPE
    (fun s hs => (hP0 s hs).trans (hP0 0 le_rfl).symm)
    (fun s hs => (hP1 s hs).trans (hP1 1 le_rfl).symm)
    (by rw [p0]; exact h0) (by rw [p1]; exact h1) hPt
  exact ⟨G, hG, hGE, fun u hu => (hG0 u hu).trans p0, fun u hu => (hG1 u hu).trans p1, hcol⟩

end TangleB
