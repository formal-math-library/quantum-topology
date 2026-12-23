import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FirstMarks
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.GermSpokes

/-!
# The carried strip of a germ follows its schedules

The nodes and the carried spokes of a germ at a fine mesh follow the schedules of the components:
each level time is alone in the gaps next to it and inside a step, and there the spokes lean as the
cosine of the carried angle says.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.eventually_isScheduled`
-/

noncomputable section

open Set Function Real Filter
open scoped Topology RealInnerProductSpace

namespace Canon.UnorientedDiagram.Layout.IsValid

open Canon Canon.Flyping

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- **The carried strip follows its schedules.** For scheduled times of the target, a change of
parameter of each component that sends no rational to a level time, and a fine mesh with the
corners at even nodes. -/
theorem eventually_isScheduled {D : UnorientedDiagram} {P : D.Layout} {hP : P.IsValid}
    {E : LinkDiagram} {e : Fin E.numCrossings ≃ Fin D.numCrossings}
    {r : Fin E.numCrossings → Bool}
    {hedge : ∀ x, slotEquiv e r (E.edge x) =
      D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x)}
    {ι : Type*} [Fintype ι] (comp : ι ≃ Fin (hP.routeDrawing e r hedge).numPolygons)
    {start : ι → ℕ} {σ : ι → GermSchedule} {vt : ι → ℕ → ℕ}
    (hT : ∀ i, hP.IsTargetTimes e r hedge (comp i) (start i) (σ i) (vt i))
    {v : ι → ℝ → Space}
    (hv : ∀ i, Polygon.IsLevelDirection ((hP.routeDrawing e r hedge).size (comp i))
      ((hP.routeDrawing e r hedge).polygon (comp i)) (v i))
    {τ : ι → ℝ → ℝ} (hτ : ∀ i, Continuous (τ i)) (hτ' : ∀ i, StrictMono (τ i))
    (hτ₁ : ∀ i t, τ i (t + 1) = τ i t + 1)
    (hrat : ∀ i (q : ℚ), sin ((σ i).carried (τ i q)) ≠ 0)
    {ℓ : ι → ℝ → ℝ} (hℓ : ∀ i t, 0 < ℓ i t) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      (∀ i, ∀ j : ℤ, ∃ k : ℤ,
        τ i (2 * k / N) = j / (hP.routeDrawing e r hedge).size (comp i)) →
      let s := fun i => (start i : ℝ) / (hP.routeDrawing e r hedge).size (comp i)
      let p := sampled N fun i t => Polygon.curve ((hP.routeDrawing e r hedge).size (comp i))
        ((hP.routeDrawing e r hedge).polygon (comp i))
        (Polygon.uniformTime ((hP.routeDrawing e r hedge).size (comp i))) (max · 0)
        (τ i t + s i)
      let S := stripSpokes N lam (fun i t => levelNormal (v i (τ i t + s i)))
        (fun i t => v i (τ i t + s i)) (fun i t => (σ i).companion (τ i t))
        (fun i t => (σ i).twist (τ i t)) ℓ
      hP.IsScheduled e r hedge N comp start σ vt (fun i k => τ i (k / N)) p (S true) := by
  classical
  set m : ι → ℝ := fun i => ((hP.routeDrawing e r hedge).size (comp i) : ℕ) with hm_def
  have hm : ∀ i, 0 < m i := fun i => Nat.cast_pos.2 ((hP.routeDrawing e r hedge).size_pos _)
  by_cases hin : ∀ i x, sin ((σ i).carried x) = 0 → ∀ j : ℤ, x ≠ j / m i
  swap
  · -- the corners at nodes are not level
    push Not at hin
    obtain ⟨i, x, hx, j, rfl⟩ := hin
    refine .of_forall fun N _ hnode => absurd hx ?_
    obtain ⟨k, hk⟩ := hnode i j
    rw [← hk]
    have := hrat i (2 * k / N)
    push_cast at this
    exact this
  -- the level times are apart from each other and from the corners
  have hrad : ∀ i, ∃ η > (0 : ℝ), ∀ x, sin ((σ i).carried x) = 0 → ∀ y ∈ Icc (x - η) (x + η),
      0 < cos ((σ i).carried x) * cos ((σ i).carried y) ∧
        (sin ((σ i).carried y) = 0 → y = x) ∧ ∀ j : ℤ, y ≠ j / m i := by
    intro i
    obtain ⟨η, hη, hη'⟩ := exists_signRadius (f := fun x => sin ((σ i).carried x))
      (g := fun x => cos ((σ i).carried x) * sin (π * m i * x) ^ 2)
      ((continuous_cos.comp (σ i).continuous_carried).mul (by fun_prop))
      (fun x => by simpa using ((σ i).sin_cos_add_intCast true x 1).1)
      (fun x => by
        simp only [show π * m i * (x + 1) = π * m i * x +
          ((hP.routeDrawing e r hedge).size (comp i) : ℕ) * π by rw [hm_def]; ring,
          sin_add_nat_mul_pi, mul_pow, ← pow_mul, Even.neg_one_pow (even_two.mul_left _), one_mul,
          show cos ((σ i).carried (x + 1)) = cos ((σ i).carried x) by
            simpa using ((σ i).sin_cos_add_intCast true x 1).2])
      (finite_zeros (continuous_sin.comp (σ i).continuous_carried)
        (fun x hx => (σ i).eventually_height_changes true hx) isCompact_Icc)
      (fun x hx => (σ i).eventually_height_changes true hx)
      (fun x hx => mul_ne_zero (fun h => by
          simpa [hx, h] using sin_sq_add_cos_sq ((σ i).carried x))
        (pow_ne_zero 2 (sin_ne_zero_iff.2 fun n hn => hin i x hx n (by
          rw [eq_div_iff (hm i).ne']
          exact mul_left_cancel₀ pi_ne_zero (by linarith)))))
    refine ⟨η, hη, fun x hx y hy => ?_⟩
    obtain ⟨hg, hz⟩ := (hη' x hx).1 y hy
    refine ⟨?_, hz, fun j hj => ?_⟩
    · rw [mul_mul_mul_comm] at hg
      exact pos_of_mul_pos_left hg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [hj, show π * m i * (j / m i) = j * π by field_simp [(hm i).ne'],
        sin_int_mul_pi] at hg
      simp at hg
  choose η hη hrad using hrad
  filter_upwards [eventually_all.2 fun i => eventually_dist_image_lt (hτ i) (hτ₁ i) (hη i)]
    with N hclose hN0 hnode s p S
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  let t : ι → ℤ → ℝ := fun i k => τ i (k / N)
  have htmono : ∀ i, StrictMono (t i) := fun i a b hab =>
    hτ' i (div_lt_div_of_pos_right (Int.cast_lt.2 hab) hN)
  -- the gaps next to a level time are within the radius
  have hwin : ∀ i k, ∀ x ∈ Ioo (t i k) (t i (k + 1)), ∀ y ∈ Icc (t i (k - 1)) (t i (k + 2)),
      y ∈ Icc (x - η i) (x + η i) := fun i k x hx y hy => by
    have h1 := abs_lt.1 (hclose i ((k : ℝ) / N) ((k + 2 : ℤ) / N) (by
      rw [abs_le]; push_cast; constructor <;> ring_nf <;> linarith [inv_pos.2 hN]))
    have h2 := abs_lt.1 (hclose i (((k - 1 : ℤ) : ℝ) / N) ((k + 1 : ℤ) / N) (by
      rw [abs_le]; push_cast; constructor <;> ring_nf <;> linarith [inv_pos.2 hN]))
    exact ⟨by linarith [hx.2, hy.1, h2.1], by linarith [hx.1, hy.2, h1.1]⟩
  have hS : ∀ i j, S true i j = (lam / N * ℓ i (j / N)) •
      angleField (levelNormal (v i (t i j + s i))) (v i (t i j + s i))
        ((σ i).carried (t i j)) := fun i j => by
    show _ • angleField _ _ ((σ i).companion _ - (σ i).twist _) = _
    rw [(σ i).companion_sub_twist]
    rfl
  refine
    { targetTimes := hT
      strictMono := htmono
      add_period := fun i k => ?_
      corner := fun i a => ?_
      node := fun i k => rfl
      height := fun i k => ?_
      alone := fun i k x hx _ hx0 y hy => ?_
      side := fun i k x hx hx0 j hj a ha => ?_ }
  · rw [Int.cast_add, Int.cast_natCast, add_div, div_self hN.ne', hτ₁]
  · obtain ⟨k, hk⟩ := hnode i a
    exact ⟨2 * k, by simpa using hk⟩
  · have h0 := hrat i ((k : ℚ) / N)
    push_cast at h0
    rw [hS, PiLp.smul_apply, smul_eq_mul, (coord_angleField ((hv i).level _) ((hv i).norm_eq _) _).2.2,
      mul_left_comm]
    exact mul_pos (mul_pos (div_pos hlam hN) (hℓ i _)) (mul_self_pos.2 h0)
  · obtain ⟨-, hz, hj⟩ := hrad i x hx0 y (hwin i k x hx y hy)
    exact ⟨hz, fun a ha => hj a (by simpa using ha)⟩
  · intro u
    have hmono := (htmono i).monotone
    have hy := hwin i k x hx (t i j) ⟨hmono hj.1, hmono hj.2⟩
    -- the node is on the step of the level time
    have hlat : ∀ n : ℤ, (n : ℝ) / m i ∉ Icc (x - η i) (x + η i) := fun n hn =>
      (hrad i x hx0 _ hn).2.2 n rfl
    have h0 : (a : ℝ) / m i < t i j := not_le.1 fun g => hlat a
      ⟨by push_cast; linarith [hy.1], by push_cast; linarith [ha.1, hη i]⟩
    have h1 : t i j < ((a : ℝ) + 1) / m i := not_le.1 fun g => hlat (a + 1)
      ⟨by push_cast; linarith [ha.2, hη i], by push_cast; linarith [hy.2]⟩
    rw [div_lt_iff₀ (hm i)] at h0
    rw [lt_div_iff₀ (hm i)] at h1
    have hpos := (hv i).inner_edge_pos ((hP.routeDrawing e r hedge).size_pos _)
      (fun n => congrArg (hP.routeDrawing e r hedge).point
        ((hP.routeDrawing e r hedge).place_mod (comp i) n))
      (start i + a) (b := t i j * m i - a) ⟨by linarith, by linarith⟩
    rw [show (((start i + a : ℕ) : ℝ) + (t i j * m i - a)) /
        (hP.routeDrawing e r hedge).size (comp i) = t i j + s i by
      push_cast
      show _ / m i = t i j + (start i : ℝ) / m i
      field_simp [(hm i).ne']
      ring, inner_eq_sum, (hv i).level, zero_mul, add_zero, add_assoc (start i)] at hpos
    obtain ⟨w0, w1, -⟩ := coord_angleField ((hv i).level _) ((hv i).norm_eq (t i j + s i))
      ((σ i).carried (t i j))
    rw [hS, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, w0, w1]
    have hcos := (hrad i x hx0 _ hy).1
    have := mul_pos (mul_pos (mul_pos (div_pos hlam hN) (hℓ i ((j : ℝ) / N))) hcos) hpos
    simp only [u]
    linarith

end Canon.UnorientedDiagram.Layout.IsValid
