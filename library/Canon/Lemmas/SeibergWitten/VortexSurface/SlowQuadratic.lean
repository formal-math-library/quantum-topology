/-
Small solutions of quadratic equations.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Small solutions of quadratic equations

The equation `L x + Q x x + e = 0` has a linear part `L` and a quadratic part `Q`. Smallness is
measured by a seminorm: the norm of a vector may be large. A small error `e` has a small solution,
and small solutions are unique. The solution is the limit of the iteration `L y = -(e + Q x x)`: it
contracts for the seminorm, and in the norm up to multiples of the seminorm.

## Main results

* `SeibergWitten.exists_add_apply_add_eq_zero`: existence of a small solution.
* `SeibergWitten.eq_of_add_apply_add_eq_zero`: its uniqueness.
-/

open Filter

namespace SeibergWitten

/-- Differences of quadratic terms are small. -/
private theorem le_half_of_apply_eq {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {L : X →L[ℝ] Z} {Q : X →L[ℝ] X →L[ℝ] Z}
    {n : Seminorm ℝ X} {m : Seminorm ℝ Z} {C M R s : ℝ} (hn : ∀ x, n x ≤ C * m (L x))
    (hx : ∀ x, ‖x‖ ≤ C * ‖L x‖ + M * n x) (hm : ∀ x y, m (Q x y) ≤ C * R * (n x * n y))
    (hQ : ∀ x y, ‖Q x y‖ ≤ C * R * (n x * ‖y‖ + ‖x‖ * n y)) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hs : 4 * C ^ 2 * R * s ≤ 1) {x y D w : X} (hxs : n x ≤ s) (hys : n y ≤ s)
    (h : L w = -(Q D x + Q y D)) :
    n w ≤ n D / 2 ∧ ‖w‖ ≤ ‖D‖ / 2 + C ^ 2 * R * (‖x‖ + ‖y‖) * n D + M * n w := by
  have hD := apply_nonneg n D
  constructor
  · calc n w ≤ C * m (L w) := hn w
      _ ≤ C * (C * R * (n D * s) + C * R * (s * n D)) := by
        rw [h, map_neg_eq_map]
        gcongr
        exact (map_add_le_add m _ _).trans (add_le_add ((hm D x).trans (by gcongr))
          ((hm y D).trans (by gcongr)))
      _ = 4 * C ^ 2 * R * s * n D / 2 := by ring
      _ ≤ n D / 2 := by gcongr; exact mul_le_of_le_one_left hD hs
  · refine (hx w).trans (add_le_add_left ?_ _)
    calc C * ‖L w‖ ≤ C * (C * R * (n D * ‖x‖ + ‖D‖ * s) + C * R * (s * ‖D‖ + ‖y‖ * n D)) := by
          rw [h, norm_neg]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add ((hQ D x).trans (by gcongr))
            ((hQ y D).trans (by gcongr)))
      _ = 4 * C ^ 2 * R * s * ‖D‖ / 2 + C ^ 2 * R * (‖x‖ + ‖y‖) * n D := by ring
      _ ≤ ‖D‖ / 2 + C ^ 2 * R * (‖x‖ + ‖y‖) * n D := by
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg D) hs

/-- A sequence is Cauchy if its steps contract for a function `f`, and in the norm up to multiples
of `f`. -/
private theorem cauchySeq_of_norm_le_add {X : Type*} [NormedAddCommGroup X] {u : ℕ → X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ n, f (u (n + 2) - u (n + 1)) ≤ f (u (n + 1) - u n) / 2)
    (h' : ∀ n, ‖u (n + 2) - u (n + 1)‖ ≤ ‖u (n + 1) - u n‖ / 2 + K * f (u (n + 1) - u n)) :
    CauchySeq u := by
  have h1 (n : ℕ) : ‖u (n + 1) - u n‖ + 4 * K * f (u (n + 1) - u n) ≤
      (‖u 1 - u 0‖ + 4 * K * f (u 1 - u 0)) * (3 / 4) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linarith [h' n, mul_le_mul_of_nonneg_left (h n) hK, norm_nonneg (u (n + 1) - u n)]
  refine cauchySeq_of_le_geometric (3 / 4) (‖u 1 - u 0‖ + 4 * K * f (u 1 - u 0)) (by norm_num)
    fun n => ?_
  rw [dist_comm, dist_eq_norm]
  exact (le_add_of_nonneg_right (by have := hf (u (n + 1) - u n); positivity)).trans (h1 n)

/-- **Small solutions of quadratic equations**, measured by a seminorm. -/
theorem exists_add_apply_add_eq_zero {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z)
    (hL : Function.Surjective L) (Q : X →L[ℝ] X →L[ℝ] Z) (n : Seminorm ℝ X) (m : Seminorm ℝ Z)
    {C M R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) (hM : ∀ x, n x ≤ M * ‖x‖) (hn : ∀ x, n x ≤ C * m (L x))
    (hx : ∀ x, ‖x‖ ≤ C * ‖L x‖ + M * n x) (hm : ∀ x y, m (Q x y) ≤ C * R * (n x * n y))
    (hQ : ∀ x y, ‖Q x y‖ ≤ C * R * (n x * ‖y‖ + ‖x‖ * n y)) {e : Z}
    (he : 16 * C ^ 3 * R * m e ≤ 1) : ∃ x, L x + Q x x + e = 0 ∧ n x ≤ 2 * C * m e := by
  choose T hT using fun x => hL (-(e + Q x x))
  have he0 := apply_nonneg m e
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * C * m e := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : 4 * C ^ 2 * R * s ≤ 1 / 2 := by rw [hs]; linarith
  have hstep {x y : X} (hxs : n x ≤ s) (hys : n y ≤ s) := le_half_of_apply_eq hn hx hm hQ hC hR
    (hs1.trans (by norm_num)) hxs hys (D := x - y) (w := T x - T y) (by
      simp only [map_sub, _root_.sub_apply, hT]
      abel)
  -- the iteration from the origin
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℕ → X, u 0 = 0 ∧ ∀ i, u (i + 1) = T (u i) :=
    ⟨fun i => T^[i] 0, rfl, fun i => Function.iterate_succ_apply' T i 0⟩
  have hub (i : ℕ) : n (u i) ≤ s := by
    induction i with
    | zero => simpa [hu0] using hs0
    | succ i ih =>
      calc n (u (i + 1)) ≤ C * m (L (u (i + 1))) := hn _
        _ ≤ C * (m e + C * R * (s * s)) := by
          rw [hu, hT, map_neg_eq_map]
          gcongr
          exact (map_add_le_add m _ _).trans (add_le_add_right ((hm _ _).trans (by gcongr)) _)
        _ = s / 2 + 4 * C ^ 2 * R * s * s / 4 := by rw [hs]; ring
        _ ≤ s := by linarith [mul_le_mul_of_nonneg_right hs1 hs0]
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, ‖u i‖ ≤ K := by
    refine ⟨4 * (‖T 0‖ + |M| * s), fun i => ?_⟩
    induction i with
    | zero => rw [hu0, norm_zero]; positivity
    | succ i ih =>
      obtain ⟨h1, h2⟩ := hstep (y := 0) (hub i) (by simpa using hs0)
      rw [sub_zero] at h1 h2
      rw [norm_zero, add_zero, ← hu] at h2
      have h3 : C ^ 2 * R * ‖u i‖ * n (u i) ≤ C ^ 2 * R * ‖u i‖ * s := by gcongr; exact hub i
      have h4 : M * n (u (i + 1) - T 0) ≤ |M| * s := by
        refine mul_le_mul (le_abs_self M) ?_ (apply_nonneg n _) (abs_nonneg M)
        rw [hu]
        linarith [hub i]
      linarith [mul_le_mul_of_nonneg_right hs1 (norm_nonneg (u i)),
        norm_sub_norm_le (u (i + 1)) (T 0), norm_nonneg (T 0), mul_nonneg (abs_nonneg M) hs0]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨x, hux⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_norm_le_add (u := u)
    (apply_nonneg n) (K := C ^ 2 * R * (K + K) + |M|) (by positivity)
    (fun i => by simpa only [hu] using (hstep (hub (i + 1)) (hub i)).1) fun i => by
      obtain ⟨h1, h2⟩ := hstep (hub (i + 1)) (hub i)
      rw [← hu, ← hu] at h1 h2
      have h3 := apply_nonneg n (u (i + 1) - u i)
      have h4 : C ^ 2 * R * (‖u (i + 1)‖ + ‖u i‖) * n (u (i + 1) - u i) ≤
        C ^ 2 * R * (K + K) * n (u (i + 1) - u i) := by gcongr <;> apply hK
      have h5 : M * n (u (i + 1 + 1) - u (i + 1)) ≤ |M| * n (u (i + 1) - u i) :=
        mul_le_mul (le_abs_self M) (by linarith) (apply_nonneg n _) (abs_nonneg M)
      linarith)
  have hcont : Continuous n := (LipschitzWith.of_le_add_mul' M fun y z =>
    (le_map_add_map_sub n y z).trans (by rw [dist_eq_norm]; gcongr; exact hM _)).continuous
  refine ⟨x, tendsto_nhds_unique (f := fun i => L (u (i + 1)) + Q (u i) (u i) + e) (l := atTop)
    ?_ (tendsto_const_nhds.congr fun i => by rw [hu, hT]; abel),
    (le_of_tendsto ((hcont.tendsto x).comp hux) (.of_forall hub)).trans_eq hs⟩
  exact (((L.continuous.tendsto x).comp (hux.comp (tendsto_add_atTop_nat 1))).add
    (((Q.continuous.clm_apply continuous_id).tendsto x).comp hux)).add_const e

/-- **Uniqueness of small solutions** of quadratic equations. -/
theorem eq_of_add_apply_add_eq_zero {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : X →L[ℝ] Z) (Q : X →L[ℝ] X →L[ℝ] Z)
    (n : Seminorm ℝ X) (m : Seminorm ℝ Z) {C M R s : ℝ} (hn : ∀ x, n x ≤ C * m (L x))
    (hx : ∀ x, ‖x‖ ≤ C * ‖L x‖ + M * n x) (hm : ∀ x y, m (Q x y) ≤ C * R * (n x * n y))
    (hQ : ∀ x y, ‖Q x y‖ ≤ C * R * (n x * ‖y‖ + ‖x‖ * n y)) (hC : 1 ≤ C) (hR : 1 ≤ R)
    (hs : 4 * C ^ 2 * R * s ≤ 1) {e : Z} {x y : X} (hxs : n x ≤ s) (hys : n y ≤ s)
    (h : L x + Q x x + e = 0) (h' : L y + Q y y + e = 0) : x = y := by
  obtain ⟨h1, h2⟩ := le_half_of_apply_eq hn hx hm hQ hC hR hs hxs hys (D := x - y) (w := x - y) (by
    simp only [map_sub, _root_.sub_apply]
    rw [eq_neg_iff_add_eq_zero, ← sub_eq_zero.2 (h.trans h'.symm)]
    abel)
  have h3 : n (x - y) = 0 := le_antisymm (by linarith) (apply_nonneg n _)
  rw [h3, mul_zero, mul_zero, add_zero, add_zero] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

end SeibergWitten
