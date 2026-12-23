import Canon.Lemmas.Montesinos.Polygon.Lorentz
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Discreteness of plane reflection groups

For a mirror system in the form of signature `(2, 1)` whose chamber holds a point, only finitely
many elements of the Coxeter group move the standard basis within a given bound.  Hence a product
of two reflections in meeting lines has finite order, and every future point has a translate in
the closed chamber.

## Main results

* `PolygonPlane.finite_setOf_norm_le`
* `PolygonPlane.isOfFinOrder_of_sq_lt_one`
* `PolygonPlane.exists_pairing_nonneg`
-/

noncomputable section

open MirrorChamber

namespace PolygonPlane

variable {B : Type*} {M : CoxeterMatrix B} {n : B → Fin 3 → ℝ}

/-- The group keeps the future. -/
theorem rep_mem_future (h : IsMirrorSystem form M n) (w : M.Group) {x : Fin 3 → ℝ}
    (hx : x ∈ future) : h.rep w x ∈ future := by
  induction w using M.toCoxeterSystem.simple_induction_left generalizing x with
  | one => simpa using hx
  | mul_simple_left w i ih =>
    rw [map_mul, M.toCoxeterSystem_simple, h.rep_simple, Module.End.mul_apply]
    exact reflect_mem_future (h.unit i) (ih hx)

/-- A vector is determined by its products with the standard basis. -/
theorem abs_apply_eq_abs_form_single (x : Fin 3 → ℝ) (i : Fin 3) :
    |x i| = |form (Pi.single i 1) x| := by
  fin_cases i <;> simp [form_apply]

/-- The form is bounded by the norms. -/
theorem abs_form_le (x y : Fin 3 → ℝ) : |form x y| ≤ 3 * (‖x‖ * ‖y‖) := by
  have h : ∀ i, |x i * y i| ≤ ‖x‖ * ‖y‖ := fun i => by
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _)
  rw [form_apply, abs_le]
  obtain ⟨a0, b0⟩ := abs_le.1 (h 0)
  obtain ⟨a1, b1⟩ := abs_le.1 (h 1)
  obtain ⟨a2, b2⟩ := abs_le.1 (h 2)
  constructor <;> linarith

variable [Finite B]

/-- The chamber is open. -/
theorem isOpen_chamber : IsOpen (chamber form n) := by
  rw [show chamber form n = ⋂ i, {x | 0 < form (n i) x} by ext; simp [chamber]]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (form (n i)).continuous_of_finiteDimensional

/-- **Discreteness.**  Finitely many elements move the basis within a bound. -/
theorem finite_setOf_norm_le (h : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty)
    (C : ℝ) : {w : M.Group | ∀ i, ‖h.rep w (Pi.single i 1)‖ ≤ C}.Finite := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_chamber x hx
  set C' := max C 1
  have hC' : 0 < C' := lt_max_of_lt_right one_pos
  set ε := δ / (3 * C' * (3 * (‖x‖ + 1)) + 1) with hεdef
  have hε : 0 < ε := by rw [hεdef]; positivity
  let f : M.Group → (Fin 3 → Fin 3 → ℝ) := fun w i => h.rep w (Pi.single i 1)
  obtain ⟨t, -, ht, hcover⟩ := (ProperSpace.isCompact_closedBall (0 : Fin 3 → Fin 3 → ℝ)
    C').finite_cover_balls (half_pos hε)
  have hmem : ∀ w ∈ {w : M.Group | ∀ i, ‖h.rep w (Pi.single i 1)‖ ≤ C},
      ∃ c ∈ t, f w ∈ Metric.ball c (ε / 2) := fun w hw => by
    have : f w ∈ Metric.closedBall 0 C' := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hC'.le]
      exact fun i => (hw i).trans (le_max_left _ _)
    simpa using hcover this
  choose! c hc hfc using hmem
  refine Set.Finite.of_finite_image (ht.subset (Set.image_subset_iff.2 hc)) fun w hw w' hw' e => ?_
  have hd : ‖f w' - f w‖ < ε := by
    rw [← dist_eq_norm]
    calc dist (f w') (f w) ≤ dist (f w') (c w') + dist (c w') (f w) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hfc w' hw') (by rw [← e, dist_comm]; exact hfc w hw)
      _ = ε := add_halves ε
  refine inv_mul_eq_one.1 (h.eq_one_of_mem_chamber hx (hball ?_))
  rw [Metric.mem_ball, dist_eq_norm]
  set z := h.rep w' x - h.rep w x with hz
  have hsum : ∀ v : M.Group, h.rep v x = ∑ i, x i • h.rep v (Pi.single i 1) := fun v => by
    conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin 3 → ℝ) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp
  have hz' : ‖z‖ ≤ 3 * (‖x‖ + 1) * ε := by
    rw [hz, hsum, hsum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖x i • h.rep w' (Pi.single i 1) - x i • h.rep w (Pi.single i 1)‖
        ≤ ∑ _i : Fin 3, (‖x‖ + 1) * ε := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← smul_sub, norm_smul]
          exact mul_le_mul ((norm_le_pi_norm x i).trans (le_add_of_nonneg_right zero_le_one))
            ((norm_le_pi_norm (f w' - f w) i).trans hd.le) (norm_nonneg _) (by positivity)
      _ = 3 * (‖x‖ + 1) * ε := by rw [Finset.sum_const, Finset.card_univ]; simp; ring
  have hstep : h.rep (w⁻¹ * w') x - x = h.rep w⁻¹ z := by
    rw [hz, map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  rw [hstep]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_)
    (show 3 * C' * (3 * (‖x‖ + 1) * ε) < δ by
      have e1 : ε * (3 * C' * (3 * (‖x‖ + 1)) + 1) = δ := div_mul_cancel₀ _ (by positivity)
      nlinarith)
  rw [Real.norm_eq_abs, abs_apply_eq_abs_form_single, h.pairing_rep_left, inv_inv]
  refine (abs_form_le _ _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((hw i).trans (le_max_left _ _)) (by norm_num)) hz'
    (norm_nonneg _) (by positivity)

/-- Two group elements acting as reflections in meeting lines have a product of finite order. -/
theorem isOfFinOrder_of_sq_lt_one (h : IsMirrorSystem form M n)
    (hne : (chamber form n).Nonempty) {a b : M.Group} {u v : Fin 3 → ℝ}
    (ha : h.rep a = reflect form u) (hb : h.rep b = reflect form v) (hu : form u u = 1)
    (hv : form v v = 1) (hc : form u v ^ 2 < 1) : IsOfFinOrder (a * b) := by
  choose C hC using fun i : Fin 3 => norm_pow_le hu hv hc (Pi.single i 1)
  have hfin : (Set.range fun k : ℕ => (a * b) ^ k).Finite := by
    refine (finite_setOf_norm_le h hne (|C 0| + |C 1| + |C 2|)).subset ?_
    rintro _ ⟨k, rfl⟩ i
    simp only [map_pow, map_mul, ha, hb]
    refine (hC i k).trans ?_
    fin_cases i <;> simp <;>
      linarith [le_abs_self (C 0), le_abs_self (C 1), le_abs_self (C 2), abs_nonneg (C 0),
        abs_nonneg (C 1), abs_nonneg (C 2)]
  by_contra hnf
  exact Set.infinite_range_of_injective
    (injective_pow_iff_not_isOfFinOrder.2 hnf) hfin

/-- **Every future point has a translate in the closed chamber.** -/
theorem exists_pairing_nonneg (h : IsMirrorSystem form M n) {q p : Fin 3 → ℝ}
    (hq : q ∈ chamber form n) (hqf : q ∈ future) (hp : p ∈ future) :
    ∃ w : M.Group, ∀ i, 0 ≤ form (n i) (h.rep w p) := by
  set g : M.Group → ℝ := fun w => form q (h.rep w p) with hg
  have hneg : ∀ w, g w < 0 := fun w => form_neg hqf (rep_mem_future h w hp)
  set R := |g 1| + |form p p| + ‖q‖
  obtain ⟨C₁, hC₁⟩ := exists_norm_le (δ := -form q q) (neg_pos.2 hqf.1) R
  obtain ⟨C₂, hC₂⟩ := exists_norm_le (δ := -form p p) (neg_pos.2 hp.1)
    (|C₁| + 1 + 3 * (‖p‖ * 1))
  have hfin : {w | g 1 ≤ g w}.Finite := by
    refine (finite_setOf_norm_le h ⟨q, hq⟩ C₂).subset fun w (hw : g 1 ≤ g w) i => ?_
    have hy : ‖h.rep w p‖ ≤ C₁ := hC₁ q hqf (neg_neg _).symm
      (by linarith [abs_nonneg (g 1), abs_nonneg (form p p)]) _
      (by rw [h.pairing_rep]; linarith [abs_nonneg (g 1), norm_nonneg q])
      (by
        show |g w| ≤ R
        rw [abs_of_neg (hneg w)]
        linarith [neg_le_abs (g 1), abs_nonneg (form p p), norm_nonneg q])
    refine hC₂ (h.rep w p) (rep_mem_future h w hp) ?_ ?_ _ ?_ ?_
    · rw [h.pairing_rep, neg_neg]
    · linarith [le_abs_self C₁, norm_nonneg p]
    · rw [h.pairing_rep]
      have : |form (Pi.single i 1 : Fin 3 → ℝ) (Pi.single i 1)| = 1 := by
        fin_cases i <;> simp [form_apply]
      rw [this]
      linarith [abs_nonneg C₁, norm_nonneg p]
    · rw [h.pairing_rep]
      refine (abs_form_le _ _).trans ?_
      rw [Pi.norm_single, norm_one]
      linarith [abs_nonneg C₁]
  obtain ⟨w, hw, hmax⟩ := Set.exists_max_image _ g hfin ⟨1, show g 1 ≤ g 1 from le_rfl⟩
  refine ⟨w, fun i => le_of_not_gt fun hi => ?_⟩
  have hstep : g w < g (M.simple i * w) := by
    simp only [hg, map_mul, h.rep_simple, Module.End.mul_apply, reflect_apply, map_sub, map_smul,
      smul_eq_mul, form_comm q (n i)]
    nlinarith [mul_neg_of_neg_of_pos hi (hq i)]
  exact absurd (hmax _ (le_trans hw hstep.le)) hstep.not_ge

end PolygonPlane

end
