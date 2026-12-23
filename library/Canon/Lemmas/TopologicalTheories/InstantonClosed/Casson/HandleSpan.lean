/-
Velocities of twist words at tuples all of whose commutators differ from one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerVelocity
import Canon.Lemmas.SU2Rep.Ergodicity.MixingTransitive

/-!
# Twist velocities where no commutator is trivial

At a tuple with all commutators different from `1` the velocities of identity words fill the
kernel of the differential of the relator.  Moving along the curves of single handles keeps all
commutators, so the velocity of a curve joining two handles, read at all points of the two
fibres, moves the first commutator in every direction.  What is left moves in each handle
separately and is spanned by the two twists and by the second twist at a point one first twist
away.

## Main definitions

* `FarTopology.InstantonClosed.Casson.adAct`: conjugation of matrices by an element of `SU(2)`.
* `FarTopology.InstantonClosed.Casson.HandleReach`: being joined by a word keeping commutators.

## Main results

* `FarTopology.InstantonClosed.Casson.handle_twistVelocity_span`
-/

open Matrix WittenVolume SU2Rep Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- Conjugation of matrices by an element of `SU(2)`, as a linear map. -/
def adAct (p : specialUnitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LinearMap.mulLeft ℝ p.1).comp (LinearMap.mulRight ℝ (p⁻¹).1)

/-- The value of a conjugation. -/
theorem adAct_apply (p : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adAct p X = p.1 * X * (p⁻¹).1 := by
  simp [adAct, mul_assoc]

/-- Conjugation by a product. -/
theorem adAct_adAct (p q : specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adAct p (adAct q X) = adAct (p * q) X := by
  simp [adAct_apply, _root_.mul_inv_rev, mul_assoc]

/-- Conjugation by `1`. -/
theorem adAct_one (X : Matrix (Fin 2) (Fin 2) ℂ) : adAct 1 X = X := by
  simp [adAct_apply]

/-- Conjugation keeps `su(2)`. -/
theorem adAct_mem (p : specialUnitaryGroup (Fin 2) ℂ) {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ su2) : adAct p X ∈ su2 := by
  rw [adAct_apply]
  exact conj_mem_su2 p hX

/-- Conjugation is adjoint to the conjugation by the inverse. -/
theorem trace_mul_adAct (p : specialUnitaryGroup (Fin 2) ℂ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (X * adAct p Y).trace = (adAct p⁻¹ X * Y).trace := by
  rw [adAct_apply, adAct_apply, inv_inv, Matrix.trace_mul_comm X, mul_assoc,
    Matrix.trace_mul_comm (p⁻¹.1 * X * p.1), mul_assoc p.1, Matrix.trace_mul_comm p.1]
  simp only [mul_assoc]

/-- An element is a real multiple of `1` plus its part in `su(2)`. -/
theorem coe_eq_add_imPart (A : specialUnitaryGroup (Fin 2) ℂ) :
    A.1 = (A.1 0 0).re • (1 : Matrix (Fin 2) (Fin 2) ℂ) + imPart A :=
  coe_eq_smul_one_add A

/-- The part in `su(2)` is fixed by its element. -/
theorem adAct_imPart (A : specialUnitaryGroup (Fin 2) ℂ) : adAct A (imPart A) = imPart A := by
  have h : imPart A = A.1 - (A.1 0 0).re • 1 := eq_sub_of_add_eq' (coe_eq_add_imPart A).symm
  have hA : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  rw [adAct_apply, h]
  simp [mul_sub, sub_mul, mul_assoc, hA]

/-- Elements whose parts in `su(2)` commute, commute. -/
theorem commute_of_imPart {A B : specialUnitaryGroup (Fin 2) ℂ}
    (h : imPart A * imPart B = imPart B * imPart A) : Commute A B := by
  apply Subtype.ext
  show A.1 * B.1 = B.1 * A.1
  rw [coe_eq_add_imPart A, coe_eq_add_imPart B]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- The trace of a traceless matrix times an element only sees the part in `su(2)`. -/
theorem trace_mul_imPart {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : Y.trace = 0)
    (A : specialUnitaryGroup (Fin 2) ℂ) : (Y * imPart A).trace = (Y * A.1).trace := by
  conv_rhs => rw [coe_eq_add_imPart A]
  simp [mul_add, hY]

/-- With `c ≠ 1`, every vector of `su(2)` is a multiple of the part of an element `b` whose half
trace does not change when multiplied by `c`. -/
theorem exists_smul_imPart_eq {c : specialUnitaryGroup (Fin 2) ℂ} (hc : c ≠ 1)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) :
    ∃ (r : ℝ) (b : specialUnitaryGroup (Fin 2) ℂ),
      halfTrace (c * b) = halfTrace b ∧ X = r • imPart b := by
  obtain ⟨x, y, z, rfl⟩ := mem_su2_iff_exists.1 hX
  by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
  · obtain ⟨b, h1, h2, -⟩ := exists_halfTrace_eq_zero c c
    exact ⟨0, b, by rw [h1, h2], by rw [zero_smul, su2Mat_eq_zero_iff]; exact h0⟩
  have hsq := re_sq_add_su2Coord_sq c
  set c₀ := (c.1 0 0).re
  have hc0 : c₀ ≠ 1 := fun h => by
    rw [h] at hsq
    have e0 : su2Coord c.1 0 = 0 := by
      nlinarith [sq_nonneg (su2Coord c.1 1), sq_nonneg (su2Coord c.1 2)]
    have e1 : su2Coord c.1 1 = 0 := by
      nlinarith [sq_nonneg (su2Coord c.1 0), sq_nonneg (su2Coord c.1 2)]
    have e2 : su2Coord c.1 2 = 0 := by
      nlinarith [sq_nonneg (su2Coord c.1 0), sq_nonneg (su2Coord c.1 1)]
    refine hc (Subtype.ext ?_)
    rw [coe_eq_smul_one_add c, e0, e1, e2, show su2Mat 0 0 0 = 0 from
      su2Mat_eq_zero_iff.2 ⟨rfl, rfl, rfl⟩, show (c.1 0 0).re = 1 from h]
    simp
  set d := su2Coord c.1 0 * x + su2Coord c.1 1 * y + su2Coord c.1 2 * z
  set w := -d / (1 - c₀) with hw
  set n := Real.sqrt (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) with hn
  have hpos : 0 < w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
    rcases not_and_or.1 h0 with hx | h0
    · positivity
    rcases not_and_or.1 h0 with hy | hz <;> positivity
  have hn0 : n ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hn2 : n ^ 2 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  have hm : (Complex.normSq ⟨w / n, x / n⟩ : ℂ) + Complex.normSq ⟨y / n, z / n⟩ = 1 := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_one]
    congr 1
    simp only [Complex.normSq_mk]
    field_simp
    linarith
  refine ⟨n, su2Mk ⟨w / n, x / n⟩ ⟨y / n, z / n⟩ hm, ?_, ?_⟩
  · have hd : (1 - c₀) * w = -d := mul_div_cancel₀ _ (sub_ne_zero.2 (Ne.symm hc0))
    simp only [halfTrace, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, su2Mk]
    simp
    simp only [d, su2Coord, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hd
    simp only [c₀] at hd
    field_simp
    linear_combination -hd
  · simp only [imPart, su2Coord, su2Mk, smul_su2Mat]
    simp [mul_div_cancel₀, hn0]

/-- A matrix of `su(2)` orthogonal to all commutators with `su(2)` is `0`. -/
theorem eq_zero_of_re_trace_commutator {ξ : Matrix (Fin 2) (Fin 2) ℂ} (hξ : ξ ∈ su2)
    (h : ∀ X ∈ su2, ∀ Y ∈ su2, ((ξ * X - X * ξ) * Y).trace.re = 0) : ξ = 0 := by
  obtain ⟨p, q, r, rfl⟩ := mem_su2_iff_exists.1 hξ
  have key : ∀ a b c : ℝ, q * c - r * b = 0 ∧ r * a - p * c = 0 ∧ p * b - q * a = 0 := by
    intro a b c
    have e : su2Mat p q r * su2Mat a b c - su2Mat a b c * su2Mat p q r =
        su2Mat (2 * (q * c - r * b)) (2 * (r * a - p * c)) (2 * (p * b - q * a)) := by
      rw [su2Mat_mul, su2Mat_mul, show a * p + b * q + c * r = p * a + q * b + r * c by ring,
        add_sub_add_left_eq_sub, su2Mat_sub]
      congr 1 <;> ring
    have h' := h _ (su2Mat_mem a b c) _
      (su2Mat_mem (2 * (q * c - r * b)) (2 * (r * a - p * c)) (2 * (p * b - q * a)))
    rw [e, re_trace_su2Mat_mul] at h'
    have h1 := mul_self_nonneg (q * c - r * b)
    have h2 := mul_self_nonneg (r * a - p * c)
    have h3 := mul_self_nonneg (p * b - q * a)
    refine ⟨mul_self_eq_zero.1 ?_, mul_self_eq_zero.1 ?_, mul_self_eq_zero.1 ?_⟩ <;> nlinarith
  have k1 := key 1 0 0
  have k2 := key 0 1 0
  rw [su2Mat_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [k1.2.1, k1.2.2, k2.2.2]

/-! ### Joining inside the fibres -/

/-- Being joined by a word of twist flows keeping every commutator. -/
def HandleReach (x y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∃ (N : ℕ) (T : Fin N → TwistCurve g) (s : Fin N → ℝ),
    (∀ X, handle (layerWord T s X) = handle X) ∧ layerWord T s x = y

/-- Being joined inside the fibres is transitive. -/
theorem HandleReach.trans {x y z : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : HandleReach x y) (h' : HandleReach y z) : HandleReach x z := by
  obtain ⟨N, T, s, hT, rfl⟩ := h
  obtain ⟨M, T', s', hT', rfl⟩ := h'
  exact ⟨N + M, Fin.append T T', Fin.append s s', fun X => by rw [layerWord_append, hT', hT],
    layerWord_append _ _ _ _ _⟩

/-- Being joined inside the fibres is symmetric. -/
theorem HandleReach.symm {x y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : HandleReach x y) : HandleReach y x := by
  obtain ⟨N, T, s, hT, rfl⟩ := h
  exact ⟨N, T ∘ Fin.rev, -(s ∘ Fin.rev),
    fun X => by conv_rhs => rw [← layerWord_rev' T s X, hT],
    layerWord_rev T s x⟩

/-- A flow along one of the two curves of a handle keeps all commutators. -/
theorem handle_twistFlow_of_single (i : Fin g) (T : TwistCurve g)
    (hT : T = .first i ∨ T = .second i) (t : ℝ)
    (X : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    handle (twistFlow T t X) = handle X := by
  funext k
  rcases hT with rfl | rfl
  · rcases eq_or_ne k i with rfl | hk
    · simp only [handle, twistFlow, twistMove, curveValue, Function.update_self,
        Function.update_of_ne (show ((k, 0) : Fin g × Fin 2) ≠ (k, 1) by simp), _root_.mul_inv_rev,
        inv_inv]
      have hc := (commute_twistPower t (X (k, 0))).inv_left
      generalize twistPower t (X (k, 0)) = h at hc ⊢
      calc _ = X (k, 0) * X (k, 1) * (h⁻¹ * (X (k, 0))⁻¹ * h) * (X (k, 1))⁻¹ := by group
        _ = _ := by rw [hc.inv_right.eq]; group
    · simp [handle, twistFlow, twistMove, hk]
  · rcases eq_or_ne k i with rfl | hk
    · simp only [handle, twistFlow, twistMove, curveValue, Function.update_self,
        Function.update_of_ne (show ((k, 1) : Fin g × Fin 2) ≠ (k, 0) by simp), _root_.mul_inv_rev,
        inv_inv]
      have hc := (commute_twistPower t (X (k, 1))).inv_left
      generalize twistPower t (X (k, 1)) = h at hc ⊢
      calc _ = X (k, 0) * (h⁻¹ * X (k, 1)) * h * (X (k, 0))⁻¹ * (X (k, 1))⁻¹ := by group
        _ = _ := by rw [hc.eq]; group
    · simp [handle, twistFlow, twistMove, hk]

/-- One flow along a curve of a single handle stays inside the fibres. -/
theorem handleReach_twistFlow (i : Fin g) (T : TwistCurve g) (hT : T = .first i ∨ T = .second i)
    (t : ℝ) (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    HandleReach x (twistFlow T t x) :=
  ⟨1, ![T], ![t], fun X => by rw [layerWord_single, handle_twistFlow_of_single i T hT],
    layerWord_single T t x⟩

/-- Replacing a handle twice. -/
theorem setHandle_setHandle (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (i : Fin g)
    (a b a' b' : specialUnitaryGroup (Fin 2) ℂ) :
    setHandle (setHandle x i a b) i a' b' = setHandle x i a' b' := by
  funext p
  obtain ⟨j, r⟩ := p
  by_cases hj : j = i
  · subst hj; fin_cases r <;> simp [setHandle]
  · simp [setHandle, hj]

/-- The pairs in one handle with its commutator are joined inside the fibres. -/
theorem handleReach_setHandle (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (i : Fin g)
    (hi : handle x i ≠ 1) {a' b' : specialUnitaryGroup (Fin 2) ℂ}
    (h : a' * b' * a'⁻¹ * b'⁻¹ = handle x i) : HandleReach x (setHandle x i a' b') := by
  set a := x (i, 0) with ha
  set b := x (i, 1) with hb'
  set c := handle x i
  have hc : a * b * a⁻¹ * b⁻¹ = c := rfl
  have hnc : ∀ {p q : specialUnitaryGroup (Fin 2) ℂ}, p * q * p⁻¹ * q⁻¹ = c → ¬ Commute p q :=
    fun hpq hh => hi (hpq.symm.trans (commutator_eq_one_iff.2 hh))
  have fst : ∀ (p p' q : specialUnitaryGroup (Fin 2) ℂ), p * q * p⁻¹ * q⁻¹ = c →
      p' * q * p'⁻¹ * q⁻¹ = c → HandleReach (setHandle x i p q) (setHandle x i p' q) := by
    intro p p' q hp hp'
    have he : p * q * p⁻¹ = p' * q * p'⁻¹ := mul_right_cancel (hp.trans hp'.symm)
    have hu : Commute (p'⁻¹ * p) q := by
      rw [commute_iff_eq]
      calc p'⁻¹ * p * q = p'⁻¹ * (p * q * p⁻¹) * p := by group
        _ = _ := by rw [he]; group
    obtain ⟨t, ht⟩ := exists_twistPower_eq
      (noncentral_of_not_commute fun hh => hnc hp hh.symm) hu
    convert handleReach_twistFlow i (.second i) (.inr rfl) t (setHandle x i p q) using 1
    have hv : curveValue (.second i) (setHandle x i p q) = q := by simp [curveValue, setHandle]
    rw [twistFlow, hv, ht, twistMove_second_eq, setHandle_setHandle]
    congr 1 <;> simp [setHandle]
  have snd : ∀ (p q q' : specialUnitaryGroup (Fin 2) ℂ), p * q * p⁻¹ * q⁻¹ = c →
      Commute (q⁻¹ * q') p → HandleReach (setHandle x i p q) (setHandle x i p q') := by
    intro p q q' hp hu
    obtain ⟨t, ht⟩ := exists_twistPower_eq (noncentral_of_not_commute (hnc hp)) hu.inv_left
    convert handleReach_twistFlow i (.first i) (.inl rfl) t (setHandle x i p q) using 1
    have hv : curveValue (.first i) (setHandle x i p q) = p := by simp [curveValue, setHandle]
    rw [twistFlow, hv, ht, twistMove_first_eq, setHandle_setHandle]
    congr 1 <;> simp [setHandle]
  set d := b⁻¹ * b'
  obtain ⟨z, hzd, hz⟩ : ∃ z, Commute z d ∧ z * b * z⁻¹ = a * b * a⁻¹ := by
    by_cases hd : d.1 ≠ 1 ∧ d.1 ≠ -1
    · refine exists_commute_conj_eq hd (halfTrace_conj a b) ?_
      calc halfTrace (d * (a * b * a⁻¹)) = halfTrace (c * b') := by
            rw [halfTrace_mul_comm]; congr 1; rw [← hc]; simp only [d]; group
        _ = halfTrace (a' * b' * a'⁻¹) := by congr 1; rw [← h]; group
        _ = halfTrace (b * d) := by rw [halfTrace_conj]; simp [d]
        _ = _ := halfTrace_mul_comm _ _
    · exact ⟨a, (commute_of_central hd a).symm, rfl⟩
  have hzc : z * b * z⁻¹ * b⁻¹ = c := by rw [hz, hc]
  have hzc' : z * b' * z⁻¹ * b'⁻¹ = c := by
    calc z * b' * z⁻¹ * b'⁻¹ = z * b * (d * z⁻¹ * d⁻¹) * b⁻¹ := by simp only [d]; group
      _ = _ := by rw [hzd.symm.inv_right.eq, mul_inv_cancel_right, hzc]
  have h0 : setHandle x i a b = x := by simp [setHandle, ha, hb']
  have r := ((fst a z b hc hzc).trans (snd z b b' hzc hzd.symm)).trans (fst z a' b' hzc' h)
  rwa [h0] at r

/-! ### The differentials of the commutators -/

/-- The differential of a commutator. -/
theorem cocycleAt_handle (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (i : Fin g)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    cocycleAt x (handle FreeGroup.of i) ξ =
      su2Family _ ξ (i, 0) + adAct (x (i, 0)) (su2Family _ ξ (i, 1)) -
        adAct (x (i, 0) * x (i, 1) * (x (i, 0))⁻¹) (su2Family _ ξ (i, 0)) -
        adAct (handle x i) (su2Family _ ξ (i, 1)) := by
  simp only [cocycleAt_apply, handle, freeCocycle_mul, freeCocycle_inv_of, freeCocycle_of,
    map_mul, map_inv, FreeGroup.lift_apply_of, inv_inv, adAct_apply, _root_.mul_inv_rev]
  simp [mul_assoc, sub_eq_add_neg]

/-- The differential of the relator, one handle at a time. -/
theorem cocycleAt_relator_succ (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (k : Fin g)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    cocycleAt x (relator FreeGroup.of (k + 1)) ξ = cocycleAt x (relator FreeGroup.of k) ξ +
      adAct (relator x k) (cocycleAt x (handle FreeGroup.of k) ξ) := by
  simp only [cocycleAt_apply, relator_succ, freeCocycle_mul, lift_relator, adAct_apply]

/-- The differential of a letter. -/
theorem cocycleAt_of (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (r : Fin g × Fin 2)
    (ξ : (Fin g × Fin 2) × Fin 3 → ℝ) :
    cocycleAt x (FreeGroup.of r) ξ = su2Family _ ξ r :=
  freeCocycle_of _ _ _

/-- Velocities of identity words lie in the kernel of the differential of the relator. -/
theorem cocycleAt_relator_eq_zero {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    {ξ : (Fin g × Fin 2) × Fin 3 → ℝ} (hξ : ξ ∈ twistVelocities x) :
    cocycleAt x (relator FreeGroup.of g) ξ = 0 := by
  obtain ⟨N, T, s, σ, hid, hξ⟩ := hξ
  refine cocycleAt_eq_zero (c := fun t : ℝ => layerWord T (s + t • σ) x)
    (by simpa using hid 1 x)
    (continuous_layerWord_line T s σ x).continuousAt hξ fun t => ?_
  rw [lift_relator, lift_relator, relator_layerWord]

/-- Inside the fibres velocities are carried with the differentials of all commutators. -/
theorem HandleReach.exists_velocity {x y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (h : HandleReach y x) {η : (Fin g × Fin 2) × Fin 3 → ℝ} (hη : η ∈ twistVelocities y) :
    ∃ ξ ∈ twistVelocities x, ∀ k, cocycleAt x (handle FreeGroup.of k) ξ =
      cocycleAt y (handle FreeGroup.of k) η := by
  obtain ⟨N, T, s, hT, rfl⟩ := h
  refine ⟨_, layerPush_mem_twistVelocities T s hη, fun k => ?_⟩
  exact cocycleAt_layerPush T s y (fun X => by rw [lift_handle, lift_handle, hT]) η

/-- The commutator of a handle moves in every direction with the following one absorbing. -/
theorem exists_velocity_handle {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ} {i j : Fin g}
    (hij : (j : ℕ) = i + 1) (hi : handle x i ≠ 1) (hj : handle x j ≠ 1)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ su2) :
    ∃ ξ ∈ twistVelocities x, cocycleAt x (handle FreeGroup.of i) ξ = Z ∧
      ∀ k, k ≠ i → k ≠ j → cocycleAt x (handle FreeGroup.of k) ξ = 0 := by
  have hne : i ≠ j := TwistCurve.ne_of_mix hij
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi su2CoordLin
  let W : Submodule ℝ ((Fin g × Fin 2) × Fin 3 → ℝ) := twistVelocities x ⊓
    ⨅ k : {k : Fin g // k ≠ i ∧ k ≠ j}, (cocycleAt x (handle FreeGroup.of k.1)).ker
  suffices htop : W.map (L.comp (cocycleAt x (handle FreeGroup.of i))) = ⊤ by
    obtain ⟨ξ, hξ, hL⟩ := Submodule.mem_map.1
      (show L Z ∈ W.map (L.comp (cocycleAt x (handle FreeGroup.of i))) from
        htop ▸ Submodule.mem_top)
    refine ⟨ξ, hξ.1, sub_eq_zero.1 (eq_zero_of_su2CoordLin_eq_zero
      (su2.sub_mem (freeCocycle_mem_su2 _ (su2Family_mem ξ) _) hZ) fun t => ?_), fun k h1 h2 => ?_⟩
    · rw [map_sub, sub_eq_zero]
      exact congrFun hL t
    · exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hξ.2 ⟨k, h1, h2⟩)
  by_contra hne'
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne')
  set c := handle x i
  set e := handle x j
  set ξ₀ := su2Mat (f (Pi.single 0 1)) (f (Pi.single 1 1)) (f (Pi.single 2 1))
  have hpair : ∀ Y ∈ su2, (ξ₀ * Y).trace.re = -2 * f (L Y) := by
    intro Y hY
    obtain ⟨p, q, r, rfl⟩ := mem_su2_iff_exists.1 hY
    have hL : L (su2Mat p q r) = p • Pi.single (M := fun _ : Fin 3 => ℝ) 0 1 +
        q • Pi.single (M := fun _ : Fin 3 => ℝ) 1 1 +
        r • Pi.single (M := fun _ : Fin 3 => ℝ) 2 1 := by
      funext t
      fin_cases t <;> simp [L, su2CoordLin_zero, su2CoordLin_one, su2CoordLin_two, su2Mat]
    rw [hL, map_add, map_add, map_smul, map_smul, map_smul, re_trace_su2Mat_mul]
    simp only [smul_eq_mul]
    ring
  set η := adAct c⁻¹ ξ₀
  have hη : η ∈ su2 := adAct_mem _ (su2Mat_mem _ _ _)
  have horth : ∀ b β : specialUnitaryGroup (Fin 2) ℂ, halfTrace (c * b) = halfTrace b →
      halfTrace (e⁻¹ * β) = halfTrace β →
        ((η * imPart b - imPart b * η) * imPart β).trace.re = 0 := by
    intro b β hb hβ
    obtain ⟨a, ha⟩ := exists_conj_eq_of_halfTrace_eq hb.symm
    obtain ⟨a', ha'⟩ := exists_conj_eq_of_halfTrace_eq hβ
    have hc₁ : a * b * a⁻¹ * b⁻¹ = c := by rw [ha, mul_inv_cancel_right]
    have hc₂ : a' * (e⁻¹ * β) * a'⁻¹ * (e⁻¹ * β)⁻¹ = e := by rw [ha']; group
    set y₁ := setHandle x i a b
    set y := setHandle y₁ j a' (e⁻¹ * β)
    have he : handle y₁ j = e := handle_setHandle_of_ne x a b hne.symm
    have hreach : HandleReach x y := (handleReach_setHandle x i hi hc₁).trans
      (handleReach_setHandle y₁ j (he ▸ hj) (hc₂.trans he.symm))
    obtain ⟨ξ, hξ, hξk⟩ := hreach.symm.exists_velocity
      (flowVelocity_mem_twistVelocities (.mix i j hij) y)
    set V := flowVelocity (.mix i j hij) y
    have hV : su2Family _ (coordOf V) = V := su2Family_coordOf (flowVelocity_mem _ y)
    have hk0 : ∀ k, k ≠ i → k ≠ j → cocycleAt x (handle FreeGroup.of k) ξ = 0 := fun k h1 h2 => by
      rw [hξk, cocycleAt_handle, hV]
      simp [V, flowVelocity, h1, h2]
    have hy0 : y (i, 0) = a := by simp [y, y₁, setHandle, hne]
    have hy1 : y (i, 1) = b := by simp [y, y₁, setHandle, hne]
    have hγ : mixValue i j y = b⁻¹ * β := by
      rw [mixValue, hy1]
      simp [y, setHandle, ha']
    set Ξ := imPart (mixValue i j y) with hΞ
    have hzi : cocycleAt x (handle FreeGroup.of i) ξ = adAct c (adAct b Ξ - Ξ) := by
      rw [hξk, cocycleAt_handle, hV]
      have e0 : V (i, 0) = -adAct a Ξ := by
        simp [V, flowVelocity, adAct_apply, hy0, hne, Ξ]
      have e1 : V (i, 1) = Ξ - adAct b Ξ := by
        simp [V, flowVelocity, adAct_apply, hy1, hne, Ξ]
      have hh : handle y i = c := by rw [handle, hy0, hy1, hc₁]
      rw [e0, e1, hy0, hy1, hh, ha, map_neg, map_sub, map_sub, map_sub, adAct_adAct, adAct_adAct,
        adAct_adAct]
      have e2 : c * b * a = a * b := by rw [← ha]; group
      rw [e2]
      abel
    have h0 : (ξ₀ * adAct c (adAct b Ξ - Ξ)).trace.re = 0 := by
      have hΞm : Ξ ∈ su2 := su2Mat_mem _ _ _
      rw [hpair _ (adAct_mem _ (su2.sub_mem (adAct_mem _ hΞm) hΞm)), ← hzi]
      have : L (cocycleAt x (handle FreeGroup.of i) ξ) ∈ LinearMap.ker f :=
        hfW (Submodule.mem_map.2 ⟨ξ, ⟨hξ, (Submodule.mem_iInf _).2 fun k =>
          LinearMap.mem_ker.2 (hk0 k.1 k.2.1 k.2.2)⟩, rfl⟩)
      rw [LinearMap.mem_ker.1 this, mul_zero]
    rw [trace_mul_adAct, mul_sub, Matrix.trace_sub, trace_mul_adAct, ← Matrix.trace_sub,
      ← sub_mul, hΞ, trace_mul_imPart (by
        rw [Matrix.trace_sub, (adAct_mem _ hη).2, hη.2, sub_zero]), hγ, Submonoid.coe_mul,
      ← mul_assoc] at h0
    have hb' : (b⁻¹).1 = (b.1 0 0).re • 1 - imPart b := coe_inv_eq_smul_one_sub b
    have hbb : b.1 * (b⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel b)
    have e3 : (adAct b⁻¹ η - η) * (b⁻¹).1 = η * imPart b - imPart b * η := by
      rw [adAct_apply, inv_inv, sub_mul, mul_assoc, hbb, mul_one, hb']
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      abel
    rw [e3, ← trace_mul_imPart (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])] at h0
    exact h0
  have hη0 : η = 0 := eq_zero_of_re_trace_commutator hη fun X hX Y hY => by
    obtain ⟨r, b, hb, rfl⟩ := exists_smul_imPart_eq hi hX
    obtain ⟨r', β, hβ, rfl⟩ := exists_smul_imPart_eq (inv_ne_one.2 hj) hY
    have h := horth b β hb hβ
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.trace_smul, Complex.smul_re, h,
      smul_zero]
  have hξ0 : ξ₀ = 0 := by
    rw [← adAct_one ξ₀, ← mul_inv_cancel c, ← adAct_adAct]
    rw [show adAct c⁻¹ ξ₀ = 0 from hη0, map_zero]
  obtain ⟨h0, h1, h2⟩ := su2Mat_eq_zero_iff.1 hξ0
  exact hf (LinearMap.pi_ext' fun t => LinearMap.ext_ring (by fin_cases t <;> simpa))

/-! ### One handle -/

/-- Parameters with the same matrices are equal. -/
theorem eq_of_su2Family_eq {ξ η : (Fin g × Fin 2) × Fin 3 → ℝ}
    (h : ∀ r, su2Family (Fin g × Fin 2) ξ r = su2Family (Fin g × Fin 2) η r) : ξ = η := by
  funext k
  rw [← su2CoordLin_su2Family ξ k.1 k.2, h, su2CoordLin_su2Family]

/-- The second twist keeps the commutator of its handle to first order. -/
theorem cocycleAt_flowVelocity_second (i : Fin g)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    cocycleAt x (handle FreeGroup.of i) (coordOf (flowVelocity (.second i) x)) = 0 := by
  rw [cocycleAt_handle, su2Family_coordOf (flowVelocity_mem _ x)]
  simp only [flowVelocity, ← adAct_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (show ((i, 1) : Fin g × Fin 2) ≠ (i, 0) by simp), map_zero, map_neg,
    adAct_adAct, inv_mul_cancel_right]
  rw [← adAct_adAct (x (i, 0)) (x (i, 1)), adAct_imPart]
  abel

/-- In one handle the two twists and a pushed second twist span the kernel of the differential
of the commutator. -/
theorem mem_twistVelocities_of_single {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    {i : Fin g} (hi : handle x i ≠ 1) {ξ : (Fin g × Fin 2) × Fin 3 → ℝ}
    (hsupp : ∀ r : Fin g × Fin 2, r.1 ≠ i → su2Family _ ξ r = 0)
    (h0 : cocycleAt x (handle FreeGroup.of i) ξ = 0) : ξ ∈ twistVelocities x := by
  set a := x (i, 0)
  set b := x (i, 1)
  have hab : ¬ Commute a b := fun h => hi (commutator_eq_one_iff.2 h)
  have hIm : ∀ γ, imPart γ ∈ su2 := fun _ => su2Mat_mem _ _ _
  set A := imPart a
  set B := imPart b
  set C := imPart (b * a)
  -- the first twist
  have m₁ := flowVelocity_mem_twistVelocities (.first i) x
  set e₁ := coordOf (flowVelocity (.first i) x)
  have v₁ : ∀ r, su2Family _ e₁ r = Pi.single (M := fun _ => Matrix (Fin 2) (Fin 2) ℂ) (i, 1)
      (-adAct b A) r := fun r => by
    rw [su2Family_coordOf (flowVelocity_mem _ x), adAct_apply]
    rfl
  -- the second twist
  have m₂ := flowVelocity_mem_twistVelocities (.second i) x
  set e₂ := coordOf (flowVelocity (.second i) x)
  have v₂ : ∀ r, su2Family _ e₂ r = Pi.single (M := fun _ => Matrix (Fin 2) (Fin 2) ℂ) (i, 0)
      (-adAct a B) r := fun r => by
    rw [su2Family_coordOf (flowVelocity_mem _ x), adAct_apply]
    rfl
  -- the second twist one first twist away
  set y := setHandle x i a (b * a)
  have hy0 : y (i, 0) = a := by simp [y, setHandle]
  have hy1 : y (i, 1) = b * a := by simp [y, setHandle]
  set t := (upperEigenvalue a).arg / (upperEigenvalue a).im
  have ht : twistPower t a = a :=
    twistPower_arg (im_upperEigenvalue_ne_zero (noncentral_of_not_commute hab))
  have hyx : layerWord ![TwistCurve.first i] ![t] y = x := by
    rw [layerWord_single, twistFlow, show curveValue (.first i) y = a from hy0, ht,
      twistMove_first_eq, hy0, hy1, setHandle_setHandle]
    simp [setHandle, a, b]
  have m₃ := layerPush_mem_twistVelocities ![TwistCurve.first i] ![t]
    (flowVelocity_mem_twistVelocities (.second i) y)
  set e₃ := layerPush ![TwistCurve.first i] ![t] y (coordOf (flowVelocity (.second i) y))
  rw [hyx] at m₃
  have v₃ : ∀ r, r ≠ (i, 1) → su2Family _ e₃ r =
      Pi.single (M := fun _ => Matrix (Fin 2) (Fin 2) ℂ) (i, 0) (-adAct a C) r := fun r hr => by
    have h := cocycleAt_layerPush ![TwistCurve.first i] ![t] y (w := FreeGroup.of r)
      (fun X => by simp [layerWord_single, twistFlow, twistMove, hr])
      (coordOf (flowVelocity (.second i) y))
    rw [cocycleAt_of, cocycleAt_of, su2Family_coordOf (flowVelocity_mem _ y)] at h
    rw [h, adAct_apply]
    simp only [flowVelocity, hy0, hy1, C]
  -- the equation
  have heq : ∀ ζ : (Fin g × Fin 2) × Fin 3 → ℝ, cocycleAt x (handle FreeGroup.of i) ζ = 0 →
      adAct b⁻¹ (adAct a⁻¹ (su2Family _ ζ (i, 0))) - adAct a⁻¹ (su2Family _ ζ (i, 0)) =
        adAct a⁻¹ (adAct b⁻¹ (su2Family _ ζ (i, 1))) - adAct b⁻¹ (su2Family _ ζ (i, 1)) := by
    intro ζ hζ
    have h := congrArg (adAct (a * b)⁻¹) hζ
    rw [cocycleAt_handle, map_zero, map_sub, map_sub, map_add, adAct_adAct, adAct_adAct,
      adAct_adAct] at h
    simp only [handle] at h
    rw [show (a * b)⁻¹ * a = b⁻¹ by group, show (a * b)⁻¹ * (a * b * a⁻¹) = a⁻¹ by group,
      show (a * b)⁻¹ * (a * b * a⁻¹ * b⁻¹) = a⁻¹ * b⁻¹ by group, _root_.mul_inv_rev,
      ← adAct_adAct, ← adAct_adAct] at h
    rw [← sub_eq_zero, ← h]
    abel
  set P := adAct b A - A
  set L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi su2CoordLin
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
    Complex.reLm.comp ((Matrix.traceLinearMap (Fin 2) ℝ ℂ).comp (LinearMap.mulLeft ℝ P))
  have hφ : ∀ ζ : (Fin g × Fin 2) × Fin 3 → ℝ, cocycleAt x (handle FreeGroup.of i) ζ = 0 →
      φ (adAct a⁻¹ (su2Family _ ζ (i, 0))) = 0 := by
    intro ζ hζ
    show ((P * _).trace).re = 0
    have h := congrArg (fun M => (A * M).trace) (heq ζ hζ)
    generalize adAct a⁻¹ (su2Family _ ζ (i, 0)) = α at h ⊢
    generalize adAct b⁻¹ (su2Family _ ζ (i, 1)) = γ at h
    simp only [mul_sub, Matrix.trace_sub] at h
    rw [trace_mul_adAct b⁻¹, trace_mul_adAct a⁻¹, inv_inv, inv_inv,
      show adAct a A = A from adAct_imPart a, sub_self] at h
    rw [sub_mul, Matrix.trace_sub, h, Complex.zero_re]
  have hP : P ≠ 0 := fun h => hab <| by
    have hbA : b.1 * A = A * b.1 := by
      have h' := congrArg (fun M => M * b.1) (sub_eq_zero.1 h)
      simpa only [adAct_apply, mul_assoc, coe_inv_mul_self, mul_one] using h'
    refine Subtype.ext ?_
    show a.1 * b.1 = b.1 * a.1
    rw [coe_eq_add_imPart a, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      hbA]
  -- the plane orthogonal to `P`
  have hplane : ∀ X ∈ su2, φ X = 0 → ∃ s t : ℝ, X = s • B + t • C := by
    intro X hX hφX
    obtain ⟨p₁, p₂, p₃, hPe⟩ := mem_su2_iff_exists.1
      (su2.sub_mem (adAct_mem b (hIm a)) (hIm a) : P ∈ su2)
    let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      p₁ • LinearMap.proj 0 + p₂ • LinearMap.proj 1 + p₃ • LinearMap.proj 2
    have hf : ∀ Y ∈ su2, φ Y = -2 * f (L Y) := by
      intro Y hY
      obtain ⟨u, v, w, rfl⟩ := mem_su2_iff_exists.1 hY
      show ((P * _).trace).re = _
      rw [show P = su2Mat p₁ p₂ p₃ from hPe, re_trace_su2Mat_mul]
      simp [f, L, su2CoordLin_zero, su2CoordLin_one, su2CoordLin_two, su2Mat]
    have hf0 : f ≠ 0 := fun h => hP <| by
      rw [show P = su2Mat p₁ p₂ p₃ from hPe, su2Mat_eq_zero_iff]
      have h' := fun t : Fin 3 => LinearMap.congr_fun h (Pi.single t 1)
      exact ⟨by simpa [f] using h' 0, by simpa [f] using h' 1, by simpa [f] using h' 2⟩
    have hker : ∀ Y ∈ su2, φ Y = 0 → L Y ∈ LinearMap.ker f := fun Y hY hY0 => by
      have := hf Y hY
      rw [hY0] at this
      exact LinearMap.mem_ker.2 (by linarith)
    have hBK : φ B = 0 := by
      have h := hφ e₂ (cocycleAt_flowVelocity_second i x)
      simpa [v₂, adAct_adAct, adAct_one, B] using h
    have hCK : φ C = 0 := by
      have h := hφ e₃ (by
        have h := cocycleAt_layerPush ![TwistCurve.first i] ![t] y
          (w := handle FreeGroup.of i) (fun X => by
            rw [lift_handle, lift_handle, layerWord_single,
              handle_twistFlow_of_single i _ (.inl rfl)])
          (coordOf (flowVelocity (.second i) y))
        rw [hyx] at h
        rw [h]
        exact cocycleAt_flowVelocity_second i y)
      simpa [v₃, adAct_adAct, adAct_one, C] using h
    have hli : LinearIndependent ℝ ![L B, L C] := by
      refine LinearIndependent.pair_iff.2 fun s u hsu => ?_
      have hM : s • B + u • C = 0 := eq_zero_of_su2CoordLin_eq_zero
        (su2.add_mem (su2.smul_mem _ (hIm _)) (su2.smul_mem _ (hIm _))) fun k => by
          simpa [L, map_add] using congrFun hsu k
      have hBC : B * C ≠ C * B := fun h => hab <| by
        have hc := commute_of_imPart h
        rw [commute_iff_eq, ← mul_assoc, mul_assoc b a b] at hc
        exact (mul_left_cancel ((mul_assoc b b a).symm.trans hc)).symm
      have hu : u = 0 := by
        by_contra hu
        apply hBC
        rw [← inv_smul_smul₀ hu C, eq_neg_of_add_eq_zero_right hM]
        simp
      subst hu
      refine ⟨by_contra fun hs => hBC ?_, rfl⟩
      simp only [zero_smul, add_zero, smul_eq_zero, hs, false_or] at hM
      simp [hM]
    have hspan : Submodule.span ℝ (Set.range ![L B, L C]) = LinearMap.ker f := by
      refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨k, rfl⟩
        fin_cases k
        exacts [hker B (hIm _) hBK, hker C (hIm _) hCK]
      · have hd := f.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.2 (f.surjective hf0), finrank_top, Module.finrank_self,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
        rw [finrank_span_eq_card hli, Fintype.card_fin]
        omega
    have hmem := hker X hX hφX
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c 0, c 1, sub_eq_zero.1 (eq_zero_of_su2CoordLin_eq_zero (su2.sub_mem hX
      (su2.add_mem (su2.smul_mem _ (hIm _)) (su2.smul_mem _ (hIm _)))) fun k => ?_)⟩
    rw [map_sub, sub_eq_zero]
    simpa [L, Fin.sum_univ_two] using (congrFun hc k).symm
  obtain ⟨s, u, hsu⟩ := hplane _ (adAct_mem _ (su2Family_mem ξ (i, 0))) (hφ ξ h0)
  set ζ := ξ + s • e₂ + u • e₃
  have hne : ((i, 0) : Fin g × Fin 2) ≠ (i, 1) := by simp
  have hζ0 : su2Family _ ζ (i, 0) = 0 := by
    have h := congrArg (adAct a) hsu
    rw [adAct_adAct, mul_inv_cancel, adAct_one] at h
    simp [ζ, v₂, v₃ _ hne, h, B, C]
  have hζs : ∀ r : Fin g × Fin 2, r.1 ≠ i → su2Family _ ζ r = 0 := fun r hr => by
    have hr0 : r ≠ (i, 0) := fun h => hr (by rw [h])
    have hr1 : r ≠ (i, 1) := fun h => hr (by rw [h])
    simp [ζ, v₂, v₃ _ hr1, hsupp r hr, hr0]
  have hζK : cocycleAt x (handle FreeGroup.of i) ζ = 0 := by
    have h2 := cocycleAt_flowVelocity_second i x
    have h3 := cocycleAt_layerPush ![TwistCurve.first i] ![t] y
      (w := handle FreeGroup.of i) (fun X => by
        rw [lift_handle, lift_handle, layerWord_single,
          handle_twistFlow_of_single i _ (.inl rfl)])
      (coordOf (flowVelocity (.second i) y))
    rw [hyx, cocycleAt_flowVelocity_second] at h3
    simp [ζ, h0, e₂, e₃, h2, h3]
  set G := adAct b⁻¹ (su2Family _ ζ (i, 1))
  have hG : a.1 * G = G * a.1 := by
    have h := heq ζ hζK
    rw [hζ0, map_zero, map_zero, sub_zero] at h
    have h' := congrArg (fun M => a.1 * M) (sub_eq_zero.1 h.symm)
    have hA : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
    simp only [adAct_apply a⁻¹, inv_inv, ← mul_assoc, hA, one_mul] at h'
    exact h'.symm
  obtain ⟨r, hr⟩ : ∃ r : ℝ, G = r • A := by
    have hGm : G ∈ su2 := adAct_mem _ (su2Family_mem ζ _)
    obtain ⟨u₁, u₂, u₃, hGe⟩ := mem_su2_iff_exists.1 hGm
    have hAG : A * G = G * A := by
      have h := hG
      rw [coe_eq_add_imPart a, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one] at h
      exact add_left_cancel h
    rw [hGe] at hAG ⊢
    simp only [A, imPart] at hAG ⊢
    rw [su2Mat_commute_iff] at hAG
    obtain ⟨c₁, c₂, c₃⟩ := hAG
    set α₁ := su2Coord a.1 0
    set α₂ := su2Coord a.1 1
    set α₃ := su2Coord a.1 2
    have hα : α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2 ≠ 0 := fun h => by
      have h1 : α₁ = 0 := by nlinarith [sq_nonneg α₂, sq_nonneg α₃]
      have h2 : α₂ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₃]
      have h3 : α₃ = 0 := by nlinarith [sq_nonneg α₁, sq_nonneg α₂]
      refine hab (Subtype.ext ?_)
      show a.1 * b.1 = b.1 * a.1
      rw [coe_eq_smul_one_add a]
      simp [α₁, α₂, α₃] at h1 h2 h3
      simp [h1, h2, h3, su2Mat_eq_zero_iff.2]
    refine ⟨(α₁ * u₁ + α₂ * u₂ + α₃ * u₃) / (α₁ ^ 2 + α₂ ^ 2 + α₃ ^ 2), ?_⟩
    rw [smul_su2Mat]
    congr 1 <;> field_simp
    · linear_combination α₃ * c₂ - α₂ * c₃
    · linear_combination α₁ * c₃ - α₃ * c₁
    · linear_combination α₂ * c₁ - α₁ * c₂
  have hζe : ζ = (-r) • e₁ := by
    refine eq_of_su2Family_eq fun q => ?_
    have hq1 : su2Family _ ζ (i, 1) = r • adAct b A := by
      have h := congrArg (adAct b) hr
      rwa [adAct_adAct, mul_inv_cancel, adAct_one, map_smul] at h
    rcases eq_or_ne q (i, 1) with rfl | hq
    · simp [v₁, hq1]
    rcases eq_or_ne q (i, 0) with rfl | hq'
    · simp [v₁, hζ0, hq]
    · have : q.1 ≠ i := fun h => by
        obtain ⟨k, l⟩ := q
        subst h
        fin_cases l <;> simp_all
      simp [v₁, hζs q this, hq]
  have hξe : ξ = (-r) • e₁ - s • e₂ - u • e₃ := by
    rw [← hζe]
    simp only [ζ]
    abel
  rw [hξe]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ m₁)
    (Submodule.smul_mem _ _ m₂)) (Submodule.smul_mem _ _ m₃)

/-- **Span where no commutator is trivial.**  The velocities of identity words fill the kernel
of the differential of the relator. -/
theorem handle_twistVelocity_span {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hx : ∀ k, handle x k ≠ 1) {ξ : (Fin g × Fin 2) × Fin 3 → ℝ}
    (hξ : cocycleAt x (relator FreeGroup.of g) ξ = 0) : ξ ∈ twistVelocities x := by
  have hrel : ∀ (ζ : (Fin g × Fin 2) × Fin 3 → ℝ) (m : ℕ), m ≤ g →
      (∀ k : Fin g, (k : ℕ) < m → cocycleAt x (handle FreeGroup.of k) ζ = 0) →
        cocycleAt x (relator FreeGroup.of m) ζ = 0 := by
    intro ζ m hm hk
    induction m with
    | zero => simp [cocycleAt_apply, relator_zero, freeCocycle_one]
    | succ m ih =>
      rw [show m + 1 = ((⟨m, hm⟩ : Fin g) : ℕ) + 1 from rfl, cocycleAt_relator_succ,
        hk ⟨m, hm⟩ (Nat.lt_succ_self m), map_zero, add_zero]
      exact ih (Nat.le_of_succ_le hm) fun k h => hk k (Nat.lt_succ_of_lt h)
  have kill : ∀ m ≤ g, ∃ η ∈ twistVelocities x,
      ∀ k : Fin g, (k : ℕ) < m → cocycleAt x (handle FreeGroup.of k) (ξ - η) = 0 := by
    intro m hm
    induction m with
    | zero => exact ⟨0, Submodule.zero_mem _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨η, hη, hk⟩ := ih (Nat.le_of_succ_le hm)
      set i : Fin g := ⟨m, hm⟩
      by_cases hlast : m + 1 = g
      · refine ⟨η, hη, fun k hkm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hkm with h | h
        · exact hk k h
        have h0 := hrel (ξ - η) m (Nat.le_of_succ_le hm) hk
        have hker : cocycleAt x (relator FreeGroup.of g) (ξ - η) = 0 := by
          rw [map_sub, hξ, cocycleAt_relator_eq_zero hη, sub_zero]
        have e := cocycleAt_relator_succ x i (ξ - η)
        rw [show ((i : Fin g) : ℕ) + 1 = g from hlast, show ((i : Fin g) : ℕ) = m from rfl, h0,
          zero_add, hker] at e
        rw [show k = i from Fin.ext h, ← adAct_one (cocycleAt x (handle FreeGroup.of i) (ξ - η)),
          ← inv_mul_cancel (relator x m), ← adAct_adAct, ← e, map_zero]
      · set j : Fin g := ⟨m + 1, lt_of_le_of_ne hm hlast⟩
        obtain ⟨ζ, hζ, hζi, hζk⟩ := exists_velocity_handle (i := i) (j := j) rfl (hx i) (hx j)
          (freeCocycle_mem_su2 (FreeGroup.lift x) (su2Family_mem (ξ - η)) (handle FreeGroup.of i))
        refine ⟨η + ζ, Submodule.add_mem _ hη hζ, fun k hkm => ?_⟩
        rw [← sub_sub, map_sub]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hkm with h | h
        · rw [hk k h, hζk k (Fin.ne_of_lt h) (fun e => by
            have := congrArg Fin.val e; simp [j] at this; omega), sub_zero]
        · rw [show k = i from Fin.ext h, hζi, cocycleAt_apply, sub_self]
  obtain ⟨η, hη, hk⟩ := kill g le_rfl
  set ζ := ξ - η
  have hsum : ζ = ∑ i, fun p : (Fin g × Fin 2) × Fin 3 => if p.1.1 = i then ζ p else 0 := by
    funext p
    simp [Finset.sum_apply]
  have hζm : ζ ∈ twistVelocities x := by
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    set ζi := fun p : (Fin g × Fin 2) × Fin 3 => if p.1.1 = i then ζ p else 0
    have hV : ∀ r, su2Family (Fin g × Fin 2) ζi r =
        if r.1 = i then su2Family (Fin g × Fin 2) ζ r else 0 := fun r => by
      simp only [su2Family_apply, ζi]
      split_ifs
      · rfl
      · exact su2Mat_eq_zero_iff.2 ⟨rfl, rfl, rfl⟩
    refine mem_twistVelocities_of_single (hx i) (fun r hr => by rw [hV, if_neg hr]) ?_
    have h := hk i i.isLt
    rw [cocycleAt_handle] at h ⊢
    rwa [hV, hV, if_pos rfl, if_pos rfl]
  exact sub_add_cancel ξ η ▸ Submodule.add_mem _ hζm hη

end FarTopology.InstantonClosed.Casson

end
