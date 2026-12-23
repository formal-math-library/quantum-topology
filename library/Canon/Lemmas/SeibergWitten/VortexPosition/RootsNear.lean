/-
Functions with zeros near given points.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PolynomialWinding
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.SeibergWitten.VortexPosition.StableTube

/-!
# Zeros near given points

The winding numbers on circles determine the points near which a function has its zeros, up to a
multiple of the error.

## Main results

* `SeibergWitten.VortexPosition.hasRootsNear_of_norm_eval_le`: functions whose zeros are counted by
  a polynomial.
* `SeibergWitten.VortexPosition.HasRootsNear.exists_eq_zero`: the zeros near the points.
* `SeibergWitten.VortexPosition.HasRootsNear.exists_embedding`: the points are unique.
-/

open Complex EmbeddedContact.Ends Metric Polynomial Set

noncomputable section

namespace SeibergWitten.VortexPosition

variable {f : ℂ → ℂ} {d ε : ℝ} {m n : ℕ} {y : Fin m → ℂ}

theorem HasRootsNear.mono (h : HasRootsNear f d ε y) {d' ε' : ℝ} (hd : d' ≤ d) (hε : ε ≤ ε') :
    HasRootsNear f d' ε' y :=
  ⟨fun x hx h0 => (h.1 x (ball_subset_ball hd hx) h0).imp fun _ hi => hi.trans hε,
    fun z s hs hz hy => h.2 z s hs (hz.trans (ball_subset_ball hd)) fun i => hε.trans_lt (hy i)⟩

/-- Nearby points. -/
theorem HasRootsNear.of_norm_sub_le (h : HasRootsNear f d ε y) (hε : 0 ≤ ε) {δ : ℝ}
    {y' : Fin m → ℂ} (hy : ∀ i, ‖y i - y' i‖ ≤ δ) : HasRootsNear f d (ε + δ) y' := by
  refine ⟨fun x hx h0 => (h.1 x hx h0).imp fun i hi => ?_, fun z s hs hz hy' => ?_⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub x (y i) (y' i)).trans (add_le_add hi (hy i))
  · have h1 (i) : |‖y i - z‖ - ‖y' i - z‖| ≤ δ :=
      (abs_norm_sub_norm_le _ _).trans (by simpa using hy i)
    have h2 (i) := abs_le.1 (h1 i)
    have h3 (i) := lt_abs.1 (hy' i)
    have h4 := h.2 z s hs hz fun i => lt_abs.2 ((h3 i).imp
      (fun h => by linarith [(h2 i).1]) fun h => by linarith [(h2 i).2])
    convert h4 using 4 with i
    rw [mem_ball_iff_norm, mem_ball_iff_norm]
    rcases h3 i with h | h
    · exact iff_of_false (by linarith [(h2 i).1, (h2 i).2]) (by linarith [(h2 i).1])
    · exact iff_of_true (by linarith [(h2 i).1, (h2 i).2]) (by linarith [(h2 i).2])

/-- The roots of a product of linear factors. -/
theorem roots_prod_eq_map (y : Fin m → ℂ) : (∏ i, (X - C (y i))).roots = Finset.univ.val.map y := by
  rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map y), Multiset.map_map]
  rfl

open Classical in
/-- Functions whose zeros are counted by a polynomial. -/
theorem hasRootsNear_of_norm_eval_le {κ M : ℝ} (hw : ∀ z s, 0 < s → closedBall z s ⊆ ball 0 d →
      (∀ x ∈ sphere z s, κ ≤ ‖f x‖) → HasWinding (fun t => f (z + s * exp (2 * Real.pi * t * I))) 1
        ((∏ i, (X - C (y i))).roots.filter (· ∈ ball z s)).card)
    (hf : ∀ x ∈ ball 0 d, ‖(∏ i, (X - C (y i))).eval x‖ ≤ M * (‖f x‖ + κ)) (hM : 0 ≤ M)
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (h : 2 * M * κ < ε ^ m) : HasRootsNear f d ε y := by
  have h1 (x : ℂ) (hx : x ∈ ball 0 d) (h0 : ‖f x‖ ≤ κ) : ∃ i, ‖x - y i‖ < ε := by
    by_contra! h1
    have h2 := (hf x hx).trans (mul_le_mul_of_nonneg_left (add_le_add_left h0 κ) hM)
    have h3 : ε ^ m ≤ ∏ i, ‖x - y i‖ := by
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => hε) fun i _ => h1 i
    simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod] at h2
    linarith
  refine ⟨fun x hx h0 => (h1 x hx ?_).imp fun i hi => hi.le, fun z s hs hz hy => ?_⟩
  · rwa [h0, norm_zero]
  · have h2 := hw z s hs hz fun x hx => ?_
    · rw [roots_prod_eq_map, Multiset.filter_map, Multiset.card_map] at h2
      exact h2
    · by_contra! h2
      obtain ⟨i, hi⟩ := h1 x (hz (sphere_subset_closedBall hx)) h2.le
      have h3 := (abs_norm_sub_norm_le (y i - z) (x - z)).trans_eq
        (by rw [sub_sub_sub_cancel_right, norm_sub_rev])
      rw [mem_sphere_iff_norm.1 hx] at h3
      exact (h3.trans_lt hi).not_gt (hy i)

/-- A gap between finitely many numbers. -/
private theorem exists_gap (D : Finset ℝ) (hε : 0 < ε) :
    ∃ s, ε ≤ s ∧ s ≤ 8 ^ D.card * ε ∧ ∀ x ∈ D, x ≤ s ∨ 8 * s < x := by
  induction D using Finset.strongInduction generalizing ε with
  | H D ih =>
    by_cases h : ∀ x ∈ D, x ≤ ε ∨ 8 * ε < x
    · exact ⟨ε, le_rfl, le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num)), h⟩
    · push Not at h
      obtain ⟨x, hx, h1, h2⟩ := h
      obtain ⟨s, h3, h4, h5⟩ := ih (D.erase x) (Finset.erase_ssubset hx) (ε := 8 * ε)
        (by positivity)
      refine ⟨s, by linarith, h4.trans_eq ?_, fun x' hx' => ?_⟩
      · rw [← Finset.card_erase_add_one hx]
        ring
      · rcases eq_or_ne x' x with rfl | h6
        · exact Or.inl (h2.trans h3)
        · exact h5 x' (Finset.mem_erase.2 ⟨h6, hx'⟩)

/-- The winding number on a circle in a gap. -/
private theorem HasRootsNear.hasWinding (h : HasRootsNear f d ε y) {s : ℝ} {z : ℂ} (hε : 0 < ε)
    (hs : ε ≤ s) (hz : ‖z‖ + 4 * s < d) (hy : ∀ i, ‖y i - z‖ ≤ s ∨ 8 * s < ‖y i - z‖) :
    HasWinding (fun t => f (z + (4 * s : ℝ) * exp (2 * Real.pi * t * I))) 1
      ({i | ‖y i - z‖ ≤ s} : Finset (Fin m)).card := by
  have h1 := h.2 z (4 * s) (by linarith)
    (closedBall_subset_ball' (by rwa [dist_zero_right, add_comm])) fun i => by
      rcases hy i with h2 | h2
      · exact lt_abs.2 (Or.inr (by linarith))
      · exact lt_abs.2 (Or.inl (by linarith))
  convert h1 using 4 with i
  rw [mem_ball_iff_norm]
  exact ⟨fun h2 => by linarith, fun h2 => (hy i).resolve_right (by linarith)⟩

/-- **The zeros near the points.** -/
theorem HasRootsNear.exists_eq_zero (h : HasRootsNear f d ε y) (hε : 0 < ε)
    (hf : ContinuousOn f (ball 0 d)) {i : Fin m} (hi : ‖y i‖ + 4 * 8 ^ m * ε < d) :
    ∃ x, ‖x - y i‖ ≤ 4 * 8 ^ m * ε ∧ f x = 0 := by
  classical
  obtain ⟨s, hs, hs', hD⟩ := exists_gap (Finset.univ.image fun j => ‖y j - y i‖) hε
  have h1 : s ≤ 8 ^ m * ε := by
    refine hs'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hε.le)
    exact Finset.card_image_le.trans_eq (Finset.card_fin m)
  have h2 := h.hasWinding hε hs (by linarith) fun j =>
    hD _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  by_contra! h3
  have h0 : 0 ≤ 4 * s := by linarith
  have h4 (σ : ℝ) (hσ : σ ∈ Icc 0 (4 * s)) (t : ℝ) :
      ‖y i + σ * exp (2 * Real.pi * t * I) - y i‖ ≤ 4 * s :=
    (mem_sphere_iff_norm.1 (circle_mem_sphere (y i) hσ.1 t)).trans_le hσ.2
  have h5 := h2.of_isPreconnected (F := fun p => f (y i + p.1 * exp (2 * Real.pi * p.2 * I)))
    isPreconnected_Icc (hf.comp (by fun_prop) fun p hp => ?_)
    (fun σ hσ t => h3 _ ((h4 σ hσ t).trans (by linarith))) one_pos (fun σ _ t => ?_)
    (right_mem_Icc.2 h0) (left_mem_Icc.2 h0)
  · simp only [ofReal_zero, zero_mul, add_zero] at h5
    have h6 : f (y i) ≠ 0 := h3 _ (by rw [sub_self, norm_zero]; positivity)
    have h7 : HasWinding (fun _ => f (y i)) 1 0 := by
      simpa [exp_log h6] using hasWinding_exp (T := 1) (continuous_const (y := log (f (y i)))) rfl
    have h8 := Finset.card_eq_zero.1 (Int.natCast_eq_zero.1 (h5.unique h7))
    exact Finset.notMem_empty i (h8 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, by
      rw [sub_self, norm_zero]; linarith⟩)
  · have h6 := norm_add_le (y i + p.1 * exp (2 * Real.pi * p.2 * I) - y i) (y i)
    rw [sub_add_cancel] at h6
    rw [mem_ball_zero_iff]
    linarith [h4 p.1 hp.1 p.2]
  · have h6 : 2 * Real.pi * (t + 1 : ℝ) * I = 2 * Real.pi * t * I + 2 * Real.pi * I := by
      push_cast
      ring
    simp only [h6, exp_periodic _]

/-- **The points are unique**, up to a multiple of the error. -/
theorem HasRootsNear.exists_embedding (h : HasRootsNear f d ε y) (hε : 0 < ε) {y' : Fin n → ℂ}
    (h' : HasRootsNear f d ε y') (hy : ∀ i, ‖y i‖ + 4 * 8 ^ (m * (m + n)) * ε < d) :
    ∃ σ : Fin m ↪ Fin n, ∀ i, ‖y i - y' (σ i)‖ ≤ 8 ^ (m * (m + n)) * ε := by
  classical
  let p : Fin m ⊕ Fin n → ℂ := Sum.elim y y'
  obtain ⟨s, hs, hs', hD⟩ := exists_gap
    (Finset.univ.image fun q : Fin m × (Fin m ⊕ Fin n) => ‖p q.2 - y q.1‖) hε
  have h1 : s ≤ 8 ^ (m * (m + n)) * ε := by
    refine hs'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) hε.le)
    exact Finset.card_image_le.trans_eq (by simp)
  have hD' (i q) : ‖p q - y i‖ ≤ s ∨ 8 * s < ‖p q - y i‖ :=
    hD _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, q)))
  -- the points of both families near one of the first family
  let A (i : Fin m) : Finset (Fin m) := {j | ‖y j - y i‖ ≤ s}
  let B (i : Fin m) : Finset (Fin n) := {j | ‖y' j - y i‖ ≤ s}
  have hAB (i) : (A i).card = (B i).card := by
    have h2 := hy i
    have h3 := (h.hasWinding hε hs (by linarith) fun j => hD' i (.inl j)).unique
      (h'.hasWinding hε hs (by linarith) fun j => hD' i (.inr j))
    exact_mod_cast h3
  have hi (i) : i ∈ A i := Finset.mem_filter.2 ⟨Finset.mem_univ i, by
    rw [sub_self, norm_zero]; linarith⟩
  have hinj {A A' : Finset (Fin m)} {B B' : Finset (Fin n)} (hAB : A.card = B.card)
      (hAB' : A'.card = B'.card) (hA : A = A') (hB : B = B') (i : A) (i' : A')
      (h2 : (Finset.equivOfCardEq hAB i : Fin n) = Finset.equivOfCardEq hAB' i') :
      (i : Fin m) = i' := by
    subst hA hB
    exact congrArg _ ((Finset.equivOfCardEq hAB).injective (Subtype.ext h2))
  have hmem (i) : ‖y' (Finset.equivOfCardEq (hAB i) ⟨i, hi i⟩ : Fin n) - y i‖ ≤ s :=
    (Finset.mem_filter.1 (Finset.equivOfCardEq (hAB i) ⟨i, hi i⟩).2).2
  refine ⟨⟨fun i => Finset.equivOfCardEq (hAB i) ⟨i, hi i⟩, fun i i' h2 => ?_⟩, fun i => ?_⟩
  · beta_reduce at h2
    have h3 : ‖y i - y i'‖ ≤ 2 * s := by
      have h4 := hmem i'
      rw [← h2] at h4
      have h5 := norm_sub_le_norm_sub_add_norm_sub (y i)
        (y' (Finset.equivOfCardEq (hAB i) ⟨i, hi i⟩ : Fin n)) (y i')
      rw [norm_sub_rev (y i) (y' _)] at h5
      linarith [hmem i]
    have h4 (q) : ‖p q - y i‖ ≤ s ↔ ‖p q - y i'‖ ≤ s := by
      have h5 := norm_sub_le_norm_sub_add_norm_sub (p q) (y i) (y i')
      have h6 := norm_sub_le_norm_sub_add_norm_sub (p q) (y i') (y i)
      rw [norm_sub_rev (y i') (y i)] at h6
      exact ⟨fun h7 => (hD' i' q).resolve_right (by linarith),
        fun h7 => (hD' i q).resolve_right (by linarith)⟩
    exact hinj (hAB i) (hAB i') (Finset.filter_congr fun j _ => h4 (.inl j))
      (Finset.filter_congr fun j _ => h4 (.inr j)) _ _ h2
  · rw [norm_sub_rev]
    exact (hmem i).trans h1

/-- Points outside the disc do not matter. -/
theorem HasRootsNear.of_append {y' : Fin n → ℂ} (h : HasRootsNear f d ε (Fin.append y y'))
    (hε : 0 ≤ ε) (hy' : ∀ i, d + ε ≤ ‖y' i‖) : HasRootsNear f d ε y := by
  refine ⟨fun x hx h0 => ?_, fun z s hs hz hy => ?_⟩
  · obtain ⟨i, hi⟩ := h.1 x hx h0
    induction i using Fin.addCases with
    | left i => exact ⟨i, by simpa using hi⟩
    | right i =>
      rw [Fin.append_right] at hi
      have h1 := norm_sub_norm_le (y' i) x
      rw [norm_sub_rev] at h1
      linarith [hy' i, mem_ball_zero_iff.1 hx]
  · have h1 : ‖z‖ + s < d := by
      obtain ⟨u, hu, hzu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ z = ‖z‖ * u :=
        ⟨exp (arg z * I), norm_exp_ofReal_mul_I _, (norm_mul_exp_arg_mul_I z).symm⟩
      have h2 : z + s * u ∈ ball 0 d := hz (by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, hu, mul_one, norm_real,
          Real.norm_of_nonneg hs.le])
      rw [mem_ball_zero_iff] at h2
      nth_rw 1 [hzu] at h2
      rwa [← add_mul, norm_mul, hu, mul_one, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)] at h2
    have h2 (i) : ε < ‖y' i - z‖ - s := by
      linarith [norm_sub_norm_le (y' i) z, hy' i]
    have h3 := h.2 z s hs hz fun i => by
      induction i using Fin.addCases with
      | left i => simpa using hy i
      | right i => exact lt_abs.2 (Or.inl (by simpa using h2 i))
    have h4 (i) : ¬ y' i ∈ ball z s := fun h4 => by
      linarith [mem_ball_iff_norm.1 h4, h2 i]
    convert h3 using 2
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
    simp only [Fin.append_right, h4, if_false, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [Fin.append_left]

end SeibergWitten.VortexPosition
