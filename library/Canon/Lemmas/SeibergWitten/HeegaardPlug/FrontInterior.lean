import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsFront

/-!
# Behind the front

The pages end inside the flat ball about a zero. Behind the last page all points of the ball that
are near its plane lie in the set in which the lines run there.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.time_eq_of_continuousOn`: the time in a flat ball.
* `SeibergWitten.HeegaardPlug.PlugField.IsFront.exists_forall_mem_interior`
-/

open Complex Manifold Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w δ : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M}

/-- There is only one continuous time in the flat ball about a zero. -/
theorem time_eq_of_continuousOn (hD : IsPlugDiagram a b c T) {j : Fin g ⊕ Fin g} {τ : ℂ × ℝ → ℝ}
    (hτ : ContinuousOn τ (Sum.elim F.lower F.upper j).source) (hτ0 : τ 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ p ∈ (Sum.elim F.lower F.upper j).source,
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ p * I)))
    {p : ℂ × ℝ} (hp : p ∈ (Sum.elim F.lower F.upper j).source) :
    F.time (Sum.elim F.lower F.upper j p) = τ p := by
  set f := Sum.elim F.lower F.upper j
  refine (time_eq hD.lt ?_ (hτF p hp)).1
  have h1 {q : ℂ × ℝ} (hq : q ∈ f.source) (h : τ q ∈ Icc (3 / 4 : ℝ) (9 / 4)) :
      τ q ∈ Ioo (3 / 4 : ℝ) (9 / 4) := by
    obtain ⟨t, ht, h2⟩ := F.winding_handles _ (F.target_subset j (f.map_source hq))
    have h3 : τ q = t := eq_of_exp_eq (T := T) (h := 0) (h' := 0) (by linarith [hD.lt])
      (abs_lt.2 ⟨by linarith [hD.lt, h.1, ht.2], by linarith [hD.lt, h.2, ht.1]⟩)
      (by simpa using (hτF q hq).symm.trans h2)
    exact h3 ▸ ht
  have h2 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • p ∈ f.source := by
    rw [(F.isFlatZero j).source_eq] at hp ⊢
    have h3 : ‖(t • p).1‖ ^ 2 + (t • p).2 ^ 2 = t ^ 2 * (‖p.1‖ ^ 2 + p.2 ^ 2) := by
      rw [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, smul_eq_mul]
      ring
    exact (h3.trans_le (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.1 ht.2))).trans_lt hp
  have h3 : ContinuousOn (fun t : ℝ => τ (t • p)) (Icc 0 1) :=
    hτ.comp (by fun_prop) h2
  have h4 : τ 0 ∈ Icc (1 : ℝ) 2 := by
    rw [hτ0]
    rcases j with i | i <;> norm_num [zeroSign]
  constructor
  · by_contra! h
    obtain ⟨t, ht, h5⟩ := intermediate_value_Icc' zero_le_one h3
      (show (3 / 4 : ℝ) ∈ Icc (τ ((1 : ℝ) • p)) (τ ((0 : ℝ) • p)) by
        rw [one_smul, zero_smul]
        exact ⟨h, by linarith [h4.1]⟩)
    have h6 := h1 (h2 t ht) (by rw [show τ (t • p) = 3 / 4 from h5]; norm_num)
    exact h6.1.ne' h5
  · by_contra! h
    obtain ⟨t, ht, h5⟩ := intermediate_value_Icc zero_le_one h3
      (show (9 / 4 : ℝ) ∈ Icc (τ ((0 : ℝ) • p)) (τ ((1 : ℝ) • p)) by
        rw [one_smul, zero_smul]
        exact ⟨by linarith [h4.2], h⟩)
    have h6 := h1 (h2 t ht) (by rw [show τ (t • p) = 9 / 4 from h5]; norm_num)
    exact h6.2.ne h5

/-- Behind the front all points of the flat ball near the plane lie in the interior of the set. -/
theorem IsFront.exists_forall_mem_interior (hD : IsPlugDiagram a b c T) {C : Set S}
    {P : ℂ → S} {t₀ δ₁ R₀ : ℝ} {j : Fin g ⊕ Fin g}
    (hfr : F.IsFront A (zeroSign j) w δ R₀ δ₁ t₀ (Sum.elim F.lower F.upper j) P)
    (h : F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j) C P) (hA : IsClosed A)
    (hw : 0 < w) (hδ : 0 < δ) (hδ₁ : 0 < δ₁) {τ : ℂ × ℝ → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ (Sum.elim F.lower F.upper j).source) (hτ0 : τ 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ p ∈ (Sum.elim F.lower F.upper j).source,
      F.winding (Sum.elim F.lower F.upper j p) = exp (2 * π / T * (τ p * I)) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ τ p (p.1, -2 * p.2))) :
    ∃ s > 0, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 / 4 → |p.2| < s → zeroSign j * (τ p - t₀) < 0 →
      Sum.elim F.lower F.upper j p ∈ interior A := by
  set f := Sum.elim F.lower F.upper j
  have hS {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 < 1) : p ∈ f.source := by
    rw [(F.isFlatZero j).source_eq]
    exact hp
  have htime {p : ℂ × ℝ} (hp : p ∈ f.source) : F.time (f p) = τ p :=
    time_eq_of_continuousOn hD hτ.continuousOn hτ0 (fun p hp => (hτF p hp).1) hp
  have hσ : |zeroSign j| = 1 ∧ zeroSign j * zeroSign j = 1 := by
    rcases j with i | i <;> simp [zeroSign]
  have hρ := F.scale_pos
  have hk : 0 < π * F.scale ^ 2 / w := by positivity
  have hkw : w * (π * F.scale ^ 2 / w) = π * F.scale ^ 2 := mul_div_cancel₀ _ hw.ne'
  set k := π * F.scale ^ 2 / w
  -- the points off the axis
  obtain ⟨s, hs, h1⟩ : ∃ s > 0, ∀ p : ℂ × ℝ, ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 / 2 → |p.2| < s →
      zeroSign j * (τ p - t₀) < 0 → p.1 ≠ 0 → f p ∈ A := by
    refine ⟨min (δ₁ / k) (min (δ / k) (16 * δ₁ / δ)), by positivity, fun p hp hps hpt hp0 => ?_⟩
    rw [lt_min_iff, lt_min_iff, lt_div_iff₀ hk, lt_div_iff₀ hk, lt_div_iff₀ hδ] at hps
    obtain ⟨hs1, hs2, hs3⟩ := hps
    have hR : 0 < ‖p.1‖ := norm_pos_iff.2 hp0
    set R := ‖p.1‖
    have hR2 : R ^ 2 < 1 / 2 := by nlinarith [sq_nonneg p.2]
    let z : ℂ := ⟨w * arg p.1 / (2 * π), zeroSign j * (k * R ^ 2 * p.2)⟩
    have hz : |z.im| = k * R ^ 2 * |p.2| := by
      rw [abs_mul, hσ.1, one_mul, abs_mul, abs_of_pos (by positivity)]
    have hflat {r : ℝ} (hr : 0 < r) : flatPoint (zeroSign j) F.scale w r z =
        ((r : ℂ) * exp (arg p.1 * I), R ^ 2 * p.2 / r ^ 2) := by
      refine Prod.ext ?_ ?_
      · have h2 : 2 * π * (w * arg p.1 / (2 * π)) / w = arg p.1 := by field_simp
        exact congrArg (fun x : ℂ => (r : ℂ) * exp (x * I)) (by exact_mod_cast congrArg ofReal h2)
      · show zeroSign j * w * (zeroSign j * (k * R ^ 2 * p.2)) / (π * F.scale ^ 2 * r ^ 2) = _
        rw [div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (w * k * R ^ 2 * p.2 * r ^ 2) * hσ.2 + (R ^ 2 * p.2 * r ^ 2) * hkw
    have hp1 : flatPoint (zeroSign j) F.scale w R z = p := by
      rw [hflat hR, norm_mul_exp_arg_mul_I, mul_div_cancel_left₀ _ (by positivity)]
    -- the line of the point reaches the front later
    obtain ⟨R', hR', h2, h3, h4⟩ := hfr.exists_page_eq z 0 (by rw [hz]; nlinarith [abs_nonneg p.2])
      ⟨by linarith, hδ₁.le⟩
    rw [mul_zero, sub_zero] at h3 h4
    have h5 := (h.exists_page_eq z R' hR'.1 hR'.2 (by rw [hz]; nlinarith [abs_nonneg p.2])).1
    have h6 : τ (flatPoint (zeroSign j) F.scale w R' z) = t₀ := by
      rw [← htime h5, ← h4]
      exact time_page hD.lt h3 (h4 ▸ F.target_subset j (f.map_source h5))
    have h7 : R < R' := by
      by_contra! h7
      let γ (r : ℝ) : ℂ × ℝ := ((r : ℂ) * exp (arg p.1 * I), R ^ 2 * p.2 / r ^ 2)
      have h0 {r : ℝ} (hr : r ∈ Icc R' R) : 0 < r := hR'.1.trans_le hr.1
      have h8 {r : ℝ} (hr : r ∈ Icc R' R) : γ r ∈ f.source := by
        have h9 : |p.2| ≤ r ^ 2 := by
          nlinarith [pow_le_pow_left₀ hR'.1.le hr.1 2]
        have h10 : |R ^ 2 * p.2 / r ^ 2| ≤ 1 / 2 := by
          rw [abs_div, abs_mul, abs_of_pos (pow_pos hR 2), abs_of_pos (pow_pos (h0 hr) 2),
            div_le_iff₀ (pow_pos (h0 hr) 2)]
          exact mul_le_mul hR2.le h9 (abs_nonneg _) (by norm_num)
        have h11 : ‖(γ r).1‖ = r := by
          rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (h0 hr).le]
        refine hS ?_
        rw [h11]
        have h12 := sq_le_sq' (abs_le.1 h10).1 (abs_le.1 h10).2
        have h13 := pow_le_pow_left₀ (h0 hr).le hr.2 2
        have h14 : (γ r).2 = R ^ 2 * p.2 / r ^ 2 := rfl
        rw [h14]
        linarith
      have h9 {r : ℝ} (hr : r ∈ Icc R' R) : HasDerivAt (fun r => zeroSign j * τ (γ r))
          (r⁻¹ * (zeroSign j * fderiv ℝ τ (γ r) ((γ r).1, -2 * (γ r).2))) r := by
        have h10 : HasDerivAt γ (r⁻¹ • ((γ r).1, -2 * (γ r).2)) r := by
          have h11 := ((hasDerivAt_id r).ofReal_comp.mul_const (exp (arg p.1 * I))).prodMk
            (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 (h0 hr).ne')).const_mul (R ^ 2 * p.2))
          refine h11.congr_deriv (Prod.ext ?_ ?_)
          · simp [γ, inv_mul_cancel_left₀ (ofReal_ne_zero.2 (h0 hr).ne')]
          · have h12 := (h0 hr).ne'
            simp [γ]
            field_simp
        have h11 := ((hτ.contDiffAt (f.open_source.mem_nhds (h8 hr))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt r h10
        refine (h11.const_mul (zeroSign j)).congr_deriv ?_
        rw [map_smul, smul_eq_mul, mul_left_comm]
      have h10 : MonotoneOn (fun r => zeroSign j * τ (γ r)) (Icc R' R) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun r hr => (h9 hr).continuousAt.continuousWithinAt)
          (fun r hr => (h9 (interior_subset hr)).differentiableAt.differentiableWithinAt)
          fun r hr => ?_
        have hr := interior_subset hr
        rw [(h9 hr).deriv]
        exact mul_nonneg (inv_nonneg.2 (h0 hr).le) ((hτF _ (h8 hr)).2 fun h => mul_ne_zero
          (ofReal_ne_zero.2 (h0 hr).ne') (exp_ne_zero _) (congrArg Prod.fst h)).le
      have h11 := h10 (left_mem_Icc.2 h7) (right_mem_Icc.2 h7) h7
      simp only [γ, ← hflat hR, ← hflat hR'.1, hp1, h6] at h11
      linarith
    have hR₀ : R ∈ Ioc 0 R₀ := ⟨hR, h7.le.trans hR'.2⟩
    have hz' : |z.im| < δ * R ^ 2 := by
      rw [hz]
      nlinarith [abs_nonneg p.2, pow_pos hR 2]
    have h8 : (P z, τ p) ∈ F.page.source ∧ F.page (P z, τ p) = f p := by
      have h9 := h.page_time hD hR₀ hz'
      rw [hp1] at h9
      exact htime (hS (by linarith)) ▸ ⟨h9.1, h9.2.1⟩
    exact interior_subset (h8.2 ▸ hfr.mem_interior z R (τ p) hR₀ hz' h8.1 (by rw [hp1, h8.2])
      (by linarith))
  refine ⟨s, hs, fun p hp hps hpt => ?_⟩
  let V : Set (ℂ × ℝ) := (f.source ∩ τ ⁻¹' {t | zeroSign j * (t - t₀) < 0}) ∩
    ({q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 / 2} ∩ {q | |q.2| < s})
  have hV : IsOpen V := (hτ.continuousOn.isOpen_inter_preimage f.open_source
    (isOpen_lt (by fun_prop) continuous_const)).inter ((isOpen_lt (by fun_prop)
      continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  have hVf : V ⊆ f.source := fun q hq => hq.1.1
  have h2 : Dense {q : ℂ × ℝ | q.1 ≠ 0} :=
    ((dense_compl_singleton (0 : ℂ)).prod dense_univ).mono fun q hq => hq.1
  have h3 : f '' V ⊆ A := by
    rintro _ ⟨q, hq, rfl⟩
    refine hA.closure_subset_iff.2 ?_ ((f.continuousAt (hVf hq)).continuousWithinAt
      |>.mem_closure_image (h2.open_subset_closure_inter hV hq))
    rintro _ ⟨q, hq, rfl⟩
    exact h1 q hq.1.2.1 hq.1.2.2 hq.1.1.2 hq.2
  exact interior_maximal h3 (f.isOpen_image_of_subset_source hV hVf)
    ⟨p, ⟨⟨hS (by linarith), hpt⟩, hp.trans_lt (by norm_num), hps⟩, rfl⟩

end SeibergWitten.HeegaardPlug.PlugField
