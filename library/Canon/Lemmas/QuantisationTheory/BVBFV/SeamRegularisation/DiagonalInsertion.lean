/-
Forms small at the diagonal of the seam with the width inserted at the centre heights.
-/
import Canon.Lemmas.Manifold.AngularForm.Radial
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerLift
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.DiagonalTame

/-!
# The width inserted at the centre

Let a form be small of exponent one at the diagonal and insert the velocity of the centre heights
at a width.  Multiples of it in the other velocities do not count, so those can be corrected to
tame ones once they are scaled down from a given scale to the scale of the feet and the width.
The value is then at most any multiple of the width over the square of the order of the heights
times the power of the quotient of the scales.  With a velocity of the feet of the size of the
width inserted instead, the other velocities tame at a comparable scale, it is at most any multiple
of the square of the width over that order.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalSmall.exists_insertion_le`,
  `QuantisationTheory.BVBFV.SeamRegularisation.IsDiagonalSmall.exists_translation_le`
-/

open Set Filter Function
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

theorem centreHeights_eq_smul (w : ℝ) : centreHeights w = w • centreHeights 1 := by
  simp only [centreHeights, Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [mul_comm]

theorem norm_centreHeights_one : ‖centreHeights 1‖ = 5 := by
  simp [centreHeights, Prod.norm_def]

/-- The centre is in the wrong quadrant and in the window of five widths. -/
theorem centreHeights_mem_wrong {t C : ℝ} (ht : 0 < t) (hC : 5 ≤ C) :
    centreHeights t ∈ wrongHeights ∧ centreHeights t ∈ windowHeights C t := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, rfl⟩ <;> simp only [centreHeights, abs_neg]
  · linarith
  · linarith
  · rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right hC ht.le
  · rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right hC ht.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}
  {O : Set (E × E)} {D : (E × E) × (ℝ × ℝ × ℝ) → ((E × E) × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [NormedSpace ℝ E] in
/-- The width over the square of the order of the heights. -/
theorem div_heightOrder_sq_le {v : E × E} {t : ℝ} (ht : 0 < t) :
    t / heightOrder v t ^ 2 ≤ t / windowScale v t ^ 2 + 1 := by
  rw [heightOrder]
  rcases le_total (windowScale v t) (√t) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right zero_le_one
  · rw [min_eq_right h, Real.sq_sqrt ht.le, div_self ht.ne']
    exact le_add_of_nonneg_left (by positivity)

/-- **The width inserted at the centre**: at most any multiple of the width over the square of the
order of the heights times the power of the quotient of the scales. -/
theorem IsDiagonalSmall.exists_insertion_le (hD : IsDiagonalSmall O wrongHeights 1 D) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ v ∈ O, ‖v.1 - v.2‖ ≤ r → ∀ t ∈ Ioc 0 r, ∀ S : ℝ, windowScale v t ≤ C * S →
      ∀ (β : Fin q → E × E) (lam : Fin q → ℝ),
        (∀ i, ‖β i‖ ≤ C ∧ |lam i| * √S ≤ C ∧
          ‖(β i).1 - (β i).2 - lam i • (v.1 - v.2)‖ ≤ C * S) →
        |D (v, centreHeights t) (Fin.cons (0, centreHeights 1) fun i => (β i, 0))| ≤
          ε * (t / windowScale v t ^ 2 + 1) * (C * S / windowScale v t) ^ q := by
  obtain ⟨r, hr, hb⟩ := hD (|C| * (|C| + 1) + 5) ε hε
  refine ⟨r, hr, fun v hv hd t ht S hS β lam hβ => ?_⟩
  set K := |C| * (|C| + 1) + 5
  set σ := windowScale v t with hσd
  set o := heightOrder v t with hod
  have ht0 := ht.1
  have hσ : 0 < σ := windowScale_pos ht0
  have ho : 0 < o := heightOrder_pos ht0
  have hCS : 0 < C * S := hσ.trans_le hS
  set μ := σ / (C * S) with hμd
  have hμ : μ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hσ hCS, (div_le_one hCS).2 hS⟩
  have hK : 0 ≤ K := by positivity
  obtain ⟨hwrong, hwin⟩ := centreHeights_mem_wrong ht0 (show (5 : ℝ) ≤ K from
    le_add_of_nonneg_left (by positivity))
  set u₀ : (E × E) × (ℝ × ℝ × ℝ) := (0, o • centreHeights 1)
  set u : Fin q → (E × E) × (ℝ × ℝ × ℝ) :=
    fun i => μ • (β i, (lam i * t) • centreHeights 1) with hu
  have htame : IsDiagonalTame K v (centreHeights t)
      (Fin.cons (α := fun _ => (E × E) × (ℝ × ℝ × ℝ)) u₀ u) := by
    refine Fin.cases ?_ fun i => ?_
    · simp only [Fin.cons_zero, u₀, show (centreHeights t).2.2 = t from rfl, Prod.fst_zero,
        Prod.snd_zero, norm_zero, sub_self]
      refine ⟨hK, 0, by simpa using hK, by simpa using mul_nonneg hK hσ.le, ?_⟩
      rw [zero_smul, sub_zero, norm_smul, Real.norm_of_nonneg ho.le, norm_centreHeights_one,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ho.le
    · obtain ⟨h1, h2, h3⟩ := hβ i
      have hC0 : 0 ≤ C := (norm_nonneg _).trans h1
      have hCK : C * (C + 1) ≤ K := by
        simp only [K, abs_of_nonneg hC0]
        linarith
      have hCK' : C ≤ K := le_trans (by nlinarith) hCK
      simp only [Fin.cons_succ, hu, Prod.smul_fst, Prod.smul_snd,
        show (centreHeights t).2.2 = t from rfl]
      refine ⟨?_, μ * lam i, ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hμ.1.le]
        exact ((mul_le_of_le_one_left (norm_nonneg _) hμ.2).trans h1).trans hCK'
      · rw [abs_mul, abs_of_pos hμ.1, mul_assoc]
        refine (mul_le_of_le_one_left (by positivity) hμ.2).trans ?_
        refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) (abs_nonneg _)).trans ?_
        rw [Real.sqrt_mul hC0, mul_left_comm]
        refine (mul_le_mul (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : √C ≤ C + 1) h2
          (by positivity) (by linarith)).trans ?_
        linarith
      · rw [← smul_sub, mul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg hμ.1.le]
        refine (mul_le_mul_of_nonneg_left h3 hμ.1.le).trans ?_
        rw [hμd, div_mul_cancel₀ _ hCS.ne']
        exact le_mul_of_one_le_left hσ.le (le_add_of_nonneg_of_le (by positivity) (by norm_num))
      · rw [centreHeights_eq_smul t, smul_smul, smul_smul, mul_assoc, sub_self, norm_zero]
        exact mul_nonneg hK ho.le
  have hval := hb v hv hd t ht _ hwin hwrong _ htame
  have hval0 : D (v, centreHeights t) (Fin.cons u₀ u) =
      o * (μ ^ q * D (v, centreHeights t)
        (Fin.cons (0, centreHeights 1) fun i => (β i, 0))) := by
    set x : (E × E) × (ℝ × ℝ × ℝ) := (0, centreHeights 1)
    have e : (Fin.cons u₀ u : Fin (q + 1) → (E × E) × (ℝ × ℝ × ℝ)) = fun j =>
        Fin.cons (α := fun _ => ℝ) o (fun _ => μ) j •
          Fin.cons (α := fun _ => (E × E) × (ℝ × ℝ × ℝ)) x
            (fun i => (β i, 0) + (lam i * t) • x) j := by
      refine funext (Fin.cases ?_ fun i => ?_)
      · simp [u₀, x]
      · simp [hu, x]
    rw [e, ContinuousAlternatingMap.map_smul_univ, Fin.prod_univ_succ, smul_eq_mul, mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [AngularForm.apply_cons_add_smul]
  rw [hval0, abs_mul, abs_mul, abs_of_pos ho, abs_of_pos (pow_pos hμ.1 q), pow_one] at hval
  rw [show C * S / σ = μ⁻¹ by rw [hμd, inv_div], inv_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_heightOrder_sq_le ht0) hε.le) (by positivity))
  rw [← hod] at hval ⊢
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hμ.1 q)]
  have h : |D (v, centreHeights t) (Fin.cons (0, centreHeights 1) fun i => (β i, 0))| * μ ^ q ≤
      ε * (t / o) / o := by
    rw [le_div_iff₀ ho]
    linarith
  exact h.trans_eq (by rw [sq, ← div_div, mul_div_assoc])

omit [NormedSpace ℝ E] in
/-- Scales comparable up to a constant at least one have orders comparable up to it. -/
theorem heightOrder_le_mul {v v' : E × E} {w c : ℝ} (hc : 1 ≤ c)
    (h : windowScale v w ≤ c * windowScale v' w) : heightOrder v w ≤ c * heightOrder v' w := by
  rcases le_total (windowScale v' w) (√w) with h' | h'
  · exact (min_le_left _ _).trans (by rw [heightOrder, min_eq_left h']; exact h)
  · refine (min_le_right _ _).trans ?_
    rw [heightOrder, min_eq_right h']
    exact le_mul_of_one_le_left (Real.sqrt_nonneg w) hc

/-- **A velocity of the size of the width inserted at the centre**: at most any multiple of the
square of the width over the order of the heights at a comparable scale. -/
theorem IsDiagonalSmall.exists_translation_le (hD : IsDiagonalSmall O wrongHeights 1 D) {C : ℝ}
    (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ v v' : E × E, v' ∈ O → ‖v'.1 - v'.2‖ ≤ r → ∀ w ∈ Ioc 0 r,
      windowScale v w ≤ C * windowScale v' w → windowScale v' w ≤ C * windowScale v w →
      windowScale v w ≤ 1 → ∀ η : E × E, ‖η‖ ≤ C → ∀ (β : Fin q → E × E) (b lam : Fin q → ℝ),
        (∀ i, ‖β i‖ ≤ C ∧ |lam i| * √(windowScale v w) ≤ C ∧
          ‖(β i).1 - (β i).2 - lam i • (v'.1 - v'.2)‖ ≤ C * windowScale v w ∧
          |b i - lam i * w| ≤ C * heightOrder v w) →
        |D (v', centreHeights w) (Fin.cons (w • η, 0) fun i => (β i, b i • centreHeights 1))| ≤
          ε * (w / heightOrder v w) ^ 2 := by
  set K := 5 * C ^ 2
  have hCK : C ≤ K := by
    simp only [K]
    nlinarith
  obtain ⟨r, hr, hb⟩ := hD K (ε / C) (by positivity)
  refine ⟨r, hr, fun v v' hv hd w hw h₁ h₂ hS η hη β b lam hβ => ?_⟩
  set S := windowScale v w
  set S' := windowScale v' w with hS'
  set o := heightOrder v w
  have hw0 := hw.1
  have ho : 0 < o := heightOrder_pos hw0
  have hS'0 : 0 < S' := windowScale_pos hw0
  have hoS : o ≤ S := min_le_left _ _
  have ho' : o ≤ C * heightOrder v' w := heightOrder_le_mul hC h₁
  obtain ⟨hwrong, hwin⟩ := centreHeights_mem_wrong hw0 (show (5 : ℝ) ≤ K by
    simp only [K]
    nlinarith)
  have htame : IsDiagonalTame K v' (centreHeights w)
      (Fin.cons (α := fun _ => (E × E) × (ℝ × ℝ × ℝ)) (o • η, 0)
        fun i => (β i, b i • centreHeights 1)) := by
    have hK : 0 ≤ K := by positivity
    refine Fin.cases ?_ fun i => ?_
    · simp only [Fin.cons_zero, show (centreHeights w).2.2 = w from rfl]
      have hn : ‖o • η‖ ≤ o * C := by
        rw [norm_smul, Real.norm_of_nonneg ho.le]
        exact mul_le_mul_of_nonneg_left hη ho.le
      refine ⟨hn.trans (le_trans ?_ hCK), 0, by simpa using hK, ?_, ?_⟩
      · exact mul_le_of_le_one_left (by linarith) (hoS.trans hS)
      · rw [zero_smul, sub_zero]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_fst_le _) (norm_snd_le _)).trans ?_)
        refine (add_le_add hn hn).trans ?_
        calc o * C + o * C = o * (2 * C) := by ring
          _ ≤ C * S' * (2 * C) :=
            mul_le_mul_of_nonneg_right (hoS.trans h₁) (by linarith)
          _ ≤ K * S' := by
            simp only [K]
            nlinarith [mul_nonneg hS'0.le (sq_nonneg C)]
      · rw [zero_smul, sub_zero, norm_zero]
        exact mul_nonneg hK (heightOrder_pos hw0).le
    · obtain ⟨g₁, g₂, g₃, g₄⟩ := hβ i
      simp only [Fin.cons_succ, show (centreHeights w).2.2 = w from rfl]
      refine ⟨g₁.trans hCK, lam i, ?_, ?_, ?_⟩
      · refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) (abs_nonneg _)).trans ?_
        rw [Real.sqrt_mul (by linarith), mul_left_comm]
        refine (mul_le_mul (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩ : √C ≤ C) g₂
          (by positivity) (by linarith)).trans ?_
        simp only [K]
        nlinarith
      · refine g₃.trans ((mul_le_mul_of_nonneg_left h₁ (by linarith)).trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by simp only [K]; nlinarith) hS'0.le
      · rw [centreHeights_eq_smul w, smul_smul, ← sub_smul, norm_smul, norm_centreHeights_one,
          Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (g₄.trans (mul_le_mul_of_nonneg_left ho' (by linarith)))
          (by norm_num)).trans_eq ?_
        simp only [K]
        ring
  have hval := hb v' hv hd w hw _ hwin hwrong _ htame
  have e : (Fin.cons (w • η, 0) fun i => (β i, b i • centreHeights 1) :
      Fin (q + 1) → (E × E) × (ℝ × ℝ × ℝ)) =
      update (Fin.cons (o • η, 0) fun i => (β i, b i • centreHeights 1)) 0
        ((w / o) • ((o • η, 0) : (E × E) × (ℝ × ℝ × ℝ))) := by
    rw [Fin.update_cons_zero]
    refine congrArg (fun x => Fin.cons (α := fun _ => (E × E) × (ℝ × ℝ × ℝ)) x _) ?_
    simp [smul_smul, div_mul_cancel₀ w ho.ne']
  rw [e, ContinuousAlternatingMap.map_update_smul,
    update_eq_self_iff.2 (Fin.cons_zero _ _).symm, smul_eq_mul, abs_mul,
    abs_of_nonneg (div_nonneg hw0.le ho.le)]
  rw [pow_one] at hval
  refine (mul_le_mul_of_nonneg_left hval (div_nonneg hw0.le ho.le)).trans ?_
  have h3 : w / heightOrder v' w ≤ C * (w / o) := by
    rw [mul_div_assoc', div_le_div_iff₀ (heightOrder_pos hw0) ho]
    calc w * o ≤ w * (C * heightOrder v' w) := mul_le_mul_of_nonneg_left ho' hw0.le
      _ = _ := by ring
  calc w / o * (ε / C * (w / heightOrder v' w)) ≤ w / o * (ε / C * (C * (w / o))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
          (div_nonneg hw0.le ho.le)
    _ = _ := by field_simp

end QuantisationTheory.BVBFV.SeamRegularisation

end
