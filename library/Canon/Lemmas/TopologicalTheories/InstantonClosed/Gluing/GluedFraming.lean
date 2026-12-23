/-
Solutions of glued bordered equations on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedBorder

/-!
# Glued bordered equations have solutions

If two bordered pieces have bounded solution operators, and the glued equation is close to each
piece on its side of the neck, the glued bordered equation has a solution for every right hand
side.  With `exists_norm_le_of_gluedBorder` the glued bordered equation is then bijective.

* `FarTopology.InstantonClosed.exists_solution_of_gluedBorder`: the solution.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H P P' Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P'] [NormedSpace ℝ P']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Multiplication by a function of time with values in the unit interval. -/
theorem exists_timeMul {φ : ℝ → ℝ} (hφ : Continuous φ) (hI : ∀ t, φ t ∈ Icc (0 : ℝ) 1) :
    ∃ T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), (∀ f t, T f t = φ t • f t) ∧ ∀ f, ‖T f‖ ≤ ‖f‖ := by
  refine ⟨mulOp (scalePath φ hφ (C := 1) (fun t => abs_le.2 ⟨by linarith [(hI t).1], (hI t).2⟩)
    (.const ℝ (ContinuousLinearMap.id ℝ H))), fun f t => by simp, fun f => ?_⟩
  refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun t => ?_
  simp only [mulOp_apply, scalePath_apply, smul_apply, BoundedContinuousFunction.const_apply,
    ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI t).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hI t).2).trans (f.norm_coe_le_norm t)

/-- **The glued bordered equation is solvable.**  For long overlaps and small differences it has a
solution for every right hand side. -/
theorem exists_solution_of_gluedBorder [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧ ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y')
      (R₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P) (R₁ : (ℝ →ᵇ H) × Y' →L[ℝ] (ℝ →ᵇ H) × P'),
      (∀ w, IsWeakPath i A₀ B₀ ⇑(w.1 - Ψ (R₀ w).2) (R₀ w).1 ∧ Q (R₀ w).1 + M (R₀ w).2 = w.2) →
      (∀ w, IsWeakPath i A₁ B₁ ⇑(w.1 - Ψ' (R₁ w).2) (R₁ w).1 ∧ Q' (R₁ w).1 + M' (R₁ w).2 = w.2) →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c →
      (∀ t, t ≤ L → A t = A₀ t) → (∀ t, -L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, -L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      (∀ p t, -L ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖) → (∀ p t, t ≤ L → ‖Ψ' p t‖ ≤ η * ‖p‖) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ -L → v t = w t) → Q v = Q w) →
      (∀ v w : ℝ →ᵇ H, (∀ t, L ≤ t → v t = w t) → Q' v = Q' w) →
      ∀ (f : ℝ →ᵇ H) (y : Y) (y' : Y'), ∃ (v : ℝ →ᵇ H) (p : P) (p' : P'),
        IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v ∧ Q v + M p = y ∧ Q' v + M' p' = y' := by
  obtain ⟨C, hC, hsteps⟩ := exists_slowSteps
  obtain ⟨Cs, -, hstep⟩ := exists_step
  set L₀ := 16 * c * C + 1 with hL₀
  have hL₀0 : 0 < L₀ := by positivity
  set ε := 1 / (16 * c + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hk : (C / L₀ + ε) * c ≤ 1 / 8 := by
    have h1 : C / L₀ * c ≤ 1 / 16 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL₀0]
      linarith
    have h2 : ε * c ≤ 1 / 16 := by
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hkη : ε * c ≤ 1 / 8 := le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (div_nonneg hC hL₀0.le)) hc) hk
  refine ⟨L₀ + 1, ε, ε, by linarith, hε0, hε0, fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁
    h₀ h₁ hR₀ hR₁ hA₀ hA₁ hn₀ hn₁ hΨ hΨ' hQ hQ' f y y' => ?_⟩
  obtain ⟨χ, d, hχ, hdc, hI, hd, hone₀, hzero₀, hone₁, hzero₁⟩ := hsteps L₀ hL₀0
  obtain ⟨ψ, dψ, hψ, -, hψI, hψ0, hψ1, -, -⟩ := hstep 0
  have hχc : ∀ j, Continuous (χ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hχ j t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  have hflip : ∀ {φ : ℝ → ℝ}, (∀ t, φ t ∈ Icc (0 : ℝ) 1) → ∀ t, 1 - φ t ∈ Icc (0 : ℝ) 1 :=
    fun h t => ⟨sub_nonneg.2 (h t).2, sub_le_self _ (h t).1⟩
  choose glue hglue hglue' using fun j => exists_timeMul (H := H) (hχc j) (hI j)
  choose off hoff hoff' using
    fun j => exists_timeMul (H := H) (continuous_const.sub (hχc j)) (hflip (hI j))
  obtain ⟨cut₀, hcut₀, hcut₀'⟩ := exists_timeMul (H := H) (continuous_const.sub hψc) (hflip hψI)
  obtain ⟨cut₁, hcut₁, hcut₁'⟩ := exists_timeMul (H := H) hψc hψI
  let Bₚ : Fin 2 → ℝ →ᵇ (H →L[ℝ] H) := ![B₀, B₁]
  have hnear : ∀ j t, χ j t ≠ 0 → ‖B t - Bₚ j t‖ ≤ ε := Fin.forall_fin_two.2
    ⟨fun t ht => hn₀ t (not_lt.1 fun hlt => ht (hzero₀ t hlt.le)),
      fun t ht => hn₁ t (not_lt.1 fun hlt => ht (hzero₁ t hlt.le))⟩
  let Aₚ : Fin 2 → ℝ → S →ₗ[ℝ] H := ![A₀, A₁]
  have hA : ∀ j t, χ j t ≠ 0 → A t = Aₚ j t := Fin.forall_fin_two.2
    ⟨fun t ht => hA₀ t (not_lt.1 fun hlt => ht (hzero₀ t hlt.le)),
      fun t ht => hA₁ t (not_lt.1 fun hlt => ht (hzero₁ t hlt.le))⟩
  choose m hm hmv using
    exists_commutator hχc hdc hI hd (div_nonneg hC hL₀0.le) hε0.le hnear
  -- What a piece solution, cut off by its step, adds to the right hand side.
  let E₀ : (ℝ →ᵇ H) × P →L[ℝ] (ℝ →ᵇ H) :=
    (mulOp (m 0)).coprod ((off 0).comp Ψ)
  let E₁ : (ℝ →ᵇ H) × P' →L[ℝ] (ℝ →ᵇ H) :=
    (mulOp (m 1)).coprod ((off 1).comp Ψ')
  have hE₀ : ∀ x, ‖E₀ x‖ ≤ (C / L₀ + ε) * ‖x.1‖ + ε * ‖x.2‖ := fun x => by
    refine (norm_add_le _ _).trans (add_le_add ((mulOp (m 0)).le_of_opNorm_le
      ((norm_mulOp_le _).trans (hm 0)) _) ((BoundedContinuousFunction.norm_le
        (by positivity)).2 fun t => ?_))
    show ‖off 0 (Ψ x.2) t‖ ≤ _
    rw [hoff]
    rcases le_total t 1 with ht | ht
    · simp only [Pi.sub_apply, hone₀ t ht, sub_self, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply, abs_of_nonneg (hflip (hI 0) t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hflip (hI 0) t).2).trans
        (hΨ _ t (by linarith))
  have hE₁ : ∀ x, ‖E₁ x‖ ≤ (C / L₀ + ε) * ‖x.1‖ + ε * ‖x.2‖ := fun x => by
    refine (norm_add_le _ _).trans (add_le_add ((mulOp (m 1)).le_of_opNorm_le
      ((norm_mulOp_le _).trans (hm 1)) _) ((BoundedContinuousFunction.norm_le
        (by positivity)).2 fun t => ?_))
    show ‖off 1 (Ψ' x.2) t‖ ≤ _
    rw [hoff]
    rcases le_total (-1) t with ht | ht
    · simp only [Pi.sub_apply, hone₁ t ht, sub_self, zero_smul, norm_zero]
      positivity
    · rw [norm_smul, Real.norm_eq_abs, Pi.sub_apply, abs_of_nonneg (hflip (hI 1) t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hflip (hI 1) t).2).trans
        (hΨ' _ t (by linarith))
  -- The approximate inverse leaves an error smaller than half the data.
  let T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ContinuousLinearMap.id ℝ _ +
    (E₀.comp (R₀.comp ((ContinuousLinearMap.inl ℝ _ Y).comp cut₀)) +
      E₁.comp (R₁.comp ((ContinuousLinearMap.inl ℝ _ Y').comp cut₁)))
  have herr : ∀ g, ‖T g - g‖ ≤ 1 / 2 * ‖g‖ := fun g => by
    have hx₀ : ‖R₀ (cut₀ g, (0 : Y))‖ ≤ c * ‖g‖ := (R₀.le_of_opNorm_le_of_le hR₀
      (by simpa [Prod.norm_def] using hcut₀' g))
    have hx₁ : ‖R₁ (cut₁ g, (0 : Y'))‖ ≤ c * ‖g‖ := (R₁.le_of_opNorm_le_of_le hR₁
      (by simpa [Prod.norm_def] using hcut₁' g))
    have hb : ∀ a b : ℝ, a ≤ c * ‖g‖ → b ≤ c * ‖g‖ →
        (C / L₀ + ε) * a + ε * b ≤ 1 / 4 * ‖g‖ := fun a b ha hb => by
      refine (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_left hb hε0.le)).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g)
    have e : T g - g = E₀ (R₀ (cut₀ g, 0)) + E₁ (R₁ (cut₁ g, 0)) := by
      simp [T]
    rw [e]
    refine (norm_add_le_of_le
      ((hE₀ _).trans (hb _ _ ((norm_fst_le _).trans hx₀) ((norm_snd_le _).trans hx₀)))
      ((hE₁ _).trans (hb _ _ ((norm_fst_le _).trans hx₁)
        ((norm_snd_le _).trans hx₁)))).trans_eq ?_
    ring
  obtain ⟨K, hK, -⟩ := exists_rightInverse_of_approx T (ContinuousLinearMap.id ℝ _) zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun w => by simp) fun w => by simpa using herr w
  set g := K (f - (E₀ (R₀ (0, y)) + E₁ (R₁ (0, y')))) with hg
  set x₀ := R₀ (cut₀ g, y) with hx₀
  set x₁ := R₁ (cut₁ g, y') with hx₁
  have hf : f = g + (E₀ x₀ + E₁ x₁) := by
    have h := hK (f - (E₀ (R₀ (0, y)) + E₁ (R₁ (0, y'))))
    rw [← hg] at h
    have a₀ : E₀ x₀ = E₀ (R₀ (cut₀ g, 0)) + E₀ (R₀ (0, y)) := by
      rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, hx₀]
    have a₁ : E₁ x₁ = E₁ (R₁ (cut₁ g, 0)) + E₁ (R₁ (0, y')) := by
      rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, hx₁]
    simp only [T, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] at h
    rw [a₀, a₁]
    linear_combination (norm := abel) -h
  refine ⟨glue 0 x₀.1 + glue 1 x₁.1, x₀.2, x₁.2, ?_, ?_, ?_⟩
  · have h := (isWeak_step (B := B) (Bₚ := Bₚ) (Aₚ := Aₚ) (j := 0) (h₀ (cut₀ g, y)).1
      (hA 0) (hχ 0)).add
      (isWeak_step (B := B) (Bₚ := Bₚ) (Aₚ := Aₚ) (j := 1) (h₁ (cut₁ g, y')).1 (hA 1) (hχ 1))
    convert h using 1
    · funext t
      have hsplit : χ 0 t • cut₀ g t + χ 1 t • cut₁ g t = g t := by
        rw [hcut₀, hcut₁, smul_smul, smul_smul, ← add_smul, Pi.sub_apply]
        have : χ 0 t * (1 - ψ t) + χ 1 t * ψ t = 1 := by
          rcases le_total t 0 with ht | ht
          · rw [hψ0 t ht, hone₀ t (by linarith)]
            ring
          · rcases le_total t 1 with ht1 | ht1
            · rw [hone₀ t ht1, hone₁ t (by linarith)]
              ring
            · rw [hψ1 t (by linarith), hone₁ t (by linarith)]
              ring
        rw [this, one_smul]
      simp only [hf, E₀, E₁, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
        BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_add, Pi.sub_apply,
        Pi.add_apply, mulOp_apply, hmv, hoff, ← hx₀, ← hx₁, ← hsplit, smul_sub, sub_smul, one_smul]
      abel
    · funext t
      simp [hglue, ← hx₀, ← hx₁]
  · rw [hQ _ x₀.1 fun t ht => by
      simp [hglue, hone₀ t (by linarith), hzero₁ t (by linarith)]]
    exact (h₀ (cut₀ g, y)).2
  · rw [hQ' _ x₁.1 fun t ht => by
      simp [hglue, hone₁ t (by linarith), hzero₀ t (by linarith)]]
    exact (h₁ (cut₁ g, y')).2

end FarTopology.InstantonClosed

end
