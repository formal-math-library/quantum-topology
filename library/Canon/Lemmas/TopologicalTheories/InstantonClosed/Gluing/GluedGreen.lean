/-
Green operators of glued equations on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RightInverse

/-!
# Glueing Green operators

An equation `v' + A(t) v + B(t) v = f` which has, before the time `L`, the operator of a first
equation and a term close to its term, and likewise after `-L` for a second one, is glued from
the two.  If both have
bounded solution operators then so has it, with a bound that depends only on theirs; if their
bounded solutions are controlled by the right hand sides then its bounded solutions are unique.

* `FarTopology.InstantonClosed.exists_gluedGreen`: the glued solution operator.
* `FarTopology.InstantonClosed.exists_eq_zero_of_glued`: uniqueness for the glued equation.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- Slow steps in time around zero: `χ₀` is one before `1` and zero after `L + 1`, `χ₁` zero
before `-L - 1` and one after `-1`, with derivatives small for long `L`. -/
theorem exists_slowSteps : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∃ χ d : Fin 2 → ℝ → ℝ,
    (∀ j t, HasDerivAt (χ j) (d j t) t) ∧ (∀ j, Continuous (d j)) ∧
      (∀ j t, χ j t ∈ Icc (0 : ℝ) 1) ∧ (∀ j t, |d j t| ≤ C / L) ∧
      (∀ t, t ≤ 1 → χ 0 t = 1) ∧ (∀ t, L + 1 ≤ t → χ 0 t = 0) ∧
      (∀ t, -1 ≤ t → χ 1 t = 1) ∧ ∀ t, t ≤ -(L + 1) → χ 1 t = 0 := by
  obtain ⟨C, hC, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hdc, hχI, hχ0, hχ1, hd, -⟩ := hstep 0
  refine ⟨C, hC, fun L hL => ⟨![fun t => 1 - χ ((t - 1) / L), fun t => χ ((t + 1 + L) / L)],
    ![fun t => -(d ((t - 1) / L) * (1 / L)), fun t => d ((t + 1 + L) / L) * (1 / L)],
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩,
    Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    Fin.forall_fin_two.2 ⟨fun t => ⟨sub_nonneg.2 (hχI _).2, sub_le_self _ (hχI _).1⟩,
      fun t => hχI _⟩,
    Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩⟩
  · exact ((hχ _).comp t (((hasDerivAt_id t).sub_const 1).div_const L)).const_sub 1
  · exact (hχ _).comp t ((((hasDerivAt_id t).add_const 1).add_const L).div_const L)
  · show Continuous fun t => -(d ((t - 1) / L) * (1 / L))
    fun_prop
  · show Continuous fun t => d ((t + 1 + L) / L) * (1 / L)
    fun_prop
  · show |-(d ((t - 1) / L) * (1 / L))| ≤ C / L
    rw [abs_neg, abs_mul, abs_of_pos (one_div_pos.2 hL), mul_one_div]
    exact div_le_div_of_nonneg_right (hd _) hL.le
  · show |d ((t + 1 + L) / L) * (1 / L)| ≤ C / L
    rw [abs_mul, abs_of_pos (one_div_pos.2 hL), mul_one_div]
    exact div_le_div_of_nonneg_right (hd _) hL.le
  · show 1 - χ ((t - 1) / L) = 1
    rw [hχ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), sub_zero]
  · show 1 - χ ((t - 1) / L) = 0
    rw [hχ1 _ (by rw [zero_add, le_div_iff₀ hL]; linarith), sub_self]
  · exact hχ1 _ (by rw [zero_add, le_div_iff₀ hL]; linarith)
  · exact hχ0 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)

variable {C L ε : ℝ} {χ d : Fin 2 → ℝ → ℝ} {B : ℝ →ᵇ (H →L[ℝ] H)}
  {Bₚ : Fin 2 → ℝ →ᵇ (H →L[ℝ] H)}

/-- The commutator of the glued equation with a step, as a path of operators. -/
theorem exists_commutator (hχc : ∀ j, Continuous (χ j)) (hdc : ∀ j, Continuous (d j))
    (hI : ∀ j t, χ j t ∈ Icc (0 : ℝ) 1) (hd : ∀ j t, |d j t| ≤ C) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hnear : ∀ j t, χ j t ≠ 0 → ‖B t - Bₚ j t‖ ≤ ε) (j : Fin 2) :
    ∃ m : ℝ →ᵇ (H →L[ℝ] H), ‖m‖ ≤ C + ε ∧ ∀ t x,
      m t x = d j t • x + χ j t • ((B t - Bₚ j t) x) := by
  have hb : ∀ t, ‖d j t • ContinuousLinearMap.id ℝ H + χ j t • (B t - Bₚ j t)‖ ≤ C + ε :=
      fun t => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hd j t) ContinuousLinearMap.norm_id_le (norm_nonneg _) hC).trans_eq
        (mul_one C)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI j t).1]
      rcases eq_or_ne (χ j t) 0 with h | h
      · rw [h, zero_mul]
        exact hε
      · exact (mul_le_mul (hI j t).2 (hnear j t h) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (((hdc j).smul continuous_const).add ((hχc j).smul (B.continuous.sub (Bₚ j).continuous)))
      (C + ε) hb,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (add_nonneg hC hε) hb,
    fun t x => rfl⟩

/-- A piece solution times its step solves the glued equation up to the commutator. -/
theorem isWeak_step {j : Fin 2} {Aₚ : Fin 2 → ℝ → S →ₗ[ℝ] H} {f v : ℝ → H}
    (h : IsWeakPath i (Aₚ j) (Bₚ j) f v) (hA : ∀ t, χ j t ≠ 0 → A t = Aₚ j t)
    (hχ : ∀ t, HasDerivAt (χ j) (d j t) t) :
    IsWeakPath i A B (fun t => χ j t • f t + (d j t • v t + χ j t • ((B t - Bₚ j t) (v t))))
      (fun t => χ j t • v t) := by
  convert IsWeakPath.congr_operator ((h.timeSmul hχ).change (⇑B)) (A := A) (fun t => ?_) using 1
  · funext t
    rw [map_smul]
    abel
  · rcases eq_or_ne (χ j t) 0 with h0 | h0
    · exact Or.inl (by rw [h0, zero_smul])
    · exact Or.inr (hA t h0)

/-- **The glued solution operator.**  For long overlaps and small differences its bound depends
only on that of the pieces. -/
theorem exists_gluedGreen [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (R₀ R₁ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      (∀ f : ℝ →ᵇ H, IsWeakPath i A₀ B₀ f (R₀ f)) → (∀ f : ℝ →ᵇ H, IsWeakPath i A₁ B₁ f (R₁ f)) →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → (∀ t, t ≤ L → A t = A₀ t) → (∀ t, -L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, -L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      ∃ R : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H), (∀ f : ℝ →ᵇ H, IsWeakPath i A B f (R f)) ∧
        ∀ f, ‖R f‖ ≤ 4 * c * ‖f‖ := by
  obtain ⟨C, hC, hsteps⟩ := exists_slowSteps
  obtain ⟨Cs, -, hstep⟩ := exists_step
  set L₀ := 8 * c * C + 1 with hL₀
  have hL₀0 : 0 < L₀ := by positivity
  have hk : c * (C / L₀) ≤ 1 / 8 := by
    rw [mul_div_assoc', div_le_iff₀ hL₀0]
    linarith
  have hε0 : 0 < 1 / (8 * c + 1) := by positivity
  have hkε : c * (1 / (8 * c + 1)) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨L₀ + 1, _, by linarith, hε0, 
    fun A A₀ A₁ B B₀ B₁ R₀ R₁ h₀ h₁ hR₀ hR₁ hA₀ hA₁ hn₀ hn₁ => ?_⟩
  obtain ⟨χ, d, hχ, hdc, hI, hd, hone₀, hzero₀, hone₁, hzero₁⟩ := hsteps L₀ hL₀0
  obtain ⟨ψ, dψ, hψ, -, hψI, hψ0, hψ1, -, -⟩ := hstep 0
  have hχc : ∀ j, Continuous (χ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hχ j t).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun t => (hψ t).continuousAt
  let Bₚ : Fin 2 → ℝ →ᵇ (H →L[ℝ] H) := ![B₀, B₁]
  let Aₚ : Fin 2 → ℝ → S →ₗ[ℝ] H := ![A₀, A₁]
  have hA : ∀ j t, χ j t ≠ 0 → A t = Aₚ j t := Fin.forall_fin_two.2
    ⟨fun t ht => hA₀ t (not_lt.1 fun hlt => ht (hzero₀ t hlt.le)),
      fun t ht => hA₁ t (not_lt.1 fun hlt => ht (hzero₁ t hlt.le))⟩
  let Rₚ : Fin 2 → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ![R₀, R₁]
  have hnear : ∀ j t, χ j t ≠ 0 → ‖B t - Bₚ j t‖ ≤ 1 / (8 * c + 1) := Fin.forall_fin_two.2
    ⟨fun t ht => hn₀ t (not_lt.1 fun hlt => ht (hzero₀ t hlt.le)),
      fun t ht => hn₁ t (not_lt.1 fun hlt => ht (hzero₁ t hlt.le))⟩
  choose m hm hmv using
    exists_commutator hχc hdc hI hd (div_nonneg hC hL₀0.le) hε0.le hnear
  let one : ℝ →ᵇ (H →L[ℝ] H) := .const ℝ (ContinuousLinearMap.id ℝ H)
  let cut : Fin 2 → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ![
    mulOp (scalePath (fun t => 1 - ψ t) (continuous_const.sub hψc)
      (C := 1) (fun t => abs_le.2 ⟨by linarith [(hψI t).2], by linarith [(hψI t).1]⟩) one),
    mulOp (scalePath ψ hψc
      (C := 1) (fun t => abs_le.2 ⟨by linarith [(hψI t).1], (hψI t).2⟩) one)]
  let glue : Fin 2 → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fun j =>
    mulOp (scalePath (χ j) (hχc j) (C := 1)
      (fun t => abs_le.2 ⟨by linarith [(hI j t).1], (hI j t).2⟩) one)
  have hcut : ∀ j f, ‖cut j f‖ ≤ ‖f‖ := fun j f => by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun t => ?_
    fin_cases j <;> simp only [cut, one, mulOp_apply, scalePath_apply, smul_apply,
      BoundedContinuousFunction.const_apply, ContinuousLinearMap.id_apply, norm_smul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
    · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (f.norm_coe_le_norm t)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hψI t).1, (hψI t).2]
    · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (f.norm_coe_le_norm t)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hψI t).1, (hψI t).2]
  have hglue : ∀ j t f, glue j f t = χ j t • f t := fun j t f => by
    simp [glue, one]
  have hRₚ : ∀ j f, ‖Rₚ j (cut j f)‖ ≤ c * ‖f‖ := fun j f =>
    ((Rₚ j).le_opNorm _).trans (mul_le_mul ((Fin.forall_fin_two.2 ⟨hR₀, hR₁⟩ : ∀ j, ‖Rₚ j‖ ≤ c) j)
      (hcut j f) (norm_nonneg _) hc)
  -- The approximate solution and the right hand side that it solves.
  set Q := ∑ j, (glue j).comp ((Rₚ j).comp (cut j)) with hQ
  set D := ContinuousLinearMap.id ℝ (ℝ →ᵇ H) + ∑ j, (mulOp (m j)).comp ((Rₚ j).comp (cut j))
    with hD
  have herr : ∀ f, ‖D f - f‖ ≤ 1 / 2 * ‖f‖ := fun f => by
    have h : ∀ j, ‖mulOp (m j) (Rₚ j (cut j f))‖ ≤ 1 / 4 * ‖f‖ := fun j =>
      ((mulOp (m j)).le_of_opNorm_le_of_le ((norm_mulOp_le _).trans (hm j)) (hRₚ j f)).trans
        (by nlinarith [norm_nonneg f])
    simp only [hD, add_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left,
      Fin.sum_univ_two, ContinuousLinearMap.comp_apply]
    exact (norm_add_le_of_le (h 0) (h 1)).trans_eq (by ring)
  have hQweak : ∀ f : ℝ →ᵇ H, IsWeakPath i A B (D f) (Q f) := fun f => by
    have hj : ∀ j, IsWeakPath i (Aₚ j) (Bₚ j) (cut j f) (Rₚ j (cut j f)) :=
      Fin.forall_fin_two.2 ⟨h₀ _, h₁ _⟩
    have h := (isWeak_step (B := B) (hj 0) (hA 0) (hχ 0)).add
      (isWeak_step (B := B) (hj 1) (hA 1) (hχ 1))
    convert h using 1
    · funext t
      simp only [hD, add_apply, ContinuousLinearMap.id_apply, Fin.sum_univ_two,
        ContinuousLinearMap.comp_apply, BoundedContinuousFunction.coe_add, Pi.add_apply,
        mulOp_apply, hmv]
      have hsplit : χ 0 t • cut 0 f t + χ 1 t • cut 1 f t = f t := by
        simp only [cut, one, mulOp_apply, scalePath_apply, smul_apply,
          BoundedContinuousFunction.const_apply, ContinuousLinearMap.id_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul]
        rcases le_total t 0 with ht | ht
        · rw [hψ0 t ht, hone₀ t (by linarith)]
          simp
        · rcases le_total t 1 with ht1 | ht1
          · rw [hone₀ t ht1, hone₁ t (by linarith), ← add_smul]
            simp
          · rw [hψ1 t (by linarith), hone₁ t (by linarith)]
            simp
      rw [← hsplit]
      abel
    · funext t
      simp [hQ, hglue, Fin.sum_univ_two]
  obtain ⟨K, hK, hKb⟩ := exists_rightInverse_of_approx D (ContinuousLinearMap.id ℝ _) zero_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (fun w => by simp) fun w => by simpa using herr w
  refine ⟨Q.comp K, fun f => ?_, fun f => ?_⟩
  · have h := hQweak (K f)
    rwa [hK] at h
  · have hb : ∀ g, ‖Q g‖ ≤ 2 * c * ‖g‖ := fun g => by
      have h : ∀ j, ‖glue j (Rₚ j (cut j g))‖ ≤ c * ‖g‖ := fun j =>
        (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
          rw [hglue, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI j t).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hI j t).2).trans
            (((Rₚ j (cut j g)).norm_coe_le_norm t).trans (hRₚ j g))
      simp only [hQ, Fin.sum_univ_two, add_apply, ContinuousLinearMap.comp_apply]
      exact (norm_add_le_of_le (h 0) (h 1)).trans_eq (by ring)
    exact (hb _).trans ((mul_le_mul_of_nonneg_left (hKb f) (by positivity)).trans_eq (by ring))

/-- **Uniqueness for the glued equation.**  If bounded solutions of the pieces are controlled by
their right hand sides then a bounded solution of the homogeneous glued equation vanishes. -/
theorem exists_eq_zero_of_glued {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧ ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)),
      (∀ f v : ℝ →ᵇ H, IsWeakPath i A₀ B₀ f v → ‖v‖ ≤ c * ‖f‖) →
      (∀ f v : ℝ →ᵇ H, IsWeakPath i A₁ B₁ f v → ‖v‖ ≤ c * ‖f‖) →
      (∀ t, t ≤ L → A t = A₀ t) → (∀ t, -L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, -L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → v = 0 := by
  obtain ⟨C, hC, hsteps⟩ := exists_slowSteps
  set L₀ := 4 * c * C + 1 with hL₀
  have hL₀0 : 0 < L₀ := by positivity
  have hk : c * (C / L₀) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hL₀0]
    linarith
  have hε0 : 0 < 1 / (4 * c + 1) := by positivity
  have hkε : c * (1 / (4 * c + 1)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨L₀ + 1, _, by linarith, hε0, 
    fun A A₀ A₁ B B₀ B₁ h₀ h₁ hA₀ hA₁ hn₀ hn₁ v hv => ?_⟩
  obtain ⟨χ, d, hχ, hdc, hI, hd, hone₀, hzero₀, hone₁, hzero₁⟩ := hsteps L₀ hL₀0
  have hχc : ∀ j, Continuous (χ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hχ j t).continuousAt
  let Bₚ : Fin 2 → ℝ →ᵇ (H →L[ℝ] H) := ![B₀, B₁]
  -- Read from the side of the pieces: the commutator of `Bₚ j` with the step times `v`.
  have hnear : ∀ j t, χ j t ≠ 0 → ‖(Bₚ j t : H →L[ℝ] H) - B t‖ ≤ 1 / (4 * c + 1) :=
    Fin.forall_fin_two.2
      ⟨fun t ht => (norm_sub_rev _ _).trans_le
          (hn₀ t (not_lt.1 fun hlt => ht (hzero₀ t hlt.le))),
        fun t ht => (norm_sub_rev _ _).trans_le
          (hn₁ t (not_lt.1 fun hlt => ht (hzero₁ t hlt.le)))⟩
  let Aₚ : Fin 2 → ℝ → S →ₗ[ℝ] H := ![A₀, A₁]
  have hA : ∀ j t, χ j t ≠ 0 → Aₚ j t = A t := Fin.forall_fin_two.2
    ⟨fun t ht => (hA₀ t (not_lt.1 fun hlt => ht (hzero₀ t hlt.le))).symm,
      fun t ht => (hA₁ t (not_lt.1 fun hlt => ht (hzero₁ t hlt.le))).symm⟩
  have hsmall : ∀ j t, ‖χ j t • v t‖ ≤ 1 / 2 * ‖v‖ := fun j t => by
    obtain ⟨m, hm, hmv⟩ := exists_commutator (B := Bₚ j) (Bₚ := fun _ => B) (χ := fun _ => χ j)
      (d := fun _ => d j) (fun _ => hχc j) (fun _ => hdc j) (fun _ => hI j) (fun _ => hd j)
      (div_nonneg hC hL₀0.le) hε0.le (fun _ => hnear j) 0
    let w : ℝ →ᵇ H := mulOp (scalePath (χ j) (hχc j) (C := 1)
      (fun t => abs_le.2 ⟨by linarith [(hI j t).1], (hI j t).2⟩)
      (.const ℝ (ContinuousLinearMap.id ℝ H))) v
    have hwt : ∀ s, w s = χ j s • v s := fun s => by simp [w]
    have hweak : IsWeakPath i (Aₚ j) (Bₚ j) (mulOp m v) w := by
      have h := isWeak_step (B := Bₚ j) (Bₚ := fun _ => B) (χ := fun _ => χ j)
        (d := fun _ => d j) (j := (0 : Fin 2)) (Aₚ := fun _ => A) hv (hA j) (hχ j)
      convert h using 1
      · funext s
        simp [hmv]
      · funext s
        exact hwt s
    have hw : ‖w‖ ≤ c * ‖mulOp m v‖ :=
      (Fin.forall_fin_two.2 ⟨fun f v => h₀ f v, fun f v => h₁ f v⟩ :
        ∀ j, ∀ f v : ℝ →ᵇ H, IsWeakPath i (Aₚ j) (Bₚ j) f v → ‖v‖ ≤ c * ‖f‖) j _ _ hweak
    rw [← hwt]
    refine (w.norm_coe_le_norm t).trans (hw.trans ?_)
    refine (mul_le_mul_of_nonneg_left ((mulOp m).le_of_opNorm_le
      ((norm_mulOp_le _).trans hm) v) hc).trans ?_
    nlinarith [norm_nonneg v]
  have hhalf : ‖v‖ ≤ 1 / 2 * ‖v‖ :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
    rcases le_total t 0 with ht | ht
    · simpa [hone₀ t (by linarith)] using hsmall 0 t
    · simpa [hone₁ t (by linarith)] using hsmall 1 t
  exact norm_eq_zero.1 (by linarith [norm_nonneg v])

end FarTopology.InstantonClosed

end
