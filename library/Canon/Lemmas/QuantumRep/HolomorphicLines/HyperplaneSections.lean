/-
Sections of the powers of the hyperplane bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PolynomialGrowth
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.HolomorphicLines
import Canon.Lemmas.QuantumRep.HolomorphicLines.HyperplaneBundle

/-!
# Sections of the powers of the hyperplane bundle

The holomorphic sections of the powers of the hyperplane bundle are the homogeneous polynomials in
the coordinates.

## Main results

* `QuantumRep.SUn.IsHyperplaneBundle.exists_isHomogeneous`: sections are polynomials.
* `QuantumRep.SUn.IsHyperplaneBundle.eval_mem_holomorphicSections`: polynomials are sections.
-/

open FurtherTheory.Faithful Filter FurtherNotions.MongeAmpere Set StatementNotions Topology
open scoped ComplexOrder ContDiff Manifold

noncomputable section

namespace QuantumRep.SUn

variable {T M : Type*} [TopologicalSpace M] {Z : T → Fin 4 → ℂ} {n : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {L : PositiveLine n 3 M T} {i : M → Fin 4}

/-- Sections are bounded on a compact manifold. -/
theorem exists_norm_le_of_mem_smoothSections [CompactSpace M] {m k : ℕ} {L : PositiveLine n m M T}
    {f : T → ℂ} (hf : f ∈ L.smoothSections k) : ∃ C, ∀ p, ‖f p‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (L.continuous_norm_sq hf).continuousOn
  refine ⟨√C, fun p => Real.le_sqrt_of_sq_le ?_⟩
  have h1 := hC (L.proj p) (mem_univ _)
  rw [Real.norm_of_nonneg (sq_nonneg _)] at h1
  refine le_of_eq_of_le ?_ h1
  have h2 := L.mem_source (L.proj p)
  rw [L.norm_sq_eq hf h2, L.norm_sq_eq hf (x := L.proj p) (by rwa [L.proj_lift]), L.proj_lift]

/-- **The holomorphic sections** of the powers of the hyperplane bundle are the homogeneous
polynomials in the coordinates. -/
theorem IsHyperplaneBundle.exists_isHomogeneous [CompactSpace M] (hL : IsHyperplaneBundle L Z i)
    (h0 : ∀ p, Z p ≠ 0) (hsurj : ∀ z, ∃ (a : ℂ) (p : T), z = a • Z p) {k : ℕ} (hk : k ≠ 0)
    {f : T → ℂ} (hf : f ∈ L.holomorphicSections k) : ∃ P : MvPolynomial (Fin 4) ℂ,
      P.IsHomogeneous k ∧ ∀ p, (√(∑ j, ‖Z p j‖ ^ 2) : ℂ) ^ k * f p = MvPolynomial.eval (Z p) P := by
  choose a p hap using hsurj
  have hN : ∀ p, 0 < √(∑ j, ‖Z p j‖ ^ 2) := fun p => sqrt_sum_norm_sq_pos (h0 p)
  let G : (Fin 4 → ℂ) → ℂ := fun z =>
    a z ^ k * ((√(∑ j, ‖Z (p z) j‖ ^ 2) : ℂ) ^ k * f (p z))
  have hG : ∀ x z, z (i x) ≠ 0 → G z = z (i x) ^ k * L.coeff k f x (ratios (i x) z) := by
    intro x z hz
    have h1 : z (i x) = a z * Z (p z) (i x) := congrFun (hap z) (i x)
    have h2 := mul_ne_zero_iff.1 (h1 ▸ hz)
    have h3 := hf.1.1 x (p z) ((hL.mem_source_iff x _).2 h2.2)
    rw [hL.chart_proj, hL.frame_eq, ← ratios_smul _ h2.1, ← hap] at h3
    have h4 : (√(∑ j, ‖Z (p z) j‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hN _).ne'
    simp only [G]
    rw [h3, h1, div_pow, mul_pow]
    field_simp
  have hex : ∀ z : Fin 4 → ℂ, z ≠ 0 → ∃ x, z (i x) ≠ 0 := fun z hz => by
    have h1 : z (i (L.proj (p z))) = a z * Z (p z) (i (L.proj (p z))) := congrFun (hap z) _
    refine ⟨L.proj (p z), ?_⟩
    rw [h1]
    exact mul_ne_zero (fun h => hz (by rw [hap z, h, zero_smul]))
      ((hL.mem_source_iff _ _).1 (L.mem_source _))
  have hG0 : G 0 = 0 := by
    have h1 : a 0 = 0 := (smul_eq_zero.1 (hap 0).symm).resolve_right (h0 _)
    simp [G, h1, hk]
  have hd : ∀ x z, z (i x) ≠ 0 → DifferentiableAt ℂ G z := fun x z hz => by
    have h1 : DifferentiableAt ℂ (fun z : Fin 4 → ℂ => z (i x)) z := by fun_prop
    have h2 : DifferentiableAt ℂ (L.coeff k f x) (ratios (i x) z) :=
      (hf.2 x).differentiableAt (by rw [hL.target_chart]; exact univ_mem)
    have h3 := h2.comp z (differentiableAt_ratios hz)
    refine ((h1.fun_pow k).fun_mul h3).congr_of_eventuallyEq ?_
    filter_upwards [h1.continuousAt.eventually_ne hz] with w hw using hG x w hw
  obtain ⟨C, hC⟩ := exists_norm_le_of_mem_smoothSections hf.1
  have hb : ∀ z, ‖G z‖ ≤ 2 ^ k * C * ‖z‖ ^ k := fun z => by
    have h1 : ‖a z‖ * √(∑ j, ‖Z (p z) j‖ ^ 2) ≤ 2 * ‖z‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h2 : ∀ j, ‖a z‖ ^ 2 * ‖Z (p z) j‖ ^ 2 ≤ ‖z‖ ^ 2 := fun j => by
        rw [← mul_pow, ← norm_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hap]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z j) 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
      refine (Finset.sum_le_sum fun j _ => h2 j).trans_eq ?_
      simp
      ring
    calc ‖G z‖ = (‖a z‖ * √(∑ j, ‖Z (p z) j‖ ^ 2)) ^ k * ‖f (p z)‖ := by
          simp only [G, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hN _).le]
          ring
      _ ≤ (2 * ‖z‖) ^ k * C := by gcongr; exact hC _
      _ = 2 ^ k * C * ‖z‖ ^ k := by ring
  have hc : Continuous G := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, hG0]
      refine squeeze_zero_norm hb ?_
      have h1 : Continuous fun z : Fin 4 → ℂ => 2 ^ k * C * ‖z‖ ^ k := by fun_prop
      simpa [hk] using h1.tendsto 0
    · obtain ⟨x, hx⟩ := hex z hz
      exact (hd x z hx).continuousAt
  obtain ⟨x₀, hx₀⟩ := hex (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (p 0))
  obtain ⟨P, hP⟩ := exists_mvPolynomial_of_growth hc (F := MvPolynomial.X (i x₀))
    (MvPolynomial.X_ne_zero _) (fun z hz => hd x₀ z (by simpa using hz)) (C := 2 ^ k * C) (k := k)
    fun z => (hb z).trans (by gcongr; linarith [norm_nonneg z])
  obtain ⟨P, hPk, hP⟩ := exists_isHomogeneous_of_eval (k := k) (fun b z => by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [hG0, hk]
    rcases eq_or_ne z 0 with rfl | hz
    · simp [hG0]
    obtain ⟨x, hx⟩ := hex z hz
    rw [hG x z hx, hG x (b • z) (mul_ne_zero hb0 hx), ratios_smul _ hb0, Pi.smul_apply, smul_eq_mul,
      mul_pow, mul_assoc]) hP
  refine ⟨P, hPk, fun q => ?_⟩
  have hx := (hL.mem_source_iff (L.proj q) q).1 (L.mem_source _)
  have h1 := hf.1.1 (L.proj q) q (L.mem_source _)
  have h2 : (√(∑ j, ‖Z q j‖ ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hN _).ne'
  rw [hL.chart_proj, hL.frame_eq] at h1
  rw [← hP, hG _ _ hx, h1, div_pow]
  field_simp

/-- Homogeneous polynomials in the coordinates are holomorphic sections. -/
theorem IsHyperplaneBundle.eval_mem_holomorphicSections (hL : IsHyperplaneBundle L Z i)
    (h0 : ∀ p, Z p ≠ 0) {k : ℕ} {P : MvPolynomial (Fin 4) ℂ} (hP : P.IsHomogeneous k) :
    (fun p => MvPolynomial.eval (Z p) P / (√(∑ j, ‖Z p j‖ ^ 2) : ℂ) ^ k) ∈
      L.holomorphicSections k := by
  refine PositiveLine.mem_holomorphicSections_of_isHolomorphicAt fun x =>
    ⟨fun w => MvPolynomial.eval ((i x).insertNth (α := fun _ => ℂ) 1 w) P, ?_, ?_⟩
  · exact .of_forall fun w => DifferentiableAt.comp (g := fun z => MvPolynomial.eval z P) w
      (AnalyticOnNhd.eval_mvPolynomial P _ (mem_univ _)).differentiableAt
      (differentiable_insertNth (i x) w)
  filter_upwards [(L.chart x).open_source.mem_nhds (L.mem_source x)] with y hy p hp
  subst hp
  have h1 := (hL.mem_source_iff x p).1 hy
  have h2 : (√(∑ j, ‖Z p j‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrt_sum_norm_sq_pos (h0 p)).ne'
  rw [hL.chart_proj, insertNth_ratios h1, eval_smul_of_isHomogeneous hP, Pi.div_apply, Pi.pow_apply,
    hL.frame_eq, div_pow, inv_pow]
  field_simp

end QuantumRep.SUn
