/-
The curvature equation for vortices whose zeros move slowly.
-/
import Canon.Lemmas.Analysis.LaplacianBarrier
import Canon.Lemmas.Analysis.LaplacianBounds
import Canon.Lemmas.Analysis.LaplacianProduct
import Canon.Lemmas.SeibergWitten.VortexEnd.MovingZeros
import Canon.Lemmas.SeibergWitten.VortexEnd.NearSolution

/-!
# Slow families of vortices

Let the zeros of a polynomial in one variable depend on a parameter in a Euclidean space, and let
them move slowly. On the product of the parameters and the plane we consider the equation
`Δ g = κ (|P|² exp (2 g) - 1)` for all variables. The potentials of the single vortices are
approximate solutions. There is a solution near them, and it is unique among all functions at a
bounded distance from the potentials. On a ball two solutions are at the centre exponentially close.

## Main results

* `SeibergWitten.VortexEnd.IsSlow`: slow families.
* `SeibergWitten.VortexEnd.exists_laplacian_eq_of_isSlow`: the solution.
* `SeibergWitten.VortexEnd.exists_abs_sub_le_of_isSlow`: the comparison of solutions.
* `SeibergWitten.VortexEnd.exists_eq_of_isSlow`: uniqueness.
-/

open Complex Filter InnerProductSpace Laplacian Polynomial SeibergWitten.PlaneVortex WithLp
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {κ : ℝ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The size of the potentials** in terms of the distances from the zeros. -/
theorem exists_abs_potential_add_log_le (hκ : 0 < κ) (m : ℕ) : ∃ H : ℝ, ∀ (a : Fin m → ℂ) (z : ℂ),
    |potential κ (∏ i, (X - C (a i))) z + Real.log (∏ i, (1 + ‖z - a i‖))| ≤ H := by
  obtain ⟨K, hK⟩ := exists_exp_potential_le hκ m
  refine ⟨Real.log K, fun a z => ?_⟩
  have h1 : 0 < ∏ i, (1 + ‖z - a i‖) := Finset.prod_pos fun i _ => by positivity
  obtain ⟨h2, h3⟩ := hK a z
  have h4 : 0 < Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖) := by
    positivity
  have h5 : Real.log (Real.exp (potential κ (∏ i, (X - C (a i))) z) * ∏ i, (1 + ‖z - a i‖)) =
      potential κ (∏ i, (X - C (a i))) z + Real.log (∏ i, (1 + ‖z - a i‖)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_exp]
  have hK0 : 0 < K := h4.trans_le h3
  rw [← h5, abs_le]
  constructor
  · have h6 := Real.log_nonneg h2
    rw [Real.log_mul hK0.ne' h4.ne'] at h6
    linarith
  · exact Real.log_le_log h4 h3

/-- The potentials of one polynomial for two constants have a bounded difference. -/
private theorem exists_abs_potential_sub_potential_le (hκ : 0 < κ) {κ' : ℝ} (hκ' : 0 < κ') (m : ℕ) :
    ∃ H : ℝ, ∀ (a : Fin m → ℂ) (z : ℂ),
      |potential κ' (∏ i, (X - C (a i))) z - potential κ (∏ i, (X - C (a i))) z| ≤ H := by
  obtain ⟨H, hH⟩ := exists_abs_potential_add_log_le hκ m
  obtain ⟨H', hH'⟩ := exists_abs_potential_add_log_le hκ' m
  refine ⟨H + H', fun a z => ?_⟩
  have h1 := abs_le.1 (hH a z)
  have h2 := abs_le.1 (hH' a z)
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {m : ℕ} {δ : V → ℝ} {n : ℕ} {a : Fin m → V → ℂ}

/-- The zeros `a i` depend smoothly on the parameter `b`, and they move with the speed `δ b`. -/
structure IsSlow (δ : V → ℝ) (n : ℕ) (a : Fin m → V → ℂ) : Prop where
  contDiff (i : Fin m) : ContDiff ℝ ∞ (a i)
  norm_le (i : Fin m) (j : ℕ) (b : V) : 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (a i) b‖ ≤ δ b ^ j

/-- The Laplacian of the potentials along the base. -/
theorem exists_abs_laplacian_base_le (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Fin m → V → ℂ} {δ : V → ℝ}, IsSlow δ 2 a → ∀ b z, 0 ≤ δ b →
        |Δ (fun c => familyPotential κ a (c, z)) b| ≤ C * δ b ^ 2 := by
  obtain ⟨A, hA⟩ := exists_norm_iteratedFDeriv_potential_prod_le.{0} hκ m two_ne_zero
  refine ⟨Module.finrank ℝ V * |A|, by positivity, fun {a δ} ha b z hδ => ?_⟩
  rw [← Real.norm_eq_abs]
  refine (LaplacianDecay.norm_laplacian_le _ _).trans ?_
  rw [mul_assoc]
  gcongr
  exact (hA (E := V) (x := b) ha.contDiff hδ (fun i j hj hjn => ha.norm_le i j b hj hjn) z).trans
    (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))

/-- The Laplacian of the potentials. -/
theorem laplacian_familyPotential (hκ : 0 < κ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (p : WithLp 2 (V × ℂ)) : Δ (fun p : WithLp 2 (V × ℂ) => familyPotential κ a (ofLp p)) p =
      Δ (fun c => familyPotential κ a (c, p.snd)) p.fst +
        κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * familyPotential κ a (ofLp p)) - 1) := by
  rw [LaplacianDecay.laplacian_prod (contDiff_infty.1 (contDiff_familyPotential hκ ha) 2)]
  congr 1
  have h1 := laplacian_potential hκ (monic_prod_X_sub_C (fun i => a i p.fst) Finset.univ) p.snd
  simp only [eval_prod, eval_sub, eval_X, eval_C] at h1
  exact h1

/-- The derivative of a difference. -/
private theorem norm_fderiv_mul_sub_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f g : W → ℝ} {x : W} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) {t : ℝ}
    (ht : 0 ≤ t) (η : ℝ) : ‖fderiv ℝ (fun y => t * (f y - g y + η)) x‖ ≤
      t * (‖iteratedFDeriv ℝ 1 f x‖ + ‖iteratedFDeriv ℝ 1 g x‖) := by
  rw [(((hf.hasFDerivAt.fun_sub hg.hasFDerivAt).add_const η).const_mul t).fderiv, norm_smul,
    Real.norm_of_nonneg ht, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht

/-- The derivatives of a function in the Euclidean norm of the product. -/
theorem norm_iteratedFDeriv_comp_ofLp_le {V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V × W → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (p : WithLp 2 (V × W)) :
    ‖iteratedFDeriv ℝ n (fun p : WithLp 2 (V × W) => f (ofLp p)) p‖ ≤
      ‖iteratedFDeriv ℝ n f (ofLp p)‖ := by
  have h1 : ‖(prodContinuousLinearEquiv 2 ℝ V W : WithLp 2 (V × W) →L[ℝ] V × W)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
      rw [one_mul]
      exact max_le (WithLp.norm_fst_le _ p) (WithLp.norm_snd_le _ p)
  refine (congrArg norm ((prodContinuousLinearEquiv 2 ℝ V W :
    WithLp 2 (V × W) →L[ℝ] V × W).iteratedFDeriv_comp_right hf p (mod_cast le_top))).trans_le ?_
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)

/-- **A barrier** for the linearised equation of slow families. -/
theorem exists_slow_barrier (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ c, 0 < c → ∃ B : ℝ,
      ∀ {a : Fin m → V → ℂ}, IsSlow (fun _ => δ) 2 a → ∃ b : WithLp 2 (V × ℂ) → ℝ, ContDiff ℝ ∞ b ∧
        (∀ p, 1 ≤ b p ∧ b p ≤ B ∧ ‖fderiv ℝ b p‖ ≤ B) ∧
          ∀ p, 1 ≤ c * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 *
            Real.exp (2 * familyPotential κ a (ofLp p))) * b p - Δ b p := by
  have hκ' : 0 < 2 * κ := by positivity
  obtain ⟨H, hH⟩ := exists_abs_potential_sub_potential_le hκ hκ' m
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_laplacian_base_le V hκ m
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_laplacian_base_le V hκ' m
  obtain ⟨A₁, hA₁⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ m one_ne_zero
  obtain ⟨A₂, hA₂⟩ := exists_norm_iteratedFDeriv_familyPotential_le.{0} hκ' m one_ne_zero
  obtain ⟨δ, hδ, hδκ⟩ := exists_pos_mul_lt (half_pos hκ) (C₁ + C₂)
  have hδ0 : 0 < min 1 δ := lt_min one_pos hδ
  have hδ2 : min 1 δ ^ 2 ≤ δ :=
    (pow_le_of_le_one hδ0.le (min_le_left _ _) two_ne_zero).trans (min_le_right _ _)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  refine ⟨min 1 δ, hδ0, min_le_left _ _, fun c hc => ?_⟩
  set η := H + κ / 2 + 2 * κ * Real.exp (2 * H) / c with hη
  have hcη : 2 * κ * Real.exp (2 * H) ≤ c * (η - H) := by
    have h3 : c * (η - H) = c * (κ / 2) + 2 * κ * Real.exp (2 * H) := by
      rw [hη]
      field_simp
      ring
    rw [h3]
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨max (2 / κ * (H + η)) (2 / κ * (A₂ + A₁)), fun {a} ha => ?_⟩
  have hG₁ := contDiff_familyPotential hκ ha.contDiff
  have hG₂ := contDiff_familyPotential hκ' ha.contDiff
  have hh (p : V × ℂ) : |familyPotential (2 * κ) a p - familyPotential κ a p| ≤ H := hH _ _
  refine ⟨fun p => 2 / κ * (familyPotential (2 * κ) a (ofLp p) - familyPotential κ a (ofLp p) + η),
    (contDiff_const.mul ((hG₂.sub hG₁).add contDiff_const)).comp contDiff_ofLp,
    fun p => ⟨?_, ?_, ?_⟩, fun p => ?_⟩
  · beta_reduce
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    have h3 : 0 ≤ 2 * κ * Real.exp (2 * H) / c := by positivity
    linarith [(abs_le.1 (hh (ofLp p))).1]
  · refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left (add_le_add_left ((le_abs_self _).trans (hh (ofLp p))) _)
      (by positivity)
  · have h3 (i : Fin m) (j : ℕ) (h : 1 ≤ j) (h' : j ≤ 1) : ‖iteratedFDeriv ℝ j (a i) p.fst‖ ≤ 1 :=
      (ha.norm_le i j p.fst h (h'.trans one_le_two)).trans (pow_le_one₀ hδ0.le (min_le_left _ _))
    rw [← norm_iteratedFDeriv_one]
    refine (norm_iteratedFDeriv_comp_ofLp_le
      (contDiff_const.mul ((hG₂.sub hG₁).add contDiff_const)) 1 p).trans ?_
    rw [norm_iteratedFDeriv_one]
    refine (norm_fderiv_mul_sub_le (hG₂.differentiable (by simp) _)
      (hG₁.differentiable (by simp) _) (by positivity) η).trans ((mul_le_mul_of_nonneg_left
        (add_le_add ?_ ?_) (by positivity)).trans (le_max_right _ _))
    · exact hA₂ ha.contDiff h3 p.snd
    · exact hA₁ ha.contDiff h3 p.snd
  · have hF {f : V × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
        ContDiffAt ℝ 2 (fun p : WithLp 2 (V × ℂ) => f (ofLp p)) p :=
      ((contDiff_infty.1 hf 2).comp (prodContinuousLinearEquiv 2 ℝ V ℂ).contDiff).contDiffAt
    have hΔ : Δ (fun p : WithLp 2 (V × ℂ) =>
        2 / κ * (familyPotential (2 * κ) a (ofLp p) - familyPotential κ a (ofLp p) + η)) p =
          2 / κ * (Δ (fun p : WithLp 2 (V × ℂ) => familyPotential (2 * κ) a (ofLp p)) p -
            Δ (fun p : WithLp 2 (V × ℂ) => familyPotential κ a (ofLp p)) p) := by
      refine (laplacian_smul (2 / κ) (((hF hG₂).sub (hF hG₁)).add contDiffAt_const)).trans ?_
      rw [smul_eq_mul]
      congr 1
      refine (((hF hG₂).sub (hF hG₁)).laplacian_add contDiffAt_const).trans ?_
      rw [laplacian_const, Pi.zero_apply, add_zero]
      exact (hF hG₂).laplacian_sub (hF hG₁)
    rw [hΔ, laplacian_familyPotential hκ ha.contDiff, laplacian_familyPotential hκ' ha.contDiff]
    set u := ‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * familyPotential κ a (ofLp p)) with hu
    have h3 : ‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * familyPotential (2 * κ) a (ofLp p)) =
        u * Real.exp (2 * (familyPotential (2 * κ) a (ofLp p) - familyPotential κ a (ofLp p))) := by
      rw [hu, mul_assoc, ← Real.exp_add]
      ring_nf
    have hu0 : 0 ≤ u := by positivity
    have h4 := abs_le.1 (hh (ofLp p))
    have h5 := abs_le.1 (h₁ ha p.fst p.snd hδ0.le)
    have h6 := abs_le.1 (h₂ ha p.fst p.snd hδ0.le)
    have h7 := mul_le_mul_of_nonneg_left hδ2 (add_nonneg hC₁ hC₂)
    have h8 : 2 * κ * Real.exp (2 * (familyPotential (2 * κ) a (ofLp p) -
        familyPotential κ a (ofLp p))) ≤ c * (familyPotential (2 * κ) a (ofLp p) -
          familyPotential κ a (ofLp p) + η) := by
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hκ'.le).trans
        (hcη.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le))
    have h9 := mul_le_mul_of_nonneg_left h8 hu0
    have h10 := mul_nonneg hκ.le hu0
    rw [h3]
    have h11 : 1 = 2 / κ * (κ / 2) := by field_simp
    refine h11.trans_le ?_
    rw [mul_left_comm, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

omit [FiniteDimensional ℝ V] in
theorem IsSlow.mono {δ' : V → ℝ} {k : ℕ} (ha : IsSlow δ n a) (hk : k ≤ n)
    (h : ∀ b, 0 ≤ δ b ∧ δ b ≤ δ' b) : IsSlow δ' k a :=
  ⟨ha.contDiff, fun i j b hj hn => (ha.norm_le i j b hj (hn.trans hk)).trans
    (pow_le_pow_left₀ (h b).1 (h b).2 j)⟩

/-- The norm of the vortices is at most one. -/
theorem norm_sq_mul_exp_le_one (hκ : 0 < κ) (a : Fin m → ℂ) (z : ℂ) :
    ‖∏ i, (z - a i)‖ ^ 2 * Real.exp (2 * potential κ (∏ i, (X - C (a i))) z) ≤ 1 := by
  have h := (potential_spec hκ (monic_prod_X_sub_C a Finset.univ)).2.norm_le_one z
  simp only [eval_prod, eval_sub, eval_X, eval_C] at h
  rw [← norm_mul_exp_sq]
  exact pow_le_one₀ (norm_nonneg _) h

/-- **Solutions near the potentials** of a slow family. -/
theorem exists_laplacian_eq_of_isSlow (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {a : Fin m → V → ℂ}, IsSlow (fun _ => δ₀) 2 a → ∃ g : WithLp 2 (V × ℂ) → ℝ,
        ContDiff ℝ ∞ g ∧ (∀ p, |g p - familyPotential κ a (ofLp p)| ≤ 1) ∧
          ∀ p, Δ g p = κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * g p) - 1) := by
  obtain ⟨δ₁, hδ₁, hδ1, hB⟩ := exists_slow_barrier V hκ m
  obtain ⟨B, hB⟩ := hB κ hκ
  obtain ⟨C, hC, hCΔ⟩ := exists_abs_laplacian_base_le V hκ m
  obtain ⟨δ₂, hδ₂, hδCB⟩ := exists_pos_mul_lt one_half_pos (C * |B|)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ₁ δ₂ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact lt_min hδ₁ hδ₂
  have hδ' : δ ≤ δ₁ ∧ δ ≤ δ₂ := le_min_iff.1 hδ.le
  refine ⟨δ, hδ0, fun {a} ha => ?_⟩
  obtain ⟨b, hb, hbB, hbΔ⟩ := hB (ha.mono le_rfl fun _ => ⟨hδ0.le, hδ'.1⟩)
  have hδ2 : C * |B| * δ ^ 2 ≤ 1 / 2 := by
    refine le_trans ?_ hδCB.le
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one hδ0.le (hδ'.1.trans hδ1)
      two_ne_zero).trans hδ'.2) (by positivity)
  have hb1 (p : WithLp 2 (V × ℂ)) : 0 ≤ C * δ ^ 2 * b p ∧ C * δ ^ 2 * b p ≤ 1 / 2 := by
    obtain ⟨h1, h2, -⟩ := hbB p
    refine ⟨mul_nonneg (by positivity) (zero_le_one.trans h1), le_trans ?_ hδ2⟩
    rw [mul_right_comm]
    gcongr
    exact h2.trans (le_abs_self B)
  have hP : ContDiff ℝ ∞ fun p : V × ℂ => κ * ‖∏ i, (p.2 - a i p.1)‖ ^ 2 :=
    contDiff_const.mul ((contDiff_prod fun i _ =>
      contDiff_snd.sub ((ha.contDiff i).comp contDiff_fst)).norm_sq ℝ)
  have hb2 (p : WithLp 2 (V × ℂ)) : Δ (fun p => C * δ ^ 2 * b p) p = C * δ ^ 2 * Δ b p :=
    laplacian_smul (C * δ ^ 2) (contDiff_infty.1 hb 2).contDiffAt
  obtain ⟨g, hg, hgG, hgΔ⟩ := exists_laplacian_eq_near (κ := κ) (K := κ)
    (f := fun p : WithLp 2 (V × ℂ) => κ * ‖∏ i, (p.snd - a i p.fst)‖ ^ 2) (hP.comp contDiff_ofLp)
    (fun p => by positivity) ((contDiff_familyPotential hκ ha.contDiff).comp contDiff_ofLp)
    (contDiff_const.mul hb) (fun p => by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hκ.le (norm_sq_mul_exp_le_one hκ (fun i => a i p.fst) p.snd))
    hb1 (fun p => by
      have h1 : Δ (fun p : WithLp 2 (V × ℂ) => familyPotential κ a (ofLp p)) p -
          (κ * ‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * familyPotential κ a (ofLp p)) - κ) =
            Δ (fun c => familyPotential κ a (c, p.snd)) p.fst := by
        rw [laplacian_familyPotential hκ ha.contDiff]
        ring
      refine (congrArg abs h1).trans_le ((hCΔ ha p.fst p.snd hδ0.le).trans ?_)
      refine le_of_le_of_eq (le_mul_of_one_le_right (by positivity) (hbΔ p)) ?_
      rw [hb2, Function.comp_apply]
      ring)
  exact ⟨g, hg, fun p => (hgG p).trans ((hb1 p).2.trans (by norm_num)),
    fun p => by rw [hgΔ]; ring⟩

/-- **Local comparison** of solutions for a slow family. -/
theorem exists_abs_sub_le_of_isSlow (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ M : ℝ, ∃ c C : ℝ, 0 < c ∧
      0 ≤ C ∧ ∀ {a : Fin m → V → ℂ} {g₁ g₂ : WithLp 2 (V × ℂ) → ℝ} {p : WithLp 2 (V × ℂ)}
        {R η N : ℝ}, IsSlow (fun _ => δ₀) 2 a → 0 < R → (∀ q ∈ Metric.closedBall p R,
          ContDiffAt ℝ 2 g₁ q ∧ ContDiffAt ℝ 2 g₂ q ∧ |g₁ q - familyPotential κ a (ofLp q)| ≤ M ∧
            |g₂ q - familyPotential κ a (ofLp q)| ≤ M ∧ |g₁ q - g₂ q| ≤ N ∧
              |Δ g₁ q - κ * ‖∏ i, (q.snd - a i q.fst)‖ ^ 2 * Real.exp (2 * g₁ q) -
                (Δ g₂ q - κ * ‖∏ i, (q.snd - a i q.fst)‖ ^ 2 * Real.exp (2 * g₂ q))| ≤ η) →
          |g₁ p - g₂ p| ≤ C * (η + N * Real.exp (-(c * R))) := by
  obtain ⟨δ₀, hδ₀, -, hB⟩ := exists_slow_barrier V hκ m
  refine ⟨δ₀, hδ₀, fun M => ?_⟩
  obtain ⟨B, hB⟩ := hB (κ * Real.exp (-(2 * M))) (by positivity)
  obtain ⟨c, C, hc, hC, hle⟩ := LaplacianDecay.exists_le_of_barrier (WithLp 2 (V × ℂ)) B
  refine ⟨c, C, hc, hC, fun {a g₁ g₂ p R η N} ha hR h => ?_⟩
  obtain ⟨b, hb, hbB, hbΔ⟩ := hB ha
  have hp := h p (Metric.mem_closedBall_self hR.le)
  have hη := (abs_nonneg _).trans hp.2.2.2.2.2
  have hN := (abs_nonneg _).trans hp.2.2.2.2.1
  have key {g₁ g₂ : WithLp 2 (V × ℂ) → ℝ} (h : ∀ q ∈ Metric.closedBall p R,
      ContDiffAt ℝ 2 g₁ q ∧ ContDiffAt ℝ 2 g₂ q ∧ |g₂ q - familyPotential κ a (ofLp q)| ≤ M ∧
        |g₁ q - g₂ q| ≤ N ∧ |Δ g₁ q - κ * ‖∏ i, (q.snd - a i q.fst)‖ ^ 2 * Real.exp (2 * g₁ q) -
          (Δ g₂ q - κ * ‖∏ i, (q.snd - a i q.fst)‖ ^ 2 * Real.exp (2 * g₂ q))| ≤ η) :
      g₁ p - g₂ p ≤ C * (η + N * Real.exp (-(c * R))) := by
    refine hle (u := g₁ - g₂) (contDiff_infty.1 hb 2) hbB
      (fun q => ⟨by positivity, hbΔ q⟩) hR hN hη (fun q hq => ?_) fun q hq hq0 => ?_
    · obtain ⟨h1, h2, -, h3, -⟩ := h q hq
      exact ⟨h1.sub h2, (le_abs_self _).trans h3⟩
    · obtain ⟨h1, h2, h3, -, h4⟩ := h q (Metric.ball_subset_closedBall hq)
      rw [h1.laplacian_sub h2]
      rw [Pi.sub_apply] at hq0 ⊢
      have h5 : 0 ≤ κ * ‖∏ i, (q.snd - a i q.fst)‖ ^ 2 := by positivity
      have h6 : Real.exp (-(2 * M)) * Real.exp (2 * familyPotential κ a (ofLp q)) ≤
          Real.exp (2 * g₂ q) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [(abs_le.1 h3).1])
      have h7 : Real.exp (2 * g₂ q) * (g₁ q - g₂ q) ≤
          Real.exp (2 * g₁ q) - Real.exp (2 * g₂ q) := by
        have h8 : Real.exp (2 * g₁ q) = Real.exp (2 * g₂ q) * Real.exp (2 * (g₁ q - g₂ q)) := by
          rw [← Real.exp_add]
          ring_nf
        have h9 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * (g₁ q - g₂ q)))
          (Real.exp_pos (2 * g₂ q)).le
        have h10 := mul_pos (Real.exp_pos (2 * g₂ q)) hq0
        rw [h8]
        linarith
      have h8 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h6 hq0.le).trans h7) h5
      linarith [(abs_le.1 h4).1]
  refine abs_sub_le_iff.2 ⟨key fun q hq => ?_, key fun q hq => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h q hq
    exact ⟨h1, h2, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h q hq
    rw [abs_sub_comm] at h5 h6
    exact ⟨h2, h1, h3, h5, h6⟩

/-- **Uniqueness** of the solution for a slow family, among all functions at a bounded distance from
the potentials. -/
theorem exists_eq_of_isSlow (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hκ : 0 < κ) (m : ℕ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {a : Fin m → V → ℂ}
      {g₁ g₂ : WithLp 2 (V × ℂ) → ℝ} {M : ℝ}, IsSlow (fun _ => δ₀) 2 a → ContDiff ℝ 2 g₁ →
        ContDiff ℝ 2 g₂ →
        (∀ p, |g₁ p - familyPotential κ a (ofLp p)| ≤ M) →
        (∀ p, |g₂ p - familyPotential κ a (ofLp p)| ≤ M) →
        (∀ p, Δ g₁ p = κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * g₁ p) - 1)) →
        (∀ p, Δ g₂ p = κ * (‖∏ i, (p.snd - a i p.fst)‖ ^ 2 * Real.exp (2 * g₂ p) - 1)) →
          g₁ = g₂ := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_abs_sub_le_of_isSlow V hκ m
  refine ⟨δ₀, hδ₀, fun {a g₁ g₂ M} ha hg₁ hg₂ hM₁ hM₂ h₁ h₂ => funext fun p => ?_⟩
  obtain ⟨c, C, hc, hC, hle⟩ := h M
  have h3 : Tendsto (fun R => C * (0 + 2 * M * Real.exp (-(c * R)))) atTop
      (𝓝 (C * (0 + 2 * M * 0))) :=
    ((((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)).const_mul
      (2 * M)).const_add 0).const_mul C)
  have h4 : |g₁ p - g₂ p| ≤ C * (0 + 2 * M * 0) := by
    refine ge_of_tendsto h3 ((eventually_gt_atTop 0).mono fun R hR => ?_)
    refine hle ha hR fun q _ => ⟨hg₁.contDiffAt, hg₂.contDiffAt, hM₁ q, hM₂ q, ?_, ?_⟩
    · have h5 := abs_le.1 (hM₁ q)
      have h6 := abs_le.1 (hM₂ q)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [h₁, h₂]
      refine le_of_eq (abs_eq_zero.2 ?_)
      ring
  rw [mul_zero, add_zero, mul_zero] at h4
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h4)

end SeibergWitten.VortexEnd
