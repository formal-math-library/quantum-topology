/-
The size of the two parts of a solution and of their derivatives.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Parts
import Canon.Lemmas.SeibergWitten.MovingField.WeakBound

/-!
# The two parts of a solution

For the solutions with the expected size we collect how large the two parts of the spinor, along the
vacuum and across it, and their derivatives are, and which equations of second order they satisfy.

## Main results

* `SeibergWitten.MovingField.isMild_comp`: functions of the vacuum.
* `SeibergWitten.MovingField.BoundedSolution.isBigO_slope_mul_second`: the derivative of the spinor
  times its part across the vacuum is small.
* `SeibergWitten.MovingField.BoundedSolution.isBigO_connectionLaplacian_first`,
  `SeibergWitten.MovingField.BoundedSolution.isBigO_connectionLaplacian_second`: the equations of
  second order.
-/

open Asymptotics Complex EmbeddedContact Filter Set Topology
open SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {D K : ℝ}

/-- The inverse of the square of the length is smooth away from zero. -/
theorem contDiffOn_inv_norm_sq :
    ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹) {0}ᶜ := by
  refine ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)).contDiffOn.inv fun z hz h => hz ?_
  have h2 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
  exact Prod.ext (by simpa using h2.1) (by simpa using h2.2)

/-- The coefficient of the first part of a spinor in its part along the vacuum. -/
def dualFst (z : ℂ × ℂ) : ℂ := conj z.1 * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹ : ℝ)

/-- The coefficient of the second part of a spinor in its part along the vacuum. -/
def dualSnd (z : ℂ × ℂ) : ℂ := conj z.2 * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹ : ℝ)

theorem contDiffOn_dualFst : ContDiffOn ℝ ∞ dualFst {0}ᶜ :=
  (conjCLE.contDiff.comp contDiff_fst).contDiffOn.mul
    (ofRealCLM.contDiff.comp_contDiffOn contDiffOn_inv_norm_sq)

theorem contDiffOn_dualSnd : ContDiffOn ℝ ∞ dualSnd {0}ᶜ :=
  (conjCLE.contDiff.comp contDiff_snd).contDiffOn.mul
    (ofRealCLM.contDiff.comp_contDiffOn contDiffOn_inv_norm_sq)

theorem firstPart_eq (s t α β : ℂ × ℂ → ℂ) : firstPart s t α β =
    fun p => dualFst (s p, t p) * α p + dualSnd (s p, t p) * β p := by
  funext p
  rw [firstPart, dualFst, dualSnd, ofReal_inv]
  ring

theorem norm_sq_covariantDeriv_le (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ) (p : ℂ × ℂ)
    (i : Fin 4) : ‖covariantDeriv A η p (axis i)‖ ^ 2 ≤ gradientSq A η p :=
  Finset.single_le_sum (f := fun i => ‖covariantDeriv A η p (axis i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem IsMild.differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : BoundedSolution D K → ℂ × ℂ → E} (hb : IsMild b) {S : BoundedSolution D K} {p : ℂ × ℂ}
    (hp : p ∈ S.domain) : DifferentiableAt ℝ (b S) p :=
  ((hb.contDiffOn S).contDiffAt (S.isVacuumOn.isOpen.mem_nhds hp)).differentiableAt (by simp)

theorem IsMild.isBigO_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : BoundedSolution D K → ℂ × ℂ → E} (hb : IsMild b) (z : ℂ × ℂ) :
    (fun x => fderiv ℝ (b x.1) x.2 z) =O[points D K] fun _ => (1 : ℝ) := by
  refine IsBigO.trans (IsBigO.of_bound ‖z‖ (.of_forall fun y => ?_)) hb.isBigO_fderiv
  rw [mul_comm]
  exact ContinuousLinearMap.le_opNorm _ _

theorem eventuallyEq_points {E : Type*} {f g : BoundedSolution D K × (ℂ × ℂ) → E}
    (h : ∀ x, x.2 ∈ x.1.domain → f x = g x) : f =ᶠ[points D K] g :=
  eventually_principal.2 h

section Vacuum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : ℂ × ℂ → E}

theorem isBigO_vacuum (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) {n : ℕ} (hn : n ≤ 3) :
    (fun x => iteratedFDeriv ℝ n (fun q => ψ (x.1.s q, x.1.t q)) x.2) =O[points D K]
      fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hψ D
  exact isBigO_principal.2 ⟨C, fun x hx => by simpa using (hC x.1.isVacuumOn).2 x.2 hx n hn⟩

/-- Functions of the vacuum. -/
theorem isMild_comp (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) :
    IsMild fun (S : BoundedSolution D K) p => ψ (S.s p, S.t p) where
  contDiffOn S := by
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le hψ D
    exact (hC S.isVacuumOn).1
  isBigO := by
    have h := (isBigO_vacuum (D := D) (K := K) hψ (n := 0) (by norm_num)).norm_left
    simp only [norm_iteratedFDeriv_zero] at h
    exact h.of_norm_left
  isBigO_fderiv := by
    have h := (isBigO_vacuum (D := D) (K := K) hψ (n := 1) (by norm_num)).norm_left
    simp only [norm_iteratedFDeriv_one] at h
    exact h.of_norm_left

theorem isBigO_flatLaplacian_comp (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) :
    (fun x => flatLaplacian (fun q => ψ (x.1.s q, x.1.t q)) x.2) =O[points D K]
      fun _ => (1 : ℝ) :=
  (IsBigO.of_bound 4 (.of_forall fun _ => norm_flatLaplacian_le _ _)).trans
    (isBigO_vacuum hψ (n := 2) (by norm_num))

/-- The derivatives of functions of the vacuum. -/
theorem isMild_fderiv_comp (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) (x : ℂ × ℂ) :
    IsMild fun (S : BoundedSolution D K) p => fderiv ℝ (fun q => ψ (S.s q, S.t q)) p x where
  contDiffOn S := (((isMild_comp hψ).contDiffOn S).fderiv_of_isOpen S.isVacuumOn.isOpen
    le_rfl).clm_apply contDiffOn_const
  isBigO := (isMild_comp hψ).isBigO_fderiv_apply x
  isBigO_fderiv := by
    refine IsBigO.trans (isBigO_principal.2 ⟨‖x‖, fun y hy => ?_⟩)
      (isBigO_vacuum (D := D) (K := K) hψ (n := 2) (by norm_num))
    have h1 := ((isMild_comp hψ).contDiffOn y.1).contDiffAt (y.1.isVacuumOn.isOpen.mem_nhds hy)
    have h2 := (fderiv ℝ (fderiv ℝ fun q => ψ (y.1.s q, y.1.t q)) y.2).flip.le_opNorm x
    rwa [(hasFDerivAt_fderiv_apply (h1.of_le (WithTop.coe_le_coe.2 le_top)) x).fderiv,
      ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, mul_comm,
      ← ContinuousLinearMap.opNorm_flip]

end Vacuum

theorem IsMild.mul {a b : BoundedSolution D K → ℂ × ℂ → ℂ} (ha : IsMild a) (hb : IsMild b) :
    IsMild fun S p => a S p * b S p where
  contDiffOn S := (ha.contDiffOn S).mul (hb.contDiffOn S)
  isBigO := by simpa using ha.isBigO.mul hb.isBigO
  isBigO_fderiv := by
    have h1 (S : BoundedSolution D K) (p : ℂ × ℂ) (hp : p ∈ S.domain) :
        fderiv ℝ (fun p => a S p * b S p) p = a S p • fderiv ℝ (b S) p + b S p • fderiv ℝ (a S) p :=
      fderiv_fun_mul (ha.differentiableAt hp) (hb.differentiableAt hp)
    refine IsBigO.congr' ?_ (eventuallyEq_points fun x hx => (h1 x.1 x.2 hx).symm) .rfl
    simpa using (ha.isBigO.smul hb.isBigO_fderiv).add (hb.isBigO.smul ha.isBigO_fderiv)

theorem IsMild.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : BoundedSolution D K → ℂ × ℂ → ℝ} {b : BoundedSolution D K → ℂ × ℂ → E} (ha : IsMild a)
    (hb : IsMild b) : IsMild fun S p => a S p • b S p where
  contDiffOn S := (ha.contDiffOn S).smul (hb.contDiffOn S)
  isBigO := by simpa using ha.isBigO.smul hb.isBigO
  isBigO_fderiv := by
    have h1 : (fun x => (fderiv ℝ (a x.1) x.2).smulRight (b x.1 x.2)) =O[points D K]
        fun _ => (1 : ℝ) := by
      refine IsBigO.of_norm_left ?_
      simpa using ha.isBigO_fderiv.norm_left.mul hb.isBigO.norm_left
    refine IsBigO.congr' ?_ (eventuallyEq_points fun x hx =>
      (fderiv_fun_smul (ha.differentiableAt hx) (hb.differentiableAt hx)).symm) .rfl
    have h2 := ha.isBigO.smul hb.isBigO_fderiv
    simp only [smul_eq_mul, mul_one] at h2
    exact h2.add h1

theorem IsMild.comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : BoundedSolution D K → ℂ × ℂ → E} (hb : IsMild b)
    (L : E →L[ℝ] F) : IsMild fun S p => L (b S p) where
  contDiffOn S := L.contDiff.comp_contDiffOn (hb.contDiffOn S)
  isBigO := (L.isBigO_comp _ _).trans hb.isBigO
  isBigO_fderiv := by
    refine IsBigO.congr' ?_ (eventuallyEq_points fun x hx =>
      (L.hasFDerivAt.comp x.2 (hb.differentiableAt hx).hasFDerivAt).fderiv.symm) .rfl
    refine IsBigO.trans (IsBigO.of_bound ‖L‖ (.of_forall fun x => ?_)) hb.isBigO_fderiv
    exact L.opNorm_comp_le _

theorem isMild_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    IsMild fun (_ : BoundedSolution D K) _ => c where
  contDiffOn _ := contDiffOn_const
  isBigO := isBigO_const_const c one_ne_zero _
  isBigO_fderiv := by
    simp only [fderiv_fun_const, Pi.zero_apply]
    exact isBigO_zero _ _

theorem IsMild.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : BoundedSolution D K → ℂ × ℂ → E} (ha : IsMild a) (hb : IsMild b) :
    IsMild fun S p => a S p + b S p where
  contDiffOn S := (ha.contDiffOn S).add (hb.contDiffOn S)
  isBigO := ha.isBigO.add hb.isBigO
  isBigO_fderiv := (ha.isBigO_fderiv.add hb.isBigO_fderiv).congr' (eventuallyEq_points fun _ hx =>
    (fderiv_fun_add (ha.differentiableAt hx) (hb.differentiableAt hx)).symm) .rfl

namespace BoundedSolution

/-- The part of the spinor along the vacuum. -/
abbrev first (S : BoundedSolution D K) : ℂ × ℂ → ℂ := firstPart S.s S.t S.α S.β

/-- The part of the spinor across the vacuum. -/
abbrev second (S : BoundedSolution D K) : ℂ × ℂ → ℂ := secondPart S.s S.t S.α S.β

/-- The size of the derivatives of the spinor. -/
def slope (S : BoundedSolution D K) (p : ℂ × ℂ) : ℝ :=
  √(gradientSq S.A S.α p + gradientSq S.A S.β p) + 1

theorem size_bounds (S : BoundedSolution D K) {p : ℂ × ℂ} (hp : p ∈ S.domain) :
    S.κ * ‖S.second p‖ ^ 2 ≤ K * S.size p ∧
      gradientSq S.A S.α p + gradientSq S.A S.β p ≤ K * S.κ * S.size p := by
  have h := S.isBoundedAt p hp
  have hκ := zero_lt_one.trans_le S.one_le
  have h1 : defect S.s S.t S.α S.β p + K / S.κ ≤ S.size p := by
    rw [size, add_div, ← add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have h2 := S.nonneg hp
  exact ⟨h.secondPart_le.trans (mul_le_mul_of_nonneg_left h1 h2),
    h.gradientSq_le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))⟩

theorem isBigO_slope_mul_second :
    (fun x => x.1.slope x.2 * ‖x.1.second x.2‖) =O[points D K] fun x => x.1.size x.2 := by
  refine isBigO_principal.2 ⟨2 * K + 1, ?_⟩
  rintro ⟨S, p⟩ (hp : p ∈ S.domain)
  obtain ⟨h1, h2⟩ := S.size_bounds hp
  have hκ := zero_lt_one.trans_le S.one_le
  have h3 := S.one_div_le_size hp
  have h4 := S.size_nonneg hp
  have h5 := S.nonneg hp
  dsimp only [slope]
  set v := ‖S.second p‖
  set G := gradientSq S.A S.α p + gradientSq S.A S.β p
  set m := S.size p
  have hG : 0 ≤ G := add_nonneg (gradientSq_nonneg _) (gradientSq_nonneg _)
  have h6 : v ^ 2 ≤ K * m * (1 / S.κ) := by
    rw [mul_one_div, le_div_iff₀ hκ]
    linarith
  have h7 : v ≤ (K + 1) * m := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h6.trans ?_)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    nlinarith [sq_nonneg m, mul_nonneg h5 (sq_nonneg m), mul_nonneg (sq_nonneg K) (sq_nonneg m)]
  have h8 : √G * v ≤ K * m := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt hG]
    refine (mul_le_mul h2 h6 (sq_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h4]
  linarith

theorem isBigO_one_slope : (fun _ => (1 : ℝ)) =O[points D K] fun x => x.1.slope x.2 := by
  refine isBigO_principal.2 ⟨1, fun x _ => ?_⟩
  have h1 : 1 ≤ x.1.slope x.2 := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  rw [norm_one, one_mul, Real.norm_of_nonneg (zero_le_one.trans h1)]
  exact h1

theorem isBigO_second : (fun x => x.1.second x.2) =O[points D K] fun x => x.1.size x.2 := by
  have h1 := (isBigO_one_slope (D := D) (K := K)).mul (isBigO_refl
    (fun x : BoundedSolution D K × (ℂ × ℂ) => ‖x.1.second x.2‖) _)
  simp only [one_mul] at h1
  exact (h1.trans isBigO_slope_mul_second).of_norm_left

theorem isBigO_size : (fun x => x.1.size x.2) =O[points D K] fun _ => (1 : ℝ) := by
  refine isBigO_principal.2 ⟨2 * D ^ 2 + K + 1, fun x hx => ?_⟩
  rw [norm_one, mul_one, Real.norm_of_nonneg (x.1.size_nonneg hx)]
  exact x.1.size_le hx

theorem isBigO_defect :
    (fun x => defect x.1.s x.1.t x.1.α x.1.β x.2) =O[points D K] fun x => x.1.size x.2 := by
  refine isBigO_principal.2 ⟨K + 2, ?_⟩
  rintro ⟨S, p⟩ (hp : p ∈ S.domain)
  have h1 := S.one_div_le_size hp
  have h2 := S.size_nonneg hp
  have h3 := S.nonneg hp
  have h4 : (K + 1) / S.κ ≤ (K + 1) * S.size p := by
    rw [div_eq_mul_one_div]
    gcongr
  have h5 : 0 ≤ (K + 1) / S.κ := div_nonneg (by positivity) (zero_le_one.trans S.one_le)
  have h6 : defect S.s S.t S.α S.β p = S.size p - (K + 1) / S.κ := by
    rw [size]
    ring
  rw [Real.norm_of_nonneg h2, h6, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem isBigO_spinor : (fun x => x.1.α x.2) =O[points D K] (fun _ => (1 : ℝ)) ∧
    (fun x => x.1.β x.2) =O[points D K] fun _ => (1 : ℝ) := by
  have h0 (S : BoundedSolution D K) (p : ℂ × ℂ) (hp : p ∈ S.domain) :
      ‖S.α p‖ ^ 2 + ‖S.β p‖ ^ 2 ≤ 2 * D ^ 2 + K := by
    have h1 := S.isVacuumOn.norm_sq_le hp
    have h2 := (S.isBoundedAt p hp).defect_nonneg
    have h3 : K / S.κ ≤ K := div_le_self (S.nonneg hp) S.one_le
    rw [defect] at h2
    linarith
  constructor <;> refine isBigO_principal.2 ⟨2 * D ^ 2 + K + 1, fun x hx => ?_⟩ <;>
    have h1 := h0 x.1 x.2 hx <;> rw [norm_one, mul_one]
  · nlinarith [sq_nonneg (‖x.1.α x.2‖ - 1), sq_nonneg ‖x.1.β x.2‖]
  · nlinarith [sq_nonneg (‖x.1.β x.2‖ - 1), sq_nonneg ‖x.1.α x.2‖]

theorem isBigO_covariantDeriv (i : Fin 4) :
    (fun x => covariantDeriv x.1.A x.1.α x.2 (axis i)) =O[points D K] (fun x => x.1.slope x.2) ∧
      (fun x => covariantDeriv x.1.A x.1.β x.2 (axis i)) =O[points D K] fun x => x.1.slope x.2 := by
  have h0 (S : BoundedSolution D K) (p : ℂ × ℂ) {c : ℝ}
      (hc : c ^ 2 ≤ gradientSq S.A S.α p + gradientSq S.A S.β p) : c ≤ 1 * ‖S.slope p‖ := by
    have h1 := (Real.le_sqrt_of_sq_le hc).trans (le_add_of_nonneg_right zero_le_one)
    rw [one_mul]
    exact h1.trans (le_abs_self _)
  exact ⟨isBigO_principal.2 ⟨1, fun x _ => h0 _ _ ((norm_sq_covariantDeriv_le _ _ _ i).trans
    (le_add_of_nonneg_right (gradientSq_nonneg _)))⟩, isBigO_principal.2 ⟨1, fun x _ => h0 _ _
      ((norm_sq_covariantDeriv_le _ _ _ i).trans (le_add_of_nonneg_left (gradientSq_nonneg _)))⟩⟩

theorem isBigO_covariantDeriv_second (i : Fin 4) :
    (fun x => covariantDeriv x.1.A x.1.second x.2 (axis i)) =O[points D K] fun _ => (1 : ℝ) := by
  refine isBigO_principal.2 ⟨K + 1, fun x hx => ?_⟩
  have h1 := (norm_sq_covariantDeriv_le x.1.A x.1.second x.2 i).trans
    (x.1.isBoundedAt x.2 hx).gradientSq_secondPart_le
  rw [norm_one, mul_one]
  nlinarith [sq_nonneg (‖covariantDeriv x.1.A x.1.second x.2 (axis i)‖ - 1)]

/-- The derivative of a combination of bounded sections. -/
theorem isBigO_covariantDeriv_sub {a b η θ : BoundedSolution D K → ℂ × ℂ → ℂ} (ha : IsMild a)
    (hb : IsMild b) (hη : ∀ S, ContDiffOn ℝ ∞ (η S) S.domain)
    (hθ : ∀ S, ContDiffOn ℝ ∞ (θ S) S.domain)
    (h1 : (fun x => η x.1 x.2) =O[points D K] fun _ => (1 : ℝ))
    (h2 : (fun x => θ x.1 x.2) =O[points D K] fun _ => (1 : ℝ)) (z : ℂ × ℂ) :
    (fun x => covariantDeriv x.1.A (fun q => a x.1 q * η x.1 q + b x.1 q * θ x.1 q) x.2 z -
      (a x.1 x.2 * covariantDeriv x.1.A (η x.1) x.2 z +
        b x.1 x.2 * covariantDeriv x.1.A (θ x.1) x.2 z)) =O[points D K] fun _ => (1 : ℝ) := by
  refine IsBigO.congr' (f₁ := fun x => fderiv ℝ (a x.1) x.2 z * η x.1 x.2 +
    fderiv ℝ (b x.1) x.2 z * θ x.1 x.2) ?_ (eventuallyEq_points fun x hx => ?_) .rfl
  · simpa using ((ha.isBigO_fderiv_apply z).mul h1).add ((hb.isBigO_fderiv_apply z).mul h2)
  · have hn := x.1.isVacuumOn.isOpen.mem_nhds hx
    have h4 := ((hη x.1).contDiffAt hn).differentiableAt (by simp)
    have h5 := ((hθ x.1).contDiffAt hn).differentiableAt (by simp)
    have h6 := ha.differentiableAt hx
    have h7 := hb.differentiableAt hx
    rw [covariantDeriv_add (h6.fun_mul h4) (h7.fun_mul h5), covariantDeriv_mul h6 h4,
      covariantDeriv_mul h7 h5]
    ring

theorem contDiffOn_second (S : BoundedSolution D K) : ContDiffOn ℝ ∞ S.second S.domain :=
  S.isVacuumOn.contDiffOn_secondPart S.isSolutionOn

theorem contDiffOn_first (S : BoundedSolution D K) : ContDiffOn ℝ ∞ S.first S.domain :=
  S.isVacuumOn.contDiffOn_firstPart S.isSolutionOn

theorem contDiffOn_covariantDeriv (S : BoundedSolution D K) {η : ℂ × ℂ → ℂ}
    (hη : ContDiffOn ℝ ∞ η S.domain) (z : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (fun p => covariantDeriv S.A η p z) S.domain := fun _ hp =>
  (contDiffAt_covariantDeriv
    (S.isSolutionOn.contDiffOn_form.contDiffAt (S.isVacuumOn.isOpen.mem_nhds hp))
    (hη.contDiffAt (S.isVacuumOn.isOpen.mem_nhds hp)) z).contDiffWithinAt

theorem isBigO_first : (fun x => x.1.first x.2) =O[points D K] fun _ => (1 : ℝ) := by
  simp only [first, firstPart_eq]
  simpa using ((isMild_comp contDiffOn_dualFst).isBigO.mul isBigO_spinor.1).add
    ((isMild_comp contDiffOn_dualSnd).isBigO.mul isBigO_spinor.2)

theorem isBigO_covariantDeriv_first (i : Fin 4) :
    (fun x => covariantDeriv x.1.A x.1.first x.2 (axis i)) =O[points D K]
      fun x => x.1.slope x.2 := by
  have h1 := isMild_comp (D := D) (K := K) contDiffOn_dualFst
  have h2 := isMild_comp (D := D) (K := K) contDiffOn_dualSnd
  have h3 := isBigO_covariantDeriv_sub h1 h2 (fun S => S.isSolutionOn.contDiffOn_first)
    (fun S => S.isSolutionOn.contDiffOn_second) isBigO_spinor.1 isBigO_spinor.2 (axis i)
  have h4 := (h1.isBigO.mul (isBigO_covariantDeriv i).1).add
    (h2.isBigO.mul (isBigO_covariantDeriv i).2)
  simp only [one_mul] at h4
  refine ((h3.trans isBigO_one_slope).add h4).congr_left fun x => ?_
  rw [first, firstPart_eq]
  ring

theorem norm_sq_ne_zero (S : BoundedSolution D K) {p : ℂ × ℂ} (hp : p ∈ S.domain) :
    ‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2 ≠ 0 :=
  (S.isVacuumOn.norm_sq_pos hp).ne'

theorem eventually_eq (S : BoundedSolution D K) {p : ℂ × ℂ} (hp : p ∈ S.domain) : ∀ᶠ q in 𝓝 p,
    S.α q = S.s q * S.first q + -dualSnd (S.s q, S.t q) * S.second q ∧
      S.β q = S.t q * S.first q + dualFst (S.s q, S.t q) * S.second q := by
  filter_upwards [S.isVacuumOn.isOpen.mem_nhds hp] with q hq
  simp only [dualFst, dualSnd, ofReal_inv]
  exact eq_firstPart_add_secondPart (S.norm_sq_ne_zero hq)

/-- The derivatives of the spinor up to bounded terms. -/
theorem isBigO_covariantDeriv_spinor_sub (i : Fin 4) :
    (fun x => covariantDeriv x.1.A x.1.α x.2 (axis i) -
        x.1.s x.2 * covariantDeriv x.1.A x.1.first x.2 (axis i)) =O[points D K] (fun _ => (1 : ℝ)) ∧
      (fun x => covariantDeriv x.1.A x.1.β x.2 (axis i) -
        x.1.t x.2 * covariantDeriv x.1.A x.1.first x.2 (axis i)) =O[points D K]
          fun _ => (1 : ℝ) := by
  have h0 := isBigO_covariantDeriv_second (D := D) (K := K) i
  have h1 {a b : ℂ × ℂ → ℂ} (ha : ContDiffOn ℝ ∞ a {0}ᶜ) (hb : ContDiffOn ℝ ∞ b {0}ᶜ) :
      (fun x : BoundedSolution D K × (ℂ × ℂ) => covariantDeriv x.1.A (fun q =>
        a (x.1.s q, x.1.t q) * x.1.first q + b (x.1.s q, x.1.t q) * x.1.second q) x.2 (axis i) -
          a (x.1.s x.2, x.1.t x.2) * covariantDeriv x.1.A x.1.first x.2 (axis i)) =O[points D K]
            fun _ => (1 : ℝ) := by
    have h2 := isBigO_covariantDeriv_sub (isMild_comp (D := D) (K := K) ha) (isMild_comp hb)
      contDiffOn_first contDiffOn_second isBigO_first (isBigO_second.trans isBigO_size) (axis i)
    have h3 := (isMild_comp hb).isBigO.mul h0
    simp only [one_mul] at h3
    refine (h2.add h3).congr_left fun x => ?_
    ring
  have h2 (x : BoundedSolution D K × (ℂ × ℂ)) (hx : x.2 ∈ x.1.domain) := x.1.eventually_eq hx
  exact ⟨(h1 contDiffOn_fst contDiffOn_dualSnd.neg).congr' (eventuallyEq_points fun x hx =>
      congrArg (· - _) (covariantDeriv_congr ((h2 x hx).mono fun q hq => hq.1.symm) _)) .rfl,
    (h1 contDiffOn_snd contDiffOn_dualFst).congr' (eventuallyEq_points fun x hx =>
      congrArg (· - _) (covariantDeriv_congr ((h2 x hx).mono fun q hq => hq.2.symm) _)) .rfl⟩

/-- The length of the part of the spinor along the vacuum is near one. -/
theorem isBigO_norm_sq_first_sub :
    (fun x => ‖x.1.first x.2‖ ^ 2 - 1) =O[points D K] fun x => x.1.size x.2 := by
  have h1 := (isMild_comp (D := D) (K := K) contDiffOn_inv_norm_sq).isBigO
  have h2 := h1.mul isBigO_defect
  have h3 := (h1.mul h1).mul (isBigO_second.norm_left.mul
    (isBigO_second.trans isBigO_size).norm_left)
  simp only [one_mul, mul_one] at h2 h3
  refine (h2.add h3).neg_left.congr' (eventuallyEq_points fun x hx => ?_) .rfl
  have h4 := x.1.norm_sq_ne_zero hx
  rw [defect_eq h4]
  field_simp
  ring

/-- The equation for the part of the spinor along the vacuum. -/
theorem isBigO_connectionLaplacian_first :
    (fun x => connectionLaplacian x.1.A x.1.first x.2 +
      x.1.κ * defect x.1.s x.1.t x.1.α x.1.β x.2 * x.1.first x.2) =O[points D K]
        fun x => x.1.slope x.2 := by
  obtain ⟨C, hC, h⟩ := exists_norm_connectionLaplacian_sub_le D
  have h1 : (fun x => √(‖x.1.α x.2‖ ^ 2 + ‖x.1.β x.2‖ ^ 2)) =O[points D K] fun _ => (1 : ℝ) := by
    have h2 := (isBigO_spinor (D := D) (K := K)).1.norm_left.add isBigO_spinor.2.norm_left
    refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun x => ?_)) h2
    rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (norm_nonneg (x.1.α x.2)) (norm_nonneg (x.1.β x.2))]
  have h2 : (fun x => √(gradientSq x.1.A x.1.α x.2 + gradientSq x.1.A x.1.β x.2)) =O[points D K]
      fun x => x.1.slope x.2 := by
    refine IsBigO.of_bound 1 (.of_forall fun x => ?_)
    rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_abs_self _)
  refine IsBigO.trans (isBigO_principal.2 ⟨C, fun x hx => ?_⟩) (h2.add (h1.trans isBigO_one_slope))
  exact (h x.1.isVacuumOn x.1.isSolutionOn x.2 hx).2.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)

/-- The equation for the part of the spinor across the vacuum. -/
theorem isBigO_connectionLaplacian_second :
    (fun x => connectionLaplacian x.1.A x.1.second x.2 - (x.1.κ * (‖x.1.α x.2‖ ^ 2 +
      ‖x.1.β x.2‖ ^ 2 + ‖x.1.s x.2‖ ^ 2 + ‖x.1.t x.2‖ ^ 2 : ℝ) * x.1.second x.2 +
        2 * ∑ i, (fderiv ℝ x.1.s x.2 (axis i) * x.1.t x.2 -
          fderiv ℝ x.1.t x.2 (axis i) * x.1.s x.2) * covariantDeriv x.1.A x.1.first x.2 (axis i)))
            =O[points D K] fun _ => (1 : ℝ) := by
  have hs : IsMild fun S : BoundedSolution D K => S.s := isMild_comp contDiffOn_fst
  have ht : IsMild fun S : BoundedSolution D K => S.t := isMild_comp contDiffOn_snd
  have hs' : (fun x => flatLaplacian x.1.s x.2) =O[points D K] fun _ => (1 : ℝ) :=
    isBigO_flatLaplacian_comp contDiffOn_fst
  have ht' : (fun x => flatLaplacian x.1.t x.2) =O[points D K] fun _ => (1 : ℝ) :=
    isBigO_flatLaplacian_comp contDiffOn_snd
  have h1 := IsBigO.fun_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    ((hs.isBigO_fderiv_apply (axis i)).mul (isBigO_covariantDeriv_spinor_sub i).2).sub
      ((ht.isBigO_fderiv_apply (axis i)).mul (isBigO_covariantDeriv_spinor_sub i).1)
  have h2 := (hs'.mul isBigO_spinor.2).sub (ht'.mul isBigO_spinor.1)
  simp only [one_mul] at h1 h2
  refine ((h1.const_mul_left 2).add h2).congr' (eventuallyEq_points fun x hx => ?_) .rfl
  have hn := x.1.isVacuumOn.isOpen.mem_nhds hx
  have h3 := x.1.isSolutionOn
  have h4 : x.1.second = fun q => -x.1.t q * x.1.α q + x.1.s q * x.1.β q := by
    funext q
    rw [second, secondPart]
    ring
  have h5 := connectionLaplacian_mul_add_mul (h3.contDiffOn_form.contDiffAt hn)
    (h3.contDiffOn_first.contDiffAt hn) (h3.contDiffOn_second.contDiffAt hn)
    (x.1.isVacuumOn.contDiffOn_snd.contDiffAt hn).neg
    (x.1.isVacuumOn.contDiffOn_fst.contDiffAt hn)
  have h6 : fderiv ℝ (fun q => -x.1.t q) = fun q => -fderiv ℝ x.1.t q :=
    funext fun _ => fderiv_fun_neg
  have h7 : flatLaplacian (fun q => -x.1.t q) x.2 = -flatLaplacian x.1.t x.2 := by
    simp [flatLaplacian, h6, fderiv_fun_neg]
  rw [← h4, h6, h7, connectionLaplacian_fst h3 x.1.isVacuumOn.isOpen hx,
    connectionLaplacian_snd h3 x.1.isVacuumOn.isOpen hx] at h5
  rw [h5, second, secondPart]
  have k1 := conj_mul' (x.1.s x.2)
  have k2 := conj_mul' (x.1.t x.2)
  simp only [Fin.sum_univ_four, neg_apply]
  push_cast
  simp only [map_mul, conj_conj]
  linear_combination 2 * x.1.κ * x.1.α x.2 * x.1.t x.2 * k1 -
    2 * x.1.κ * x.1.β x.2 * x.1.s x.2 * k2

end BoundedSolution

end SeibergWitten.MovingField
