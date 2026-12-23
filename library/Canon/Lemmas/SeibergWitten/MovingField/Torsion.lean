/-
The torsion of the curvature of a solution for a large field that varies.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Holomorphic
import Canon.Lemmas.SeibergWitten.MovingField.SolutionSize
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The torsion as a distribution

The curvature of a solution of the Seiberg-Witten equations for a large field is not of type
`(1, 1)` for the complex structure given by the field: the other part is `κ` times a product of the
two parts of the spinor. We show that, as a distribution, it is bounded away from the zeros of the
spinor.

By Green's identity the product is a sum of second derivatives of small functions, of products of
bounded functions with derivatives of the part of the spinor along the vacuum, and of bounded terms.
As this part is nearly holomorphic, the products are derivatives of small functions, too.

## Main results

* `SeibergWitten.MovingField.flatLaplacian_re_conj_mul_sub`: **Green's identity**.
* `SeibergWitten.MovingField.exists_abs_integral_le`: **the torsion** is bounded as a distribution.
-/

open Asymptotics Complex EmbeddedContact Filter MeasureTheory Set
open SeibergWitten.VortexPosition SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {D K : ℝ}

/-- **Green's identity** for two sections. -/
theorem flatLaplacian_re_conj_mul_sub {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {u v : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hA : ContDiffAt ℝ ∞ A p) (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) :
    flatLaplacian (fun q => (conj (u q) * v q).re) p - 2 * ∑ i, fderiv ℝ
      (fun q => (conj (covariantDeriv A u q (axis i)) * v q).re) p (axis i) =
        (conj (u p) * connectionLaplacian A v p - conj (connectionLaplacian A u p) * v p).re := by
  have h0 : ContDiffAt ℝ 2 (fun q => (conj (u q) * v q).re) p :=
    (reCLM.contDiff.contDiffAt.comp p ((conjCLE.contDiff.contDiffAt.comp p hu).mul hv)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have h1 (z : ℂ × ℂ) : (fun q => fderiv ℝ (fun q => (conj (u q) * v q).re) q z) =ᶠ[nhds p]
      fun q => (conj (covariantDeriv A u q z) * v q).re +
        (conj (u q) * covariantDeriv A v q z).re := by
    filter_upwards [eventually_differentiableAt (hu.of_le (WithTop.coe_le_coe.2 le_top)),
      eventually_differentiableAt (hv.of_le (WithTop.coe_le_coe.2 le_top))] with q hq hq'
    rw [fderiv_re_conj_mul hq hq' z, add_re]
  have hd {η : ℂ × ℂ → ℂ} (hη : ContDiffAt ℝ ∞ η p) (z : ℂ × ℂ) :=
    (contDiffAt_covariantDeriv hA hη z).differentiableAt (by simp)
  have hu' := hu.differentiableAt (by simp)
  have hv' := hv.differentiableAt (by simp)
  have h2 {η θ : ℂ × ℂ → ℂ} (hη : DifferentiableAt ℝ η p) (hθ : DifferentiableAt ℝ θ p) :
      DifferentiableAt ℝ (fun q => (conj (η q) * θ q).re) p :=
    reCLM.differentiableAt.comp p ((conjCLE.differentiableAt.comp p hη).mul hθ)
  simp only [flatLaplacian, ← fderiv_fderiv_apply h0, (h1 _).fderiv_eq,
    fderiv_fun_add (h2 (hd hu _) hv') (h2 hu' (hd hv _)), add_apply,
    fderiv_re_conj_mul (A := A) (hd hu _) hv', fderiv_re_conj_mul (A := A) hu' (hd hv _),
    connectionLaplacian, map_sum, Finset.mul_sum, Finset.sum_mul, sub_re, re_sum, add_re,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem contDiffOn_fieldStructure (x : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (fun z => fieldStructure Prod.fst Prod.snd z x) {0}ᶜ := by
  have h0 : ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => I * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹ : ℝ)) {0}ᶜ :=
    contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn contDiffOn_inv_norm_sq)
  have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => ((‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp ((contDiff_fst.norm_sq ℝ).sub (contDiff_snd.norm_sq ℝ))
  have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => 2 * conj z.1 * z.2 :=
    (contDiff_const.mul (conjCLE.contDiff.comp contDiff_fst)).mul contDiff_snd
  have h3 (a b : ℂ) : ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => I * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹ : ℝ) *
      ((‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 : ℝ) * a + 2 * conj z.1 * z.2 * b)) {0}ᶜ :=
    h0.mul ((h1.mul contDiff_const).add (h2.mul contDiff_const)).contDiffOn
  refine ((h3 x.1 (-conj x.2)).prodMk (h3 x.2 (conj x.1))).congr fun z _ => ?_
  simp [fieldStructure, div_eq_mul_inv, sub_eq_add_neg]

/-- Products with the derivative of the part of the spinor along the vacuum. -/
theorem isWeaklyBounded_covariantDeriv {b : BoundedSolution D K → ℂ × ℂ → ℂ} (hb : IsMild b)
    (x : ℂ × ℂ) : IsWeaklyBounded fun S p =>
      (b S p * conj (S.first p) * covariantDeriv S.A S.first p x).re := by
  have hY : IsMild fun (S : BoundedSolution D K) p =>
      (b S p).re • x + (b S p).im • fieldStructure S.s S.t p x :=
    ((hb.comp_clm reCLM).smul (isMild_const x)).add
      ((hb.comp_clm imCLM).smul (isMild_comp (contDiffOn_fieldStructure x)))
  have h1 := IsWeaklyBounded.fderiv_apply (F := fun S p => ‖S.first p‖ ^ 2 - 1)
    (fun S => (S.contDiffOn_first.norm_sq ℝ).sub contDiffOn_const)
      BoundedSolution.isBigO_norm_sq_first_sub hY
  refine (h1.const_mul (1 / 2)).of_sub (fun S => ?_) ?_
  · exact continuous_re.comp_continuousOn (((hb.contDiffOn S).continuousOn.mul
      (continuous_conj.comp_continuousOn S.contDiffOn_first.continuousOn)).mul
        (S.contDiffOn_covariantDeriv S.contDiffOn_first x).continuousOn)
  · obtain ⟨C, hC, h2⟩ := exists_norm_covariantDeriv_firstPart_sub_le D K
    have h3 : (fun y => covariantDeriv y.1.A y.1.first y.2 (fieldStructure y.1.s y.1.t y.2 x) -
        I * covariantDeriv y.1.A y.1.first y.2 x) =O[points D K] fun _ => (1 : ℝ) :=
      isBigO_principal.2 ⟨C * ‖x‖, fun y hy => by
        simpa using h2 y.1.one_le y.1.isVacuumOn y.1.isSolutionOn hy (y.1.isBoundedAt y.2 hy) x⟩
    have h4 := (hb.isBigO.norm_left).mul ((BoundedSolution.isBigO_first.norm_left).mul h3.norm_left)
    simp only [one_mul] at h4
    refine IsBigO.trans (isBigO_principal.2 ⟨1, fun y hy => ?_⟩) h4
    have hn := y.1.isVacuumOn.isOpen.mem_nhds hy
    have h5 := (y.1.contDiffOn_first.contDiffAt hn).differentiableAt (by simp)
    have h6 (a c : ℝ) (z w : ℂ × ℂ) : covariantDeriv y.1.A y.1.first y.2 (a • z + c • w) =
        a * covariantDeriv y.1.A y.1.first y.2 z + c * covariantDeriv y.1.A y.1.first y.2 w := by
      simp [covariantDeriv]
      ring
    have h7 (b u z w : ℂ) : (b * conj u * z).re -
        1 / 2 * (2 * (conj u * (b.re * z + b.im * w)).re) =
          -(b.im * (conj u * (w - I * z)).re) := by
      simp
      ring
    rw [fderiv_sub_const, fderiv_norm_sq (A := y.1.A) h5, h6]
    rw [h7, norm_neg, one_mul, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (abs_im_le_norm _) ((abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_conj]))
      (abs_nonneg _) (norm_nonneg _)

theorem isBigO_re_conj_mul {f g : BoundedSolution D K × (ℂ × ℂ) → ℂ}
    {a b : BoundedSolution D K × (ℂ × ℂ) → ℝ} (hf : f =O[points D K] a) (hg : g =O[points D K] b) :
    (fun x => (conj (f x) * g x).re) =O[points D K] fun x => a x * b x := by
  refine IsBigO.trans (IsBigO.of_bound 1 (.of_forall fun x => ?_)) (hf.norm_left.mul hg.norm_left)
  rw [one_mul, norm_mul, norm_norm, norm_norm, ← norm_conj (f x), ← norm_mul]
  exact abs_re_le_norm _

/-- Products of the two parts of the spinor. -/
theorem isWeaklyBounded_mul_second {ψ : ℂ × ℂ → ℂ} (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) :
    IsWeaklyBounded fun (S : BoundedSolution D K) p =>
      S.κ * (ψ (S.s p, S.t p) * conj (S.first p) * S.second p).re := by
  let θ (z : ℂ × ℂ) : ℂ := conj (ψ z) * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹ / 2 : ℝ)
  have hθ : ContDiffOn ℝ ∞ θ {0}ᶜ := (conjCLE.contDiff.comp_contDiffOn hψ).mul
    (ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_inv_norm_sq.div_const 2))
  let τ (S : BoundedSolution D K) (p : ℂ × ℂ) : ℂ := θ (S.s p, S.t p) * S.first p
  have hτ (S : BoundedSolution D K) : ContDiffOn ℝ ∞ (τ S) S.domain :=
    ((isMild_comp hθ).contDiffOn S).mul S.contDiffOn_first
  -- the two small functions
  have h1 {η : BoundedSolution D K → ℂ × ℂ → ℂ} (hη : ∀ S, ContDiffOn ℝ ∞ (η S) S.domain)
      (h : (fun x => η x.1 x.2) =O[points D K] fun x => x.1.slope x.2) :
      (∀ S, ContDiffOn ℝ ∞ (fun p => (conj (η S p) * S.second p).re) S.domain) ∧
        (fun x => (conj (η x.1 x.2) * x.1.second x.2).re) =O[points D K] fun x => x.1.size x.2 := by
    exact ⟨fun S => reCLM.contDiff.comp_contDiffOn ((conjCLE.contDiff.comp_contDiffOn (hη S)).mul
      S.contDiffOn_second), (isBigO_re_conj_mul h (isBigO_refl _ _).norm_right).trans
        BoundedSolution.isBigO_slope_mul_second⟩
  have hθ' := isMild_comp (D := D) (K := K) hθ
  have h2 := hθ'.isBigO.mul BoundedSolution.isBigO_first
  simp only [one_mul] at h2
  have h3 (i : Fin 4) : (fun x => covariantDeriv x.1.A (τ x.1) x.2 (axis i)) =O[points D K]
      fun x => x.1.slope x.2 := by
    have h4 := hθ'.isBigO.mul (BoundedSolution.isBigO_covariantDeriv_first i)
    have h5 := (hθ'.isBigO_fderiv_apply (axis i)).mul BoundedSolution.isBigO_first
    simp only [one_mul] at h4 h5
    refine (h4.add (h5.trans BoundedSolution.isBigO_one_slope)).congr'
      (eventuallyEq_points fun x hx => (covariantDeriv_mul (hθ'.differentiableAt hx)
        ((x.1.contDiffOn_first.contDiffAt (x.1.isVacuumOn.isOpen.mem_nhds hx)).differentiableAt
          (by simp)) _).symm) .rfl
  -- the error in the equation for the multiple of the first part
  have h4 : (fun x => connectionLaplacian x.1.A (τ x.1) x.2 +
      x.1.κ * defect x.1.s x.1.t x.1.α x.1.β x.2 * τ x.1 x.2) =O[points D K]
        fun x => x.1.slope x.2 := by
    have h5 := hθ'.isBigO.mul BoundedSolution.isBigO_connectionLaplacian_first
    have h6 := IsBigO.fun_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      (hθ'.isBigO_fderiv_apply (axis i)).mul (BoundedSolution.isBigO_covariantDeriv_first i)
    have h7 := (isBigO_flatLaplacian_comp (D := D) (K := K) hθ).mul BoundedSolution.isBigO_first
    simp only [one_mul] at h5 h6 h7
    refine ((h5.add (h6.const_mul_left 2)).add (h7.trans BoundedSolution.isBigO_one_slope)).congr'
      (eventuallyEq_points fun x hx => ?_) .rfl
    have hn := x.1.isVacuumOn.isOpen.mem_nhds hx
    rw [connectionLaplacian_mul (x.1.isSolutionOn.contDiffOn_form.contDiffAt hn)
      ((hθ'.contDiffOn x.1).contDiffAt hn) (x.1.contDiffOn_first.contDiffAt hn)]
    ring
  have ha := h1 hτ (h2.trans BoundedSolution.isBigO_one_slope)
  have hc (i : Fin 4) := h1 (fun S => S.contDiffOn_covariantDeriv (hτ S) (axis i)) (h3 i)
  have hb (i : Fin 4) : IsMild fun (S : BoundedSolution D K) p =>
      -2 * conj (θ (S.s p, S.t p)) * S.t p * fderiv ℝ S.s p (axis i) +
        2 * conj (θ (S.s p, S.t p)) * S.s p * fderiv ℝ S.t p (axis i) :=
    ((isMild_comp ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn hθ)).mul
      contDiffOn_snd)).mul (isMild_fderiv_comp contDiffOn_fst (axis i))).add
    ((isMild_comp ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn hθ)).mul
      contDiffOn_fst)).mul (isMild_fderiv_comp contDiffOn_snd (axis i)))
  refine (((IsWeaklyBounded.flatLaplacian ha.1 ha.2).add ((IsWeaklyBounded.sum Finset.univ
    fun i _ => IsWeaklyBounded.fderiv_apply (hc i).1 (hc i).2 (isMild_const (axis i))).const_mul
      (-2))).add (IsWeaklyBounded.sum Finset.univ fun i _ => isWeaklyBounded_covariantDeriv (hb i)
        (axis i))).of_sub ?_ ?_
  · exact fun S => continuousOn_const.mul (continuous_re.comp_continuousOn
      ((((isMild_comp hψ).contDiffOn S).continuousOn.mul (continuous_conj.comp_continuousOn
        S.contDiffOn_first.continuousOn)).mul S.contDiffOn_second.continuousOn))
  have h5 := isBigO_re_conj_mul h2 BoundedSolution.isBigO_connectionLaplacian_second
  have h6 := ((isBigO_re_conj_mul h4 (isBigO_refl (fun x => x.1.second x.2) _).norm_right).trans
    BoundedSolution.isBigO_slope_mul_second).trans BoundedSolution.isBigO_size
  simp only [one_mul] at h5
  refine (h6.sub h5).congr' (eventuallyEq_points fun x hx => ?_) .rfl
  have hn := x.1.isVacuumOn.isOpen.mem_nhds hx
  have h7 := flatLaplacian_re_conj_mul_sub (x.1.isSolutionOn.contDiffOn_form.contDiffAt hn)
    ((hτ x.1).contDiffAt hn) (x.1.contDiffOn_second.contDiffAt hn)
  have h8 : ψ (x.1.s x.2, x.1.t x.2) =
      2 * (‖x.1.s x.2‖ ^ 2 + ‖x.1.t x.2‖ ^ 2 : ℝ) * conj (θ (x.1.s x.2, x.1.t x.2)) := by
    have h9 := ofReal_ne_zero.2 (x.1.norm_sq_ne_zero hx)
    simp only [θ, map_mul, conj_conj, conj_ofReal]
    push_cast at h9 ⊢
    field_simp
  rw [neg_mul, ← sub_eq_add_neg, h7, defect, h8]
  simp only [← re_sum, ← re_ofReal_mul, ← sub_re, ← add_re]
  congr 1
  generalize connectionLaplacian x.1.A (τ x.1) x.2 = L
  simp only [τ, map_mul, map_add, conj_ofReal, Fin.sum_univ_four]
  push_cast
  ring

/-- The function that bounds the size of a solution. -/
theorem BoundedSolution.size_le_mul (S : BoundedSolution D K) {p : ℂ × ℂ} (hp : p ∈ S.domain)
    {K' : ℝ} (hK : K * D + K + 1 ≤ K') :
    S.size p ≤ (2 * D ^ 2 + 1) * (1 - ‖S.first p‖ ^ 2 + K' / S.κ) := by
  have hκ := zero_lt_one.trans_le S.one_le
  have h0 := S.nonneg hp
  have h1 := S.isVacuumOn.one_le p hp
  have h2 := S.isVacuumOn.norm_sq_le hp
  have h3 := (S.isBoundedAt p hp).defect_nonneg
  have h4 := S.norm_sq_ne_zero hp
  rw [size]
  rw [defect_eq h4] at h3 ⊢
  set m := ‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2
  have hm : 0 < m := lt_of_le_of_ne (by positivity) h4.symm
  set X := 1 - ‖firstPart S.s S.t S.α S.β p‖ ^ 2
  have h5 : 0 ≤ ‖secondPart S.s S.t S.α S.β p‖ ^ 2 / m := by positivity
  rw [div_eq_mul_inv K] at h3
  rw [div_eq_mul_inv K', div_eq_mul_inv (K + 1)]
  have he : 0 < S.κ⁻¹ := inv_pos.2 hκ
  set e := S.κ⁻¹
  have h6 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 he.le)
  have h7 : 0 ≤ X + K * D * e := by
    refine (mul_nonneg_iff_of_pos_left hm).1 ?_
    linarith
  have h8 := mul_le_mul_of_nonneg_right h2 h7
  have h9 := mul_le_mul_of_nonneg_right hK he.le
  have h10 := mul_le_mul_of_nonneg_left (h9.trans' (by nlinarith : K * D * e ≤ _)) (sq_nonneg D)
  have h11 := mul_nonneg h0 he.le
  linarith

/-- **The torsion** is bounded as a distribution. -/
theorem exists_abs_integral_le (D K : ℝ) : ∃ K' : ℝ, 0 < K' ∧ ∀ κ, K' ≤ κ →
    ∀ {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {g : ℂ × ℂ → ℝ},
      IsVacuumOn D U s t → IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
        (fun p => conj (s p) * t p) U A α β → (∀ q ∈ U, IsBoundedAt s t α β A K κ q) →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U → ∀ x y,
      |∫ p, g p * (connectionCurvature A p (fieldStructure s t p x) (fieldStructure s t p y) -
        connectionCurvature A p x y)| ≤ K' * ‖x‖ * ‖y‖ * ∫ p, (|g p| + (‖fderiv ℝ g p‖ +
          ‖fderiv ℝ (fderiv ℝ g) p‖) * (1 - ‖firstPart s t α β p‖ ^ 2 + K' / κ)) := by
  have hψ (a b c : ℂ) : ContDiffOn ℝ ∞ (fun z : ℂ × ℂ => (a * conj z.1 ^ 2 +
      b * (conj z.1 * conj z.2) + c * conj z.2 ^ 2) * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)⁻¹ : ℝ)) {0}ᶜ := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => conj z.1 := conjCLE.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => conj z.2 := conjCLE.contDiff.comp contDiff_snd
    exact (((contDiff_const.mul (h1.pow 2)).add (contDiff_const.mul (h1.mul h2))).add
      (contDiff_const.mul (h2.pow 2))).contDiffOn.mul
        (ofRealCLM.contDiff.comp_contDiffOn contDiffOn_inv_norm_sq)
  obtain ⟨c₁, C₁, hC₁, h₁⟩ := isWeaklyBounded_mul_second (D := D) (K := K) (hψ (-2 * I) 0 (-2 * I))
  obtain ⟨c₂, C₂, hC₂, h₂⟩ := isWeaklyBounded_mul_second (D := D) (K := K) (hψ (-2) 0 2)
  obtain ⟨c₃, C₃, hC₃, h₃⟩ := isWeaklyBounded_mul_second (D := D) (K := K) (hψ 0 (-4) 0)
  refine ⟨2 * (C₁ + C₂ + C₃) * (2 * D ^ 2 + 1) + (|K| * |D| + |K| + 1), by positivity,
    fun κ hκ {U s t α β A g} hs h hb hg hc hgU x y => ?_⟩
  set K' := 2 * (C₁ + C₂ + C₃) * (2 * D ^ 2 + 1) + (|K| * |D| + |K| + 1)
  have hK' : |K| * |D| + |K| + 1 ≤ K' := le_add_of_nonneg_left (by positivity)
  let S : BoundedSolution D K := ⟨κ, U, s, t, α, β, A, (le_add_of_nonneg_left (by positivity)).trans
    (hK'.trans hκ), hs, h, hb⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x.1 * y.2 - x.2 * y.1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (x.1 * conj y.1 + x.2 * conj y.2).im := ⟨_, rfl⟩
  have k1 : x.1 * y.2 - x.2 * y.1 = d.re + d.im * I := hd.symm.trans (re_add_im d).symm
  have k2 : conj x.1 * conj y.2 - conj x.2 * conj y.1 = d.re - d.im * I := by
    have k := congrArg conj k1
    simp only [map_sub, map_add, map_mul, conj_ofReal, conj_I] at k
    rw [k]
    ring
  have k3 : x.1 * conj y.1 - conj x.1 * y.1 + x.2 * conj y.2 - conj x.2 * y.2 = 2 * a * I := by
    rw [ha]
    apply Complex.ext <;> simp
    ring
  have e (p : ℂ × ℂ) (hp : p ∈ U) := connectionCurvature_fieldStructure_sub h hp
    (S.norm_sq_ne_zero hp) x y
  simp only [k1, k2, k3] at e
  let W (a b c : ℂ) (p : ℂ × ℂ) : ℝ := κ * ((a * conj (s p) ^ 2 + b * (conj (s p) * conj (t p)) +
    c * conj (t p) ^ 2) * ((‖s p‖ ^ 2 + ‖t p‖ ^ 2)⁻¹ : ℝ) * conj (firstPart s t α β p) *
      secondPart s t α β p).re
  have e' (p : ℂ × ℂ) : g p * (connectionCurvature A p (fieldStructure s t p x)
      (fieldStructure s t p y) - connectionCurvature A p x y) =
        d.re * (g p * W (-2 * I) 0 (-2 * I) p) + d.im * (g p * W (-2) 0 2 p) +
          a * (g p * W 0 (-4) 0 p) := by
    by_cases hp : g p = 0
    · simp [hp]
    have k (m u v z w : ℂ) : -(2 * I) * conj (z ^ 2 * (d.re + d.im * I) + z * w * (2 * a * I) +
        w ^ 2 * (d.re - d.im * I)) / m * (conj u * v) =
          d.re * ((-2 * I * conj z ^ 2 + 0 * (conj z * conj w) + -2 * I * conj w ^ 2) * m⁻¹ *
            conj u * v) + d.im * ((-2 * conj z ^ 2 + 0 * (conj z * conj w) + 2 * conj w ^ 2) * m⁻¹ *
              conj u * v) + a * ((0 * conj z ^ 2 + -4 * (conj z * conj w) + 0 * conj w ^ 2) * m⁻¹ *
                conj u * v) := by
      simp only [map_add, map_sub, map_mul, map_pow, conj_ofReal, conj_I, map_ofNat]
      linear_combination (2 * d.im * conj z ^ 2 + 4 * a * conj z * conj w - 2 * d.im * conj w ^ 2) *
        m⁻¹ * conj u * v * I_sq
    rw [e p (hgU (subset_tsupport g hp)), k, add_re, add_re, re_ofReal_mul, re_ofReal_mul,
      re_ofReal_mul, ← ofReal_inv]
    ring
  have i₁ : Integrable fun p => g p * W (-2 * I) 0 (-2 * I) p :=
    integrable_mul_of_tsupport_subset hg.continuous hc hgU (c₁ S)
  have i₂ : Integrable fun p => g p * W (-2) 0 2 p :=
    integrable_mul_of_tsupport_subset hg.continuous hc hgU (c₂ S)
  have i₃ : Integrable fun p => g p * W 0 (-4) 0 p :=
    integrable_mul_of_tsupport_subset hg.continuous hc hgU (c₃ S)
  have b₁ : |∫ p, g p * W (-2 * I) 0 (-2 * I) p| ≤ C₁ * ∫ p, S.bound g p := h₁ S g hg hc hgU
  have b₂ : |∫ p, g p * W (-2) 0 2 p| ≤ C₂ * ∫ p, S.bound g p := h₂ S g hg hc hgU
  have b₃ : |∫ p, g p * W 0 (-4) 0 p| ≤ C₃ * ∫ p, S.bound g p := h₃ S g hg hc hgU
  rw [integral_congr_ae (.of_forall e'), integral_add _ (i₃.const_mul _),
    integral_add (i₁.const_mul _) (i₂.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul]
  swap
  · exact (i₁.const_mul _).add (i₂.const_mul _)
  have hd' : ‖d‖ ≤ 2 * (‖x‖ * ‖y‖) := by
    rw [hd, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (norm_fst_le x) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul (norm_snd_le x) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _)
  have ha' : |a| ≤ 2 * (‖x‖ * ‖y‖) := by
    rw [ha, two_mul]
    refine (abs_im_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_)) <;>
      rw [norm_mul, norm_conj]
    · exact mul_le_mul (norm_fst_le x) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _)
    · exact mul_le_mul (norm_snd_le x) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _)
  have hI : ∫ p, S.bound g p ≤ (2 * D ^ 2 + 1) * ∫ p, (|g p| + (‖fderiv ℝ g p‖ +
      ‖fderiv ℝ (fderiv ℝ g) p‖) * (1 - ‖firstPart s t α β p‖ ^ 2 + K' / κ)) := by
    have hm : ContinuousOn (fun p => 1 - ‖firstPart s t α β p‖ ^ 2 + K' / κ) S.domain :=
      (continuousOn_const.sub (S.contDiffOn_first.continuousOn.norm.pow 2)).add continuousOn_const
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall (S.bound_nonneg hgU))
      ((S.integrable_add_mul hg hc hgU hm).const_mul _) (.of_forall fun p => ?_)
    dsimp only
    rw [BoundedSolution.bound, mul_add, mul_left_comm]
    refine add_le_add (le_mul_of_one_le_left (abs_nonneg _)
        (le_add_of_nonneg_left (mul_nonneg zero_le_two (sq_nonneg D)))) ?_
    by_cases hp : p ∈ tsupport g
    · refine mul_le_mul_of_nonneg_left (S.size_le_mul (hgU hp) (hK'.trans' ?_)) (by positivity)
      rw [← abs_mul]
      exact add_le_add (add_le_add (le_abs_self (K * D)) (le_abs_self K)) (by norm_num)
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hp (tsupport_fderiv_subset ℝ h),
        ContinuousLinearMap.opNorm_zero, fderiv_of_notMem_tsupport ℝ hp, norm_zero, add_zero,
        zero_mul, zero_mul]
  have hI0 : 0 ≤ ∫ p, S.bound g p := integral_nonneg (S.bound_nonneg hgU)
  set J := ∫ p, S.bound g p
  set T := ∫ p, (|g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) *
    (1 - ‖firstPart s t α β p‖ ^ 2 + K' / κ))
  have hT : 0 ≤ T := nonneg_of_mul_nonneg_right (hI0.trans hI) (by positivity)
  have b (r J' C : ℝ) (hr : |r| ≤ 2 * (‖x‖ * ‖y‖)) (hJ : |J'| ≤ C * J) :
      |r * J'| ≤ 2 * (‖x‖ * ‖y‖) * (C * J) := by
    rw [abs_mul]
    exact mul_le_mul hr hJ (abs_nonneg _) (by positivity)
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add
    (b _ _ _ ((abs_re_le_norm d).trans hd') b₁) (b _ _ _ ((abs_im_le_norm d).trans hd') b₂))
      (b _ _ _ ha' b₃)).trans ?_)
  have h1 : 2 * (C₁ + C₂ + C₃) * J ≤ K' * T := by
    refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hT
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg x) (norm_nonneg y))]

end SeibergWitten.MovingField
