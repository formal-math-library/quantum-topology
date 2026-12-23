/-
The state integral does not see the choice of quads.
-/
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.StatementNotions.StateIntegral.TurnedLine
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The state integral does not see the choice of quads

A quad in each tetrahedron is chosen for a Neumann–Zagier datum.  When one of them is turned, the
matrix `B` gets another determinant, and the state integral changes by one of the elementary factors
that Dimofte and Garoufalidis leave open.  The planes of absolute convergence are those of angle
structures.

## Main results

* `StatementNotions.StateIntegral.integrable_shapeIntegrand`: absolute convergence.
* `StatementNotions.StateIntegral.exists_stateIntegral_turned`: the state integrals of two data that
  differ by the quad of one tetrahedron.
-/

open MeasureTheory Filter Topology AndersenKashaev
open scoped Real

noncomputable section

namespace StatementNotions.StateIntegral

variable {b : ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- An integral over functions on a point. -/
theorem integral_eq_of_unique [Unique ι] [Fintype ι] (F : (ι → ℝ) → ℂ) :
    ∫ y, F y = ∫ t : ℝ, F fun _ => t := by
  have hu : MeasurePreserving (MeasurableEquiv.funUnique ι ℝ).symm
      (volume : Measure ℝ) (volume : Measure (ι → ℝ)) := by
    convert (volume_preserving_funUnique ι ℝ).symm _
  exact (hu.integral_comp' F).symm

/-- An integral over a space of functions, one variable first. -/
theorem integral_eq_integral_update {F : (ι → ℝ) → ℂ} (hF : Integrable F) (i : ι) :
    ∫ y, F y = ∫ y : {j // ¬j = i} → ℝ, ∫ t : ℝ,
      F (Function.update (fun j => if h : j = i then 0 else y ⟨j, h⟩) i t) := by
  have hmp := (volume_preserving_piEquivPiSubtypeProd (fun _ : ι => ℝ) fun j => j = i).symm
  have hint := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [← hmp.integral_comp' F]
  refine (integral_prod_symm _ hint).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  refine (@integral_eq_of_unique {j // j = i} inferInstance (Subtype.fintype _) _).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun t => congrArg F (funext fun j => ?_))
  rcases eq_or_ne j i with rfl | hj
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  · simp [MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hj]

/-- Integrals that agree up to a factor in one variable. -/
theorem integral_eq_of_update {G G' : (ι → ℝ) → ℂ} (hG : Integrable G) (hG' : Integrable G')
    (i : ι) (C : ℂ) (h : ∀ y : ι → ℝ, ∫ t : ℝ, G (Function.update y i t) =
      C * ∫ t : ℝ, G' (Function.update y i t)) : ∫ y, G y = C * ∫ y, G' y := by
  rw [integral_eq_integral_update hG i, integral_eq_integral_update hG' i, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => h _)

open Matrix in
/-- The integrand of a state integral, with the quadratic form `K` and the linear form `w`. -/
def shapeIntegrand (b : ℂ) (K : Matrix ι ι ℝ) (w : ι → ℝ) (z : ι → ℂ) : ℂ :=
  (∏ j, Complex.faddeevPhiC b (centre b - z j)) *
    Complex.exp (-(π * Complex.I * (z ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ z -
      2 * centre b * (z ⬝ᵥ fun j => (w j : ℂ)))))

open Matrix in
/-- A symmetric quadratic form where one variable is singled out. -/
theorem quadraticForm_update {K : Matrix ι ι ℝ} (hK : K.IsSymm) (y : ι → ℂ) (i : ι) (x : ℂ) :
    Function.update y i x ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ Function.update y i x =
      Function.update y i 0 ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ Function.update y i 0 +
        2 * x * (K.map ((↑) : ℝ → ℂ) *ᵥ Function.update y i 0) i + K i i * x ^ 2 := by
  set u := Function.update y i (0 : ℂ) with hu
  have h1 : Function.update y i x = u + Pi.single i x := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hu]
    · simp [hu, hj]
  have h2 : ∀ v : ι → ℂ, Pi.single i x ⬝ᵥ v = x * v i := fun v => single_dotProduct v x i
  have h3 : (u ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ Pi.single i x) =
      x * (K.map ((↑) : ℝ → ℂ) *ᵥ u) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, hK.eq, dotProduct_single, mul_comm]
  rw [h1, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h2, h2, h3]
  simp only [mulVec_single, Pi.smul_apply, col_apply, map_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  ring

open Matrix in
/-- A linear form where one variable is singled out. -/
theorem linearForm_update (w y : ι → ℂ) (i : ι) (x : ℂ) :
    Function.update y i x ⬝ᵥ w = Function.update y i 0 ⬝ᵥ w + x * w i := by
  have h1 : Function.update y i x = Function.update y i 0 + Pi.single i x := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [h1, add_dotProduct, single_dotProduct]

open Matrix in
/-- The quadratic form `K'` and the linear form `w'` arise from `K` and `w` when the quad of the
tetrahedron `i` is turned. -/
structure IsTurned (K K' : Matrix ι ι ℝ) (w w' : ι → ℝ) (i : ι) : Prop where
  isSymm : K.IsSymm
  isSymm' : K'.IsSymm
  ne_zero : K i i ≠ 0
  apply_self : K' i i = 1 - (K i i)⁻¹
  apply_left : ∀ j, j ≠ i → K' i j = -(K i j * (K i i)⁻¹)
  apply : ∀ j l, j ≠ i → l ≠ i → K' j l = K j l - K i j * K i l * (K i i)⁻¹
  weight_self : w' i = 1 - w i * (K i i)⁻¹
  weight : ∀ j, j ≠ i → w' j = w j - K i j * w i * (K i i)⁻¹

omit [DecidableEq ι] in
open Matrix in
/-- The forms after the turn, where the turned variable vanishes. -/
theorem IsTurned.forms_eq {K K' : Matrix ι ι ℝ} {w w' : ι → ℝ} {i : ι} (h : IsTurned K K' w w' i)
    {u : ι → ℂ} (hu : u i = 0) :
    (K'.map ((↑) : ℝ → ℂ) *ᵥ u) i = -((K.map ((↑) : ℝ → ℂ) *ᵥ u) i * (K i i : ℂ)⁻¹) ∧
      u ⬝ᵥ K'.map ((↑) : ℝ → ℂ) *ᵥ u = u ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ u -
        (K.map ((↑) : ℝ → ℂ) *ᵥ u) i ^ 2 * (K i i : ℂ)⁻¹ ∧
      (u ⬝ᵥ fun j => (w' j : ℂ)) = (u ⬝ᵥ fun j => (w j : ℂ)) -
        (K.map ((↑) : ℝ → ℂ) *ᵥ u) i * w i * (K i i : ℂ)⁻¹ := by
  have h1 : ∀ j, (K' i j : ℂ) * u j = -((K i j * u j) * (K i i : ℂ)⁻¹) := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [hu]
    · rw [h.apply_left j hj]
      push_cast
      ring
  have h2 : ∀ j, u j * (w' j : ℂ) = u j * w j - (K i j * u j) * w i * (K i i : ℂ)⁻¹ := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [hu]
    · rw [h.weight j hj]
      push_cast
      ring
  have h3 : ∀ j l, u j * ((K' j l : ℂ) * u l) = u j * (K j l * u l) -
      (K i j * u j) * (K i l * u l) * (K i i : ℂ)⁻¹ := fun j l => by
    rcases eq_or_ne j i with rfl | hj
    · simp [hu]
    rcases eq_or_ne l i with rfl | hl
    · simp [hu]
    rw [h.apply j l hj hl]
    push_cast
    ring
  simp only [mulVec, dotProduct, map_apply]
  refine ⟨?_, ?_, ?_⟩
  · simp only [h1, Finset.sum_neg_distrib, Finset.sum_mul]
  · simp only [Finset.mul_sum, h3, Finset.sum_sub_distrib, sq, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring)
  · simp only [h2, Finset.sum_sub_distrib, Finset.sum_mul]

omit [DecidableEq ι] in
open Matrix in
/-- The imaginary part of a real linear form. -/
theorem mulVec_im (K : Matrix ι ι ℝ) (z : ι → ℂ) (i : ι) :
    ((K.map ((↑) : ℝ → ℂ) *ᵥ z) i).im = (K *ᵥ fun j => (z j).im) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

open Matrix in
/-- **One quad turned**, for the integral over the turned variable. -/
theorem IsTurned.integral_update {K K' : Matrix ι ι ℝ} {w w' : ι → ℝ} {i : ι}
    (h : IsTurned K K' w w' i) (hb : 0 < b.re) {η : ι → ℝ} {θ : ℝ} (hη : 0 < η i) (hθ : 0 < θ)
    (hlt : η i + θ < width b / 2) (hm : (K *ᵥ η) i + θ = w i * (width b / 2)) (y : ι → ℝ) :
    ∫ t : ℝ, shapeIntegrand b K w (fun j => Function.update y i t j + η j * Complex.I) =
      (turnFactor b)⁻¹ * (π / (π * Complex.I * K i i)) ^ (1 / 2 : ℂ) *
        Complex.exp (π * Complex.I * (centre b ^ 2 * w i ^ 2 * (K i i : ℂ)⁻¹)) *
          ∫ t : ℝ, shapeIntegrand b K' w' fun j =>
            Function.update y i t j + Function.update η i θ j * Complex.I := by
  set u : ι → ℂ := Function.update (fun j => y j + η j * Complex.I) i 0 with hu
  have hui : u i = 0 := by simp [hu]
  set L : ℂ := (K.map ((↑) : ℝ → ℂ) *ᵥ u) i with hL
  set m : ℂ := L - centre b * w i with hm'
  have hupd : ∀ x : ℂ, Function.update u i x = Function.update
      (fun j => y j + η j * Complex.I) i x := fun x => by rw [hu, Function.update_idem]
  have e1 : ∀ t : ℝ, (fun j => (Function.update y i t j : ℂ) + η j * Complex.I) =
      Function.update u i (t + η i * Complex.I) := fun t => by
    rw [hupd]
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have e2 : ∀ t : ℝ, (fun j => (Function.update y i t j : ℂ) +
      Function.update η i θ j * Complex.I) = Function.update u i (t + θ * Complex.I) := fun t => by
    rw [hupd]
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have hm1 : K i i * η i + m.im = -θ := by
    have h1 : (fun j => (u j).im) = η - Pi.single i (η i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hu]
      · simp [hu, hj]
    have h2 : m.im = (K *ᵥ η) i - K i i * η i - w i * (width b / 2) := by
      rw [hm', hL, Complex.sub_im, mulVec_im, h1, mulVec_sub, Complex.im_mul_ofReal, centre_im]
      simp only [Pi.sub_apply, mulVec_single, Pi.smul_apply, col_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
    linarith
  have key := integral_turned hb h.ne_zero hη hθ hlt hm1
  set R : ℂ := (∏ j ∈ Finset.univ.erase i, Complex.faddeevPhiC b (centre b - u j)) *
    Complex.exp (-(π * Complex.I * (u ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ u -
      2 * centre b * (u ⬝ᵥ fun j => (w j : ℂ))))) with hR
  have hprod : ∀ x : ℂ, ∏ j, Complex.faddeevPhiC b (centre b - Function.update u i x j) =
      Complex.faddeevPhiC b (centre b - x) *
        ∏ j ∈ Finset.univ.erase i, Complex.faddeevPhiC b (centre b - u j) := fun x => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hu0 : Function.update u i 0 = u := by rw [← hui, Function.update_eq_self]
  have f1 : ∀ x : ℂ, shapeIntegrand b K w (Function.update u i x) =
      R * (Complex.faddeevPhiC b (centre b - x) *
        Complex.exp (-(π * Complex.I * (K i i * x ^ 2 + 2 * m * x)))) := fun x => by
    rw [shapeIntegrand, hprod, quadraticForm_update h.isSymm,
      linearForm_update (fun j => (w j : ℂ)), hu0, hR, mul_mul_mul_comm, ← Complex.exp_add,
      mul_comm (Complex.faddeevPhiC b (centre b - x))]
    congr 2
    rw [hm']
    ring
  have f2 : ∀ x : ℂ, shapeIntegrand b K' w' (Function.update u i x) =
      R * Complex.exp (-(π * Complex.I * (centre b ^ 2 * w i ^ 2 * (K i i : ℂ)⁻¹))) *
        (Complex.faddeevPhiC b (centre b - x) *
          Complex.exp (-(π * Complex.I * (x ^ 2 - 2 * centre b * x - (m + x) ^ 2 / K i i)))) :=
      fun x => by
    obtain ⟨h1, h2, h3⟩ := h.forms_eq hui
    rw [shapeIntegrand, hprod, quadraticForm_update h.isSymm',
      linearForm_update (fun j => (w' j : ℂ)), hu0, h1, h2, h3, h.apply_self, h.weight_self, hR,
      mul_assoc (∏ j ∈ _, _), ← Complex.exp_add, mul_mul_mul_comm, ← Complex.exp_add,
      mul_comm (Complex.faddeevPhiC b (centre b - x))]
    congr 2
    rw [hm', ← hL, div_eq_mul_inv]
    push_cast
    ring
  simp only [e1, e2, f1, f2]
  rw [integral_const_mul, integral_const_mul, key]
  have h4 : Complex.exp (π * Complex.I * (centre b ^ 2 * w i ^ 2 * (K i i : ℂ)⁻¹)) *
      Complex.exp (-(π * Complex.I * (centre b ^ 2 * w i ^ 2 * (K i i : ℂ)⁻¹))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  set J := ∫ r : ℝ, Complex.faddeevPhiC b (centre b - (r + θ * Complex.I)) *
    Complex.exp (-(π * Complex.I * ((r + θ * Complex.I) ^ 2 -
      2 * centre b * (r + θ * Complex.I) - (m + (r + θ * Complex.I)) ^ 2 / K i i)))
  linear_combination (-(R * (turnFactor b)⁻¹ * (π / (π * Complex.I * K i i)) ^ (1 / 2 : ℂ) * J)) *
    h4

/-- The quantum dilogarithm of a tetrahedron times a decaying exponential is integrable. -/
theorem integrable_norm_faddeevPhiC (hb : 0 < b.re) {η θ : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (h : η + θ < width b / 2) : Integrable fun t : ℝ =>
      ‖Complex.faddeevPhiC b (centre b - (t + η * Complex.I))‖ * Real.exp (2 * π * (-θ * t)) := by
  set m := min θ (width b / 2 - η - θ)
  have hm : 0 < m := lt_min hθ (by linarith)
  have h1 : m ≤ θ := min_le_left _ _
  have h2 : m ≤ width b / 2 - η - θ := min_le_right _ _
  obtain ⟨K, hK⟩ := exists_norm_faddeevPhiC_mul_exp_le hb (η := η) (m := m) (k := -θ) hη
    (by linarith) (by linarith) (by linarith)
  refine ((_root_.StateIntegral.integrable_exp_neg_mul_abs (a := 2 * π * m)
    (by positivity)).const_mul K).mono' (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun t => ?_)
  · exact (continuous_faddeevPhiC_line hb hη (by linarith)).norm.mul (by fun_prop)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hK t

omit [DecidableEq ι] in
open Matrix in
/-- The exponent of a state integral on a plane. -/
theorem re_exponent {K : Matrix ι ι ℝ} (hK : K.IsSymm) (w t η : ι → ℝ) (c : ℂ) :
    (-(π * Complex.I * ((fun j => (t j + η j * Complex.I : ℂ)) ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ
      (fun j => (t j + η j * Complex.I : ℂ)) - 2 * c * ((fun j => (t j + η j * Complex.I : ℂ)) ⬝ᵥ
        fun j => (w j : ℂ))))).re =
      2 * π * ∑ j, t j * ((K *ᵥ η) j - w j * c.im) - 2 * π * (c.re * (η ⬝ᵥ w)) := by
  set z : ι → ℂ := fun j => t j + η j * Complex.I with hz
  have hre : ∀ j, (z j).re = t j := fun j => by simp [hz]
  have him : ∀ j, (z j).im = η j := fun j => by simp [hz]
  have h1 : (z ⬝ᵥ K.map ((↑) : ℝ → ℂ) *ᵥ z).im = 2 * ∑ j, t j * (K *ᵥ η) j := by
    have h2 : η ⬝ᵥ K *ᵥ t = t ⬝ᵥ K *ᵥ η := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hK.eq, dotProduct_comm]
    have h3 : ∀ j, ((K.map ((↑) : ℝ → ℂ) *ᵥ z) j).re = (K *ᵥ t) j := fun j => by
      simp [mulVec, dotProduct, Complex.re_sum, hre]
    have h4 : ∀ j, ((K.map ((↑) : ℝ → ℂ) *ᵥ z) j).im = (K *ᵥ η) j := fun j => by
      rw [mulVec_im]
      simp only [him]
    rw [dotProduct, Complex.im_sum]
    simp only [Complex.mul_im, hre, him, h3, h4, Finset.sum_add_distrib]
    rw [two_mul]
    exact congrArg _ h2
  have h5 : (c * (z ⬝ᵥ fun j => (w j : ℂ))).im = c.re * (η ⬝ᵥ w) + c.im * ∑ j, t j * w j := by
    rw [Complex.mul_im, dotProduct, Complex.im_sum, Complex.re_sum]
    simp [hre, him, dotProduct]
  have h6 : ∀ x : ℂ, (-(π * Complex.I * x)).re = π * x.im := fun x => by simp
  rw [h6, Complex.sub_im, h1, mul_assoc (2 : ℂ), show (2 * (c * (z ⬝ᵥ fun j => (w j : ℂ)))).im =
    2 * (c * (z ⬝ᵥ fun j => (w j : ℂ))).im by simp, h5]
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

omit [DecidableEq ι] in
open Matrix in
/-- **Absolute convergence**: the heights `η` and `θ` are the angles of an angle structure. -/
theorem integrable_shapeIntegrand (hb : 0 < b.re) {K : Matrix ι ι ℝ} (hK : K.IsSymm) {w : ι → ℝ}
    {η θ : ι → ℝ} (hη : ∀ j, 0 < η j) (hθ : ∀ j, 0 < θ j) (hlt : ∀ j, η j + θ j < width b / 2)
    (h : ∀ j, (K *ᵥ η) j + θ j = w j * (width b / 2)) :
    Integrable fun t : ι → ℝ => shapeIntegrand b K w fun j => t j + η j * Complex.I := by
  have h1 := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ)) (fun j =>
    integrable_norm_faddeevPhiC hb (hη j) (hθ j) (hlt j))
  refine (h1.const_mul (Real.exp (-(2 * π * ((centre b).re * (η ⬝ᵥ w)))))).mono' ?_
    (Eventually.of_forall fun t => le_of_eq ?_)
  · refine Continuous.aestronglyMeasurable ?_
    unfold shapeIntegrand
    refine Continuous.mul (continuous_finsetProd _ fun j _ =>
      (continuous_faddeevPhiC_line hb (hη j) (by linarith [hlt j, hθ j, width_pos hb])).comp
        (continuous_apply j)) ?_
    simp only [dotProduct, mulVec]
    fun_prop
  · have h2 : ∀ j, (K *ᵥ η) j - w j * (centre b).im = -θ j := fun j => by
      rw [centre_im]
      linarith [h j]
    have h3 : 2 * π * ∑ j, t j * ((K *ᵥ η) j - w j * (centre b).im) -
        2 * π * ((centre b).re * (η ⬝ᵥ w)) =
        -(2 * π * ((centre b).re * (η ⬝ᵥ w))) + ∑ j, 2 * π * (-θ j * t j) := by
      rw [sub_eq_neg_add, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [h2]; ring)
    rw [shapeIntegrand, norm_mul, norm_prod, Complex.norm_exp, re_exponent hK, h3, Real.exp_add,
      Finset.prod_mul_distrib, ← Real.exp_sum]
    ring

open Matrix in
/-- The angle structure after the turn. -/
theorem IsTurned.angle_eq {K K' : Matrix ι ι ℝ} {w w' : ι → ℝ} {i : ι} (h : IsTurned K K' w w' i)
    {η θ : ι → ℝ} {W : ℝ} (ha : ∀ j, (K *ᵥ η) j + θ j = w j * W) (j : ι) :
    (K' *ᵥ Function.update η i (θ i)) j + Function.update θ i (W - η i - θ i) j = w' j * W := by
  have hκ := mul_inv_cancel₀ h.ne_zero
  rcases eq_or_ne j i with rfl | hj
  · have h1 : ∀ l, K' j l * Function.update η j (θ j) l =
        -(K j l * η l * (K j j)⁻¹) + if l = j then η j + (1 - (K j j)⁻¹) * θ j else 0 := fun l => by
      rcases eq_or_ne l j with rfl | hl
      · rw [h.apply_self, Function.update_self, if_pos rfl]
        linear_combination η l * hκ
      · rw [h.apply_left l hl, Function.update_of_ne hl, if_neg hl]
        ring
    have h2 : (K' *ᵥ Function.update η j (θ j)) j =
        -((K *ᵥ η) j * (K j j)⁻¹) + (η j + (1 - (K j j)⁻¹) * θ j) := by
      simp only [mulVec, dotProduct, h1, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h2, Function.update_self, h.weight_self]
    linear_combination -(K j j)⁻¹ * ha j
  · have h1 : ∀ l, K' j l * Function.update η i (θ i) l =
        K j l * η l - K i j * (K i l * η l) * (K i i)⁻¹ +
          if l = i then -(K i j * (K i i)⁻¹ * θ i) else 0 := fun l => by
      rcases eq_or_ne l i with rfl | hl
      · rw [← h.isSymm'.apply, h.apply_left j hj, Function.update_self, if_pos rfl,
          ← h.isSymm.apply j l]
        linear_combination K l j * η l * hκ
      · rw [h.apply j l hj hl, Function.update_of_ne hl, if_neg hl]
        ring
    have h2 : (K' *ᵥ Function.update η i (θ i)) j = (K *ᵥ η) j -
        K i j * (K *ᵥ η) i * (K i i)⁻¹ + -(K i j * (K i i)⁻¹ * θ i) := by
      simp only [mulVec, dotProduct, h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h2, Function.update_of_ne hj, h.weight j hj]
    linear_combination ha j - K i j * (K i i)⁻¹ * ha i

open Matrix in
/-- **One quad turned**, for the integral over all variables. -/
theorem IsTurned.integral_shapeIntegrand {K K' : Matrix ι ι ℝ} {w w' : ι → ℝ} {i : ι}
    (h : IsTurned K K' w w' i) (hb : 0 < b.re) {η θ : ι → ℝ} (hη : ∀ j, 0 < η j)
    (hθ : ∀ j, 0 < θ j) (hlt : ∀ j, η j + θ j < width b / 2)
    (ha : ∀ j, (K *ᵥ η) j + θ j = w j * (width b / 2)) :
    ∫ t : ι → ℝ, shapeIntegrand b K w (fun j => t j + η j * Complex.I) =
      (turnFactor b)⁻¹ * (π / (π * Complex.I * K i i)) ^ (1 / 2 : ℂ) *
        Complex.exp (π * Complex.I * (centre b ^ 2 * w i ^ 2 * (K i i : ℂ)⁻¹)) *
          ∫ t : ι → ℝ, shapeIntegrand b K' w' fun j =>
            t j + Function.update η i (θ i) j * Complex.I := by
  refine integral_eq_of_update (integrable_shapeIntegrand hb h.isSymm hη hθ hlt ha)
    (integrable_shapeIntegrand hb h.isSymm' (θ := Function.update θ i (width b / 2 - η i - θ i))
      (fun j => ?_) (fun j => ?_) (fun j => ?_) (h.angle_eq ha)) i _
        fun y => h.integral_update hb (hη i) (hθ i) (hlt i) (ha i) y
  all_goals
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      linarith [hη j, hθ j, hlt j]
    · simp only [Function.update_of_ne hj]
      linarith [hη j, hθ j, hlt j]

open Matrix in
/-- The forms of a datum whose quad is turned in the tetrahedron `i`. -/
theorem isTurned_of_matrix {A B A' B' : Matrix ι ι ℝ} {n n' : ι → ℝ} {i : ι} (hB : IsUnit B.det)
    (hB' : IsUnit B'.det) (hAi : ∀ r, A' r i = B r i - A r i) (hAj : ∀ r j, j ≠ i → A' r j = A r j)
    (hBi : ∀ r, B' r i = -A r i) (hBj : ∀ r j, j ≠ i → B' r j = B r j)
    (hn : ∀ r, n' r = n r - A r i) (hs : (B⁻¹ * A).IsSymm) (hs' : (B'⁻¹ * A').IsSymm) :
    IsTurned (B⁻¹ * A) (B'⁻¹ * A') (B⁻¹ *ᵥ n) (B'⁻¹ *ᵥ n') i := by
  set K := B⁻¹ * A with hK
  set K' := B'⁻¹ * A' with hK'
  set w := B⁻¹ *ᵥ n with hw
  set w' := B'⁻¹ *ᵥ n' with hw'
  have hE : ∀ p j, (B⁻¹ * B') p j = if j = i then -K p i else (1 : Matrix ι ι ℝ) p j :=
      fun p j => by
    split_ifs with hj
    · rw [hj, hK, mul_apply, mul_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hBi]; ring
    · rw [← nonsing_inv_mul B hB, mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [hBj r j hj]
  have hsum : ∀ (p : ι) (v : ι → ℝ), ∑ j, (B⁻¹ * B') p j * v j =
      if p = i then -(K i i * v i) else v p - K p i * v i := fun p v => by
    have h1 : ∀ j, (B⁻¹ * B') p j * v j = (1 : Matrix ι ι ℝ) p j * v j +
        if j = i then -(K p i + (1 : Matrix ι ι ℝ) p i) * v i else 0 := fun j => by
      rw [hE]
      split_ifs with hj
      · rw [hj]; ring
      · ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h2 : ∑ j, (1 : Matrix ι ι ℝ) p j * v j = v p := by simp [one_apply]
    rw [h2]
    split_ifs with hp
    · rw [hp, one_apply_eq]; ring
    · rw [one_apply_ne hp]; ring
  have hA' : ∀ p l, (B⁻¹ * A') p l = if l = i then (1 : Matrix ι ι ℝ) p i - K p i else K p l :=
      fun p l => by
    split_ifs with hl
    · rw [hl, ← nonsing_inv_mul B hB, hK, mul_apply, mul_apply, mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hAi]; ring
    · rw [hK, mul_apply, mul_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [hAj r l hl]
  have hKeq : ∀ p l, (if p = i then -(K i i * K' i l) else K' p l - K p i * K' i l) =
      if l = i then (1 : Matrix ι ι ℝ) p i - K p i else K p l := fun p l => by
    rw [← hsum p fun j => K' j l, ← hA', ← mul_apply, Matrix.mul_assoc, hK',
      mul_nonsing_inv_cancel_left B' A' hB']
  have hweq : ∀ p, (if p = i then -(K i i * w' i) else w' p - K p i * w' i) = w p - K p i :=
      fun p => by
    have h1 : (B⁻¹ * B') *ᵥ w' = B⁻¹ *ᵥ n' := by
      rw [hw', ← mulVec_mulVec, mulVec_mulVec n' B', mul_nonsing_inv B' hB', one_mulVec]
    have h2 : (B⁻¹ *ᵥ n') p = w p - K p i := by
      rw [hw, hK, mul_apply, mulVec, mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hn]; ring
    rw [← hsum p w', ← h2, ← h1]
    rfl
  have h1 := hKeq i i
  rw [if_pos rfl, if_pos rfl, one_apply_eq] at h1
  have hne : K i i ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
  have hκ := mul_inv_cancel₀ hne
  have hii : K' i i = 1 - (K i i)⁻¹ := by
    linear_combination -(K i i)⁻¹ * h1 - (K' i i - 1) * hκ
  have hij : ∀ j, j ≠ i → K' i j = -(K i j * (K i i)⁻¹) := fun j hj => by
    have h2 := hKeq i j
    rw [if_pos rfl, if_neg hj] at h2
    linear_combination -(K i i)⁻¹ * h2 - K' i j * hκ
  have hwi : w' i = 1 - w i * (K i i)⁻¹ := by
    have h2 := hweq i
    rw [if_pos rfl] at h2
    linear_combination -(K i i)⁻¹ * h2 - (w' i - 1) * hκ
  refine ⟨hs, hs', hne, hii, hij, fun j l hj hl => ?_, hwi, fun j hj => ?_⟩
  · have h2 := hKeq j l
    rw [if_neg hj, if_neg hl, hij l hl, ← hs.apply] at h2
    linear_combination h2
  · have h2 := hweq j
    rw [if_neg hj, hwi, ← hs.apply] at h2
    linear_combination h2

/-- The square root that a Gaussian integral leaves. -/
theorem cpow_mul_sqrt {κ : ℝ} (hκ : κ ≠ 0) :
    (π / (π * Complex.I * κ) : ℂ) ^ (1 / 2 : ℂ) * (√|κ| : ℝ) =
      Complex.exp (-(π * Complex.I * (if 0 < κ then 1 else -1) / 4)) := by
  have hpos : 0 < |κ| := abs_pos.2 hκ
  have h1 : ((√|κ| : ℝ) : ℂ) = Complex.exp (Real.log |κ| * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    push_cast
    rfl
  have hκ' : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
  have hne : (π * Complex.I * κ : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, hκ]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : ∀ s : ℂ, s ^ 2 = -1 → (π / (π * Complex.I * κ) : ℂ) = (|κ|⁻¹ : ℝ) * s →
      (π / (π * Complex.I * κ) : ℂ) ^ (1 / 2 : ℂ) * (√|κ| : ℝ) =
        Complex.exp (Complex.log s * (1 / 2)) := fun s hs h => by
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    rw [h, Complex.cpow_def_of_ne_zero (mul_ne_zero (by simpa using hκ) hs0),
      Complex.log_ofReal_mul (inv_pos.2 hpos) hs0, h1, ← Complex.exp_add, Real.log_inv]
    congr 1
    push_cast
    ring
  split_ifs with h
  · rw [h2 (-Complex.I) (by simp) ?_, Complex.log_neg_I]
    · congr 1
      ring
    · rw [abs_of_pos h, div_eq_iff hne]
      push_cast
      linear_combination (π * κ * (κ : ℂ)⁻¹) * Complex.I_sq - π * mul_inv_cancel₀ hκ'
  · rw [h2 Complex.I (by simp) ?_, Complex.log_I]
    · congr 1
      ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) hκ), div_eq_iff hne, inv_neg]
      push_cast
      linear_combination (π * κ * (κ : ℂ)⁻¹) * Complex.I_sq - π * mul_inv_cancel₀ hκ'

/-- The quadratic form of a datum with real entries. -/
def realForm (D : NeumannZagierDatum ι) : Matrix ι ι ℝ :=
  (D.B.map (Int.cast : ℤ → ℝ))⁻¹ * D.A.map (Int.cast : ℤ → ℝ)

open Matrix in
/-- The linear form of a datum with real entries. -/
def realWeight (D : NeumannZagierDatum ι) : ι → ℝ :=
  (D.B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ fun r => (D.ν r : ℝ)

open Matrix in
/-- The forms of a datum. -/
theorem forms_datum (D : NeumannZagierDatum ι) (hdet : D.B.det ≠ 0) :
    IsUnit (D.B.map (Int.cast : ℤ → ℝ)).det ∧
      D.quadraticMatrix = (realForm D).map ((↑) : ℝ → ℂ) ∧
      ((D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun r => (D.ν r : ℂ)) =
        (fun j => (realWeight D j : ℂ)) ∧ (realForm D).IsSymm ∧
      ∀ j, (realForm D *ᵥ fun j => (D.f j : ℝ)) j + D.f'' j = realWeight D j := by
  set B := D.B.map (Int.cast : ℤ → ℝ) with hB
  set A := D.A.map (Int.cast : ℤ → ℝ) with hA
  have hBdet : IsUnit B.det := by
    rw [show B.det = (D.B.det : ℝ) from ((Int.castRingHom ℝ).map_det D.B).symm]
    simpa using hdet
  have hBc : D.B.map (Int.cast : ℤ → ℂ) = B.map ((↑) : ℝ → ℂ) := by
    ext p j
    simp [hB]
  have hAc : D.A.map (Int.cast : ℤ → ℂ) = A.map ((↑) : ℝ → ℂ) := by
    ext p j
    simp [hA]
  have hinv : (D.B.map (Int.cast : ℤ → ℂ))⁻¹ = B⁻¹.map ((↑) : ℝ → ℂ) := by
    refine inv_eq_right_inv ?_
    have h2 := congrArg (fun M : Matrix ι ι ℝ => M.map Complex.ofRealHom) (mul_nonsing_inv B hBdet)
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h2
    rw [hBc]
    exact h2
  refine ⟨hBdet, ?_, ?_, ?_, fun j => ?_⟩
  · rw [NeumannZagierDatum.quadraticMatrix, hinv, hAc]
    exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
  · rw [hinv]
    funext j
    simp [realWeight, mulVec, dotProduct, ← hB]
  · have h1 : A * Bᵀ = B * Aᵀ := by
      have h2 := congrArg (fun M : Matrix ι ι ℤ => M.map (Int.castRingHom ℝ)) D.mul_transpose_eq
      simp only [Matrix.map_mul] at h2
      exact h2
    rw [IsSymm, realForm, ← hB, ← hA, transpose_mul, transpose_nonsing_inv]
    calc Aᵀ * Bᵀ⁻¹ = B⁻¹ * (B * Aᵀ) * Bᵀ⁻¹ := by rw [nonsing_inv_mul_cancel_left B _ hBdet]
      _ = B⁻¹ * A := by
        rw [← h1, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ (by rwa [det_transpose]),
          Matrix.mul_one]
  · have h1 : A *ᵥ (fun j => (D.f j : ℝ)) + B *ᵥ (fun j => (D.f'' j : ℝ)) =
        fun r => (D.ν r : ℝ) := by
      funext r
      have h2 := congrArg (Int.cast : ℤ → ℝ) (congrFun D.flattening r)
      simpa [hA, hB, mulVec, dotProduct] using h2
    have h2 := congrFun (congrArg (B⁻¹ *ᵥ ·) h1) j
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul B hBdet, one_mulVec, Pi.add_apply] at h2
    exact h2

open Matrix in
/-- The determinant after the turn. -/
theorem det_turned {A B B' : Matrix ι ι ℝ} {i : ι} (hB : IsUnit B.det)
    (hB' : B' = B.updateCol i fun r => -A r i) : B'.det = -(B⁻¹ * A) i i * B.det := by
  have h1 : (fun r => -A r i) = B *ᵥ fun p => -(B⁻¹ * A) p i := by
    have h2 : A = B * (B⁻¹ * A) := (mul_nonsing_inv_cancel_left B A hB).symm
    funext r
    conv_lhs => rw [h2]
    simp [mulVec, dotProduct, mul_apply]
  rw [hB', h1, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul]
  ring

open Matrix in
/-- The integrand of the state integral of a datum. -/
theorem integrand_eq (D : NeumannZagierDatum ι) (hdet : D.B.det ≠ 0) (b : ℂ) (z : ι → ℂ) :
    (let c : ℂ := Complex.I * (b + b⁻¹) / 2
      let w : ι → ℂ := (D.B.map (Int.cast : ℤ → ℂ))⁻¹.mulVec fun i => (D.ν i : ℂ)
      (∏ i, Complex.faddeevPhiC b (c - z i)) * Complex.exp (-π * Complex.I *
        (c ^ 2 * ∑ i, D.f i * w i - 2 * c * z ⬝ᵥ w + z ⬝ᵥ D.quadraticMatrix.mulVec z)) *
          Complex.exp (2 * π * ∑ i, (b * (0 : ι → ℤ) i + b⁻¹ * (0 : ι → ℤ) i) * z i)) =
      Complex.exp (-(π * Complex.I * (centre b ^ 2 * ∑ i, D.f i * realWeight D i))) *
        shapeIntegrand b (realForm D) (realWeight D) z := by
  obtain ⟨-, h1, h2, -⟩ := forms_datum D hdet
  rw [h1, h2]
  simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, zero_mul, Finset.sum_const_zero,
    Complex.exp_zero, mul_one]
  rw [shapeIntegrand, mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [centre]
  push_cast
  ring

open Matrix in
/-- **The state integral does not see the choice of quads**, up to the factors that Dimofte and
Garoufalidis leave open: the quad of the tetrahedron `i` is turned. -/
theorem exists_stateIntegral_turned {D D' : NeumannZagierDatum ι} {i : ι}
    (hA : D'.A = D.A.updateCol i fun r => D.B r i - D.A r i)
    (hB : D'.B = D.B.updateCol i fun r => -D.A r i) (hν : D'.ν = fun r => D.ν r - D.A r i)
    (hf : D'.f = Function.update D.f i (D.f'' i)) (hdet : D.B.det ≠ 0) (hdet' : D'.B.det ≠ 0) :
    ∃ k l m : ℤ, ∀ b ħ : ℂ, 0 < b.re → ħ = 2 * π * Complex.I * b ^ 2 → ∀ η θ : ι → ℝ,
      (∀ j, 0 < η j ∧ 0 < θ j ∧ η j + θ j < (b + b⁻¹).re / 2) →
      (∀ r, ∑ j, (D.A r j * η j + D.B r j * θ j) = D.ν r * ((b + b⁻¹).re / 2)) →
      ∀ F F' : (ι → ℂ) → ℂ,
        (∀ z, F z = Complex.exp (-(π * Complex.I * (centre b ^ 2 * ∑ i, D.f i * realWeight D i))) *
          shapeIntegrand b (realForm D) (realWeight D) z) →
        (∀ z, F' z = Complex.exp (-(π * Complex.I * (centre b ^ 2 *
          ∑ i, D'.f i * realWeight D' i))) *
            shapeIntegrand b (realForm D') (realWeight D') z) →
        (b ^ 3 * √|(D.B.det : ℝ)|)⁻¹ * ∫ t : ι → ℝ, F (fun j => t j + η j * Complex.I) =
          Complex.exp (π ^ 2 / (6 * ħ) * k + π * Complex.I / 4 * l + ħ / 24 * m) *
            ((b ^ 3 * √|(D'.B.det : ℝ)|)⁻¹ *
              ∫ t : ι → ℝ, F' fun j => t j + Function.update η i (θ i) j * Complex.I) := by
  obtain ⟨h1, -, -, h4, h5⟩ := forms_datum D hdet
  obtain ⟨h1', -, -, h4', -⟩ := forms_datum D' hdet'
  have hT : IsTurned (realForm D) (realForm D') (realWeight D) (realWeight D') i := by
    refine isTurned_of_matrix h1 h1' (fun r => ?_) (fun r j hj => ?_) (fun r => ?_)
      (fun r j hj => ?_) (fun r => ?_) h4 h4'
    · simp [hA]
    · simp [hA, hj]
    · simp [hB]
    · simp [hB, hj]
    · simp [hν]
  set κ := realForm D i i with hκ
  have hκ0 : κ ≠ 0 := hT.ne_zero
  refine ⟨-(1 - 3 * D.f'' i), 1 - (if 0 < κ then 1 else -1) - 2 * D.f'' i, 1 - 3 * D.f'' i,
    fun b ħ hb hħ η θ hang heq F F' hF hF' => ?_⟩
  have hb0 := ne_zero_of_re_pos hb
  have hW : (b + b⁻¹).re = width b := by rw [Complex.add_re, width]
  rw [hW] at hang heq
  -- the angle structure in terms of the forms
  have ha : ∀ j, (realForm D *ᵥ η) j + θ j = realWeight D j * (width b / 2) := fun j => by
    have h6 : D.A.map (Int.cast : ℤ → ℝ) *ᵥ η + D.B.map (Int.cast : ℤ → ℝ) *ᵥ θ =
        (width b / 2) • fun r => (D.ν r : ℝ) := by
      funext r
      have h7 := heq r
      rw [Finset.sum_add_distrib] at h7
      simpa [mulVec, dotProduct, mul_comm] using h7
    have h7 := congrFun (congrArg ((D.B.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ ·) h6) j
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ h1, one_mulVec, Pi.add_apply,
      mulVec_smul, Pi.smul_apply, smul_eq_mul] at h7
    rw [mul_comm]
    exact h7
  have hint := hT.integral_shapeIntegrand hb (fun j => (hang j).1) (fun j => (hang j).2.1)
    (fun j => (hang j).2.2) ha
  -- the determinants
  have hsqrt : √|(D'.B.det : ℝ)| = √|κ| * √|(D.B.det : ℝ)| := by
    have h6 := det_turned (A := D.A.map (Int.cast : ℤ → ℝ)) (B' := D'.B.map (Int.cast : ℤ → ℝ)) h1
      (i := i) (by
        ext r j
        rcases eq_or_ne j i with rfl | hj
        · simp [hB]
        · simp [hB, hj])
    have h7 : ∀ M : Matrix ι ι ℤ, (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) := fun M =>
      ((Int.castRingHom ℝ).map_det M).symm
    rw [h7, h7] at h6
    rw [h6, neg_mul, abs_neg, abs_mul, Real.sqrt_mul (abs_nonneg _)]
    rfl
  -- the flattenings
  have hflat : ∑ j, D'.f j * realWeight D' j =
      ∑ j, D.f j * realWeight D j + D.f'' i - realWeight D i ^ 2 * κ⁻¹ := by
    have h6 : ∀ j, D'.f j * realWeight D' j = D.f j * realWeight D j -
        realForm D i j * D.f j * (realWeight D i * κ⁻¹) +
          if j = i then D.f'' i * (1 - realWeight D i * κ⁻¹) else 0 := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [hf, Function.update_self, hT.weight_self, if_pos rfl]
        linear_combination D.f j * realWeight D j * mul_inv_cancel₀ hκ0
      · rw [hf, Function.update_of_ne hj, hT.weight j hj, if_neg hj]
        ring
    have h7 := h5 i
    simp only [mulVec, dotProduct] at h7
    simp only [h6, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linear_combination -(realWeight D i * κ⁻¹) * h7
  simp only [hF, hF']
  rw [integral_const_mul, integral_const_mul, hint, hsqrt, hflat]
  set S := ∑ j, D.f j * realWeight D j
  set d := √|(D.B.det : ℝ)|
  have hs := cpow_mul_sqrt hκ0
  have hκ1 : (√|κ| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 hκ0))
  rw [eq_div_of_mul_eq hκ1 hs, turnFactor, ← Complex.exp_neg]
  push_cast
  rw [mul_comm (√|κ| : ℂ) (d : ℂ), ← mul_assoc (b ^ 3), mul_inv (b ^ 3 * (d : ℂ))]
  have hexp : ∀ A B C E G H : ℂ, A + B + C + E = G + H → Complex.exp A * Complex.exp B *
      Complex.exp C * Complex.exp E = Complex.exp G * Complex.exp H := fun A B C E G H h => by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, h]
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb0
  have hc2 : centre b ^ 2 = -(b ^ 2 + b⁻¹ ^ 2 + 2) / 4 := by
    rw [centre]
    linear_combination ((b + b⁻¹) ^ 2 / 4) * Complex.I_sq - hbb / 2
  have hħ' : (π : ℂ) ^ 2 / (6 * ħ) = -(π * Complex.I * b⁻¹ ^ 2 / 12) := by
    have h6 : (6 * ħ : ℂ) ≠ 0 := by
      rw [hħ]
      simp [Real.pi_ne_zero, hb0]
    rw [div_eq_iff h6, hħ]
    linear_combination (π ^ 2 * b⁻¹ ^ 2 * b ^ 2) * Complex.I_sq - (π ^ 2 * (b * b⁻¹ + 1)) * hbb
  have key := hexp (-(π * Complex.I * (centre b ^ 2 * S)))
    (-(π * Complex.I * ((b ^ 2 + (b ^ 2)⁻¹) / 6 + 1 / 4 + centre b ^ 2)))
    (-(π * Complex.I * (if 0 < κ then 1 else -1) / 4))
    (π * Complex.I * (centre b ^ 2 * realWeight D i ^ 2 * (κ : ℂ)⁻¹))
    (π ^ 2 / (6 * ħ) * -(1 - 3 * D.f'' i) + π * Complex.I / 4 *
      (1 - (if 0 < κ then 1 else -1) - 2 * D.f'' i) + ħ / 24 * (1 - 3 * D.f'' i))
    (-(π * Complex.I * (centre b ^ 2 * (S + D.f'' i - realWeight D i ^ 2 * (κ : ℂ)⁻¹)))) (by
      rw [hħ', hħ, hc2, inv_pow]
      ring)
  set J := ∫ t : ι → ℝ, shapeIntegrand b (realForm D') (realWeight D') fun j =>
    t j + Function.update η i (θ i) j * Complex.I
  linear_combination ((b ^ 3 * (d : ℂ))⁻¹ * (√|κ| : ℂ)⁻¹ * J) * key

end StatementNotions.StateIntegral

end
