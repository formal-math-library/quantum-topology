import Canon.Skein.Cluster.QuantumEnsemble.Schwartz
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Weyl operators on the Gaussian test functions of the line

The functions spanned by the polynomials times Gaussians have unique entire extensions, on which
shifts by complex numbers act.  The operators here satisfy the relations of the two factors of the
modular double, for every lattice with one pair of coordinates.
-/

noncomputable section

open MeasureTheory Complex ClusterAlgebra LinearMap.BilinForm

namespace FurtherNotions.WeylOperators

/-- Functions on `ℂ^Unit`, where the entire extensions of elements of `W(ℝ)` live. -/
abbrev Fn : Type := (Unit → ℂ) → ℂ

/-- A polynomial times a Gaussian. -/
def gaussian (α : ℝ) (b : Unit → ℂ) (P : MvPolynomial Unit ℂ) : Fn := fun z =>
  MvPolynomial.eval z P * cexp (-((α : ℂ) * ∑ k, (z k ^ 2 / 2 + b k * z k)))

/-- The restriction of a function on `ℂ^Unit` to the complex line. -/
def line (G : Fn) (z : ℂ) : ℂ := G fun _ => z

/-- The restriction of a function on `ℂ^Unit` to `ℝ^Unit`. -/
def realRestrict (G : Fn) (x : Unit → ℝ) : ℂ := G fun k => (x k : ℂ)

/-- Polynomials grow at most exponentially on the real line. -/
theorem poly_bound (P : MvPolynomial Unit ℂ) : ∃ C k : ℝ, 0 ≤ C ∧ 0 ≤ k ∧ ∀ t : ℝ,
    ‖MvPolynomial.eval (fun _ => (t : ℂ)) P‖ ≤ C * Real.exp (k * |t|) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, le_rfl, fun t => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, k₁, hC₁, hk₁, h₁⟩ := hp
    obtain ⟨C₂, k₂, hC₂, hk₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, max k₁ k₂, by positivity, le_max_of_le_left hk₁, fun t => ?_⟩
    have e₁ : Real.exp (k₁ * |t|) ≤ Real.exp (max k₁ k₂ * |t|) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t))
    have e₂ : Real.exp (k₂ * |t|) ≤ Real.exp (max k₁ k₂ * |t|) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg t))
    rw [map_add]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C₁ * Real.exp (k₁ * |t|) + C₂ * Real.exp (k₂ * |t|) := add_le_add (h₁ t) (h₂ t)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left e₁ hC₁, mul_le_mul_of_nonneg_left e₂ hC₂]
  | mul_X p n hp =>
    obtain ⟨C, k, hC, hk, h⟩ := hp
    refine ⟨C, k + 1, hC, by linarith, fun t => ?_⟩
    have ht : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    rw [map_mul, MvPolynomial.eval_X, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (h t) ht (abs_nonneg t) (by positivity)

/-- `e^{-at² + st}` is square integrable for `a > 0`. -/
theorem memLp_expQuad {a : ℝ} (ha : 0 < a) (s : ℝ) :
    MemLp (fun t : ℝ => Real.exp (-a * t ^ 2 + s * t)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  have h := (integrable_cexp_quadratic (b := ((2 * a : ℝ) : ℂ)) (by simp; linarith)
    ((2 * s : ℝ) : ℂ) 0).norm
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Complex.norm_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_nat_mul]
  congr 1
  simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow]
  ring

/-- Identity theorem: functions entire on the line that agree a.e. on `ℝ` are equal. -/
theorem eq_of_realRestrict_ae {G H : Fn} (hG : Differentiable ℂ (line G))
    (hH : Differentiable ℂ (line H)) (h : realRestrict G =ᵐ[volume] realRestrict H) : G = H := by
  have hc : ∀ F : Fn, Differentiable ℂ (line F) → Continuous (realRestrict F) := fun F hF =>
    show Continuous fun x : Unit → ℝ => line F (x ()) from
      hF.continuous.comp (Complex.continuous_ofReal.comp (continuous_apply ()))
  have hr : realRestrict G = realRestrict H :=
    (Continuous.ae_eq_iff_eq volume (hc G hG) (hc H hH)).1 h
  have han : AnalyticOnNhd ℂ (line G - line H) Set.univ := fun z _ => (hG.sub hH).analyticAt z
  have ht : Filter.Tendsto Complex.ofReal (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    have := Complex.continuous_ofReal.continuousWithinAt (s := {(0 : ℝ)}ᶜ) (x := 0)
    rw [← Complex.ofReal_zero]
    exact this.tendsto_nhdsWithin fun x hx => by simpa using hx
  have hfr : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, (line G - line H) z = 0 :=
    ht.frequently (Filter.Frequently.of_forall fun x : ℝ => by
      exact sub_eq_zero.2 (congrFun hr fun _ => x))
  have hl := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfr
  funext z
  exact sub_eq_zero.1 (hl (Set.mem_univ (z ())))

/-- The Weyl-ordered operator `G ↦ e^{s(z + c/2)} G(z + c)` on functions of `ℂ^Unit`. -/
def weylOp (s c : ℂ) : Fn →ₗ[ℂ] Fn where
  toFun G z := cexp (s * (z () + c / 2)) * G fun k => z k + c
  map_add' G H := by funext z; simp [mul_add]
  map_smul' a G := by funext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The Weyl operator, unfolded. -/
theorem weylOp_apply (s c : ℂ) (G : Fn) (z : Unit → ℂ) :
    weylOp s c G z = cexp (s * (z () + c / 2)) * G (fun k => z k + c) := rfl

/-- The Weyl composition law. -/
theorem weylOp_comp (s c s' c' : ℂ) (G : Fn) : weylOp s c (weylOp s' c' G) =
    cexp ((s' * c - s * c') / 2) • weylOp (s + s') (c + c') G := by
  funext z
  simp only [weylOp_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The Weyl operator at `(0, 0)` is the identity. -/
theorem weylOp_zero (G : Fn) : weylOp 0 0 G = G := by
  funext z
  simp [weylOp_apply]

/-- Weyl operators with trivial symplectic phase commute. -/
theorem weylOp_comm (s c s' c' : ℂ) (h : cexp (s' * c - s * c') = 1) (G : Fn) :
    weylOp s c (weylOp s' c' G) = weylOp s' c' (weylOp s c G) := by
  rw [weylOp_comp, weylOp_comp, add_comm s, add_comm c,
    show (s' * c - s * c') / 2 = (s * c' - s' * c) / 2 + (s' * c - s * c') by ring,
    Complex.exp_add, h, mul_one]

/-- Shifting the variable of a polynomial gives a polynomial. -/
theorem poly_shift (P : MvPolynomial Unit ℂ) (c : ℂ) : ∃ P' : MvPolynomial Unit ℂ,
    ∀ z : Unit → ℂ, MvPolynomial.eval z P' = MvPolynomial.eval (fun k => z k + c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, fun z => by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', fun z => by simp [hp', hq']⟩
  | mul_X p n hp =>
    obtain ⟨p', hp'⟩ := hp
    exact ⟨p' * (MvPolynomial.X n + MvPolynomial.C c), fun z => by simp [hp']⟩

/-- The Gaussian generators `P(z) e^{-α(z²/2 + bz)}`, `α > 0`. -/
def gaussianGens : Set Fn :=
  {G | ∃ α : ℝ, 0 < α ∧ ∃ (b : Unit → ℂ) (P : MvPolynomial Unit ℂ),
    G = gaussian α b P}

/-- The entire functions spanned by the Gaussian generators: the entire model of `W(ℝ)`. -/
def entireSpace : Submodule ℂ Fn := Submodule.span ℂ gaussianGens

/-- A Gaussian generator is dominated by two real Gaussians. -/
theorem gaussian_bound {α : ℝ} (hα : 0 < α) (b : Unit → ℂ) (P : MvPolynomial Unit ℂ) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖line (gaussian α b P) t‖ ≤
      C * (Real.exp (-(α / 2) * t ^ 2 + K * t) + Real.exp (-(α / 2) * t ^ 2 + (-K) * t)) := by
  obtain ⟨C, k, hC, hk, h⟩ := poly_bound P
  refine ⟨C, k + α * ‖b ()‖, hC, fun t => ?_⟩
  have hre : (-((α : ℂ) * ∑ k : Unit, ((t : ℂ) ^ 2 / 2 + b k * t))).re =
      -(α / 2) * t ^ 2 - α * (b ()).re * t := by
    simp [Complex.mul_re, ← Complex.ofReal_pow]
    ring
  have hb : -(α * (b ()).re * t) ≤ α * ‖b ()‖ * |t| := by
    have h1 : -((b ()).re * t) ≤ ‖b ()‖ * |t| := by
      have := neg_le_abs ((b ()).re * t)
      rw [abs_mul] at this
      linarith [mul_le_mul_of_nonneg_right (abs_re_le_norm (b ())) (abs_nonneg t)]
    have := mul_le_mul_of_nonneg_left h1 hα.le
    linarith
  have hK : Real.exp (-(α / 2) * t ^ 2 + (k + α * ‖b ()‖) * |t|) ≤
      Real.exp (-(α / 2) * t ^ 2 + (k + α * ‖b ()‖) * t) +
        Real.exp (-(α / 2) * t ^ 2 + (-(k + α * ‖b ()‖)) * t) := by
    rcases abs_cases t with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; linarith [Real.exp_pos (-(α / 2) * t ^ 2 + (-(k + α * ‖b ()‖)) * t)]
    · rw [h1, show (k + α * ‖b ()‖) * -t = -(k + α * ‖b ()‖) * t by ring]
      linarith [Real.exp_pos (-(α / 2) * t ^ 2 + (k + α * ‖b ()‖) * t)]
  unfold line gaussian
  rw [norm_mul, Complex.norm_exp, hre]
  calc _ ≤ C * Real.exp (k * |t|) * Real.exp (-(α / 2) * t ^ 2 - α * (b ()).re * t) :=
        mul_le_mul_of_nonneg_right (h t) (Real.exp_nonneg _)
    _ ≤ C * Real.exp (-(α / 2) * t ^ 2 + (k + α * ‖b ()‖) * |t|) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hK hC

/-- The line restriction of a Gaussian generator is entire. -/
theorem differentiable_line_gaussian (α : ℝ) (b : Unit → ℂ) (P : MvPolynomial Unit ℂ) :
    Differentiable ℂ (line (gaussian α b P)) := by
  have hP : Differentiable ℂ fun z : ℂ => MvPolynomial.eval (fun _ : Unit => z) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p n hp =>
      simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul differentiable_id
  unfold line gaussian
  exact hP.mul (by fun_prop)

/-- The real restriction of a Gaussian generator is square integrable. -/
theorem memLp_gaussian {α : ℝ} (hα : 0 < α) (b : Unit → ℂ) (P : MvPolynomial Unit ℂ) :
    MemLp (realRestrict (gaussian α b P)) 2 volume := by
  obtain ⟨C, K, hC, h⟩ := gaussian_bound hα b P
  have hα2 : 0 < α / 2 := half_pos hα
  have hg : MemLp (fun t : ℝ => C * (Real.exp (-(α / 2) * t ^ 2 + K * t) +
      Real.exp (-(α / 2) * t ^ 2 + (-K) * t))) 2 volume :=
    ((memLp_expQuad hα2 K).add (memLp_expQuad hα2 (-K))).const_mul C
  have hf : MemLp (line (gaussian α b P) ∘ Complex.ofReal) 2 volume := by
    refine hg.of_le ((differentiable_line_gaussian α b P).continuous.comp
      Complex.continuous_ofReal).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    refine (h t).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (add_nonneg (Real.exp_nonneg _)
      (Real.exp_nonneg _)))]
  have he : realRestrict (gaussian α b P) =
      (line (gaussian α b P) ∘ Complex.ofReal) ∘
        MeasurableEquiv.funUnique Unit ℝ := by
    funext x
    simp only [realRestrict, line, Function.comp_apply, MeasurableEquiv.funUnique_apply]
  rw [he]
  exact hf.comp_measurePreserving (volume_preserving_funUnique Unit ℝ)

/-- Every element of `entireSpace` is entire and square integrable on `ℝ`. -/
theorem entireSpace_spec {G : Fn} (hG : G ∈ entireSpace) :
    Differentiable ℂ (line G) ∧ MemLp (realRestrict G) 2 volume := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, b, P, rfl⟩ := hx
    exact ⟨differentiable_line_gaussian α b P, memLp_gaussian hα b P⟩
  | zero => exact ⟨differentiable_const 0, MemLp.zero⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  | smul a x _ hx => exact ⟨hx.1.const_smul a, hx.2.const_smul a⟩

/-- Restriction to `ℝ`, from `entireSpace` to `L²(ℝ)`. -/
def restrictL : entireSpace →ₗ[ℂ] logFeedL2 Unit where
  toFun G := (entireSpace_spec G.2).2.toLp _
  map_add' G H := by rw [← MemLp.toLp_add]; rfl
  map_smul' c G := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl

/-- `restrictL G` is a.e. the real restriction of `G`. -/
theorem restrictL_ae (G : entireSpace) : (restrictL G : (Unit → ℝ) → ℂ) =ᵐ[volume]
    realRestrict G := MemLp.coeFn_toLp (entireSpace_spec G.2).2

/-- Restriction to `ℝ` is injective on `entireSpace` (identity theorem). -/
theorem restrictL_injective : Function.Injective restrictL := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro G hG
  refine Subtype.ext (eq_of_realRestrict_ae (entireSpace_spec G.2).1 (differentiable_const 0) ?_)
  exact (restrictL_ae G).symm.trans (hG ▸ Lp.coeFn_zero _ _ _)

/-- The restrictions of `entireSpace` are exactly `W(ℝ)`. -/
theorem range_restrictL : LinearMap.range restrictL = gaussianTestFunctions Unit := by
  apply le_antisymm
  · rintro _ ⟨⟨G, hG⟩, rfl⟩
    induction hG using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, hα, b, P, rfl⟩ := hx
      exact Submodule.subset_span ⟨α, hα, b, P, restrictL_ae _⟩
    | zero => exact (map_zero restrictL).symm ▸ Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      exact (map_add restrictL ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ Submodule.add_mem _ ihx ihy
    | smul a x hx ih => exact (map_smul restrictL a ⟨x, hx⟩).symm ▸ Submodule.smul_mem _ a ih
  · refine Submodule.span_le.2 ?_
    rintro g ⟨α, hα, b, P, hg⟩
    exact ⟨⟨_, Submodule.subset_span ⟨α, hα, b, P, rfl⟩⟩, Lp.ext ((restrictL_ae _).trans hg.symm)⟩

/-- `entireSpace ≃ W(ℝ)`: every element of `W(ℝ)` has a unique entire extension. -/
def restrictEquiv : entireSpace ≃ₗ[ℂ] gaussianTestFunctions Unit :=
  (LinearEquiv.ofInjective restrictL restrictL_injective).trans
    (LinearEquiv.ofEq _ _ range_restrictL)

/-- `restrictEquiv` is restriction to `ℝ`. -/
theorem restrictEquiv_coe (G : entireSpace) :
    (restrictEquiv G : logFeedL2 Unit) = restrictL G := rfl

/-- The Weyl operators send a Gaussian generator to a multiple of a Gaussian generator. -/
theorem weylOp_gaussian (s c : ℂ) {α : ℝ} (hα : 0 < α) (b : Unit → ℂ)
    (P P' : MvPolynomial Unit ℂ)
    (hP' : ∀ z, MvPolynomial.eval z P' = MvPolynomial.eval (fun k => z k + c) P) :
    weylOp s c (gaussian α b P) =
      cexp (s * c / 2 - α * (c ^ 2 / 2 + b () * c)) •
        gaussian α (fun k => b k + c - s / α) P' := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  funext z
  simp only [weylOp_apply, gaussian, Pi.smul_apply, smul_eq_mul, hP',
    Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rw [mul_left_comm, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- The Weyl operators preserve `entireSpace`. -/
theorem weylOp_mem (s c : ℂ) {G : Fn} (hG : G ∈ entireSpace) : weylOp s c G ∈ entireSpace := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, b, P, rfl⟩ := hx
    obtain ⟨P', hP'⟩ := poly_shift P c
    rw [weylOp_gaussian s c hα b P P' hP']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hα, _, P', rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The Weyl operator on `entireSpace`. -/
def weylE (s c : ℂ) : Module.End ℂ entireSpace :=
  (weylOp s c).restrict fun _ hG => weylOp_mem s c hG

/-- The Weyl composition law on `entireSpace`. -/
theorem weylE_mul (s c s' c' : ℂ) : weylE s c * weylE s' c' =
    cexp ((s' * c - s * c') / 2) • weylE (s + s') (c + c') :=
  LinearMap.ext fun G => Subtype.ext (weylOp_comp s c s' c' G)

/-- The Weyl operator at `(0, 0)` on `entireSpace` is the identity. -/
theorem weylE_zero : weylE 0 0 = 1 :=
  LinearMap.ext fun G => Subtype.ext (weylOp_zero G)

/-- Weyl operators on `entireSpace` with trivial symplectic phase commute. -/
theorem weylE_commute (s c s' c' : ℂ) (h : cexp (s' * c - s * c') = 1) :
    Commute (weylE s c) (weylE s' c') :=
  LinearMap.ext fun G => Subtype.ext (weylOp_comm s c s' c' h G)

section TorusLift
variable {E : Type} [AddCommGroup E] {ω : ℂˣ} {B : LinearMap.BilinForm ℤ E} {A : Type} [Ring A]
  [Algebra ℂ A]

/-- An algebra map out of a quantum torus from elements satisfying its relations. -/
def torusLift (m : E → A) (hm : ∀ a b, m a * m b = algebraMap ℂ A ↑(ω ^ B a b) * m (a + b))
    (h0 : m 0 = 1) : QuantumTorus ℂ ω B →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ m, by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, hm]
    · simp only [FreeAlgebra.lift_ι_apply, map_one, h0]⟩

/-- `torusLift` sends `Z_a` to `m a`. -/
theorem torusLift_monomial (m : E → A)
    (hm : ∀ a b, m a * m b = algebraMap ℂ A ↑(ω ^ B a b) * m (a + b)) (h0 : m 0 = 1) (a : E) :
    torusLift m hm h0 (QuantumTorus.monomial ℂ ω B a) = m a := by
  simp [torusLift, QuantumTorus.monomial]

/-- An algebra map out of a quantum torus whose monomials commute with `y` commutes with `y`. -/
theorem torus_commute (f : QuantumTorus ℂ ω B →ₐ[ℂ] A) (y : A)
    (hf : ∀ a, Commute (f (QuantumTorus.monomial ℂ ω B a)) y) (x : QuantumTorus ℂ ω B) :
    Commute (f x) y := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ _ x
  induction t using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commute_algebraMap_left r y
  | grade1 a => exact hf a
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add_left hb
end TorusLift

/-- `ω^n = e^{iπħn/D}` for the modular parameter. -/
theorem modularParameter_zpow (ħ : ℂ) (D n : ℤ) :
    ((modularParameter ħ D ^ n : ℂˣ) : ℂ) = cexp (n * (Real.pi * I * ħ / D)) := by
  simp only [modularParameter, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← Complex.exp_int_mul]

/-- The entire extension of an element of `W(ℝ)` given by a Gaussian is that Gaussian. -/
theorem restrictEquiv_symm_eq (g : gaussianTestFunctions Unit) (α : ℝ) (b : Unit → ℂ)
    (P : MvPolynomial Unit ℂ)
    (hg : ((g : logFeedL2 Unit) : (Unit → ℝ) → ℂ) =ᵐ[volume]
      (fun x => gaussian α b P fun k => x k)) :
    (restrictEquiv.symm g : Fn) = gaussian α b P := by
  have h1 : restrictL (restrictEquiv.symm g) = (g : logFeedL2 Unit) := by
    rw [← restrictEquiv_coe, LinearEquiv.apply_symm_apply]
  refine eq_of_realRestrict_ae (entireSpace_spec (restrictEquiv.symm g).2).1
    (differentiable_line_gaussian α b P) ?_
  exact (restrictL_ae _).symm.trans (h1 ▸ hg)

/-- The conjugated Weyl operators act on `W(ℝ)` by their functional law on entire extensions. -/
theorem conj_weylE_ae (s c : ℂ) (g : gaussianTestFunctions Unit) (α : ℝ) (b : Unit → ℂ)
    (P : MvPolynomial Unit ℂ)
    (hg : ((g : logFeedL2 Unit) : (Unit → ℝ) → ℂ) =ᵐ[volume]
      (fun x => gaussian α b P fun k => x k)) :
    ((restrictEquiv.conjAlgEquiv ℂ (weylE s c) g : logFeedL2 Unit) : (Unit → ℝ) → ℂ)
      =ᵐ[volume] fun x => cexp (s * (x () + c / 2)) *
        gaussian α b P fun k => x k + c := by
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, restrictEquiv_coe]
  refine (restrictL_ae _).trans (Filter.Eventually.of_forall fun x => ?_)
  change weylOp s c (restrictEquiv.symm g : Fn) (fun k => (x k : ℂ)) = _
  rw [restrictEquiv_symm_eq g α b P hg, weylOp_apply]

section OfCoord
variable {E : Type} [AddCommGroup E] {N : ℕ+} {B : LinearMap.BilinForm ℤ E} (p q : E →+ (Unit → ℚ))

/-- `X_v = e^{q(z + iπħp)} T_{2πiħp}` on `entireSpace`. -/
def xOp (ħ : ℝ) (v : E) : Module.End ℂ entireSpace :=
  weylE (q v ()) (2 * Real.pi * I * ħ * p v ())

/-- `X∨_w = e^{q(z + iπp)/ħ} T_{2πip}` on `entireSpace`. -/
def dualXOp (ħ : ℝ) (w : E) : Module.End ℂ entireSpace :=
  weylE (q w () / ħ) (2 * Real.pi * I * p w ())

/-- `X_0 = 1`. -/
theorem xOp_zero (ħ : ℝ) : xOp p q ħ 0 = 1 := by
  simp [xOp, weylE_zero]

/-- `X∨_0 = 1`. -/
theorem dualXOp_zero (ħ : ℝ) : dualXOp p q ħ 0 = 1 := by
  simp [dualXOp, weylE_zero]

variable {p q} (h : ∀ v w, (B v w : ℚ) = (N : ℕ) * ∑ k, (p v k * q w k - q v k * p w k))
include h

/-- The form `B / N` in the coordinates. -/
theorem form_div (v w : E) : (B v w : ℂ) / (N : ℕ) = p v () * q w () - q v () * p w () := by
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hc := congrArg (Rat.cast : ℚ → ℂ) (h v w)
  rw [Finset.univ_unique, Finset.sum_singleton] at hc
  push_cast at hc
  rw [hc, mul_div_cancel_left₀ _ hN]

/-- The operators `X_v` satisfy the relations of the quantum torus at `q = e^{iπħ}`. -/
theorem xOp_mul (ħ : ℝ) (v w : E) : xOp p q ħ v * xOp p q ħ w = algebraMap ℂ _
    ↑(modularParameter (ħ : ℂ) (N : ℕ) ^ B v w) * xOp p q ħ (v + w) := by
  rw [← Algebra.smul_def, modularParameter_zpow, xOp, xOp, xOp, weylE_mul]
  congr 2
  · rw [show (B v w : ℂ) * (Real.pi * I * ħ / ((N : ℕ) : ℤ)) =
      (B v w : ℂ) / (N : ℕ) * (Real.pi * I * ħ) by push_cast; ring, form_div h]
    ring
  · rw [map_add, Pi.add_apply]
    push_cast
    ring
  · rw [map_add, Pi.add_apply]
    push_cast
    ring

/-- The operators `X∨_w` satisfy the relations of the quantum torus at `q∨ = e^{iπ/ħ}`. -/
theorem dualXOp_mul {ħ : ℝ} (hħ : ħ ≠ 0) (v w : E) : dualXOp p q ħ v * dualXOp p q ħ w =
    algebraMap ℂ _ ↑(modularParameter (ħ : ℂ)⁻¹ (N : ℕ) ^ B v w) * dualXOp p q ħ (v + w) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  rw [← Algebra.smul_def, modularParameter_zpow, dualXOp, dualXOp, dualXOp, weylE_mul]
  congr 2
  · rw [show (B v w : ℂ) * (Real.pi * I * (ħ : ℂ)⁻¹ / ((N : ℕ) : ℤ)) =
      (B v w : ℂ) / (N : ℕ) * (Real.pi * I * (ħ : ℂ)⁻¹) by push_cast; ring, form_div h]
    ring
  · rw [map_add, Pi.add_apply]
    push_cast
    ring
  · rw [map_add, Pi.add_apply]
    push_cast
    ring

/-- `X_v` and `X∨_w` commute when the form is integral at `w`, `v`. -/
theorem xOp_commute {ħ : ℝ} (hħ : ħ ≠ 0) (v w : E) (hw : ((N : ℕ) : ℤ) ∣ B w v) :
    Commute (xOp p q ħ v) (dualXOp p q ħ w) := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.2 hħ
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  obtain ⟨n, hn⟩ := hw
  have hf := form_div h w v
  rw [hn, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hN] at hf
  refine weylE_commute _ _ _ _ ?_
  rw [show (q w () / ħ : ℂ) * (2 * Real.pi * I * ħ * p v ()) - q v () * (2 * Real.pi * I * p w ()) =
    ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by rw [Int.cast_neg, hf]; field_simp; ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

end OfCoord

end FurtherNotions.WeylOperators
