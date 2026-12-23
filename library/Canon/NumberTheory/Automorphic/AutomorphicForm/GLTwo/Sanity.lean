import Canon.NumberTheory.Automorphic.AutomorphicForm.GLTwo
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Instances.ZMod

open MeasureTheory Matrix.GeneralLinearGroup AutomorphicForm.GLTwo
open scoped NNReal TensorProduct ContDiff

noncomputable section

namespace AutomorphicForm.GLTwo.Sanity

/-- `ε = 1` at the one place. -/
abbrev oneε : Unit → ℂ := fun _ => 1

instance : Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (oneε v)) :=
  ⟨Filter.Eventually.of_forall fun _ => IsIdempotentElem.one⟩

/-- The norm `|a| = ‖a‖₊` on `ℝˣ`. -/
def absR : ℝˣ →* ℝ≥0 := (nnnormHom : ℝ →*₀ ℝ≥0).toMonoidHom.comp (Units.coeHom ℝ)

private theorem absR_apply (a : ℝˣ) : (absR a : ℝ) = |(a : ℝ)| := by
  simp [absR, Real.norm_eq_abs]

private theorem det_diagLeftUnit {R : Type*} [CommRing R] (a : Rˣ) :
    (diagLeftUnit a : Matrix (Fin 2) (Fin 2) R).det = a := by
  simp [diagLeftUnit, Matrix.det_diagonal, Fin.prod_univ_two]

private theorem diagLeftUnit_apply_zero_zero {R : Type*} [CommRing R] (a : Rˣ) :
    (diagLeftUnit a : Matrix (Fin 2) (Fin 2) R) 0 0 = a := by
  simp [diagLeftUnit]

/-- `g ↦ |det g|` on `GL(2, ℝ)`. -/
def absDet (g : GL (Fin 2) ℝ) : ℂ := ((‖(g : Matrix (Fin 2) (Fin 2) ℝ).det‖ : ℝ) : ℂ)

/-- The matrix entry `g ↦ f(g_{ij})` on `GL(2, R)`. -/
def entry {R : Type*} [CommRing R] (i j : Fin 2) (f : R → ℂ) (g : GL (Fin 2) R) : ℂ :=
  f ((g : Matrix (Fin 2) (Fin 2) R) i j)

/-- `diag(a, 1)` is the matrix `(a 0; 0 1)`. Catches `diag(1, a)` or `diag(a, a⁻¹)`.
Catalogue: nt-def-slowly-increasing-function. -/
theorem diagLeftUnit_val (a : ℝˣ) :
    (diagLeftUnit a : Matrix (Fin 2) (Fin 2) ℝ) = !![(a : ℝ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagLeftUnit]

/-- `|det g|` is slowly increasing on `GL(2, ℝ)` (with `M₁ = 1`); it is unbounded, so a ⸢bounded⸣
definition (exponent forced to `0`) fails it. Catalogue: nt-def-slowly-increasing-function. -/
theorem absDet_mem_slowlyIncreasing : absDet ∈ slowlyIncreasing absR := by
  intro Ω hΩ c hc
  have hdet : Continuous fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ).det :=
    Continuous.matrix_det Units.continuous_val
  obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn hdet.continuousOn
  refine ⟨1, B, fun g hg a _ => ?_⟩
  rw [Real.rpow_one, absR_apply]
  simp only [absDet, Complex.norm_real, Units.val_mul, Matrix.det_mul, det_diagLeftUnit,
    norm_mul, Real.norm_eq_abs, abs_abs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hB g hg) (abs_nonneg _)

/-- `g ↦ g₁₁` is not slowly increasing for the trivial norm: `diag(a, 1)₁₁ = a` is unbounded.
Catches a vacuous bound and a torus element that does not move `g₁₁`.
Catalogue: nt-def-slowly-increasing-function. -/
theorem entry00_not_mem_slowlyIncreasing :
    entry 0 0 (fun x : ℝ => (x : ℂ)) ∉ slowlyIncreasing (1 : ℝˣ →* ℝ≥0) := by
  intro h
  obtain ⟨M₁, M₂, hM⟩ := h {1} isCompact_singleton 1 one_pos
  have ht : (|M₂| + 1 : ℝ) ≠ 0 := by positivity
  have := hM 1 rfl (Units.mk0 _ ht) (by simp)
  simp only [entry, mul_one, diagLeftUnit_apply_zero_zero, Units.val_mk0, MonoidHom.one_apply,
    NNReal.coe_one, Real.one_rpow, Complex.norm_real, Real.norm_eq_abs] at this
  rw [abs_of_pos (by positivity : (0 : ℝ) < |M₂| + 1)] at this
  linarith [le_abs_self M₂]

/-- `|det g|` is not rapidly decreasing (the bound fails for `M₁ = 0`). Catches ⸢for some `M₁`⸣.
Catalogue: nt-def-rapidly-decreasing-function. -/
theorem absDet_not_isRapidlyDecreasing : ¬ IsRapidlyDecreasing absR absDet := by
  intro h
  obtain ⟨M₂, hM⟩ := h 0 {1} isCompact_singleton 1 one_pos
  have ht : (|M₂| + 1 : ℝ) ≠ 0 := by positivity
  have := hM 1 rfl (Units.mk0 _ ht) (by
    rw [absR_apply, Units.val_mk0, abs_of_pos (by positivity)]; linarith [abs_nonneg M₂])
  simp only [absDet, mul_one, det_diagLeftUnit, Units.val_mk0, Real.rpow_zero, Complex.norm_real,
    Real.norm_eq_abs, abs_abs] at this
  rw [abs_of_pos (by positivity : (0 : ℝ) < |M₂| + 1)] at this
  linarith [le_abs_self M₂]

/-- `g ↦ exp(-|det g|)` on `GL(2, ℝ)`. -/
def expNegAbsDet (g : GL (Fin 2) ℝ) : ℂ :=
  ((Real.exp (-|(g : Matrix (Fin 2) (Fin 2) ℝ).det|) : ℝ) : ℂ)

/-- `|det g| ≥ δ > 0` on a compact `Ω ⊆ GL(2, ℝ)`. -/
private theorem exists_pos_le_abs_det {Ω : Set (GL (Fin 2) ℝ)} (hΩ : IsCompact Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ Ω, δ ≤ |(g : Matrix (Fin 2) (Fin 2) ℝ).det| := by
  have hinv : Continuous fun g : GL (Fin 2) ℝ =>
      ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det :=
    Continuous.matrix_det (Units.continuous_val.comp continuous_inv)
  obtain ⟨B, hB⟩ := hΩ.exists_bound_of_continuousOn hinv.continuousOn
  refine ⟨(max B 1)⁻¹, by positivity, fun g hg => ?_⟩
  have h1 : (g : Matrix (Fin 2) (Fin 2) ℝ).det * ((g⁻¹ : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h3 : |(g : Matrix (Fin 2) (Fin 2) ℝ).det| *
      |((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
    rw [← abs_mul, h1, abs_one]
  have h2 : |((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| ≤ max B 1 :=
    ((Real.norm_eq_abs _).symm.le.trans (hB g hg)).trans (le_max_left _ _)
  have hpos : 0 < |((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| := by
    rcases (abs_nonneg ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h3; exact absurd h3 zero_ne_one
  rw [eq_inv_of_mul_eq_one_left h3]
  exact inv_anti₀ hpos h2

/-- `exp(-δx) ≤ n!/δⁿ · c^{-n-M₁} · x^{M₁}` for `x ≥ c > 0`, `n ≥ -M₁`. -/
private theorem exp_neg_mul_le {δ c x M₁ : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hx : c ≤ x) :
    Real.exp (-(δ * x)) ≤ (⌈-M₁⌉₊).factorial / δ ^ ⌈-M₁⌉₊ * c ^ (-(⌈-M₁⌉₊ : ℝ) - M₁) *
      x ^ M₁ := by
  set n := ⌈-M₁⌉₊
  have hx0 : 0 < x := hc.trans_le hx
  have hp : 0 < (δ * x) ^ n / n.factorial := by positivity
  have h1 : Real.exp (-(δ * x)) ≤ n.factorial / δ ^ n * (x ^ n)⁻¹ := by
    rw [Real.exp_neg]
    refine (inv_anti₀ hp (Real.pow_div_factorial_le_exp (δ * x) (by positivity) n)).trans_eq ?_
    rw [mul_pow]; field_simp
  have h2 : (x ^ n)⁻¹ = x ^ M₁ * x ^ (-(n : ℝ) - M₁) := by
    rw [← Real.rpow_add hx0, show M₁ + (-(n : ℝ) - M₁) = -(n : ℝ) by ring, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have h3 : x ^ (-(n : ℝ) - M₁) ≤ c ^ (-(n : ℝ) - M₁) :=
    Real.rpow_le_rpow_of_nonpos hc hx (by linarith [Nat.le_ceil (-M₁)])
  rw [h2] at h1
  refine h1.trans ?_
  calc (n.factorial : ℝ) / δ ^ n * (x ^ M₁ * x ^ (-(n : ℝ) - M₁))
      ≤ n.factorial / δ ^ n * (x ^ M₁ * c ^ (-(n : ℝ) - M₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
    _ = _ := by ring

/-- `g ↦ exp(-|det g|)` is rapidly decreasing on `GL(2, ℝ)`: a positive non-zero instance. Catches a
vacuous (constant-`False`) definition and a bound asked with `M₂` independent of `M₁`.
Catalogue: nt-def-rapidly-decreasing-function. -/
theorem isRapidlyDecreasing_expNegAbsDet : IsRapidlyDecreasing absR expNegAbsDet := by
  intro M₁ Ω hΩ c hc
  obtain ⟨δ, hδ, hdet⟩ := exists_pos_le_abs_det hΩ
  refine ⟨(⌈-M₁⌉₊).factorial / δ ^ ⌈-M₁⌉₊ * c ^ (-(⌈-M₁⌉₊ : ℝ) - M₁), fun g hg a ha => ?_⟩
  rw [absR_apply] at ha ⊢
  have hx : 0 < |(a : ℝ)| := hc.trans_le ha
  simp only [expNegAbsDet, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Units.val_mul,
    Matrix.det_mul, det_diagLeftUnit, abs_mul]
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_mul_le hδ hc ha (M₁ := M₁))
  rw [neg_le_neg_iff, mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hdet g hg) hx.le

/-- Degenerate case: `0` is rapidly decreasing, for every idèle norm.
Catalogue: nt-def-rapidly-decreasing-function. -/
theorem isRapidlyDecreasing_zero {A : Type*} [CommRing A] [TopologicalSpace A]
    (absI : Aˣ →* ℝ≥0) : IsRapidlyDecreasing absI 0 :=
  fun _ _ _ _ _ => ⟨0, fun _ _ _ _ => by simp only [Pi.zero_apply, norm_zero, zero_mul, le_refl]⟩

/-- Rapidly decreasing functions are slowly increasing. Catches mismatched bounds.
Catalogue: nt-def-rapidly-decreasing-function. -/
theorem mem_slowlyIncreasing_of_isRapidlyDecreasing {A : Type*} [CommRing A] [TopologicalSpace A]
    (absI : Aˣ →* ℝ≥0) (φ : GL (Fin 2) A → ℂ) (h : IsRapidlyDecreasing absI φ) :
    φ ∈ slowlyIncreasing absI :=
  fun Ω hΩ c hc => ⟨0, h 0 Ω hΩ c hc⟩

/-- The Dirac measure at `h` acts by right translation: `ρ(δ_h)φ(g) = φ(g h)`. Catches left
translation. Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem localHeckeAction_dirac {A Gv : Type*} [CommRing A] [TopologicalSpace A] [Group Gv]
    [MeasurableSpace Gv] [MeasurableSingletonClass Gv] (ι : Gv →* GL (Fin 2) A) (h : Gv)
    (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    localHeckeAction ι (Measure.dirac h) 1 φ g = φ (g * ι h) := by
  simp [localHeckeAction, integral_dirac]

/-- `X = E₁₁ = (1 0; 0 0) ∈ 𝔤𝔩(2, ℝ)`. -/
def eOneOne : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- `exp(tE₁₁) = diag(eᵗ, 1)`. -/
private theorem exp_smul_eOneOne (t : ℝ) :
    NormedSpace.exp (t • eOneOne) = Matrix.diagonal ![Real.exp t, 1] := by
  rw [eOneOne, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  congr 1
  ext i
  fin_cases i
  · simp [Real.exp_eq_exp_ℝ]
  · simp [NormedSpace.exp_zero]

/-- With `X = E₁₁` and `φ(g) = g₁₂`, `ρ(X)φ(n(1)) = 0`: `n(1) exp(tX)` has constant `(1,2)` entry
(`exp(tX) n(1)` has `eᵗ`). Catches left differentiation `φ(exp(tX) g)`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem lieDerivative_entry01_upperRight :
    lieDerivative (MonoidHom.id (GL (Fin 2) ℝ)) eOneOne (entry 0 1 fun x : ℝ => (x : ℂ))
      (upperRightHom 1) = 0 := by
  have h : (fun t : ℝ => entry 0 1 (fun x : ℝ => (x : ℂ)) (upperRightHom 1 *
      MonoidHom.id (GL (Fin 2) ℝ) (Matrix.isUnit_exp ((t : ℝ) • eOneOne)).unit)) =
      fun _ => 1 := by
    funext t
    simp [entry, Units.val_mul, exp_smul_eOneOne, Matrix.mul_apply, Fin.sum_univ_two, upperRightHom]
  simp only [lieDerivative, RCLike.ofReal_real_eq_id, id, h, deriv_const]

/-- With `φ(g) = g₁₁`, `ρ(X)φ(1) = d/dt eᵗ|₀ = 1`. Catches differentiating at the wrong point.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem lieDerivative_entry00_one :
    lieDerivative (MonoidHom.id (GL (Fin 2) ℝ)) eOneOne (entry 0 0 fun x : ℝ => (x : ℂ)) 1 = 1 := by
  have h : (fun t : ℝ => entry 0 0 (fun x : ℝ => (x : ℂ)) (1 *
      MonoidHom.id (GL (Fin 2) ℝ) (Matrix.isUnit_exp ((t : ℝ) • eOneOne)).unit)) =
      fun t => ((Real.exp t : ℝ) : ℂ) := by
    funext t
    simp [entry, exp_smul_eOneOne]
  simp only [lieDerivative, RCLike.ofReal_real_eq_id, id]
  rw [h, (Real.hasDerivAt_exp 0).ofReal_comp.deriv, Real.exp_zero, Complex.ofReal_one]

instance : IsEmpty ((∅ : Finset Unit) : Set Unit) := ⟨fun x => by simpa using x.2⟩

/-- `H_∅ = ℂ` (the empty tensor product), even when `H_v = ℂ²`. Catches a tensor product over
the wrong index set (`Sᶜ`, all places). Catalogue:
nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem heckeAlgebraAt_empty :
    Nonempty (HeckeAlgebraAt (fun _ : Unit => ℂ × ℂ) (∅ : Finset Unit) ≃ₗ[ℂ] ℂ) :=
  ⟨PiTensorProduct.isEmptyEquiv _⟩

section ExtendTuple

variable {V : Type*} {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (ε v))]

/-- The extended tuple keeps `x_v` at `v ∈ S`. Catches an extension that overwrites `S` by `ε`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem extendTuple_apply_of_mem (S : Finset V) (x : ∀ v : (S : Set V), H v) {v : V}
    (hv : v ∈ S) : (extendTuple ε S x).1 v = x ⟨v, hv⟩ :=
  dif_pos hv

/-- The extended tuple is `ε_v` off `S`. Catches `0` (or `x` at a default place) off `S`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem extendTuple_apply_of_notMem (S : Finset V) (x : ∀ v : (S : Set V), H v) {v : V}
    (hv : v ∉ S) : (extendTuple ε S x).1 v = ε v :=
  dif_neg hv

/-- `H_S → H` sends `⊗_{v ∈ S} x_v` to `⊗ x_v` with `x_v = ε_v` off `S`. Catches an inclusion that
is not the pure tensor of the extended tuple.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem heckeAlgebraAtToGlobal_tprod (S : Finset V) (x : ∀ v : (S : Set V), H v) :
    heckeAlgebraAtToGlobal ε S (PiTensorProduct.tprod ℂ x) =
      RestrictedTensorProduct.tprod ℂ ε (extendTuple ε S x) := by
  rw [heckeAlgebraAtToGlobal, PiTensorProduct.lift.tprod]
  rfl

end ExtendTuple

section ActAt

variable {V : Type*} {H : V → Type*} [∀ v, AddCommMonoid (H v)] [∀ v, Module ℂ (H v)]

/-- The places of `S` in `S.toList` order, as elements of `S`. -/
def placeList (S : Finset V) : List (S : Set V) :=
  S.toList.pmap (fun v hv => ⟨v, hv⟩) fun _ hv => Finset.mem_toList.1 hv

theorem placeList_nodup (S : Finset V) : (placeList S).Nodup :=
  (Finset.nodup_toList S).pmap fun _ _ _ _ h => congrArg Subtype.val h

theorem mem_placeList (S : Finset V) (v : (S : Set V)) : v ∈ placeList S :=
  List.mem_pmap.2 ⟨v, Finset.mem_toList.2 v.2, rfl⟩

theorem placeList_map (S : Finset V) : (placeList S).map Subtype.val = S.toList := by
  simp [placeList, List.map_pmap]

open Classical in
/-- `⊗_{v ∈ S} x_v ↦ ∏_{v ∈ S} L_v(x_v)` (in `S.toList` order), for local operators `L_v`. -/
def prodActAt {E : Type*} [Semiring E] [Algebra ℂ E] (L : ∀ v, H v →ₗ[ℂ] E) (S : Finset V) :
    (⨂[ℂ] v : (S : Set V), H v) →ₗ[ℂ] E :=
  PiTensorProduct.lift (((MultilinearMap.mkPiAlgebraFin ℂ (placeList S).length E).domDomCongr
    ((placeList_nodup S).getEquivOfForallMemList _ (mem_placeList S))).compLinearMap
      fun v => L v)

theorem prodActAt_tprod {E : Type*} [Semiring E] [Algebra ℂ E] (L : ∀ v, H v →ₗ[ℂ] E)
    (S : Finset V) (x : ∀ v, H v) :
    prodActAt L S (PiTensorProduct.tprod ℂ fun v : (S : Set V) => x v) =
      (S.toList.map fun v => L v (x v)).prod := by
  rw [prodActAt, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply, ← placeList_map,
    List.map_map]
  congr 1
  conv_rhs => rw [← List.ofFn_get (placeList S)]
  rw [List.map_ofFn]
  rfl

theorem list_prod_apply {M : Type*} [AddCommMonoid M] [Module ℂ M] (l : List (Module.End ℂ M))
    (φ : M) : l.prod φ = (l.map fun T : Module.End ℂ M => ⇑T).foldr (· ∘ ·) id φ := by
  induction l with
  | nil => rfl
  | cons T l ih => rw [List.prod_cons, Module.End.mul_apply, ih]; rfl

/-- `prodActAt` satisfies the law of `HeckeAction.actAt` when each `L_v` is the local action. -/
theorem prodActAt_tprod_apply {A : Type*} [CommRing A] [TopologicalSpace A] {Gv : V → Type*}
    [∀ v, Group (Gv v)] [∀ v, MeasurableSpace (Gv v)] (ι : ∀ v, Gv v →* GL (Fin 2) A)
    (μ : ∀ v, Measure (Gv v)) (d : ∀ v, H v →ₗ[ℂ] Gv v → ℂ)
    (L : ∀ v, H v →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ))
    (hL : ∀ v p ψ, L v p ψ = localHeckeAction (ι v) (μ v) (d v p) ψ) (S : Finset V)
    (x : ∀ v, H v) (φ : GL (Fin 2) A → ℂ) :
    prodActAt L S (PiTensorProduct.tprod ℂ fun v : (S : Set V) => x v) φ =
      (S.toList.map fun v => localHeckeAction (ι v) (μ v) (d v (x v))).foldr (· ∘ ·) id φ := by
  rw [prodActAt_tprod, list_prod_apply, List.map_map]
  have h : (fun T : Module.End ℂ (GL (Fin 2) A → ℂ) => ⇑T) ∘ (fun v => L v (x v)) =
      fun v => localHeckeAction (ι v) (μ v) (d v (x v)) :=
    funext fun v => funext fun ψ => hL v (x v) ψ
  rw [h]

end ActAt

/-- The augmentation `⊗x_v ↦ x_{()}` of `H = ⊗_{ε} ℂ` (one place). -/
def augmentation : GlobalHeckeAlgebra (fun _ : Unit => ℂ) oneε →ₗ[ℂ] ℂ :=
  RestrictedTensorProduct.lift ⟨fun x => x.1 (), fun x y z μ a b _ hμ => by cases μ; exact hμ⟩

private theorem augmentation_tprod (x : RestrictedTensorProduct.Tuple oneε) :
    augmentation (RestrictedTensorProduct.tprod ℂ oneε x) = x.1 () :=
  RestrictedTensorProduct.lift_tprod _ _

private theorem augmentation_mul (a b : GlobalHeckeAlgebra (fun _ : Unit => ℂ) oneε) :
    augmentation (a * b) = augmentation a * augmentation b := by
  have h : (RestrictedTensorProduct.lmul ℂ oneε).compr₂ augmentation =
      (LinearMap.mul ℂ ℂ).compl₁₂ augmentation augmentation :=
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
      change augmentation (RestrictedTensorProduct.lmul ℂ oneε
        (RestrictedTensorProduct.tprod ℂ oneε x) (RestrictedTensorProduct.tprod ℂ oneε y)) =
          augmentation (RestrictedTensorProduct.tprod ℂ oneε x) *
            augmentation (RestrictedTensorProduct.tprod ℂ oneε y)
      simp only [RestrictedTensorProduct.lmul, RestrictedTensorProduct.map₂,
        RestrictedTensorProduct.map₂Aux, RestrictedTensorProduct.lift_tprod,
        RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply', augmentation_tprod]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

/-- `K_v = ι_v⁻¹(1)` is all of the one-point `G_v`. -/
private theorem comap_bot_one (A : Type*) [CommRing A] [TopologicalSpace A] :
    ((⊥ : Subgroup (GL (Fin 2) A)).comap (1 : Unit →* GL (Fin 2) A) : Set Unit) = Set.univ :=
  Set.eq_univ_of_forall fun _ => Subgroup.mem_comap.2 (Subgroup.one_mem _)

/-- One place, `G_v` a point, `H_v = ℂ`, `ε_v = 1`, `K = 1`, `μ_v = δ`, density `c ↦ c`, so
`ρ(f) = χ(f)` for the augmentation `χ`: the degenerate inhabitant of `HeckeAction`. -/
def trivialHeckeAction (A : Type*) [CommRing A] [TopologicalSpace A] [T1Space (GL (Fin 2) A)] :
    HeckeAction A (fun _ : Unit => ℂ) oneε ⊥ (fun _ => Unit) where
  ι _ := 1
  ι_comm v w h := (h (Subsingleton.elim v w)).elim
  closure_iSup_map := by
    have : (⨆ v : Unit, ((⊥ : Subgroup (GL (Fin 2) A)).comap (1 : Unit →* GL (Fin 2) A)).map
        (1 : Unit →* GL (Fin 2) A)) =
        ⊥ := eq_bot_iff.2 (iSup_le fun _ => by
          rintro _ ⟨x, -, rfl⟩; exact Subgroup.one_mem _)
    rw [this, Subgroup.coe_bot, closure_singleton]
  eventually_mem_nhds _ _ := by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot
  μ _ := Measure.dirac ()
  integral_mul_left _ _ _ _ := rfl
  measure_ne_zero _ := by simp only [comap_bot_one, measure_univ, ne_eq, one_ne_zero,
    not_false_eq_true]
  measure_ne_top _ := by simp only [comap_bot_one, measure_univ, ne_eq, ENNReal.one_ne_top,
    not_false_eq_true]
  density _ := LinearMap.pi fun _ => LinearMap.id
  density_ε _ := by
    funext h
    simp
  density_mem_translationFinite _ _ := show FiniteDimensional ℂ _ from inferInstance
  act := augmentation.smulRight LinearMap.id
  act_tprod x S hS φ _ _ := by
    have hloc : ∀ c : ℂ, localHeckeAction (1 : Unit →* GL (Fin 2) A) (Measure.dirac ())
        (fun _ => c) φ = c • φ := fun c => funext fun g => by
      simp [localHeckeAction, mul_comm]
    rw [LinearMap.smulRight_apply, augmentation_tprod]
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Function.comp_apply, id]
      exact (hloc (x.1 ())).symm
    · rw [hS () h, show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp
  act_mul f f' φ _ := by
    simp only [LinearMap.smulRight_apply, augmentation_mul, LinearMap.smul_apply,
      LinearMap.id_apply, mul_smul]
  actAt := prodActAt fun _ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight LinearMap.id
  actAt_tprod S x φ _ := prodActAt_tprod_apply _ _ _ _ (fun _ c ψ => funext fun g => by
    simp [localHeckeAction, mul_comm]) S x φ

/-- `HeckeAction` is inhabited: its law and its ties to `K` are consistent. Catches an
unsatisfiable law. Catalogue: nt-con-space-of-automorphic-forms. -/
theorem heckeAction_nonempty :
    Nonempty (HeckeAction ℝ (fun _ : Unit => ℂ) oneε ⊥ (fun _ => Unit)) :=
  ⟨trivialHeckeAction ℝ⟩

/-- The law and the normalisation of `ε_v` pin `ρ` at one place with `G_v` a point, whatever `μ` and
density: `ρ(⊗x_v)φ = x_{()} φ` for continuous `φ`. Catches a `HeckeAction` whose `act` is
unconstrained, or whose `ε_v` is not the normalised measure of `K_v`.
Catalogue: nt-con-space-of-automorphic-forms. -/
theorem act_tprod_eq_smul (ρ : HeckeAction ℝ (fun _ : Unit => ℂ) oneε ⊥ (fun _ => Unit))
    (x : RestrictedTensorProduct.Tuple oneε) (φ : GL (Fin 2) ℝ → ℂ) (hφ : Continuous φ) :
    ρ.act (RestrictedTensorProduct.tprod ℂ _ x) φ = x.1 () • φ := by
  rw [ρ.act_tprod x {()} (by simp) φ hφ (by simp)]
  have hK : ((⊥ : Subgroup (GL (Fin 2) ℝ)).comap (ρ.ι ()) : Set Unit) = Set.univ :=
    Set.eq_univ_of_forall fun u => Subgroup.mem_comap.2 (by
      rw [show u = 1 from rfl, map_one]; exact Subgroup.one_mem _)
  have hd : ρ.density () (x.1 ()) = fun _ => x.1 () * ((ρ.μ () Set.univ).toReal : ℂ)⁻¹ := by
    rw [show x.1 () = x.1 () • oneε () by simp [oneε], map_smul, ρ.density_ε, hK]
    funext h
    simp
  have hr : ((ρ.μ () Set.univ).toReal : ℂ) ≠ 0 := by
    have h0 := ρ.measure_ne_zero (); have h1 := ρ.measure_ne_top ()
    rw [hK] at h0 h1
    exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h0, h1⟩)
  funext g
  simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Function.comp_apply, id, localHeckeAction, hd, integral_unique,
    Measure.real, Pi.smul_apply, smul_eq_mul]
  rw [show (default : Unit) = 1 from rfl, map_one, mul_one, Complex.real_smul]
  field_simp

/-- For the trivial action `ρ(⊗_{v∈{()}} c)φ = c φ` on continuous `φ`. Catches an `H_S`-action
that does not put `x_v` at `v ∈ S`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem actAt_tprod_singleton (c : ℂ) (φ : GL (Fin 2) ℝ → ℂ) (hφ : Continuous φ) :
    (trivialHeckeAction ℝ).actAt {()} (PiTensorProduct.tprod ℂ fun _ => c) φ = c • φ := by
  rw [(trivialHeckeAction ℝ).actAt_tprod {()} (fun _ => c) φ hφ]
  funext g
  simp [trivialHeckeAction, localHeckeAction, mul_comm]

section Enveloping

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The augmentation `A_v → ℂ` (`𝔤_v ↦ 0`), through `UniversalEnvelopingAlgebra.lift`. -/
def archAugmentation : ∀ b, ArchEnvelopingAlgebra b →ₐ[ℂ] ℂ
  | true => UniversalEnvelopingAlgebra.lift ℂ (0 : Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ ℂ)
  | false => UniversalEnvelopingAlgebra.lift ℂ (0 : ℂ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℂ →ₗ⁅ℂ⁆ ℂ)

/-- The augmentation kills `𝔤_v`. -/
theorem archAugmentation_archEnvelopingι :
    ∀ b X, archAugmentation b (archEnvelopingι b X) = 0
  | true, _ => by
    simp only [archAugmentation, archEnvelopingι]
    erw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  | false, _ => by
    simp only [archAugmentation, archEnvelopingι]
    erw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl

/-- `ρ(X)φ = 0` through the trivial `ι = 1`. -/
theorem lieDerivative_one {𝕜 A : Type*} [RCLike 𝕜] [CommRing A]
    (X : Matrix (Fin 2) (Fin 2) 𝕜) (φ : GL (Fin 2) A → ℂ) :
    lieDerivative (1 : GL (Fin 2) 𝕜 →* GL (Fin 2) A) X φ = 0 := by
  funext g
  simp only [lieDerivative, MonoidHom.one_apply, mul_one, deriv_const, Pi.zero_apply]

variable {A : Type*} [CommRing A]

/-- `A_v` acting through the augmentation, `ι = 1`: the degenerate inhabitant of
`ArchEnvelopingAction`. -/
def trivialArchEnvelopingAction (b : Bool) : ArchEnvelopingAction (A := A) b 1 where
  act := (Algebra.ofId ℂ _).comp (archAugmentation b)
  act_ι X φ _ := by
    rw [AlgHom.comp_apply, archAugmentation_archEnvelopingι, map_zero, LinearMap.zero_apply,
      lieDerivative_one]

/-- The degenerate inhabitant of `EnvelopingAction`: every `ι_v = 1`, `A_v` acting through the
augmentation, `A_S` through `prodActAt`. -/
def trivialEnvelopingAction {V : Type*} (isReal : V → Bool) :
    EnvelopingAction (A := A) isReal fun _ => 1 where
  toArch v := trivialArchEnvelopingAction (isReal v)
  actAt := prodActAt fun v => (trivialArchEnvelopingAction (A := A) (isReal v)).act.toLinearMap
  actAt_tprod S x := prodActAt_tprod _ S x

/-- `ArchEnvelopingAction` is inhabited (degenerately) at either kind of place.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem archEnvelopingAction_nonempty (b : Bool) :
    Nonempty (ArchEnvelopingAction (A := ℝ) b 1) :=
  ⟨trivialArchEnvelopingAction b⟩

/-- `EnvelopingAction` is inhabited (degenerately), one real and one complex place.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem envelopingAction_nonempty :
    Nonempty (EnvelopingAction (A := ℝ) (id : Bool → Bool) fun _ => 1) :=
  ⟨trivialEnvelopingAction _⟩

/-- `A_∅ = ℂ` (the empty tensor product), at real places. Catches `A_S` over the wrong index set
(`Sᶜ`, all places).
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem envelopingAlgebraAt_empty :
    Nonempty (EnvelopingAlgebraAt (fun _ : Unit => true) (∅ : Finset Unit) ≃ₗ[ℂ] ℂ) :=
  ⟨PiTensorProduct.isEmptyEquiv _⟩

/-- `ρ(X)c = 0` on constants, at either kind of place and for every `ι`: the law `ρ(X) =
lieDerivative` on the smooth function `c`. Catches a law with the derivative dropped.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem archEnvelopingAction_act_const {b : Bool}
    {ι : GL (Fin 2) (ArchCompletion b) →* GL (Fin 2) A} (ρ : ArchEnvelopingAction b ι)
    (X : Matrix (Fin 2) (Fin 2) (ArchCompletion b)) (c : ℂ) :
    ρ.act (archEnvelopingι b X) (fun _ => c) = 0 := by
  rw [ρ.act_ι X _ fun _ => contDiff_const]
  funext g
  simp only [lieDerivative, deriv_const, Pi.zero_apply]

/-- The entries of `exp Y` are smooth in `Y ∈ 𝔤𝔩(2, ℝ)` (the exponential is analytic). -/
theorem contDiff_exp_of_apply (i j : Fin 2) :
    ContDiff ℝ ∞ fun Y : Fin 2 → Fin 2 → ℝ => NormedSpace.exp (Matrix.of Y) i j := by
  open scoped Matrix.Norms.Operator in
  have he : ContDiff ℝ ∞
      (NormedSpace.exp : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ) :=
    AnalyticOnNhd.contDiff fun x _ => NormedSpace.analyticAt_exp_of_mem_ball (𝕂 := ℝ)
      (𝔸 := Matrix (Fin 2) (Fin 2) ℝ) x
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin 2) (Fin 2) ℝ)).symm ▸
        edist_lt_top _ _)
  open scoped Matrix.Norms.Operator in
  have hof : ContDiff ℝ ∞ fun Y : Fin 2 → Fin 2 → ℝ => (Matrix.of Y : Matrix (Fin 2) (Fin 2) ℝ) :=
    (LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℝ).toLinearMap :
      (Fin 2 → Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)).contDiff
  open scoped Matrix.Norms.Operator in
  have hent : ContDiff ℝ ∞ fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j :
      Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ)).contDiff
  exact hent.comp (he.comp hof)

/-- At a real place (`A = ℝ`, `ι = id`), `ρ(E₁₁)φ(1) = 1` for `φ(g) = g₁₁`: the law applies to
the smooth `φ` and `d/dt eᵗ|₀ = 1`. Catches a sign or scaling error in `X ↦ ρ(X)`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem archEnvelopingAction_act_eOneOne_entry00
    (ρ : ArchEnvelopingAction (A := ℝ) true (MonoidHom.id (GL (Fin 2) ℝ))) :
    ρ.act (archEnvelopingι true eOneOne) (entry 0 0 fun x : ℝ => (x : ℂ)) 1 = 1 := by
  have hs : ∀ g : GL (Fin 2) ℝ, ContDiff ℝ ∞ fun Y : Fin 2 → Fin 2 → ℝ =>
      entry 0 0 (fun x : ℝ => (x : ℂ))
        (g * MonoidHom.id (GL (Fin 2) ℝ) (Matrix.isUnit_exp (Matrix.of Y)).unit) := by
    intro g
    have h : (fun Y : Fin 2 → Fin 2 → ℝ => entry 0 0 (fun x : ℝ => (x : ℂ))
        (g * MonoidHom.id (GL (Fin 2) ℝ) (Matrix.isUnit_exp (Matrix.of Y)).unit)) =
        fun Y => (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * NormedSpace.exp (Matrix.of Y) 0 0 +
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * NormedSpace.exp (Matrix.of Y) 1 0 : ℝ) : ℂ) := by
      funext Y
      simp [entry, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_exp_of_apply 0 0)).add
      (contDiff_const.mul (contDiff_exp_of_apply 1 0)))
  rw [ρ.act_ι eOneOne _ hs]
  exact lieDerivative_entry00_one

/-- `A_{{v}}` acts on `⊗ x` by `ρ_v(x_v)`. Catches an `A_S`-action that does not put `x_v` at
`v ∈ S`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem envelopingAction_actAt_singleton {V : Type*} {isReal : V → Bool}
    {ι : ∀ v, GL (Fin 2) (ArchCompletion (isReal v)) →* GL (Fin 2) A}
    (ρ : EnvelopingAction isReal ι) (v : V) (x : ∀ w, ArchEnvelopingAlgebra (isReal w)) :
    ρ.actAt {v} (PiTensorProduct.tprod ℂ fun w : (({v} : Finset V) : Set V) => x w) =
      (ρ.toArch v).act (x v) := by
  rw [ρ.actAt_tprod, Finset.toList_singleton, List.map_singleton, List.prod_singleton]

end Enveloping

/-- Every local element is ⸢elementary⸣ (the weakest `P`). -/
def allP : ∀ v : Unit, (fun _ : Unit => ℂ) v → Prop := fun _ _ => True

/-- The constant `1` is automorphic for the trivial action, over any `A ⊇ ℚ` and idèle norm. -/
private theorem isAutomorphicForm_one_of (A : Type*) [CommRing A] [TopologicalSpace A]
    [T1Space (GL (Fin 2) A)] [Algebra ℚ A] (absI : Aˣ →* ℝ≥0) :
    IsAutomorphicForm absI ℚ ⊥ allP (trivialHeckeAction A) fun _ => (1 : ℂ) where
  continuous := continuous_const
  map_rational_mul _ _ := rfl
  kFinite := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton fun _ => (1 : ℂ)).subset
    (by rintro _ ⟨t, -, rfl⟩; rfl))
  finiteDimensional_hecke ξ _ := Submodule.finiteDimensional_of_le (Submodule.span_le.2
    (by rintro _ ⟨f, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨augmentation (ξ * f), rfl⟩) :
      _ ≤ Submodule.span ℂ {fun _ : GL (Fin 2) A => (1 : ℂ)})
  slowlyIncreasing _ _ _ _ _ := ⟨0, 1, fun _ _ _ _ => by
    simp only [norm_one, Real.rpow_zero, mul_one, le_refl]⟩

/-- The constant `1` is an automorphic form (`F = ℚ`, `A = ℝ`, `K = 1`). Catches conditions that
exclude constants. Catalogue: nt-def-automorphic-form-3. -/
theorem isAutomorphicForm_one :
    IsAutomorphicForm absR ℚ ⊥ allP (trivialHeckeAction ℝ) fun _ => (1 : ℂ) :=
  isAutomorphicForm_one_of ℝ absR

/-- `g ↦ g₁₁` is not an automorphic form: it is not left `GL(2, ℚ)`-invariant (it satisfies every
other condition). Catches dropped `G_F`-invariance. Catalogue: nt-def-automorphic-form-3. -/
theorem not_isAutomorphicForm_entry00 :
    ¬ IsAutomorphicForm absR ℚ ⊥ allP (trivialHeckeAction ℝ) (entry 0 0 fun x : ℝ => (x : ℂ)) := by
  intro h
  have := h.map_rational_mul (diagLeftUnit (Units.mk0 (2 : ℚ) two_ne_zero)) 1
  simp only [entry, mul_one, Matrix.GeneralLinearGroup.map_apply, diagLeftUnit_apply_zero_zero,
    Units.val_mk0, Units.val_one, Matrix.one_apply_eq] at this
  norm_num at this

section General

variable {A : Type*} [CommRing A] [TopologicalSpace A] {V : Type*} {H : V → Type*}
  [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)] [∀ v, IsScalarTower ℂ (H v) (H v)]
  [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (ε v))] {F : Type*} [Field F] [Algebra F A]
  {K : Subgroup (GL (Fin 2) A)} {P : ∀ v, H v → Prop} {Gv : V → Type*} [∀ v, Group (Gv v)]
  [∀ v, MeasurableSpace (Gv v)] {ρ : HeckeAction A H ε K Gv} {φ : GL (Fin 2) A → ℂ}

/-- Over a field `F` that is not a number field, (iii) is not imposed, so the idèle norm does not
matter. Catches (iii) imposed for every `F` or for the wrong `F`. Catalogue:
nt-def-automorphic-form-3. -/
theorem isAutomorphicForm_iff_of_not_numberField (absI absI' : Aˣ →* ℝ≥0)
    (hF : ¬ NumberField F) :
    IsAutomorphicForm absI F K P ρ φ ↔ IsAutomorphicForm absI' F K P ρ φ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, fun hN => (hF hN).elim⟩,
    fun h => ⟨h.1, h.2, h.3, h.4, fun hN => (hF hN).elim⟩⟩

/-- Over a number field an automorphic form is slowly increasing. Catches a dropped (iii).
Catalogue: nt-def-automorphic-form-3. -/
theorem mem_slowlyIncreasing_of_isAutomorphicForm (absI : Aˣ →* ℝ≥0) [NumberField F]
    (h : IsAutomorphicForm absI F K P ρ φ) : φ ∈ slowlyIncreasing absI :=
  h.slowlyIncreasing inferInstance

end General

/-- The constants lie in `A`. Catalogue: nt-con-space-of-automorphic-forms. -/
theorem one_mem_automorphicForms :
    (fun _ => (1 : ℂ)) ∈ automorphicForms absR ℚ ⊥ allP (trivialHeckeAction ℝ) :=
  isAutomorphicForm_one

/-- `A` is a proper subspace. Catches a carrier of all functions.
Catalogue: nt-con-space-of-automorphic-forms. -/
theorem automorphicForms_ne_top : automorphicForms absR ℚ ⊥ allP (trivialHeckeAction ℝ) ≠ ⊤ :=
  fun h => not_isAutomorphicForm_entry00 (show _ ∈ automorphicForms _ _ _ _ _ from h ▸ trivial)

/-- `F\A` for `F = A = ℚ`. -/
abbrev QQ : Type := ℚ ⧸ (algebraMap ℚ ℚ).range.toAddSubgroup

/-- The constant `1` is not cuspidal. Catches "the constant term converges" without vanishing.
Catalogue: nt-def-cuspidal-condition. -/
theorem one_not_mem_cuspidal : (fun _ => (1 : ℂ)) ∉ cuspidal ℚ (Measure.dirac (0 : QQ)) := by
  intro h
  have := (h 1).2
  simp at this

/-- `g ↦ g₁₁ - 1` vanishes at `g = 1` but its constant term at `g = diag(2, 1)` is `1`. Catches
the vanishing asked only at `g = 1`. Catalogue: nt-def-cuspidal-condition. -/
theorem entry00_sub_one_not_mem_cuspidal :
    (fun g => entry 0 0 (fun x : ℚ => (x : ℂ)) g - 1) ∉ cuspidal ℚ (Measure.dirac (0 : QQ)) := by
  intro h
  have := (h (diagLeftUnit (Units.mk0 (2 : ℚ) two_ne_zero))).2
  simp [entry, diagLeftUnit, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- Degenerate case: with `dx = 0` every function is cuspidal. Catches a condition that is not
the constant term (e.g. `φ = 0`). Catalogue: nt-def-cuspidal-condition. -/
theorem cuspidal_zero_measure : cuspidal ℚ (0 : Measure QQ) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => ⟨integrable_zero_measure, by simp⟩

/-- Positive membership: with `dx = 0` every function is cuspidal, so the automorphic form `1` is a
cusp form. Catches an empty (`⊥`) `A₀`. Catalogue: nt-def-cusp-form-4. -/
theorem one_mem_cuspForms_zero_measure :
    (fun _ => (1 : ℂ)) ∈ cuspForms (1 : ℚˣ →* ℝ≥0) ℚ ⊥ allP (trivialHeckeAction ℚ)
      (0 : Measure QQ) :=
  Submodule.mem_inf.2 ⟨isAutomorphicForm_one_of ℚ 1, cuspidal_zero_measure ▸ Submodule.mem_top⟩

/-- `A₀ ⊆ A`. Catalogue: nt-def-cusp-form-4. -/
theorem cuspForms_le_automorphicForms :
    cuspForms absR ℚ ⊥ allP (trivialHeckeAction ℝ) (Measure.dirac 0) ≤
      automorphicForms absR ℚ ⊥ allP (trivialHeckeAction ℝ) :=
  inf_le_left

/-- The constant `1` is an automorphic form on `GL(2, ℚ)` but not a cusp form. Catches `A₀`
without the cuspidal condition. Catalogue: nt-def-cusp-form-4. -/
theorem one_not_mem_cuspForms :
    (fun _ => (1 : ℂ)) ∉ cuspForms (1 : ℚˣ →* ℝ≥0) ℚ ⊥ allP (trivialHeckeAction ℚ)
      (Measure.dirac (0 : QQ)) :=
  fun h => one_not_mem_cuspidal h.2

/-- A representation on a zero space is never a constituent. Catches a dropped `W ≠ 0`.
Catalogue: nt-def-constituent-of-a-representation. -/
theorem not_isConstituent_of_subsingleton (L : Submodule ℂ (GL (Fin 2) ℝ → ℂ)) {W : Type*}
    [AddCommGroup W] [Module ℂ W] [Subsingleton W]
    (π : GlobalHeckeAlgebra (fun _ : Unit => ℂ) oneε →ₙₐ[ℂ] Module.End ℂ W) :
    ¬ IsConstituent allP (trivialHeckeAction ℝ) (fun _ => ⊤) ∅ L π := fun h =>
  (h.2.1.exists_pair_ne).elim fun a ⟨b, hab⟩ => hab (Subsingleton.elim a b)

/-- The zero space has no constituents. Catches a subquotient not taken inside `L`, or `W = 0`.
Catalogue: nt-def-constituent-of-a-representation. -/
theorem not_isConstituent_bot {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : GlobalHeckeAlgebra (fun _ : Unit => ℂ) oneε →ₙₐ[ℂ] Module.End ℂ W) :
    ¬ IsConstituent allP (trivialHeckeAction ℝ) (fun _ => ⊤) ∅ ⊥ π := by
  rintro ⟨-, hW, -, U, U', hU, -, hUL, -, e, -⟩
  have hU0 : ∀ u : U, u = 0 := fun u => Subtype.ext ((Submodule.mem_bot ℂ).1 (hUL u.2))
  have hw : ∀ w : W, w = 0 := fun w => e.injective (by
    obtain ⟨u, hu⟩ := (U'.comap U.subtype).mkQ_surjective (e w)
    rw [← hu, hU0 u, map_zero, map_zero])
  obtain ⟨a, b, hab⟩ := hW.exists_pair_ne
  exact hab ((hw a).trans (hw b).symm)

/-- The augmentation representation `π(f) = χ(f)` of `H` on `W = ℂ`. -/
def augmentationRep : GlobalHeckeAlgebra (fun _ : Unit => ℂ) oneε →ₙₐ[ℂ] Module.End ℂ ℂ where
  toFun f := augmentation f • LinearMap.id
  map_smul' c f := by simp only [map_smul, smul_eq_mul, mul_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero, zero_smul]
  map_add' f g := by simp only [map_add, add_smul]
  map_mul' f g := LinearMap.ext_ring (by
    simp only [augmentation_mul, LinearMap.smul_apply, LinearMap.id_apply, Module.End.mul_apply,
      smul_eq_mul, mul_one])

/-- The constant `1` spans a one-dimensional space. -/
private theorem constOne_ne_zero : (fun _ : GL (Fin 2) ℝ => (1 : ℂ)) ≠ 0 :=
  fun h => one_ne_zero (congrFun h 1)

/-- Positive instance: the augmentation character of `H` (the trivial representation) is a
constituent of `A`, with `U = ℂ·1` and `U' = 0`. Catches a vacuous (constant-`False`) definition.
Catalogue: nt-def-constituent-of-a-representation. -/
theorem isConstituent_augmentationRep :
    IsConstituent allP (trivialHeckeAction ℝ) (fun _ => ⊤) ∅
      (automorphicForms absR ℚ ⊥ allP (trivialHeckeAction ℝ)) augmentationRep := by
  let one : RestrictedTensorProduct.Tuple oneε := ⟨oneε, Filter.Eventually.of_forall fun _ => rfl⟩
  have hone : augmentation (RestrictedTensorProduct.tprod ℂ oneε one) = 1 := augmentation_tprod one
  let U := ℂ ∙ (fun _ : GL (Fin 2) ℝ => (1 : ℂ))
  have hbot : (⊥ : Submodule ℂ (GL (Fin 2) ℝ → ℂ)).comap U.subtype = ⊥ := by
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  let e : ℂ ≃ₗ[ℂ] U ⧸ (⊥ : Submodule ℂ (GL (Fin 2) ℝ → ℂ)).comap U.subtype :=
    (LinearEquiv.toSpanNonzeroSingleton ℂ _ _ constOne_ne_zero).trans
      (Submodule.quotEquivOfEqBot _ hbot).symm
  refine ⟨⟨fun w => Submodule.subset_span ⟨_, Submodule.subset_span ⟨one, fun _ => trivial, rfl⟩,
      w, ?_⟩, fun _ _ => inferInstance, fun v₀ hv => absurd hv (Set.notMem_empty v₀)⟩,
    inferInstance, fun W _ => Ideal.eq_bot_or_top W, U, ⊥,
    fun f φ hφ => Submodule.smul_mem U (augmentation f) hφ, bot_le,
    Submodule.span_le.2 (Set.singleton_subset_iff.2 one_mem_automorphicForms),
    fun f φ hφ => by rw [(Submodule.mem_bot ℂ).1 hφ, map_zero]; exact zero_mem _, e,
    fun f φ => ?_⟩
  · change augmentation _ • w = w
    rw [hone, one_smul]
  · have : (⟨(trivialHeckeAction ℝ).act f φ, Submodule.smul_mem U (augmentation f) φ.2⟩ : U) =
        augmentation f • φ := rfl
    rw [this, Submodule.Quotient.mk_smul, map_smul]
    rfl

section SignModel

open Matrix RestrictedTensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

/-- The discrete σ-algebra on the sign group `ℤˣ`. -/
abbrev signMeasurableSpace : MeasurableSpace ℤˣ := ⊤

attribute [local instance] signMeasurableSpace

/-- The sign group is a discrete measurable space. -/
theorem signDiscreteMeasurableSpace : DiscreteMeasurableSpace ℤˣ := ⟨fun _ => trivial⟩

attribute [local instance] signDiscreteMeasurableSpace

/-- A sum over `ℤˣ` is the sum of its values at `1` and `-1`. -/
theorem sum_units_int {M : Type*} [AddCommMonoid M] (F : ℤˣ → M) :
    ∑ u, F u = F 1 + F (-1) :=
  Finset.sum_pair (by decide)

/-- The local Hecke algebra `ℂ[±1] ≅ ℂ × ℂ` at each of the two places. -/
abbrev signHecke : Fin 2 → Type := fun _ => ℂ × ℂ

/-- `ε_v = (1, 0)`, the normalised measure of `K_v = ±1`. -/
abbrev signUnit : ∀ v, signHecke v := fun _ => (1, 0)

/-- `ε_v` is idempotent at every place. -/
theorem factSignUnit : Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (signUnit v)) :=
  ⟨Filter.Eventually.of_forall fun _ => Prod.ext (mul_one 1) (mul_zero 0)⟩

attribute [local instance] factSignUnit

/-- The density `u ↦ (a + b u) / 2` of `(a, b) ∈ ℂ[±1]` against the counting measure. -/
def signDensity : (ℂ × ℂ) →ₗ[ℂ] ℤˣ → ℂ where
  toFun p u := (p.1 + p.2 * ((u : ℤ) : ℂ)) / 2
  map_add' p q := funext fun u => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c p := funext fun u => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Pi.smul_apply]; ring

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- `ι_v : ±1 → GL(2, A)`, `u ↦ diag(u, 1)` (`v = 0`) or `diag(1, u)` (`v = 1`). -/
def signEmb (v : Fin 2) : ℤˣ →* GL (Fin 2) A :=
  (Units.map (diagonalRingHom (Fin 2) A).toMonoidHom).comp
    ((MulEquiv.piUnits : (Fin 2 → A)ˣ ≃* (Fin 2 → Aˣ)).symm.toMonoidHom.comp
      ((MonoidHom.mulSingle (fun _ : Fin 2 => Aˣ) v).comp (Units.map (Int.castRingHom A))))

omit [TopologicalSpace A] in
/-- The images of `ι_v` and `ι_w` commute (both are diagonal). -/
theorem signEmb_comm (v w : Fin 2) (u u' : ℤˣ) :
    (signEmb v u : GL (Fin 2) A) * signEmb w u' = signEmb w u' * signEmb v u := by
  simp only [signEmb, MonoidHom.comp_apply]
  rw [← map_mul, mul_comm, map_mul]

omit [TopologicalSpace A] in
/-- `ι_v(-1)² = 1`. -/
theorem signEmb_neg_one_mul_self (v : Fin 2) :
    (signEmb v (-1) : GL (Fin 2) A) * signEmb v (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- `ρ(a, b)φ(g) = ((a + b) φ(g) + (a - b) φ(g ι_v(-1))) / 2`. -/
def localOp (v : Fin 2) : (ℂ × ℂ) →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ) where
  toFun p :=
    { toFun := fun φ g => ((p.1 + p.2) * φ g + (p.1 - p.2) * φ (g * signEmb v (-1))) / 2
      map_add' := fun φ ψ => funext fun g => by simp only [Pi.add_apply]; ring
      map_smul' := fun c φ => funext fun g => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' p q := LinearMap.ext fun φ => funext fun g => by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      Pi.add_apply]; ring
  map_smul' c p := LinearMap.ext fun φ => funext fun g => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      RingHom.id_apply, LinearMap.smul_apply, Pi.smul_apply]; ring

omit [TopologicalSpace A] in
theorem localOp_apply (v : Fin 2) (p : ℂ × ℂ) (φ : GL (Fin 2) A → ℂ) (g : GL (Fin 2) A) :
    localOp v p φ g = ((p.1 + p.2) * φ g + (p.1 - p.2) * φ (g * signEmb v (-1))) / 2 := rfl

omit [TopologicalSpace A] in
/-- The source's `ρ(f_v)φ(g) = ∫_{G_v} φ(g h) f_v(h) dh` is `localOp`. -/
theorem localHeckeAction_eq (v : Fin 2) (p : ℂ × ℂ) (φ : GL (Fin 2) A → ℂ) :
    localHeckeAction (signEmb v) Measure.count (signDensity p) φ = localOp v p φ := by
  funext g
  simp only [localHeckeAction, integral_count, sum_units_int, localOp_apply, signDensity,
    LinearMap.coe_mk, AddHom.coe_mk, map_one, mul_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  ring

omit [TopologicalSpace A] in
/-- `ρ` is multiplicative at each place. -/
theorem localOp_mul (v : Fin 2) (p q : ℂ × ℂ) :
    localOp (A := A) v (p * q) = localOp v p * localOp v q := by
  refine LinearMap.ext fun φ => funext fun g => ?_
  simp only [Module.End.mul_apply, localOp_apply, Prod.fst_mul, Prod.snd_mul, mul_assoc,
    signEmb_neg_one_mul_self, mul_one]
  ring

omit [TopologicalSpace A] in
/-- Local actions at two places commute. -/
theorem localOp_comm (v w : Fin 2) (p q : ℂ × ℂ) :
    localOp (A := A) v p * localOp w q = localOp w q * localOp v p := by
  refine LinearMap.ext fun φ => funext fun g => ?_
  simp only [Module.End.mul_apply, localOp_apply, mul_assoc, signEmb_comm v w (-1) (-1)]
  ring

omit [TopologicalSpace A] in
/-- `ρ(ε_v)` is idempotent on functions: `ρ(ε_v)ρ(x_w)φ = ρ(x_w)φ` when `ρ(ε_v)φ = φ`. -/
theorem localOp_signUnit_of_fixed (v w : Fin 2) (q : ℂ × ℂ) (φ : GL (Fin 2) A → ℂ)
    (h : localOp v (1, 0) φ = φ) : localOp v (1, 0) (localOp w q φ) = localOp w q φ := by
  change (localOp v (1, 0) * localOp w q : Module.End ℂ (GL (Fin 2) A → ℂ)) φ = _
  rw [localOp_comm, Module.End.mul_apply, h]

/-- `⊗x_v ↦ ρ(x_0) ρ(x_1)`, linear in each place. -/
def signActMultilinear :
    RestrictedMultilinearMap ℂ signUnit (Module.End ℂ (GL (Fin 2) A → ℂ)) where
  toFun x := localOp 0 (x.1 0) * localOp 1 (x.1 1)
  map_relation' x y z μ a b h hμ := by
    fin_cases μ
    · have h1 := h 1 (by decide)
      simp only [Fin.zero_eta] at hμ
      rw [hμ, ← h1.1, ← h1.2, map_add, map_smul, map_smul, add_mul, smul_mul_assoc,
        smul_mul_assoc]
    · have h0 := h 0 (by decide)
      simp only [Fin.mk_one] at hμ
      rw [hμ, ← h0.1, ← h0.2, map_add, map_smul, map_smul, mul_add, mul_smul_comm,
        mul_smul_comm]

omit [TopologicalSpace A] in
/-- The composite of the local actions over a list of places, in any order. -/
theorem foldr_localOp_perm {l l' : List (Fin 2)} (p : l.Perm l') (x : ∀ v, signHecke v) :
    (l.map fun v => ⇑(localOp (A := A) v (x v))).foldr (· ∘ ·) id =
      (l'.map fun v => ⇑(localOp (A := A) v (x v))).foldr (· ∘ ·) id := by
  rw [List.foldr_map, List.foldr_map]
  refine p.foldr_eq' (fun v _ w _ ψ => ?_) id
  funext φ
  exact LinearMap.congr_fun (localOp_comm w v (x w) (x v)) (ψ φ)

/-- The diagonal sign group `{diag(±1, ±1)}`, generated by the images of `ι_0`, `ι_1`. -/
def signGroup : Subgroup (GL (Fin 2) A) := ⨆ v, (signEmb (A := A) v).range

variable [IsTopologicalRing A]

variable (A) in
/-- `K`: the closure of the diagonal sign group (the group itself when `A` is Hausdorff). -/
def signCompact : Subgroup (GL (Fin 2) A) := (signGroup (A := A)).topologicalClosure

/-- `K_v = ι_v⁻¹(K)` is all of `G_v = ±1`. -/
theorem comap_signCompact (v : Fin 2) : (signCompact A).comap (signEmb v) = ⊤ :=
  eq_top_iff.2 fun u _ => Subgroup.le_topologicalClosure _
    (le_iSup (fun w => (signEmb (A := A) w).range) v ⟨u, rfl⟩)

theorem coe_comap_signCompact (v : Fin 2) :
    ((signCompact A).comap (signEmb v) : Set ℤˣ) = Set.univ := by
  rw [comap_signCompact, Subgroup.coe_top]

/-- `vol(K_v) = 2` for the counting measure. -/
theorem count_comap_signCompact (v : Fin 2) :
    (Measure.count ((signCompact A).comap (signEmb v) : Set ℤˣ)).toReal = 2 := by
  rw [coe_comap_signCompact, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_units_int]
  rfl

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- `(⊗x_v)(⊗y_v) = ⊗x_v y_v` is sent to `ρ(x_0 y_0) ρ(x_1 y_1) = ρ(⊗x_v) ρ(⊗y_v)`. -/
theorem lift_tprod_mul (x y : Tuple signUnit) :
    lift (signActMultilinear (A := A)) (tprod ℂ signUnit x * tprod ℂ signUnit y) =
      lift signActMultilinear (tprod ℂ signUnit x) *
        lift signActMultilinear (tprod ℂ signUnit y) := by
  change lift signActMultilinear (lmul ℂ signUnit (tprod ℂ signUnit x) (tprod ℂ signUnit y)) = _
  simp only [lmul, map₂, map₂Aux, lift_tprod, RestrictedMultilinearMap.coe_mk,
    LinearMap.mul_apply']
  change localOp 0 (x.1 0 * y.1 0) * localOp 1 (x.1 1 * y.1 1) =
    localOp 0 (x.1 0) * localOp 1 (x.1 1) * (localOp 0 (y.1 0) * localOp 1 (y.1 1))
  rw [localOp_mul, localOp_mul]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, localOp_comm 0 1, mul_assoc]

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- `ρ` is multiplicative on `ℂ[±1] ⊗ ℂ[±1]`. -/
theorem lift_mul (a b : GlobalHeckeAlgebra signHecke signUnit) :
    lift (signActMultilinear (A := A)) (a * b) =
      lift signActMultilinear a * lift signActMultilinear b := by
  have h : (lmul ℂ signUnit).compr₂ (lift (signActMultilinear (A := A))) =
      (LinearMap.mul ℂ _).compl₁₂ (lift signActMultilinear) (lift signActMultilinear) :=
    by
      refine Submodule.linearMap_qext (p := relations ℂ signUnit) (τ₁₂ := RingHom.id ℂ)
        (M₂ := GlobalHeckeAlgebra signHecke signUnit →ₗ[ℂ] Module.End ℂ (GL (Fin 2) A → ℂ)) ?_
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      refine Submodule.linearMap_qext (p := relations ℂ signUnit) (τ₁₂ := RingHom.id ℂ)
        (M₂ := Module.End ℂ (GL (Fin 2) A → ℂ)) ?_
      exact Finsupp.lhom_ext' fun y => LinearMap.ext_ring (lift_tprod_mul x y)
  exact LinearMap.congr_fun₂ h a b

variable (A) in
/-- A non-degenerate Hecke action: `ℂ[±1] ⊗ ℂ[±1]` acting on functions on `GL(2, A)` by right
convolution along `u ↦ diag(u, 1)` and `u ↦ diag(1, u)`, with `K` the diagonal sign group. -/
def signHeckeAction : HeckeAction A signHecke signUnit (signCompact A) (fun _ => ℤˣ) where
  ι := signEmb
  ι_comm v w _ x y := signEmb_comm v w x y
  closure_iSup_map := by
    have h : (⨆ v, ((signCompact A).comap (signEmb v)).map (signEmb v) :
        Subgroup (GL (Fin 2) A)) = signGroup := by
      simp_rw [comap_signCompact, ← MonoidHom.range_eq_map]; rfl
    change closure ((⨆ v, ((signCompact A).comap (signEmb v)).map (signEmb v) :
      Subgroup (GL (Fin 2) A)) : Set (GL (Fin 2) A)) = _
    rw [h]
    exact Subgroup.topologicalClosure_coe.symm
  eventually_mem_nhds _ _ := by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot
  μ _ := Measure.count
  integral_mul_left v k _ f := by
    simp only [integral_count]
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun _ => rfl
  measure_ne_zero v := by
    rw [coe_comap_signCompact]; exact Measure.count_ne_zero Set.univ_nonempty
  measure_ne_top v := measure_ne_top _ _
  density _ := signDensity
  density_ε v := by
    rw [count_comap_signCompact, coe_comap_signCompact, Set.indicator_univ]
    funext u
    simp [signDensity]
  density_mem_translationFinite _ _ := show FiniteDimensional ℂ _ from inferInstance
  act := lift signActMultilinear
  act_tprod x S hS φ _ hφ := by
    have hφ' : ∀ v ∉ S, localOp v (1, 0) φ = φ := fun v hv => by
      rw [← localHeckeAction_eq]; exact hφ v hv
    have hx : ∀ v ∉ S, x.1 v = (1, 0) := hS
    rw [lift_tprod]
    change localOp 0 (x.1 0) (localOp 1 (x.1 1) φ) =
      ((S.toList.map fun v => localHeckeAction (signEmb (A := A) v) Measure.count
        (signDensity (x.1 v))).foldr (· ∘ ·) id) φ
    rw [show (fun v => localHeckeAction (signEmb (A := A) v) Measure.count (signDensity (x.1 v)))
      = fun v => ⇑(localOp v (x.1 v)) from funext fun v => funext fun ψ =>
        localHeckeAction_eq v _ ψ]
    have key : ∀ S : Finset (Fin 2), S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by decide
    rcases key S with rfl | rfl | rfl | rfl
    · rw [hx 0 (by simp), hx 1 (by simp), hφ' 1 (by simp), hφ' 0 (by simp)]; simp
    · rw [hx 1 (by simp), hφ' 1 (by simp)]; simp [Finset.toList_singleton]
    · rw [hx 0 (by simp), localOp_signUnit_of_fixed 0 1 _ φ (hφ' 0 (by simp))]
      simp [Finset.toList_singleton]
    · have p : (({0, 1} : Finset (Fin 2)).toList).Perm [0, 1] :=
        List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) (by decide) (by simp)
      change _ = ((({0, 1} : Finset (Fin 2)).toList.map fun v => ⇑(localOp v (x.1 v))).foldr
        (· ∘ ·) id) φ
      rw [foldr_localOp_perm p x.1]
      rfl
  act_mul f f' φ _ := LinearMap.congr_fun (lift_mul f f') φ
  actAt := prodActAt localOp
  actAt_tprod S x φ _ := prodActAt_tprod_apply signEmb (fun _ => Measure.count)
    (fun _ => signDensity) localOp (fun v p ψ => (localHeckeAction_eq v p ψ).symm) S x φ

/-- `φ(g) = g₂₂` on `GL(2, ℝ)`. -/
def entry11 : GL (Fin 2) ℝ → ℂ := entry 1 1 fun x : ℝ => (x : ℂ)

theorem continuous_entry11 : Continuous entry11 :=
  Complex.continuous_ofReal.comp (Units.continuous_val.matrix_elem 1 1)

/-- Two places, `S = {0}`, `f_0 = (1, 1)` (the Dirac measure at `1`, so `ρ(f_0) = id`): for every
Hecke action on the sign data, `H_S` fixes `φ(g) = g₂₂`. Nothing acts at the place `1 ∉ S`:
averaging over `ι_1(±1)` (inserting `ε_1`) would send `φ` to a function vanishing at `1`, while
`φ(1) = 1`. Catches `H_S` acting through `H` with `x_v = ε_v` off `S`.
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem actAt_sign_tprod_one_one
    (ρ : HeckeAction ℝ signHecke signUnit (signCompact ℝ) (fun _ => ℤˣ))
    (hι : ∀ v, ρ.ι v = signEmb v) (hμ : ∀ v, ρ.μ v = Measure.count)
    (hd : ∀ v, ρ.density v = signDensity) :
    ρ.actAt {0} (PiTensorProduct.tprod ℂ fun _ => ((1, 1) : ℂ × ℂ)) entry11 = entry11 := by
  rw [ρ.actAt_tprod {0} (fun _ => (1, 1)) entry11 continuous_entry11]
  simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, Function.comp_apply, id, hι, hμ, hd]
  rw [localHeckeAction_eq]
  funext g
  simp only [localOp_apply]
  ring

/-- The sign model satisfies `actAt_sign_tprod_one_one` (so its hypotheses are consistent).
Catalogue: nt-con-local-hecke-enveloping-algebra-actions-hs-as-ha-on-automorph. -/
theorem signHeckeAction_actAt_entry11 :
    (signHeckeAction ℝ).actAt {0} (PiTensorProduct.tprod ℂ fun _ => ((1, 1) : ℂ × ℂ)) entry11 =
      entry11 :=
  actAt_sign_tprod_one_one _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- `ρ(a, b)` maps the constant `c` to the constant `a c`. -/
theorem localOp_const (v : Fin 2) (p : ℂ × ℂ) (c : ℂ) :
    localOp (A := A) v p (fun _ => c) = fun _ => p.1 * c := by
  funext g
  simp only [localOp_apply]
  ring

/-- Every `ρ(f)`, `f ∈ ℂ[±1] ⊗ ℂ[±1]`, maps the constant `1` to a constant. -/
theorem signHeckeAction_act_const (y : GlobalHeckeAlgebra signHecke signUnit) :
    (signHeckeAction A).act y (fun _ => 1) ∈ Submodule.span ℂ {fun _ => (1 : ℂ)} := by
  refine Submodule.Quotient.induction_on (relations ℂ signUnit) y fun l => ?_
  change Finsupp.linearCombination ℂ (signActMultilinear (A := A)).toFun l (fun _ => 1) ∈ _
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply]; exact add_mem hf hg
  | single x c =>
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply]
    refine Submodule.smul_mem _ c (Submodule.mem_span_singleton.2
      ⟨(x.1 0).1 * ((x.1 1).1 * 1), ?_⟩)
    change _ = localOp 0 (x.1 0) (localOp 1 (x.1 1) fun _ => 1)
    rw [localOp_const, localOp_const]
    funext g
    simp

section Adelic

variable (K : Type) [Field K] [NumberField K]

/-- A finite idèle has `‖a_v‖ = 1` at almost every `v`. -/
theorem finite_mulSupport_norm (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (Function.mulSupport fun v => ‖(a : FiniteAdeleRing (𝓞 K) K) v‖₊).Finite := by
  have h1 := a.val.2
  have h2 := a.inv.2
  refine ((h1.and h2).mono fun v hv => ?_)
  have hv1 : ‖(a : FiniteAdeleRing (𝓞 K) K) v‖ ≤ 1 :=
    (Valued.toNormedField.norm_le_one_iff).2 ((mem_adicCompletionIntegers _ _ _).1 hv.1)
  have hv2 : ‖((a⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v‖ ≤ 1 :=
    (Valued.toNormedField.norm_le_one_iff).2 ((mem_adicCompletionIntegers _ _ _).1 hv.2)
  have hm : (a : FiniteAdeleRing (𝓞 K) K) v *
      ((a⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v = 1 :=
    congrArg (fun x : FiniteAdeleRing (𝓞 K) K => x v) a.mul_inv
  have hn := congrArg norm hm
  rw [norm_mul, norm_one] at hn
  show ‖(a : FiniteAdeleRing (𝓞 K) K) v‖₊ = 1
  ext
  simp only [coe_nnnorm, NNReal.coe_one]
  nlinarith [norm_nonneg ((a : FiniteAdeleRing (𝓞 K) K) v),
    norm_nonneg (((a⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ) : FiniteAdeleRing (𝓞 K) K) v)]

/-- The finite idèle norm `|a|_f = ∏_v ‖a_v‖_v`. -/
def finiteIdeleNorm : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℝ≥0 where
  toFun a := ∏ᶠ v, ‖(a : FiniteAdeleRing (𝓞 K) K) v‖₊
  map_one' := by
    have h : ∀ v, (1 : FiniteAdeleRing (𝓞 K) K) v = 1 := fun _ => rfl
    simp [h]
  map_mul' a b := by
    rw [← finprod_mul_distrib (finite_mulSupport_norm K a) (finite_mulSupport_norm K b)]
    have h : ∀ v, ((a : FiniteAdeleRing (𝓞 K) K) * b) v =
        (a : FiniteAdeleRing (𝓞 K) K) v * (b : FiniteAdeleRing (𝓞 K) K) v := fun _ => rfl
    simp [h]

/-- The archimedean norm `|x|_∞ = ∏_w ‖x_w‖^{m_w}`. -/
def infiniteIdeleNorm : (InfiniteAdeleRing K)ˣ →* ℝ≥0 where
  toFun a := ⟨‖(a : InfiniteAdeleRing K)‖, by
    rw [InfiniteAdeleRing.norm_def]; positivity⟩
  map_one' := by
    have h : ∀ v, (1 : InfiniteAdeleRing K) v = 1 := fun _ => rfl
    refine NNReal.eq ?_
    show ‖((1 : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)‖ = 1
    simp [InfiniteAdeleRing.norm_def, h]
  map_mul' a b := by
    have h : ∀ v, ((a : InfiniteAdeleRing K) * b) v =
        (a : InfiniteAdeleRing K) v * (b : InfiniteAdeleRing K) v := fun _ => rfl
    refine NNReal.eq ?_
    show ‖((a * b : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)‖ =
      ‖(a : InfiniteAdeleRing K)‖ * ‖(b : InfiniteAdeleRing K)‖
    simp only [InfiniteAdeleRing.norm_def, Units.val_mul, h, norm_mul, mul_pow,
      Finset.prod_mul_distrib]

/-- The idèle norm `|a| = |a_∞|_∞ |a_f|_f` on `𝔸_Kˣ`. -/
def ideleNorm : (AdeleRing (𝓞 K) K)ˣ →* ℝ≥0 :=
  (infiniteIdeleNorm K).comp (Units.map (RingHom.fst _ _).toMonoidHom) *
    (finiteIdeleNorm K).comp (Units.map (RingHom.snd _ _).toMonoidHom)

end Adelic

/-- The adèle ring `𝔸_ℚ`. -/
abbrev AdQ : Type := AdeleRing (𝓞 ℚ) ℚ

/-- A test model, not an inhabitant: the Hecke action of `ℂ[±1] ⊗ ℂ[±1]` on functions on
`GL(2, 𝔸_ℚ)`, two places with `G_v = ±1`, `ι_0(u) = diag(u, 1)`, `ι_1(u) = diag(1, u)`, `K` the
finite diagonal sign group, `ε_v` the normalised counting measure of `K_v = ±1`. Its local data are
not the source's (`G_v = GL(2, F_v)`, `K_v = GL(2, 𝒪_v)`, `H_v` the Hecke algebra of `G_v`), so
`eventually_mem_nhds`, `integral_mul_left` and `density_mem_translationFinite` hold vacuously.
Catalogue: nt-con-space-of-automorphic-forms. -/
def adelicSignHeckeAction : HeckeAction AdQ signHecke signUnit (signCompact AdQ) (fun _ => ℤˣ) :=
  signHeckeAction AdQ

/-- The local elementary idempotents of `ℂ[±1]`: its idempotents. -/
def signIdempotent : ∀ v, signHecke v → Prop := fun _ ξ => IsIdempotentElem ξ

/-- Catalogue: nt-def-automorphic-form-3. -/
theorem isAutomorphicForm_adQ :
    IsAutomorphicForm (ideleNorm ℚ) ℚ (signCompact AdQ) signIdempotent adelicSignHeckeAction
      fun _ => (1 : ℂ) where
  continuous := continuous_const
  map_rational_mul _ _ := rfl
  kFinite := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton fun _ => (1 : ℂ)).subset
    (by rintro _ ⟨t, -, rfl⟩; rfl))
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {fun _ : GL (Fin 2) AdQ => (1 : ℂ)})
    rintro _ ⟨f, rfl⟩
    exact signHeckeAction_act_const (ξ * f)
  slowlyIncreasing _ _ _ _ _ := ⟨0, 1, fun _ _ _ _ => by simp⟩

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- `ρ(a, b)φ = a φ` when `φ` is right `ι_v(-1)`-invariant. -/
theorem localOp_of_invariant (v : Fin 2) (p : ℂ × ℂ) (φ : GL (Fin 2) A → ℂ)
    (hφ : ∀ g, φ (g * signEmb v (-1)) = φ g) : localOp v p φ = p.1 • φ := by
  funext g
  simp only [localOp_apply, hφ, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every `ρ(f)` maps a right `ι_v(-1)`-invariant `φ` into `ℂ φ`. -/
theorem signHeckeAction_act_mem_span (φ : GL (Fin 2) A → ℂ)
    (hφ : ∀ v g, φ (g * signEmb v (-1)) = φ g) (y : GlobalHeckeAlgebra signHecke signUnit) :
    (signHeckeAction A).act y φ ∈ Submodule.span ℂ {φ} := by
  refine Submodule.Quotient.induction_on (relations ℂ signUnit) y fun l => ?_
  change Finsupp.linearCombination ℂ (signActMultilinear (A := A)).toFun l φ ∈ _
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, LinearMap.add_apply]; exact add_mem hf hg
  | single x c =>
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply]
    refine Submodule.smul_mem _ c (Submodule.mem_span_singleton.2
      ⟨(x.1 1).1 * (x.1 0).1, ?_⟩)
    change _ = localOp 0 (x.1 0) (localOp 1 (x.1 1) φ)
    rw [localOp_of_invariant 1 _ φ (hφ 1), map_smul,
      localOp_of_invariant 0 _ φ (hφ 0), smul_smul]

/-- `ℚ × ℚ` with the discrete topology. -/
def QQd : Type := ℚ × ℚ

instance : CommRing QQd := inferInstanceAs (CommRing (ℚ × ℚ))
instance : Algebra ℚ QQd := inferInstanceAs (Algebra ℚ (ℚ × ℚ))
instance : TopologicalSpace QQd := ⊥
instance : DiscreteTopology QQd := ⟨rfl⟩
instance : DiscreteTopology (Matrix (Fin 2) (Fin 2) QQd) :=
  inferInstanceAs (DiscreteTopology (Fin 2 → Fin 2 → QQd))
instance : IsTopologicalRing QQd where
  continuous_add := continuous_of_discreteTopology
  continuous_mul := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

/-- The two projections `ℚ × ℚ → ℚ`. -/
def fstQ : QQd →+* ℚ := RingHom.fst ℚ ℚ
/-- The second projection. -/
def sndQ : QQd →+* ℚ := RingHom.snd ℚ ℚ

/-- The indicator of `{g | g₁ = g₂}` on `GL(2, ℚ × ℚ) = GL(2, ℚ) × GL(2, ℚ)`. -/
def diagIndicator (g : GL (Fin 2) QQd) : ℂ :=
  open Classical in if map fstQ g = map sndQ g then 1 else 0

theorem map_fstQ_algebraMap (γ : GL (Fin 2) ℚ) : map fstQ (map (algebraMap ℚ QQd) γ) = γ := by
  ext i j; simp [fstQ]; rfl

theorem map_sndQ_algebraMap (γ : GL (Fin 2) ℚ) : map sndQ (map (algebraMap ℚ QQd) γ) = γ := by
  ext i j; simp [sndQ]; rfl

theorem diagIndicator_mul_right (g k : GL (Fin 2) QQd) (hk : map fstQ k = map sndQ k) :
    diagIndicator (g * k) = diagIndicator g := by
  simp only [diagIndicator, map_mul, hk, mul_left_inj]

theorem map_fstQ_signEmb (v : Fin 2) (u : ℤˣ) :
    map fstQ (signEmb v u : GL (Fin 2) QQd) = map sndQ (signEmb v u) := by
  ext i j
  change fstQ ((signEmb v u : GL (Fin 2) QQd) i j) = sndQ ((signEmb v u : GL (Fin 2) QQd) i j)
  simp [signEmb, MulEquiv.piUnits, Matrix.diagonal, Pi.mulSingle_apply] <;>
    split_ifs <;> rfl

theorem map_fstQ_of_mem_signCompact {k : GL (Fin 2) QQd} (hk : k ∈ signCompact QQd) :
    map fstQ k = map sndQ k := by
  have hk' : k ∈ (signGroup (A := QQd) : Set (GL (Fin 2) QQd)) := by
    rw [← (isClosed_discrete (signGroup (A := QQd) : Set (GL (Fin 2) QQd))).closure_eq,
      ← Subgroup.topologicalClosure_coe]
    exact hk
  have hle : (signGroup (A := QQd) : Subgroup (GL (Fin 2) QQd)) ≤
      MonoidHom.eqLocus (map fstQ) (map sndQ) :=
    iSup_le fun v => by rintro _ ⟨u, rfl⟩; exact map_fstQ_signEmb v u
  exact hle hk'

/-- A bounded norm on `(ℚ × ℚ)ˣ`: `|a| = |a₁| |a₂|`. -/
def absQQd : QQdˣ →* ℝ≥0 :=
  ((nnnormHom : ℚ →*₀ ℝ≥0).toMonoidHom.comp ((Units.coeHom ℚ).comp
    (Units.map fstQ.toMonoidHom))) *
  ((nnnormHom : ℚ →*₀ ℝ≥0).toMonoidHom.comp ((Units.coeHom ℚ).comp
    (Units.map sndQ.toMonoidHom)))

/-- A non-constant automorphic form: `φ(g) = [g₁ = g₂]` on `GL(2, ℚ × ℚ)` (`F = ℚ` diagonal, `K`
the diagonal sign group, the Hecke action of `ℂ[±1] ⊗ ℂ[±1]`), for every norm `|·|`: continuous,
left `G_F`-invariant, right `K`-invariant, `ρ(f)φ ∈ ℂ φ`, bounded.
Catalogue: nt-def-automorphic-form-3. -/
theorem isAutomorphicForm_diagIndicator_of (absI : QQdˣ →* ℝ≥0) :
    IsAutomorphicForm absI ℚ (signCompact QQd) signIdempotent (signHeckeAction QQd)
      diagIndicator where
  continuous := continuous_of_discreteTopology
  map_rational_mul γ g := by
    simp only [diagIndicator, map_mul, map_fstQ_algebraMap, map_sndQ_algebraMap, mul_right_inj]
  kFinite := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton diagIndicator).subset
    (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact funext fun g => diagIndicator_mul_right g k (map_fstQ_of_mem_signCompact k.2)))
  finiteDimensional_hecke ξ _ := by
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {diagIndicator})
    rintro _ ⟨f, rfl⟩
    exact signHeckeAction_act_mem_span diagIndicator (fun v g => diagIndicator_mul_right g _
      (map_fstQ_of_mem_signCompact (Subgroup.le_topologicalClosure _
        (le_iSup (fun w => (signEmb (A := QQd) w).range) v ⟨-1, rfl⟩)))) (ξ * f)
  slowlyIncreasing _ _ _ _ _ := ⟨0, 1, fun _ _ _ _ => by
    simp only [diagIndicator, Real.rpow_zero, mul_one]; split_ifs <;> simp⟩

/-- A test, not an inhabitant: `φ(g) = [g₁ = g₂]` is an automorphic form for the norm `|a₁| |a₂|`.
At these parameters (`A = ℚ × ℚ` discrete, not `𝔸_ℚ`; `K` finite; `H` of dimension 4) continuity
and conditions (i) and (ii) hold for every `φ`, so the test checks only left `G_F`-invariance and
(iii) on a non-constant function. Catches conditions that exclude non-constant forms.
Catalogue: nt-def-automorphic-form-3. -/
theorem isAutomorphicForm_QQd :
    IsAutomorphicForm absQQd ℚ (signCompact QQd) signIdempotent (signHeckeAction QQd)
      diagIndicator :=
  isAutomorphicForm_diagIndicator_of absQQd

theorem map_upperRightHom (f : QQd →+* ℚ) (a : QQd) :
    map f (upperRightHom a) = upperRightHom (f a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperRightHom, Matrix.GeneralLinearGroup.map_apply]

theorem diagIndicator_upperRightHom (a : QQd) :
    diagIndicator (upperRightHom a) = if fstQ a = sndQ a then 1 else 0 := by
  simp only [diagIndicator, map_upperRightHom, injective_upperRightHom.eq_iff]

/-- `(a, b) ∈ ℚ × ℚ`. -/
def qq (a b : ℚ) : QQd := (a, b)

/-- `n(m) ∈ GL(2, ℚ)` in the first factor: `(n(m), 1) ∈ GL(2, ℚ × ℚ)`. -/
def kInf (m : ℤ) : GL (Fin 2) QQd := upperRightHom (qq m 0)

/-- The infinite subgroup `K_∞` generated by the `(n(m), 1)`, `m ∈ ℤ`. -/
def KInf : Subgroup (GL (Fin 2) QQd) := Subgroup.closure (Set.range kInf)

/-- `φ(g) = [g₁ = g₂]` is not right `K_∞`-finite: its translates by `(n(m), 1)` are the indicators
of `{g₂ = g₁ n(m)}`, linearly independent. -/
theorem diagIndicator_not_kFinite :
    diagIndicator ∉ Function.translationFinite
      (Set.range fun (k : KInf) (x : GL (Fin 2) QQd) => x * k) := by
  intro h
  change FiniteDimensional ℂ (Submodule.span ℂ _) at h
  let f : ℤ → Submodule.span ℂ ((diagIndicator ∘ ·) ''
      Set.range fun (k : KInf) (x : GL (Fin 2) QQd) => x * k) := fun m =>
    ⟨diagIndicator ∘ (· * kInf m), Submodule.subset_span
      ⟨_, ⟨⟨kInf m, Subgroup.subset_closure ⟨m, rfl⟩⟩, rfl⟩, rfl⟩⟩
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℂ) f ?_
  refine LinearIndependent.of_comp (Submodule.subtype _) ?_
  refine LinearIndependent.of_comp
    (LinearMap.pi fun j : ℤ => LinearMap.proj (upperRightHom (qq 0 j))) ?_
  convert Pi.linearIndependent_single_one ℤ ℂ using 1
  · funext m j
    change diagIndicator (upperRightHom (qq 0 j) * upperRightHom (qq m 0)) = _
    rw [← AddChar.map_add_eq_mul upperRightHom (qq 0 j) (qq m 0), diagIndicator_upperRightHom,
      show qq 0 j + qq m 0 = qq m j from Prod.ext (zero_add _) (add_zero _)]
    by_cases hmj : m = j
    · subst hmj; rw [if_pos (show fstQ (qq m m) = sndQ (qq m m) from rfl)]; simp
    · rw [if_neg fun h : fstQ (qq m j) = sndQ (qq m j) => hmj (Int.cast_injective (α := ℚ) h)]
      simp [Pi.single_apply, Ne.symm hmj]
  · rfl

end SignModel

section CircleModel

/-- `A = ℂ × ℂ`, `F = ℚ` embedded diagonally. -/
abbrev CC : Type := ℂ × ℂ

/-- The Borel σ-algebra on the circle. -/
abbrev circleMeasurableSpace : MeasurableSpace Circle := borel Circle

attribute [local instance] circleMeasurableSpace

theorem circleBorelSpace : BorelSpace Circle := ⟨rfl⟩

attribute [local instance] circleBorelSpace

/-- The Haar probability measure on the circle. -/
def circleHaar : Measure Circle := Measure.haarMeasure ⊤

instance : circleHaar.IsHaarMeasure := by unfold circleHaar; infer_instance

instance : IsProbabilityMeasure circleHaar :=
  ⟨by simpa [circleHaar] using
    Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩

/-- `ι : z ↦ (diag(z, 1), 1)`. -/
def circleEmb : Circle →* GL (Fin 2) CC :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) CC).toMonoidHom).comp
    ((MulEquiv.piUnits : (Fin 2 → CC)ˣ ≃* (Fin 2 → CCˣ)).symm.toMonoidHom.comp
      ((MonoidHom.mulSingle (fun _ : Fin 2 => CCˣ) 0).comp
        ((MulEquiv.prodUnits.symm.toMonoidHom).comp
          ((MonoidHom.inl ℂˣ ℂˣ).comp Circle.toUnits))))

theorem circleEmb_val (z : Circle) :
    ((circleEmb z : GL (Fin 2) CC) : Matrix (Fin 2) (Fin 2) CC) =
      Matrix.diagonal ![((z : ℂ), 1), 1] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [circleEmb, MulEquiv.piUnits, Pi.mulSingle_apply] <;> rfl

theorem continuous_circleEmb : Continuous circleEmb := by
  have h : Continuous fun z : Circle =>
      ((circleEmb z : GL (Fin 2) CC) : Matrix (Fin 2) (Fin 2) CC) := by
    simp only [circleEmb_val]
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).prodMk
        continuous_const
    · exact continuous_const
  refine Units.continuous_iff.2 ⟨h, ?_⟩
  simp only [← map_inv]
  exact h.comp continuous_inv

/-- `K`: the closure of the image of the circle (an infinite compact subgroup). -/
def circleK : Subgroup (GL (Fin 2) CC) := circleEmb.range.topologicalClosure

theorem circleEmb_mem_circleK (z : Circle) : circleEmb z ∈ circleK :=
  Subgroup.le_topologicalClosure _ ⟨z, rfl⟩

theorem coe_comap_circleK :
    ((circleK.comap circleEmb : Subgroup Circle) : Set Circle) = Set.univ :=
  Set.eq_univ_of_forall fun z => circleEmb_mem_circleK z

/-- The functions whose right translates along the circle are integrable. -/
def circleAvgDomain : Submodule ℂ (GL (Fin 2) CC → ℂ) where
  carrier := {φ | ∀ g, Integrable (fun h : Circle => φ (g * circleEmb h)) circleHaar}
  add_mem' hφ hψ g := (hφ g).add (hψ g)
  zero_mem' _ := integrable_zero _ _ _
  smul_mem' c _ hφ g := (hφ g).smul c

/-- The average over `K`, on its domain. -/
def circleAvg : circleAvgDomain →ₗ[ℂ] (GL (Fin 2) CC → ℂ) where
  toFun φ g := ∫ h, φ.1 (g * circleEmb h) ∂circleHaar
  map_add' φ ψ := funext fun g => integral_add (φ.2 g) (ψ.2 g)
  map_smul' c φ := funext fun g => integral_smul c _

/-- A linear extension of the average to all functions. -/
def circleAvgExt : Module.End ℂ (GL (Fin 2) CC → ℂ) :=
  (LinearMap.exists_extend circleAvg).choose

theorem circleAvgExt_of_mem {φ : GL (Fin 2) CC → ℂ} (hφ : φ ∈ circleAvgDomain) :
    circleAvgExt φ = fun g => ∫ h, φ (g * circleEmb h) ∂circleHaar :=
  LinearMap.congr_fun (LinearMap.exists_extend circleAvg).choose_spec ⟨φ, hφ⟩

theorem mem_circleAvgDomain_of_continuous {φ : GL (Fin 2) CC → ℂ} (hφ : Continuous φ) :
    φ ∈ circleAvgDomain := fun g =>
  integrableOn_univ.1 ((hφ.comp (continuous_const.mul
    continuous_circleEmb)).continuousOn.integrableOn_compact isCompact_univ)

/-- The average is right `K`-invariant. -/
theorem avg_mul_circleEmb (φ : GL (Fin 2) CC → ℂ) (g : GL (Fin 2) CC) (z : Circle) :
    ∫ h, φ (g * circleEmb z * circleEmb h) ∂circleHaar =
      ∫ h, φ (g * circleEmb h) ∂circleHaar := by
  simp only [mul_assoc, ← map_mul]
  exact integral_mul_left_eq_self (fun h => φ (g * circleEmb h)) z

theorem avg_mem_circleAvgDomain (φ : GL (Fin 2) CC → ℂ) :
    (fun g => ∫ h, φ (g * circleEmb h) ∂circleHaar) ∈ circleAvgDomain := fun _ => by
  simp only [avg_mul_circleEmb]
  exact integrable_const _

theorem circleAvgExt_avg (φ : GL (Fin 2) CC → ℂ) :
    circleAvgExt (fun g => ∫ h, φ (g * circleEmb h) ∂circleHaar) =
      fun g => ∫ h, φ (g * circleEmb h) ∂circleHaar := by
  rw [circleAvgExt_of_mem (avg_mem_circleAvgDomain φ)]
  funext g
  simp only [avg_mul_circleEmb, integral_const, probReal_univ, one_smul]

/-- One place, `G_v` the circle with its Haar probability measure, `ι(z) = (diag(z, 1), 1)`,
`K = ι(G_v)`, `H_v = ℂ`, `ε_v = 1`, `ρ(f) = χ(f) · (average over K)`. -/
def circleHeckeAction : HeckeAction CC (fun _ : Unit => ℂ) oneε circleK (fun _ => Circle) where
  ι _ := circleEmb
  ι_comm v w h := (h (Subsingleton.elim v w)).elim
  closure_iSup_map := by
    have h : (⨆ v : Unit, (circleK.comap circleEmb).map circleEmb : Subgroup (GL (Fin 2) CC)) =
        circleEmb.range := by
      rw [iSup_const]
      rw [show circleK.comap circleEmb = ⊤ from SetLike.coe_injective (coe_comap_circleK.trans
        Subgroup.coe_top.symm), ← MonoidHom.range_eq_map]
    change closure ((⨆ v : Unit, (circleK.comap circleEmb).map circleEmb :
      Subgroup (GL (Fin 2) CC)) : Set (GL (Fin 2) CC)) = _
    rw [h]
    exact Subgroup.topologicalClosure_coe.symm
  eventually_mem_nhds _ _ := by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot
  μ _ := circleHaar
  integral_mul_left _ k _ f := integral_mul_left_eq_self f k
  measure_ne_zero _ := by rw [coe_comap_circleK, measure_univ]; exact one_ne_zero
  measure_ne_top _ := measure_ne_top _ _
  density _ := LinearMap.pi fun _ => LinearMap.id
  density_ε _ := by
    rw [coe_comap_circleK, measure_univ, Set.indicator_univ]
    funext h
    simp
  density_mem_translationFinite _ c := by
    change FiniteDimensional ℂ (Submodule.span ℂ _)
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
      _ ≤ Submodule.span ℂ {fun _ : Circle => c})
    rintro _ ⟨t, -, rfl⟩
    exact Submodule.subset_span rfl
  act := augmentation.smulRight circleAvgExt
  act_tprod x S hS φ hφ hfix := by
    rw [LinearMap.smulRight_apply, augmentation_tprod, LinearMap.smul_apply, circleAvgExt_of_mem
      (mem_circleAvgDomain_of_continuous hφ)]
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
        List.foldr_nil, Function.comp_apply, id]
      funext g
      simp only [localHeckeAction, LinearMap.pi_apply, LinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm _ (x.1 ())]
      exact (integral_const_mul _ _).symm
    · have h1 := hfix () h
      rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h, hS () h]
      simp only [Finset.toList_empty, List.map_nil, List.foldr_nil, id, one_smul]
      refine Eq.trans ?_ h1
      funext g
      simp [localHeckeAction]
  act_mul f f' φ _ := by
    simp only [LinearMap.smulRight_apply, augmentation_mul, LinearMap.smul_apply, map_smul,
      mul_smul]
    rw [circleAvgExt_of_mem (mem_circleAvgDomain_of_continuous ‹_›), circleAvgExt_avg]
    exact smul_comm _ _ _
  actAt := prodActAt fun _ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight circleAvgExt
  actAt_tprod S x φ hφ := by
    rw [prodActAt_tprod]
    by_cases h : () ∈ S
    · rw [show S = {()} from Finset.eq_singleton_iff_unique_mem.2 ⟨h, fun _ _ => rfl⟩]
      simp only [Finset.toList_singleton, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, List.foldr_cons, List.foldr_nil, Function.comp_apply, id,
        LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply]
      rw [circleAvgExt_of_mem (mem_circleAvgDomain_of_continuous hφ)]
      funext g
      simp only [localHeckeAction, LinearMap.pi_apply, LinearMap.id_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm _ (x ())]
      exact (integral_const_mul _ _).symm
    · rw [show S = ∅ from Finset.eq_empty_of_forall_notMem fun v => by cases v; exact h]
      simp

/-- The first projection `ℂ × ℂ → ℂ`. -/
def fstC : CC →+* ℂ := RingHom.fst ℂ ℂ
/-- The second projection `ℂ × ℂ → ℂ`. -/
def sndC : CC →+* ℂ := RingHom.snd ℂ ℂ

/-- `g ↦ g₂⁻¹ g₁ ∈ GL(2, ℂ)`, invariant under the diagonal `GL(2, ℂ)` on the left. -/
def quotC (g : GL (Fin 2) CC) : GL (Fin 2) ℂ := (map sndC g)⁻¹ * map fstC g

/-- The additive character `w ↦ exp(i Re(z w))` of `ℂ`. -/
def chiC (z : ℂ) : Multiplicative ℂ →* ℂ where
  toFun w := Complex.exp (((z * w.toAdd).re : ℂ) * Complex.I)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, mul_add, Complex.add_re, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem chiC_injective : Function.Injective chiC := by
  intro a b h
  by_contra hab
  have hd : a - b ≠ 0 := sub_ne_zero.2 hab
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd ((Real.pi : ℂ) / (a - b)))
  simp only [chiC, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
  have h2 : (a * ((Real.pi : ℂ) / (a - b))).re =
      (b * ((Real.pi : ℂ) / (a - b))).re + Real.pi := by
    rw [show a * ((Real.pi : ℂ) / (a - b)) = b * ((Real.pi : ℂ) / (a - b)) + Real.pi by
      field_simp; ring, Complex.add_re, Complex.ofReal_re]
  rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one] at h1
  exact Complex.exp_ne_zero _ (by linear_combination -h1 / 2)

/-- `φ(g) = exp(i Re (g₂⁻¹ g₁)₁₁)` on `GL(2, ℂ × ℂ)`. -/
def circlePhi (g : GL (Fin 2) CC) : ℂ :=
  chiC 1 (Multiplicative.ofAdd (((quotC g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0))

theorem quotC_apply (g : GL (Fin 2) CC) :
    ((quotC g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      ∑ k, (((g⁻¹ : GL (Fin 2) CC) : Matrix (Fin 2) (Fin 2) CC) 0 k).2 *
        ((g : Matrix (Fin 2) (Fin 2) CC) k 0).1 := by
  simp [quotC, ← map_inv, Matrix.mul_apply, Matrix.GeneralLinearGroup.map_apply, fstC, sndC]

theorem continuous_circlePhi : Continuous circlePhi := by
  have h : Continuous fun g : GL (Fin 2) CC =>
      ((quotC g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    simp only [quotC_apply]
    refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ ?_
    · exact continuous_snd.comp ((Units.continuous_val.comp continuous_inv).matrix_elem 0 k)
    · exact continuous_fst.comp (Units.continuous_val.matrix_elem k 0)
  change Continuous fun g => Complex.exp (((1 * ((quotC g : GL (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) 0 0).re : ℂ) * Complex.I)
  simp only [one_mul]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (Complex.continuous_re.comp h)).mul continuous_const)

theorem map_fstC_algebraMap (γ : GL (Fin 2) ℚ) :
    map fstC (map (algebraMap ℚ CC) γ) = map sndC (map (algebraMap ℚ CC) γ) := by
  ext i j; simp [fstC, sndC, Matrix.GeneralLinearGroup.map_apply]

theorem quotC_algebraMap_mul (γ : GL (Fin 2) ℚ) (g : GL (Fin 2) CC) :
    quotC (map (algebraMap ℚ CC) γ * g) = quotC g := by
  simp only [quotC, map_mul, mul_inv_rev, map_fstC_algebraMap, mul_assoc, inv_mul_cancel_left]

theorem map_sndC_circleEmb (z : Circle) : map sndC (circleEmb z) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.map_apply, circleEmb_val, sndC, Matrix.one_apply]

theorem quotC_mul_circleEmb (g : GL (Fin 2) CC) (z : Circle) :
    ((quotC (g * circleEmb z) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      ((quotC g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * z := by
  have : quotC (g * circleEmb z) = quotC g * map fstC (circleEmb z) := by
    simp only [quotC, map_mul, map_sndC_circleEmb, mul_one, mul_assoc]
  rw [this, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [Matrix.GeneralLinearGroup.map_apply, circleEmb_val, fstC]

/-- `(w, 1; -1, 0) ∈ GL(2, ℂ)` in the first factor, `1` in the second. -/
def circleTestPoint (w : ℂ) : GL (Fin 2) CC :=
  ⟨!![(w, 1), (-1, 0); (1, 0), (0, 1)], !![(0, 1), (1, 0); (-1, 0), (w, 1)],
    by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem quotC_circleTestPoint (w : ℂ) :
    ((quotC (circleTestPoint w) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = w := by
  rw [quotC_apply]
  simp [circleTestPoint, Fin.sum_univ_two]

theorem circlePhi_translate (z : Circle) (w : ℂ) :
    circlePhi (circleTestPoint w * circleEmb z) = chiC z (Multiplicative.ofAdd w) := by
  simp only [circlePhi, quotC_mul_circleEmb, quotC_circleTestPoint, chiC, MonoidHom.coe_mk,
    OneHom.coe_mk, toAdd_ofAdd, one_mul, mul_comm w]

/-- `φ` is not right `K`-finite: its translates by `ι(e^{it})`, `0 ≤ t < 2π`, are distinct
additive characters of `ℂ` on the points `circleTestPoint w`, so linearly independent. -/
theorem circlePhi_not_kFinite :
    circlePhi ∉ Function.translationFinite
      (Set.range fun (k : circleK) (x : GL (Fin 2) CC) => x * k) := by
  intro h
  change FiniteDimensional ℂ (Submodule.span ℂ _) at h
  have : Infinite (Set.Ico (0 : ℝ) (2 * Real.pi)) := Set.Ico.infinite (by positivity)
  let f : Set.Ico (0 : ℝ) (2 * Real.pi) → Submodule.span ℂ ((circlePhi ∘ ·) ''
      Set.range fun (k : circleK) (x : GL (Fin 2) CC) => x * k) := fun t =>
    ⟨circlePhi ∘ (· * circleEmb (Circle.exp t)), Submodule.subset_span
      ⟨_, ⟨⟨circleEmb (Circle.exp t), circleEmb_mem_circleK _⟩, rfl⟩, rfl⟩⟩
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℂ) f ?_
  refine LinearIndependent.of_comp (Submodule.subtype _) ?_
  refine LinearIndependent.of_comp
    (LinearMap.pi fun w : Multiplicative ℂ => LinearMap.proj (circleTestPoint w.toAdd)) ?_
  have hinj : Function.Injective fun t : Set.Ico (0 : ℝ) (2 * Real.pi) =>
      chiC (Circle.exp t) := fun s t hst =>
    Subtype.ext (Circle.exp_injOn_Ico (by simp) s.2 t.2
      (Circle.coe_injective (chiC_injective hst)))
  convert (linearIndependent_monoidHom (Multiplicative ℂ) ℂ).comp _ hinj using 1
  all_goals first | rfl | exact funext fun t => funext fun w => circlePhi_translate _ _

/-- `|φ| = 1`. -/
theorem norm_circlePhi (g : GL (Fin 2) CC) : ‖circlePhi g‖ = 1 := by
  simp only [circlePhi, chiC, MonoidHom.coe_mk, OneHom.coe_mk, Complex.norm_exp_ofReal_mul_I]

theorem circlePhi_algebraMap_mul (γ : GL (Fin 2) ℚ) (g : GL (Fin 2) CC) :
    circlePhi (map (algebraMap ℚ CC) γ * g) = circlePhi g := by
  simp only [circlePhi, quotC_algebraMap_mul]

theorem circlePhi_mem_slowlyIncreasing : circlePhi ∈ slowlyIncreasing (1 : CCˣ →* ℝ≥0) :=
  fun _ _ _ _ => ⟨0, 1, fun _ _ _ _ => by simp [norm_circlePhi]⟩

/-- For `K = 1` (the trivial Hecke action, one place) `φ` is an automorphic form: continuous,
left `G_F`-invariant, bounded, with `ρ(f)φ ∈ ℂφ`. Together with `not_isAutomorphicForm_circlePhi`
it shows that (i) decides. Catalogue: nt-def-automorphic-form-3. -/
theorem isAutomorphicForm_circlePhi_bot :
    IsAutomorphicForm (1 : CCˣ →* ℝ≥0) ℚ ⊥ allP (trivialHeckeAction CC) circlePhi where
  continuous := continuous_circlePhi
  map_rational_mul := circlePhi_algebraMap_mul
  kFinite := FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton circlePhi).subset
    (by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact funext fun g => by simp [(Subgroup.mem_bot.1 k.2)]))
  finiteDimensional_hecke ξ _ := Submodule.finiteDimensional_of_le (Submodule.span_le.2
    (by rintro _ ⟨f, rfl⟩; exact Submodule.mem_span_singleton.2 ⟨augmentation (ξ * f), rfl⟩) :
      _ ≤ Submodule.span ℂ {circlePhi})
  slowlyIncreasing _ := circlePhi_mem_slowlyIncreasing

/-- For the circle action `φ` satisfies every condition but (i): it is continuous, left
`G_F`-invariant, `span{ρ(ξf)φ}` lies in `ℂ ρ(ε)φ`, and it is bounded.
Catalogue: nt-def-automorphic-form-3. -/
theorem circlePhi_conditions_circleK :
    Continuous circlePhi ∧
      (∀ (γ : GL (Fin 2) ℚ) g, circlePhi (map (algebraMap ℚ CC) γ * g) = circlePhi g) ∧
      (∀ ξ, GlobalHeckeAlgebra.IsElementaryIdempotent allP ξ → FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun f => circleHeckeAction.act (ξ * f) circlePhi))) ∧
      circlePhi ∈ slowlyIncreasing (1 : CCˣ →* ℝ≥0) :=
  ⟨continuous_circlePhi, circlePhi_algebraMap_mul, fun ξ _ =>
    Submodule.finiteDimensional_of_le (Submodule.span_le.2 (by
      rintro _ ⟨f, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨augmentation (ξ * f), rfl⟩) :
        _ ≤ Submodule.span ℂ {circleAvgExt circlePhi}), circlePhi_mem_slowlyIncreasing⟩

/-- Condition (i) over a fixed lawful Hecke action with an infinite `K`: `φ` is not an automorphic
form for `circleHeckeAction`, since its right translates by `K` are linearly independent (it
satisfies every other condition, `circlePhi_conditions_circleK`). Catches a dropped (i).
Catalogue: nt-def-automorphic-form-3. -/
theorem not_isAutomorphicForm_circlePhi :
    ¬ IsAutomorphicForm (1 : CCˣ →* ℝ≥0) ℚ circleK allP circleHeckeAction circlePhi :=
  fun h => circlePhi_not_kFinite h.kFinite

end CircleModel

section Cuspidal

/-- `A = 𝔽₂ × 𝔽₂`, `F = 𝔽₂` embedded diagonally. -/
abbrev A2 : Type := ZMod 2 × ZMod 2

/-- The discrete σ-algebra on `A`. -/
abbrev a2MeasurableSpace : MeasurableSpace A2 := ⊤

attribute [local instance] a2MeasurableSpace

/-- `F\A`, of order two. -/
abbrev Q2 : Type := A2 ⧸ (algebraMap (ZMod 2) A2).range.toAddSubgroup

theorem q2MeasurableSingletonClass : MeasurableSingletonClass Q2 :=
  ⟨fun _ => measurableSet_quotient.2 MeasurableSpace.measurableSet_top⟩

attribute [local instance] q2MeasurableSingletonClass

noncomputable instance : Fintype Q2 := Fintype.ofFinite Q2

/-- The non-trivial additive character of `A/F`: `χ(a) = (-1)^{a₁ + a₂}`. -/
def chi2 (a : A2) : ℂ := if a.1 = a.2 then 1 else -1

theorem chi2_add (a b : A2) : chi2 (a + b) = chi2 a * chi2 b := by
  have h : ∀ a b : A2, ((a + b).1 = (a + b).2 ↔ (a.1 = a.2 ↔ b.1 = b.2)) := by decide
  simp only [chi2, h a b]
  split_ifs <;> simp_all

theorem chi2_out (a : A2) : chi2 (Quotient.out (QuotientAddGroup.mk a : Q2)) = chi2 a := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.eq.1 (Quotient.out_eq' (QuotientAddGroup.mk a : Q2))
  have : a = Quotient.out (QuotientAddGroup.mk a : Q2) + algebraMap (ZMod 2) A2 t := by
    rw [ht]; abel
  rw [this, chi2_add]
  have h1 : chi2 (algebraMap (ZMod 2) A2 t) = 1 := by simp [chi2]
  rw [h1, mul_one, ← this]

/-- `∑_{x ∈ F\A} χ(x) = 0`. -/
theorem sum_chi2_out : ∑ x : Q2, chi2 (Quotient.out x) = 0 := by
  have h : ∀ x : Q2, chi2 (Quotient.out (x + QuotientAddGroup.mk ((0, 1) : A2))) =
      -chi2 (Quotient.out x) := fun x => by
    conv_lhs => rw [← Quotient.out_eq' x]
    rw [← QuotientAddGroup.mk_add, chi2_out, chi2_add]
    simp [chi2]
  have h2 := Fintype.sum_equiv (Equiv.addRight (QuotientAddGroup.mk ((0, 1) : A2) : Q2))
    (fun x => chi2 (Quotient.out (x + QuotientAddGroup.mk ((0, 1) : A2))))
    (fun x => chi2 (Quotient.out x)) fun _ => rfl
  simp only [h, Finset.sum_neg_distrib] at h2
  linear_combination -h2 / 2

/-- `∫_{F\A} f(x) dx = ∑_x f(x)` for the counting measure. -/
theorem integral_count_q2 (f : Q2 → ℂ) : ∫ x, f x ∂Measure.count = ∑ x, f x := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real]

/-- `(n(a) g)₁₀ = g₁₀` and `(n(a) g)₀₀ = g₀₀ + a g₁₀`. -/
theorem upperRightHom_mul_apply (a : A2) (g : GL (Fin 2) A2) :
    ((upperRightHom a * g : GL (Fin 2) A2) : Matrix (Fin 2) (Fin 2) A2) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) A2) 1 0 ∧
    ((upperRightHom a * g : GL (Fin 2) A2) : Matrix (Fin 2) (Fin 2) A2) 0 0 =
      (g : Matrix (Fin 2) (Fin 2) A2) 0 0 + a * (g : Matrix (Fin 2) (Fin 2) A2) 1 0 ∧
    ((upperRightHom a * g : GL (Fin 2) A2) : Matrix (Fin 2) (Fin 2) A2) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) A2) 1 1 := by
  simp [upperRightHom, Matrix.mul_apply, Fin.sum_univ_two]

/-- `φ(g) = [g₁₀ = 1] χ(g₀₀)`, a function of the first column. -/
def chiCol (g : GL (Fin 2) A2) : ℂ :=
  if (g : Matrix (Fin 2) (Fin 2) A2) 1 0 = 1 then chi2 ((g : Matrix (Fin 2) (Fin 2) A2) 0 0) else 0

/-- `φ(g) = [g₁₀ = 1] χ(g₁₁)`, a function of the bottom row. -/
def chiRow (g : GL (Fin 2) A2) : ℂ :=
  if (g : Matrix (Fin 2) (Fin 2) A2) 1 0 = 1 then chi2 ((g : Matrix (Fin 2) (Fin 2) A2) 1 1) else 0

/-- `w = (0 1; 1 0)`. -/
def w2 : GL (Fin 2) A2 :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

theorem chiCol_w2 : chiCol w2 = 1 := by simp [chiCol, w2, chi2]

theorem chiRow_w2 : chiRow w2 = 1 := by simp [chiRow, w2, chi2]

/-- A non-zero cuspidal function: `φ(g) = [g₁₀ = 1] χ(g₀₀)` has `φ(n(x) g) = χ(x) φ(g)`, so its
constant term is `φ(g) ∑_{x ∈ F\A} χ(x) = 0`. Catches the constant term without `n(x)`
(`∫ φ(g) dx = 2 φ(g)`, and `φ(w) = 1`) and the right translate `φ(g n(x))` (the first column of
`w n(x)` is that of `w`, so `∫ φ(w n(x)) dx = 2`).
Catalogue: nt-def-cuspidal-condition. -/
theorem chiCol_mem_cuspidal :
    chiCol ∈ cuspidal (ZMod 2) (Measure.count : Measure Q2) ∧ chiCol ≠ 0 := by
  refine ⟨fun g => ⟨Integrable.of_finite, ?_⟩, fun h => by
    have := congrFun h w2; rw [chiCol_w2] at this; exact one_ne_zero this⟩
  rw [integral_count_q2]
  have h : ∀ x : Q2, chiCol (upperRightHom (Quotient.out x) * g) =
      chi2 (Quotient.out x) * chiCol g := fun x => by
    obtain ⟨h10, h00, -⟩ := upperRightHom_mul_apply (Quotient.out x) g
    simp only [chiCol, h10, h00]
    split_ifs with hg
    · rw [hg, mul_one, add_comm, chi2_add]
    · rw [mul_zero]
  simp only [h, ← Finset.sum_mul, sum_chi2_out, zero_mul]

/-- A function of the bottom row is left `n(x)`-invariant, so `φ(g) = [g₁₀ = 1] χ(g₁₁)` has
constant term `2 φ(g)` and is not cuspidal (its right-translated constant term
`∑_x χ(x + g₁₁)` vanishes). Catches the right translate `φ(g n(x))`.
Catalogue: nt-def-cuspidal-condition. -/
theorem chiRow_not_mem_cuspidal : chiRow ∉ cuspidal (ZMod 2) (Measure.count : Measure Q2) := by
  intro h
  have := (h w2).2
  rw [integral_count_q2] at this
  have h' : ∀ x : Q2, chiRow (upperRightHom (Quotient.out x) * w2) = chiRow w2 := fun x => by
    obtain ⟨h10, -, h11⟩ := upperRightHom_mul_apply (Quotient.out x) w2
    simp only [chiRow, h10, h11]
  simp only [h', Finset.sum_const, chiRow_w2, nsmul_eq_mul, mul_one, Nat.cast_eq_zero,
    Finset.card_univ, Fintype.card_ne_zero] at this

/-- `n(x) g` and `g n(x)` differ in the constant term: for `φ = chiCol` (cuspidal) the
right-translated integral at `w` is `|F\A| = 2 ≠ 0`.
Catalogue: nt-def-cuspidal-condition. -/
theorem integral_chiCol_w2_mul_ne_zero :
    ∫ x, chiCol (w2 * upperRightHom (Quotient.out x)) ∂(Measure.count : Measure Q2) ≠ 0 := by
  rw [integral_count_q2]
  have h' : ∀ x : Q2, chiCol (w2 * upperRightHom (Quotient.out x)) = 1 := fun x => by
    simp [chiCol, w2, chi2, upperRightHom, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h', Finset.sum_const, nsmul_eq_mul, mul_one, ne_eq, Nat.cast_eq_zero,
    Finset.card_univ, Fintype.card_ne_zero, not_false_eq_true]

end Cuspidal

end AutomorphicForm.GLTwo.Sanity
