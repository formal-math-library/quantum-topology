/-
The Hilbert space of one-forms of finite energy and its operators.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Energy
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Dbar
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Hodge
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Forms of finite energy

The completion of the smooth forms of type `(0, 1)` of a compact Riemann surface for the energy is
a real Hilbert space.  Every smooth form of type `(0, 1)` is `∂̄u + k̄`.  An isometry `N` of the
holomorphic forms, such as the one whose graph has no periods along a Lagrangian subgroup, makes
it the part of type `(0, 1)` of the closed form with parts `∂u + N k` and `∂̄u + k̄`; the conjugate
of the other part has the same energy.  So this reflection extends to an isometry of the space,
and multiplication by a Beltrami coefficient to an operator of norm at most its bound.

## Main definitions

* `FarTopology.Beltrami.EnergyForm`, `FarTopology.Beltrami.EnergySpace`: the space.
* `FarTopology.Beltrami.parts`, `FarTopology.Beltrami.otherPart`: the parts of a closed form.
* `FarTopology.Beltrami.reflection`: the isometry between them.
* `FarTopology.Beltrami.IsCoefficient`, `FarTopology.Beltrami.multiplication`: Beltrami
  coefficients and their operators.

## Main results

* `FarTopology.Beltrami.parts_surjective`: every smooth form of type `(0, 1)` has this shape.
* `FarTopology.Beltrami.norm_reflection_apply_le`, `FarTopology.Beltrami.norm_multiplication_le`.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set UniformSpace MeasureTheory
open scoped ComplexConjugate ContDiff

noncomputable section

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The smooth forms of type `(0, 1)`, to carry the energy as inner product. -/
def EnergyForm : Type _ :=
  zeroOneForms X

instance : AddCommGroup (EnergyForm X) :=
  inferInstanceAs (AddCommGroup (zeroOneForms X))

instance : Module ℝ (EnergyForm X) :=
  inferInstanceAs (Module ℝ (zeroOneForms X))

variable {X}

/-- The coefficients of a form. -/
def EnergyForm.coeff (x : EnergyForm X) : atlas ℂ X → ℂ → ℂ :=
  (x : zeroOneForms X).1

/-- The coefficients are those of a smooth form of type `(0, 1)`. -/
theorem EnergyForm.coeff_mem (x : EnergyForm X) : x.coeff ∈ zeroOneForms X :=
  (x : zeroOneForms X).2

/-- A form of the space from its coefficients. -/
def EnergyForm.of {σ : atlas ℂ X → ℂ → ℂ} (h : σ ∈ zeroOneForms X) : EnergyForm X :=
  (⟨σ, h⟩ : zeroOneForms X)

@[simp] theorem EnergyForm.coeff_of {σ : atlas ℂ X → ℂ → ℂ} (h : σ ∈ zeroOneForms X) :
    (EnergyForm.of h).coeff = σ :=
  rfl

@[ext] theorem EnergyForm.ext {x y : EnergyForm X} (h : x.coeff = y.coeff) : x = y :=
  Subtype.ext h

@[simp] theorem EnergyForm.coeff_add (x y : EnergyForm X) : (x + y).coeff = x.coeff + y.coeff :=
  rfl

@[simp] theorem EnergyForm.coeff_smul (r : ℝ) (x : EnergyForm X) :
    (r • x).coeff = r • x.coeff :=
  rfl

/-- The product `σ τ̄` of two forms of type `(0, 1)` is a density. -/
theorem isDensity_mul_conj {σ τ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X)
    (hτ : τ ∈ zeroOneForms X) : IsDensity fun e z => σ e z * conj (τ e z) :=
  isDensity_mul (fun e => (hσ e e).1.continuousOn)
    (fun e => continuous_conj.comp_continuousOn (hτ e e).1.continuousOn)
    (fun e e' => (hσ e e').2.2) fun e e' z hz => by simp [(hτ e e').2.2 z hz]

variable [RiemannSurface X] [CompactSpace X]

/-- The inner product of the energy. -/
instance : PreInnerProductSpace.Core ℝ (EnergyForm X) where
  inner x y := (integralForm fun e z => x.coeff e z * conj (y.coeff e z)).re
  conj_inner_symm x y := by
    obtain ⟨C, hC⟩ : ∃ C : Cutoffs X, ∀ D, integralForm D = C.integral D := ⟨_, fun _ => rfl⟩
    simp only [conj_trivial, hC, Cutoffs.integral]
    rw [← conj_re, map_sum]
    simp only [← integral_conj]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext z
    obtain ⟨t, -, ht⟩ := C.nonneg j ((C.chart j).1.symm z)
    simp [ht, mul_comm]
  re_inner_nonneg x := by
    have h := isDensity_normSq_of_mem x.coeff_mem
    have h0 : IsDensity fun (_ : atlas ℂ X) (_ : ℂ) => ((0 : ℝ) : ℂ) := fun e e' =>
      ⟨locallyIntegrableOn_const _, fun z _ => by simp⟩
    have := integralForm_re_mono h0 h fun e z _ => normSq_nonneg _
    simpa [integralForm, Cutoffs.integral, mul_conj] using this
  add_left x y z := by
    rw [← add_re, ← integralForm_add (isDensity_mul_conj x.coeff_mem z.coeff_mem)
      (isDensity_mul_conj y.coeff_mem z.coeff_mem)]
    congr 2
    funext e w
    simp [add_mul]
  smul_left x y r := by
    have h : (fun e z => (r • x).coeff e z * conj (y.coeff e z)) =
        (r : ℂ) • fun e z => x.coeff e z * conj (y.coeff e z) := by
      funext e z
      simp [Complex.real_smul, mul_assoc]
    rw [h, integralForm_smul]
    simp

instance : SeminormedAddCommGroup (EnergyForm X) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (EnergyForm X) :=
  InnerProductSpace.ofCore inferInstance

/-- The norm is the square root of the energy. -/
theorem EnergyForm.norm_eq (x : EnergyForm X) : ‖x‖ = Real.sqrt (formEnergy x.coeff) := by
  show Real.sqrt (integralForm fun e z => x.coeff e z * conj (x.coeff e z)).re = _
  simp only [formEnergy, mul_conj]

variable (X) in
/-- The Hilbert space of forms of finite energy. -/
abbrev EnergySpace : Type _ :=
  Completion (EnergyForm X)

variable (X) in
/-- The smooth functions, as a space. -/
def smoothFunctions : Submodule ℝ (X → ℂ) where
  carrier := {u | IsSmoothFunction u}
  zero_mem' := isSmoothFunction_const 0
  add_mem' := IsSmoothFunction.add
  smul_mem' r u hu := by
    have e : r • u = (fun _ => (r : ℂ)) * u := funext fun x => Complex.real_smul
    show IsSmoothFunction (r • u)
    rw [e]
    exact (isSmoothFunction_const _).mul hu

/-- The part `∂̄u + k̄` of the closed form of a function and a holomorphic form. -/
def parts : smoothFunctions X × holomorphicOneForms X →ₗ[ℝ] EnergyForm X where
  toFun w := EnergyForm.of (σ := fun e z => dbar w.1.1 e z + conj (w.2.1 e z))
    (add_mem (dbar_mem w.1.2) (conjForm_mem w.2.2))
  map_add' v w := by
    refine EnergyForm.ext (funext fun e => funext fun z => ?_)
    simp only [EnergyForm.coeff_of, EnergyForm.coeff_add, Pi.add_apply, Prod.fst_add,
      Prod.snd_add, Submodule.coe_add, (dbar_add v.1.2 w.1.2).1, map_add]
    ring
  map_smul' r w := by
    refine EnergyForm.ext (funext fun e => funext fun z => ?_)
    have hu : (r • w.1 : smoothFunctions X).1 = fun x => (r : ℂ) * w.1.1 x :=
      funext fun x => Complex.real_smul
    simp only [EnergyForm.coeff_of, EnergyForm.coeff_smul, Prod.smul_fst, Prod.smul_snd, hu,
      (dbar_const_mul _ w.1.2).1, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      Submodule.coe_smul_of_tower, Complex.real_smul, map_mul, conj_ofReal]
    ring

omit [CompactSpace X] in
@[simp] theorem coeff_parts (w : smoothFunctions X × holomorphicOneForms X) :
    (parts w).coeff = fun e z => dbar w.1.1 e z + conj (w.2.1 e z) :=
  rfl

/-- **Every smooth form of type `(0, 1)` is `∂̄u + k̄`.** -/
theorem parts_surjective : Function.Surjective (parts (X := X)) := fun x => by
  let F : holomorphicOneForms X →ₗ[ℂ] ℂ :=
    { toFun θ := formPairing x.coeff θ.1
      map_add' θ θ' := by
        rw [formPairing, formPairing, formPairing, ← integralForm_add
          (isDensity_zeroOne_mul x.coeff_mem θ.2) (isDensity_zeroOne_mul x.coeff_mem θ'.2)]
        congr 1
        funext e z
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      map_smul' a θ := by
        rw [formPairing, formPairing, RingHom.id_apply, smul_eq_mul, ← integralForm_smul]
        congr 1
        funext e z
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  obtain ⟨k, hk⟩ := formToDual_surjective F
  have hd : x.coeff - (fun e z => conj (k.1 e z)) ∈ zeroOneForms X :=
    sub_mem x.coeff_mem (conjForm_mem k.2)
  obtain ⟨u, hu, hdu⟩ := (exists_dbar_eq_iff hd).2 fun θ hθ => by
    have h := LinearMap.congr_fun hk ⟨θ, hθ⟩
    simp only [formToDual, LinearMap.coe_mk, AddHom.coe_mk, conjPairing, F] at h
    have hadd := integralForm_add (isDensity_zeroOne_mul hd hθ)
      (isDensity_zeroOne_mul (conjForm_mem k.2) hθ)
    simp only [formPairing] at h ⊢
    rw [h] at hadd
    refine add_right_cancel (b := integralForm fun e z => x.coeff e z * θ e z) ?_
    rw [← hadd, zero_add]
    congr 1
    funext e z
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨(⟨u, hu⟩, k), EnergyForm.ext (funext fun e => funext fun z => ?_)⟩
  simp [hdu]

/-- The conjugate of the other part `∂u + N k` of the closed form. -/
def otherPart (N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X) :
    smoothFunctions X × holomorphicOneForms X →ₗ[ℝ] EnergyForm X where
  toFun w := EnergyForm.of
    (σ := fun e z => dbar (fun x => conj (w.1.1 x)) e z + conj ((N w.2).1 e z))
    (add_mem (dbar_mem w.1.2.conj) (conjForm_mem (N w.2).2))
  map_add' v w := by
    refine EnergyForm.ext (funext fun e => funext fun z => ?_)
    have hu : (fun x => conj ((v.1 + w.1).1 x)) =
        (fun x => conj (v.1.1 x)) + fun x => conj (w.1.1 x) := funext fun x => map_add _ _ _
    simp only [EnergyForm.coeff_of, EnergyForm.coeff_add, Prod.fst_add, hu,
      (dbar_add v.1.2.conj w.1.2.conj).1]
    simp only [Pi.add_apply, Prod.snd_add, map_add, Submodule.coe_add]
    ring
  map_smul' r w := by
    refine EnergyForm.ext (funext fun e => funext fun z => ?_)
    have hu : (fun x => conj ((r • w.1 : smoothFunctions X).1 x)) =
        fun x => (r : ℂ) * conj (w.1.1 x) := funext fun x => by
      simp [Complex.real_smul]
    simp only [EnergyForm.coeff_of, EnergyForm.coeff_smul, Prod.smul_fst, Prod.smul_snd]
    rw [hu]
    simp only [(dbar_const_mul _ w.1.2.conj).1, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      map_smul, Submodule.coe_smul_of_tower, Complex.real_smul, map_mul, conj_ofReal]
    ring

omit [CompactSpace X] in
@[simp] theorem coeff_otherPart (N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X)
    (w : smoothFunctions X × holomorphicOneForms X) :
    (otherPart N w).coeff = fun e z => conj (del w.1.1 e z + (N w.2).1 e z) := by
  funext e z
  simp [otherPart, dbar_conj w.1.2]

/-- The two parts have the same energy. -/
theorem norm_otherPart (N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X)
    (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    (w : smoothFunctions X × holomorphicOneForms X) : ‖otherPart N w‖ = ‖parts w‖ := by
  rw [EnergyForm.norm_eq, EnergyForm.norm_eq, coeff_otherPart, coeff_parts, formEnergy_conj]
  congr 1
  rw [show (fun e z => del w.1.1 e z + (N w.2).1 e z) = del w.1.1 + (N w.2).1 from rfl,
    formEnergy_del_add w.1.2 (N w.2).2, hN]
  exact (formEnergy_dbar_add_conj w.1.2 w.2.2).symm

/-- The parts, in the completed space. -/
def partsCompl : smoothFunctions X × holomorphicOneForms X →ₗ[ℝ] EnergySpace X :=
  (Completion.toComplL : EnergyForm X →L[ℝ] EnergySpace X).toLinearMap ∘ₗ parts

/-- The parts of the smooth closed forms are dense. -/
theorem denseRange_partsCompl : DenseRange (partsCompl (X := X)) := by
  have h : Set.range (partsCompl (X := X)) = Set.range ((↑) : EnergyForm X → EnergySpace X) := by
    simp only [partsCompl, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Completion.coe_toComplL]
    exact parts_surjective.range_comp _
  rw [DenseRange, h]
  exact Completion.denseRange_coe

/-- **The reflection**: the isometry which takes the `(0, 1)` part of a closed form to the
conjugate of its other part. -/
def reflection (N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X) :
    EnergySpace X →L[ℝ] EnergySpace X :=
  ((Completion.toComplL : EnergyForm X →L[ℝ] EnergySpace X).toLinearMap ∘ₗ otherPart N).extendOfNorm
    partsCompl

section Reflection

variable {N : holomorphicOneForms X →ₗ[ℝ] holomorphicOneForms X}

/-- The reflection of the part of a closed form. -/
theorem reflection_parts (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    (w : smoothFunctions X × holomorphicOneForms X) :
    reflection N (parts w : EnergySpace X) = (otherPart N w : EnergySpace X) :=
  LinearMap.extendOfNorm_eq denseRange_partsCompl
    ⟨1, fun v => by simp [partsCompl, norm_otherPart N hN]⟩ w

/-- The reflection does not increase the norm. -/
theorem norm_reflection_apply_le (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    (x : EnergySpace X) : ‖reflection N x‖ ≤ ‖x‖ := by
  simpa [reflection] using LinearMap.norm_extendOfNorm_apply_le denseRange_partsCompl 1
    (f := (Completion.toComplL : EnergyForm X →L[ℝ] EnergySpace X).toLinearMap ∘ₗ otherPart N)
    (fun v => by simp [partsCompl, norm_otherPart N hN]) x

end Reflection

/-- A Beltrami coefficient: smooth coefficients which transform as those of `dz̄ / dz`. -/
def IsCoefficient (μ : atlas ℂ X → ℂ → ℂ) : Prop :=
  ∀ e e' : atlas ℂ X, ContDiffOn ℝ ∞ (μ e) e.1.target ∧
    ∀ z ∈ (e'.1.symm.trans e.1).source, μ e' z * deriv (e'.1.symm.trans e.1) z =
      μ e ((e'.1.symm.trans e.1) z) * conj (deriv (e'.1.symm.trans e.1) z)

omit [RiemannSurface X] [CompactSpace X] in
/-- A coefficient times the conjugate of a form of type `(0, 1)` is one. -/
theorem IsCoefficient.mul_conj_mem {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ)
    {σ : atlas ℂ X → ℂ → ℂ} (hσ : σ ∈ zeroOneForms X) :
    (fun e z => μ e z * conj (σ e z)) ∈ zeroOneForms X := fun e e' =>
  ⟨(hμ e e).1.mul (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hσ e e').1),
    fun z hz => by simp [(hσ e e').2.1 hz], fun z hz => by
      simp only [(hσ e e').2.2 z hz, map_mul, conj_conj]
      linear_combination conj (σ e ((e'.1.symm.trans e.1) z)) * (hμ e e').2 z hz⟩

/-- Multiplication of the conjugate by a coefficient, on smooth forms. -/
def multiplicationAux {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ) :
    EnergyForm X →ₗ[ℝ] EnergyForm X where
  toFun x := EnergyForm.of (hμ.mul_conj_mem x.coeff_mem)
  map_add' x y := by
    refine EnergyForm.ext (funext fun e => funext fun z => ?_)
    simp [mul_add]
  map_smul' r x := by
    refine EnergyForm.ext (funext fun e => funext fun z => ?_)
    simp [Complex.real_smul]
    ring

/-- **The operator of a Beltrami coefficient** `μ`: it takes `ā` to `μ a`. -/
def multiplication {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ) :
    EnergySpace X →L[ℝ] EnergySpace X :=
  ((Completion.toComplL : EnergyForm X →L[ℝ] EnergySpace X).toLinearMap ∘ₗ
    multiplicationAux hμ).extendOfNorm
      (Completion.toComplL : EnergyForm X →L[ℝ] EnergySpace X).toLinearMap

section Multiplication

variable {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ) {c : ℝ}

/-- Multiplication is bounded by the bound of the coefficient. -/
theorem norm_multiplicationAux_le (hc : 0 ≤ c)
    (hb : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ e z‖ ≤ c) (x : EnergyForm X) :
    ‖multiplicationAux hμ x‖ ≤ c * ‖x‖ := by
  rw [EnergyForm.norm_eq, EnergyForm.norm_eq, ← Real.sqrt_sq hc,
    ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  have h := isDensity_normSq_of_mem x.coeff_mem
  have hd : IsDensity fun e z => ((c ^ 2 * normSq (x.coeff e z) : ℝ) : ℂ) := by
    intro e e'
    push_cast
    refine ⟨(h e e').1.smul ((c : ℂ) ^ 2), fun z hz => ?_⟩
    have h1 := (h e e').2 z hz
    simp only at h1
    rw [h1]
    ring
  refine (integralForm_re_mono (isDensity_normSq_of_mem (hμ.mul_conj_mem x.coeff_mem)) hd
    fun e z hz => ?_).trans_eq ?_
  · rw [normSq_mul, normSq_conj]
    gcongr
    · exact normSq_nonneg _
    · rw [normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb e z hz) 2
  · have he : (fun e z => ((c ^ 2 * normSq (x.coeff e z) : ℝ) : ℂ)) =
        ((c ^ 2 : ℝ) : ℂ) • fun e z => (normSq (x.coeff e z) : ℂ) := by
      funext e z
      simp
    rw [he, integralForm_smul, re_ofReal_mul, ← formEnergy]

/-- The value of multiplication on a smooth form. -/
theorem multiplication_coe (hc : 0 ≤ c)
    (hb : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ e z‖ ≤ c) (x : EnergyForm X) :
    multiplication hμ (x : EnergySpace X) = (multiplicationAux hμ x : EnergySpace X) :=
  LinearMap.extendOfNorm_eq Completion.denseRange_coe
    ⟨c, fun v => by simpa using norm_multiplicationAux_le hμ hc hb v⟩ x

/-- The norm of multiplication. -/
theorem norm_multiplication_le (hc : 0 ≤ c)
    (hb : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, ‖μ e z‖ ≤ c) : ‖multiplication hμ‖ ≤ c :=
  LinearMap.opNorm_extendOfNorm_le Completion.denseRange_coe hc
    fun v => by simpa using norm_multiplicationAux_le hμ hc hb v

end Multiplication

end

end FarTopology.Beltrami
