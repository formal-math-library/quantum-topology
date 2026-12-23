/-
The fields of a potential along a straight knot.
-/
import Canon.Gauge.NahmPole
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Ansatz
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Roots
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The fields of a potential

A potential `Q` with values in the torus gives the connection `(0, ∂₂Q, -∂₁Q, 0)` and the one-form
`(∂_yQ, Φ₁, Φ₂, 0)`, where `Φ₁ - i Φ₂ = ∑ ζᵐ exp(-Λ(Q)) e` over the roots.  They solve the
equations where `ΔQ = -[Φ₁, Φ₂]`.

## Main definitions

* `KapustinWitten.skewPart`, `KapustinWitten.crossPart`: `W = skewPart W - i crossPart W`.
* `KapustinWitten.rootField`: `∑ ζᵐ exp(-Λ(Q)) e`.
* `KapustinWitten.knotConnection`, `KapustinWitten.knotHiggs`: the fields of a potential.

## Main results

* `KapustinWitten.rootField_eq_conj`: the gauge form of the one-form.
* `KapustinWitten.jetEquations_knotFields`: the equations.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The conjugate transpose as a real linear map. -/
def starMap (n : Type u) [Fintype n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => Wᴴ
      map_add' := fun W W' => conjTranspose_add W W'
      map_smul' := fun r W => by simp }

/-- The skew-Hermitian part `(W - Wᴴ) / 2`. -/
def skewPart (n : Type u) [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.id ℝ (Matrix n n ℂ) - starMap n)

/-- The part `i (W + Wᴴ) / 2`, so that `W = skewPart W - i crossPart W`. -/
def crossPart (n : Type u) [Fintype n] [DecidableEq n] : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (Complex.I / 2) • (ContinuousLinearMap.id ℝ (Matrix n n ℂ) + starMap n)

/-- The value of the skew part. -/
theorem skewPart_apply (W : Matrix n n ℂ) : skewPart n W = (1 / 2 : ℂ) • (W - Wᴴ) := rfl

/-- The value of the other part. -/
theorem crossPart_apply (W : Matrix n n ℂ) : crossPart n W = (Complex.I / 2) • (W + Wᴴ) := rfl

/-- The two parts give the matrix back. -/
theorem skewPart_sub_crossPart (W : Matrix n n ℂ) :
    skewPart n W - Complex.I • crossPart n W = W := by
  rw [skewPart_apply, crossPart_apply, smul_smul]
  linear_combination (norm := module) (-(Complex.I_mul_I) / 2) • (W + Wᴴ)

/-- The parts of `i W`. -/
theorem parts_I_smul (W : Matrix n n ℂ) :
    skewPart n (Complex.I • W) = crossPart n W ∧ crossPart n (Complex.I • W) = -skewPart n W := by
  simp only [skewPart_apply, crossPart_apply, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  constructor
  · module
  · linear_combination (norm := module) (Complex.I_mul_I / 2) • (W - Wᴴ)

/-- The skew part of `a - i b` with skew `a` and `b` is `a`, the other part `b`. -/
theorem parts_sub {a b : Matrix n n ℂ} (ha : aᴴ = -a) (hb : bᴴ = -b) :
    skewPart n (a - Complex.I • b) = a ∧ crossPart n (a - Complex.I • b) = b := by
  simp only [skewPart_apply, crossPart_apply, conjTranspose_sub, conjTranspose_smul, ha, hb,
    Complex.star_def, Complex.conj_I]
  constructor
  · module
  · linear_combination (norm := module) (-Complex.I_mul_I) • b

/-- The parts commute with the commutator by a skew element. -/
theorem parts_commutator {X : Matrix n n ℂ} (hX : Xᴴ = -X) (W : Matrix n n ℂ) :
    skewPart n (X * W - W * X) = X * skewPart n W - skewPart n W * X ∧
      crossPart n (X * W - W * X) = X * crossPart n W - crossPart n W * X := by
  simp only [skewPart_apply, crossPart_apply, conjTranspose_sub, conjTranspose_mul, hX,
    mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, add_mul, neg_mul, mul_neg]
  constructor <;> module

variable {ι : Type u} [Fintype ι]

/-- The component across the knot, `∑ ζᵐ exp(-Λ(Q)) e` with `ζ = x¹ + i x²`. -/
def rootField (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (m : ι → ℕ)
    (Q : Coord → Matrix n n ℂ) (z : Coord) : Matrix n n ℂ :=
  ∑ a, (((z 1 : ℂ) + z 2 * Complex.I) ^ m a * (Real.exp (-Λ a (Q z)) : ℂ)) • e a

/-- The connection `(0, ∂₂Q, -∂₁Q, 0)` of a potential. -/
def knotConnection (Q : Coord → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![0, fderiv ℝ Q z (Pi.single 2 1), -fderiv ℝ Q z (Pi.single 1 1), 0]

/-- The one-form `(∂_yQ, Φ₁, Φ₂, 0)` of a potential. -/
def knotHiggs (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (m : ι → ℕ)
    (Q : Coord → Matrix n n ℂ) (z : Coord) : Fin 4 → Matrix n n ℂ :=
  ![fderiv ℝ Q z (Pi.single 3 1), skewPart n (rootField e Λ m Q z),
    crossPart n (rootField e Λ m Q z), 0]

/-- The half space is open. -/
theorem isOpen_upper : IsOpen {z : Coord | 0 < z 3} :=
  isOpen_lt continuous_const (continuous_apply 3)

variable {G : Submonoid (Matrix n n ℂ)} {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ}
  {e : ι → Matrix n n ℂ} {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {Q : Coord → Matrix n n ℂ}

/-- The conjugation of the gauge form, on the sum of the roots. -/
theorem rootField_eq_conj (hΛ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      X * t 0 = t 0 * X → X * e a - e a * X = ((Λ a X : ℂ) * Complex.I) • e a)
    (hsum : ∑ a, e a = t 1 - Complex.I • t 2)
    (hH : H ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) (hH0 : H * t 0 = t 0 * H)
    (hm : ∀ a, Λ a H = m a) {z : Coord} (hQ : Q z ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hQ0 : Q z * t 0 = t 0 * Q z) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    NormedSpace.exp (Complex.I • Q z) *
        NormedSpace.exp ((-Complex.I * Complex.log ⟨z 1, z 2⟩) • H) *
        (t 1 - Complex.I • t 2) *
        (NormedSpace.exp ((Complex.I * Complex.log ⟨z 1, z 2⟩) • H) *
          NormedSpace.exp (-(Complex.I • Q z))) = rootField e Λ m Q z := by
  have hζ : ((z 1 : ℂ) + z 2 * Complex.I) = ⟨z 1, z 2⟩ := (Complex.mk_eq_add_mul_I _ _).symm
  have hne : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := fun h => hr (by simp [Complex.ext_iff] at h; simp [h])
  simp only [rootField, hζ, ← hsum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  set L := Complex.log ⟨z 1, z 2⟩
  have h1 := exp_mul_mul_exp_neg (A := (-Complex.I * L) • H) (e := e a) (c := (m a : ℂ) * L) (by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hΛ a H hH hH0, hm, smul_smul]
    congr 1
    push_cast
    linear_combination -((m a : ℂ) * L) * Complex.I_mul_I)
  have h2 := exp_mul_mul_exp_neg (A := Complex.I • Q z) (e := e a) (c := ((-Λ a (Q z) : ℝ) : ℂ))
    (by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hΛ a _ hQ hQ0, smul_smul]
      congr 1
      push_cast
      linear_combination (Λ a (Q z) : ℂ) * Complex.I_mul_I)
  rw [show (Complex.I * L) • H = -((-Complex.I * L) • H) by rw [← neg_smul, neg_mul, neg_neg]]
  simp only [mul_assoc] at h1 h2 ⊢
  calc _ = NormedSpace.exp (Complex.I • Q z) * ((NormedSpace.exp ((-Complex.I * L) • H) *
        (e a * NormedSpace.exp (-((-Complex.I * L) • H)))) *
          NormedSpace.exp (-(Complex.I • Q z))) := by simp only [mul_assoc]
    _ = _ := by
      rw [h1, smul_mul_assoc, mul_smul_comm, h2, smul_smul, Complex.exp_nat_mul,
        Complex.exp_log hne, ← Complex.ofReal_exp]

omit [DecidableEq n] in
/-- The component across the knot is smooth where the potential is. -/
theorem contDiffOn_rootField {s : Set Coord} (hQ : ContDiffOn ℝ ∞ Q s) :
    ContDiffOn ℝ ∞ (rootField e Λ m Q) s :=
  ContDiffOn.sum fun a _ =>
    ((((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (1 : Fin 4))).add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ (2 : Fin 4))).mul contDiff_const)).pow
      (m a)).contDiffOn.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (ContDiffOn.exp
        ((LinearMap.toContinuousLinearMap (Λ a)).contDiff.comp_contDiffOn hQ).neg))).smul
          contDiffOn_const

/-- The fields are smooth where the potential is. -/
theorem contDiffOn_knotFields {s : Set Coord} (hs : IsOpen s) (hQ : ContDiffOn ℝ ∞ Q s) :
    ContDiffOn ℝ ∞ (knotConnection Q) s ∧ ContDiffOn ℝ ∞ (knotHiggs e Λ m Q) s := by
  have hd : ∀ v, ContDiffOn ℝ ∞ (fun z => fderiv ℝ Q z v) s := fun v =>
    (hQ.fderiv_of_isOpen hs (m := ∞) le_rfl).clm_apply contDiffOn_const
  refine ⟨contDiffOn_pi.2 fun μ => ?_, contDiffOn_pi.2 fun μ => ?_⟩
  · fin_cases μ <;> simp [knotConnection]
    exacts [contDiffOn_const, hd _, (hd _).neg, contDiffOn_const]
  · fin_cases μ <;> simp [knotHiggs]
    exacts [hd _, (skewPart n).contDiff.comp_contDiffOn (contDiffOn_rootField hQ),
      (crossPart n).contDiff.comp_contDiffOn (contDiffOn_rootField hQ), contDiffOn_const]

/-- **The equations of the fields of a potential**: for an `x⁰`-independent potential with
values in the torus they say `ΔQ = -[Φ₁, Φ₂]`. -/
theorem jetEquations_knotFields (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t)
    (hΛ : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      X * t 0 = t 0 * X → X * e a - e a * X = ((Λ a X : ℂ) * Complex.I) • e a)
    {s : Set Coord} (hs : IsOpen s) (hQ : ContDiffOn ℝ ∞ Q s)
    (hval : ∀ z ∈ s, Q z ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧ Q z * t 0 = t 0 * Q z)
    (h0 : ∀ z ∈ s, fderiv ℝ Q z (Pi.single 0 1) = 0) {z : Coord} (hz : z ∈ s) :
    jetEquations 1 0 (jet (knotConnection Q) z) (jet (knotHiggs e Λ m Q) z) = 0 ↔
      fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 1 1)) z (Pi.single 1 1) +
          fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 2 1)) z (Pi.single 2 1) +
          fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 3 1)) z (Pi.single 3 1) =
        -(knotHiggs e Λ m Q z 1 * knotHiggs e Λ m Q z 2 -
          knotHiggs e Λ m Q z 2 * knotHiggs e Λ m Q z 1) := by
  classical
  set q : Fin 4 → Matrix n n ℂ := fun μ => fderiv ℝ Q z (Pi.single μ 1)
  have hnhds : s ∈ 𝓝 z := hs.mem_nhds hz
  have hQat : ContDiffAt ℝ ∞ Q z := hQ.contDiffAt hnhds
  have hQd : DifferentiableAt ℝ Q z := hQat.differentiableAt (by simp)
  have hdQ : DifferentiableAt ℝ (fderiv ℝ Q) z :=
    (hQat.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  set qq : Fin 4 → Fin 4 → Matrix n n ℂ := fun μ ν =>
    fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single ν 1)) z (Pi.single μ 1) with hqq_def
  have hqq : ∀ μ ν, qq μ ν = fderiv ℝ (fderiv ℝ Q) z (Pi.single μ 1) (Pi.single ν 1) :=
      fun μ ν => by
    show fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single ν 1)) z (Pi.single μ 1) = _
    have h : HasFDerivAt (fun w => fderiv ℝ Q w (Pi.single ν 1)) _ z :=
      hdQ.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single ν (1 : ℝ) : Coord) z)
    rw [h.fderiv]
    show fderiv ℝ Q z ((0 : Coord →L[ℝ] Coord) (Pi.single μ 1)) + _ = _
    rw [_root_.zero_apply, map_zero, zero_add]
    rfl
  have hsymm : ∀ μ ν, qq μ ν = qq ν μ := fun μ ν => by
    rw [hqq, hqq]
    exact hQat.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top) _ _
  have hqq0 : ∀ ν, qq 0 ν = 0 := fun ν => by
    rw [hsymm, hqq_def]
    have hev : (fun w => fderiv ℝ Q w (Pi.single 0 1)) =ᶠ[𝓝 z] fun _ => 0 :=
      eventually_of_mem hnhds h0
    simp [hev.fderiv_eq]
  -- the values of the first derivatives lie in the torus
  set S := Submodule.span ℝ (Gauge.lieAlgebra G)
  let V : Submodule ℝ (Matrix n n ℂ) :=
    S ⊓ LinearMap.ker (LinearMap.mulRight ℝ (t 0) - LinearMap.mulLeft ℝ (t 0))
  have hV : ∀ {X}, X ∈ V ↔ X ∈ S ∧ X * t 0 = t 0 * X := fun {X} => by simp [V, sub_eq_zero]
  have hline : ∀ μ, HasDerivAt (fun r : ℝ => Q (z + r • (Pi.single μ 1 : Coord))) (q μ) 0 :=
    fun μ => by
      have hl := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord) |>.const_add z
      have hz0 : z + (0 : ℝ) • (Pi.single μ 1 : Coord) = z := by simp
      have h := (hz0.symm ▸ hQd.hasFDerivAt : HasFDerivAt Q (fderiv ℝ Q z) (z + (0 : ℝ) •
        (Pi.single μ 1 : Coord))).comp_hasDerivAt (0 : ℝ) hl
      exact h.congr_deriv (congrArg _ (one_smul ℝ _))
  have hqV : ∀ μ, q μ ∈ V := fun μ => by
    have hcl : IsClosed (V : Set (Matrix n n ℂ)) := V.closed_of_finiteDimensional
    refine hcl.mem_of_tendsto (hline μ).tendsto_slope_zero ?_
    have hc : Continuous fun r : ℝ => z + r • (Pi.single μ 1 : Coord) := by fun_prop
    have h1 : ∀ᶠ r : ℝ in 𝓝[≠] 0, z + r • (Pi.single μ 1 : Coord) ∈ s :=
      (hc.tendsto' 0 z (by simp)).eventually_mem hnhds |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [h1] with r hr
    simp only [zero_add, zero_smul, add_zero]
    exact V.smul_mem _ (V.sub_mem (hV.2 (hval _ hr)) (hV.2 (hval _ hz)))
  have hskew : ∀ μ, (q μ)ᴴ = -q μ := fun μ => Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra
    hG.mem_unitaryGroup ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 (hV.1 (hqV μ)).1)
  -- the derivative of the component across the knot
  set W := rootField e Λ m Q z
  let dζ : Fin 4 → ℂ := ![0, 1, Complex.I, 0]
  set G₁ := ∑ a, ((m a : ℂ) * ((z 1 : ℂ) + z 2 * Complex.I) ^ (m a - 1) *
    (Real.exp (-Λ a (Q z)) : ℂ)) • e a with hG₁
  have hdW : ∀ μ, fderiv ℝ (rootField e Λ m Q) z (Pi.single μ 1) =
      dζ μ • G₁ + Complex.I • (q μ * W - W * q μ) := by
    intro μ
    have hW : DifferentiableAt ℝ (rootField e Λ m Q) z :=
      ((contDiffOn_rootField hQ).contDiffAt hnhds).differentiableAt (by simp)
    have hl := (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord) |>.const_add z
    have hz0 : z + (0 : ℝ) • (Pi.single μ 1 : Coord) = z := by simp
    have hf : HasFDerivAt (rootField e Λ m Q) (fderiv ℝ (rootField e Λ m Q) z)
        (z + (0 : ℝ) • (Pi.single μ 1 : Coord)) := hz0.symm ▸ hW.hasFDerivAt
    have h₁ : HasDerivAt (fun r : ℝ => rootField e Λ m Q (z + r • (Pi.single μ 1 : Coord)))
        (fderiv ℝ (rootField e Λ m Q) z (Pi.single μ 1)) 0 := by
      have h := hf.comp_hasDerivAt (0 : ℝ) hl
      exact h.congr_deriv (congrArg _ (one_smul ℝ _))
    have hcoord : ∀ κ, HasDerivAt
        (fun r : ℝ => (((z + r • (Pi.single μ 1 : Coord)) κ : ℝ) : ℂ))
        (((Pi.single μ 1 : Coord) κ : ℝ) : ℂ) 0 := fun κ => by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single μ 1 : Coord) κ)).const_add (z κ)
        |>.ofReal_comp
      simpa using h
    have h₂ := HasDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
      ((((hcoord 1).add ((hcoord 2).mul_const Complex.I)).pow (m a)).mul
        (((LinearMap.toContinuousLinearMap (Λ a)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (hline μ)).neg.exp.ofReal_comp)).smul_const (e a)
    refine (h₁.unique h₂).trans ?_
    have hc : ∀ a, q μ * e a - e a * q μ = ((Λ a (q μ) : ℂ) * Complex.I) • e a := fun a =>
      hΛ a _ (hV.1 (hqV μ)).1 (hV.1 (hqV μ)).2
    simp only [W, rootField, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, hc, Finset.smul_sum, hG₁, ← Finset.sum_add_distrib,
      smul_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← add_smul]
    congr 1
    have hΛc : LinearMap.toContinuousLinearMap (Λ a) (q μ) = Λ a (q μ) := rfl
    simp only [Pi.pow_apply, Pi.add_apply, Pi.neg_apply, Function.comp_apply,
      zero_smul, add_zero]
    erw [hΛc]
    fin_cases μ <;> simp [dζ, q] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have hW : DifferentiableAt ℝ (rootField e Λ m Q) z :=
    ((contDiffOn_rootField hQ).contDiffAt hnhds).differentiableAt (by simp)
  have hpart : ∀ (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (μ : Fin 4),
      fderiv ℝ (fun w => L (rootField e Λ m Q w)) z (Pi.single μ 1) =
        L (fderiv ℝ (rootField e Λ m Q) z (Pi.single μ 1)) := fun L μ => by
    have h : HasFDerivAt (fun w => L (rootField e Λ m Q w))
        (L.comp (fderiv ℝ (rootField e Λ m Q) z)) z := L.hasFDerivAt.comp z hW.hasFDerivAt
    rw [h.fderiv]
    rfl
  set a := skewPart n W
  set b := crossPart n W
  set da : Fin 4 → Matrix n n ℂ := fun μ => skewPart n (dζ μ • G₁) + (q μ * b - b * q μ)
  set db : Fin 4 → Matrix n n ℂ := fun μ => crossPart n (dζ μ • G₁) - (q μ * a - a * q μ)
  have hda : ∀ μ, skewPart n (fderiv ℝ (rootField e Λ m Q) z (Pi.single μ 1)) = da μ ∧
      crossPart n (fderiv ℝ (rootField e Λ m Q) z (Pi.single μ 1)) = db μ := fun μ => by
    rw [hdW, map_add, map_add, (parts_I_smul _).1, (parts_I_smul _).2,
      (parts_commutator (hskew μ) W).1, (parts_commutator (hskew μ) W).2]
    exact ⟨rfl, (sub_eq_add_neg _ _).symm⟩
  have hA : jet (knotConnection Q) z =
      (![0, q 2, -q 1, 0], fun μ => ![0, qq μ 2, -qq μ 1, 0]) := by
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    change fderiv ℝ (fun w => knotConnection Q w ν) z (Pi.single μ 1) = _
    fin_cases ν <;> simp [knotConnection, qq]
    exact DFunLike.congr_fun fderiv_fun_neg _
  have hΦ : jet (knotHiggs e Λ m Q) z =
      (![q 3, a, b, 0], fun μ => ![qq μ 3, da μ, db μ, 0]) := by
    refine Prod.ext rfl (funext₂ fun μ ν => ?_)
    change fderiv ℝ (fun w => knotHiggs e Λ m Q w ν) z (Pi.single μ 1) = _
    fin_cases ν <;> simp [knotHiggs, qq, hpart, hda]
  rw [hA, hΦ]
  obtain ⟨hi1, hi2⟩ := parts_I_smul (n := n) G₁
  refine jetEquations_knotAnsatz (fun μ ν => commute_of_commute_first hG ht (hV.1 (hqV μ)).1
    (hV.1 (hqV ν)).1 (hV.1 (hqV μ)).2 (hV.1 (hqV ν)).2) hqq0 hsymm ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [da, db, dζ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul,
      one_smul, map_zero, hi1, hi2, zero_add, zero_sub]
  · simp [show q 0 = 0 from h0 z hz]
  · simp [show q 0 = 0 from h0 z hz]
  · abel
  · abel

end KapustinWitten

end
