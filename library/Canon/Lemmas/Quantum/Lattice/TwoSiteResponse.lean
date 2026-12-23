/-
A two-site ground state in which the charges of the sites respond to each other.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.LimitGroundState
import Canon.Lemmas.Quantum.Lattice.LimitStateExistence
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Quantum.Lattice.QuasiLocal
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two qubits with a projection as their energy

On qubits at the sites of a lattice let the only term be the projection of two sites `r`, `u` on
the uniform superposition `p ⊗ p`.  The dynamics is periodic, its ground states are the states of
value zero on the projection, and in one of them the currents of the excitation numbers of the
two sites, averaged against a filter that inverts the Liouvillian outside `(-1, 1)`, have the
response `-1/4`.

* `Quantum.Lattice.TwoSiteResponse.pairTerm`: the interaction.
* `Quantum.Lattice.TwoSiteResponse.exists_model`: the dynamics, the ground state and the response.
-/

open Filter Topology MeasureTheory ComplexOrder
open CStarAlgebra (IsState)

noncomputable section

namespace Quantum.Lattice.TwoSiteResponse

/-- The matrices of one qubit. -/
abbrev M₂ : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- The excitation number. -/
def numberMatrix : M₂ := !![0, 0; 0, 1]

/-- The projection on the uniform superposition. -/
def plusMatrix : M₂ := !![1/2, 1/2; 1/2, 1/2]

/-- The centred excitation number. -/
def centredMatrix : M₂ := !![-1/2, 0; 0, 1/2]

theorem plus_mul_plus : plusMatrix * plusMatrix = plusMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [plusMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem plus_number_sum : plusMatrix * numberMatrix + numberMatrix * plusMatrix -
    (2 : ℂ) • (plusMatrix * numberMatrix * plusMatrix) = centredMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [plusMatrix, numberMatrix, centredMatrix]

theorem isSelfAdjoint_plus : IsSelfAdjoint plusMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [plusMatrix]

section Algebra

variable {A : Type*} [CStarAlgebra A] {f g : M₂ →⋆ₐ[ℂ] A} (hc : ∀ a b, Commute (f a) (g b))

include hc

theorem prod_mul_prod (a b c d : M₂) : f a * g b * (f c * g d) = f (a * c) * g (b * d) := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (g b), ← (hc c b).eq, mul_assoc (f c), ← mul_assoc]

theorem star_prod (a b : M₂) : star (f a * g b) = f (star a) * g (star b) := by
  rw [star_mul, ← map_star, ← map_star, (hc _ _).eq]

theorem isStarProjection_plus : IsStarProjection (f plusMatrix * g plusMatrix) :=
  ⟨show _ * _ = _ by rw [prod_mul_prod hc, plus_mul_plus],
    show star _ = _ by rw [star_prod hc, isSelfAdjoint_plus.star_eq]⟩

/-- The off-diagonal part of the first number at the projection. -/
theorem plus_current_left :
    f plusMatrix * g plusMatrix * f numberMatrix + f numberMatrix * (f plusMatrix * g plusMatrix) -
      (2 : ℂ) • (f plusMatrix * g plusMatrix * f numberMatrix * (f plusMatrix * g plusMatrix)) =
      f centredMatrix * g plusMatrix := by
  have hn : f numberMatrix = f numberMatrix * g 1 := by rw [map_one, mul_one]
  rw [hn, prod_mul_prod hc, prod_mul_prod hc, prod_mul_prod hc, mul_one, one_mul, plus_mul_plus,
    ← smul_mul_assoc, ← add_mul, ← sub_mul, ← map_smul, ← map_add, ← map_sub, plus_number_sum]

/-- The commutator of the averaged currents of the two numbers, as products. -/
theorem commutator_currents :
    (-(f centredMatrix * g plusMatrix)) * -(f plusMatrix * g centredMatrix) -
        -(f plusMatrix * g centredMatrix) * -(f centredMatrix * g plusMatrix) =
      f (centredMatrix * plusMatrix) * g (plusMatrix * centredMatrix) -
        f (plusMatrix * centredMatrix) * g (centredMatrix * plusMatrix) := by
  rw [neg_mul_neg, neg_mul_neg, prod_mul_prod hc, prod_mul_prod hc]

end Algebra

/-- The amplitudes of a ground vector, with the square length `8`. -/
def amplitude : Fin 2 → Fin 2 → ℂ :=
  ![![-1 - Complex.I, -1 + Complex.I], ![1 - Complex.I, 1 + Complex.I]]

/-- The value of a product of one-site operators in that vector, times the square length. -/
def expectation (a b : M₂) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, star (amplitude i j) * amplitude k l * (a i k * b j l)

theorem expectation_one : expectation 1 1 = 8 := by
  simp [expectation, amplitude, Fin.sum_univ_two, Matrix.one_apply, Complex.ext_iff]
  norm_num

theorem expectation_plus : expectation plusMatrix plusMatrix = 0 := by
  simp [expectation, amplitude, plusMatrix, Fin.sum_univ_two, Complex.ext_iff]
  norm_num

theorem expectation_response :
    expectation (centredMatrix * plusMatrix) (plusMatrix * centredMatrix) -
      expectation (plusMatrix * centredMatrix) (centredMatrix * plusMatrix) = 2 * Complex.I := by
  simp [expectation, amplitude, plusMatrix, centredMatrix, Fin.sum_univ_two, Matrix.mul_apply,
    Complex.ext_iff]
  norm_num

section State

variable {A : Type*} [CStarAlgebra A] {f g : M₂ →⋆ₐ[ℂ] A} (hc : ∀ a b, Commute (f a) (g b))
  (hne : f (Matrix.single 0 0 1) * g (Matrix.single 0 0 1) ≠ 0)

include hc hne

/-- A state with the values of the ground vector on products of one-site operators. -/
theorem exists_isState_expectation :
    ∃ ψ : A →ₗ[ℂ] ℂ, IsState ψ ∧ ∀ a b, ψ (f a * g b) = expectation a b / 8 := by
  let E : Fin 2 → Fin 2 → M₂ := fun i j => Matrix.single i j 1
  have hE : ∀ i j, star (E i j) = E j i := fun i j => by
    simp [E, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
  have hp : IsStarProjection (f (E 0 0) * g (E 0 0)) :=
    ⟨show _ * _ = _ by rw [prod_mul_prod hc]; simp [E],
      show star _ = _ by rw [star_prod hc, hE]⟩
  obtain ⟨φ, hφ, hφ1⟩ := exists_isState_apply_eq_one hp hne
  let c : A := ∑ i, ∑ j, amplitude i j • (f (E i 0) * g (E j 0))
  have key : ∀ a b : M₂, star c * (f a * g b) * c = expectation a b • (f (E 0 0) * g (E 0 0)) := by
    intro a b
    have hs : ∀ (i k : Fin 2) (x : M₂), E 0 i * x * E k 0 = x i k • E 0 0 := fun i k x => by
      simp [E, Matrix.single_mul_mul_single, Matrix.smul_single]
    simp only [c, expectation, Fin.sum_univ_two, star_add, star_smul, star_prod hc, hE, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, prod_mul_prod hc, hs, map_smul, smul_smul]
    module
  let ψ : A →ₗ[ℂ] ℂ :=
    (8⁻¹ : ℂ) • φ.comp ((LinearMap.mulLeft ℂ (star c)).comp (LinearMap.mulRight ℂ c))
  have hψ : ∀ x, ψ x = φ (star c * x * c) / 8 := fun x => by
    simp [ψ, mul_assoc, div_eq_inv_mul]
  have hval : ∀ a b, ψ (f a * g b) = expectation a b / 8 := fun a b => by
    rw [hψ, key, map_smul, hφ1, smul_eq_mul, mul_one]
  refine ⟨ψ, ⟨fun x => ?_, ?_⟩, hval⟩
  · rw [hψ, show star c * (star x * x) * c = star (x * c) * (x * c) by simp [star_mul, mul_assoc]]
    exact div_nonneg (hφ.apply_star_mul_self_nonneg _) (by norm_num)
  · have h := hval 1 1
    rw [map_one, map_one, one_mul, expectation_one] at h
    rw [h]
    norm_num

/-- A state that vanishes at the projection, with the value `i/4` at the commutator of the averaged
currents. -/
theorem exists_ground_vector :
    ∃ ψ : A →ₗ[ℂ] ℂ, IsState ψ ∧ ψ (f plusMatrix * g plusMatrix) = 0 ∧
      ψ (f (centredMatrix * plusMatrix) * g (plusMatrix * centredMatrix) -
        f (plusMatrix * centredMatrix) * g (centredMatrix * plusMatrix)) = Complex.I / 4 := by
  obtain ⟨ψ, hψ, hval⟩ := exists_isState_expectation hc hne
  refine ⟨ψ, hψ, by rw [hval, expectation_plus, zero_div], ?_⟩
  rw [map_sub, hval, hval, div_sub_div_same, expectation_response]
  ring

end State

section Evolution

variable {A : Type*} [CStarAlgebra A] {P : A} (hP : IsStarProjection P)

/-- The exponential of a multiple of a projection. -/
theorem exp_smul_projection (hP : IsStarProjection P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  let h : (ℂ × ℂ) →ₐ[ℂ] A :=
    { toFun := fun x => x.1 • P + x.2 • (1 - P)
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
          smul_smul, mul_sub, sub_mul, one_mul, mul_one, hPP, sub_self, smul_zero, add_zero]
        module
      map_zero' := by simp
      map_add' := fun x y => by simp [add_smul]; abel
      commutes' := fun r => by
        simp [Algebra.algebraMap_eq_smul_one, ← smul_add] }
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hh : Continuous h := h.toLinearMap.continuous_of_finiteDimensional
  have hz : z • P = h (z, 0) := by
    show _ = z • P + (0 : ℂ) • (1 - P)
    rw [zero_smul, add_zero]
  rw [hz, ← NormedSpace.map_exp h hh]
  show (NormedSpace.exp (z, (0 : ℂ))).1 • P + (NormedSpace.exp (z, (0 : ℂ))).2 • (1 - P) = _
  rw [Prod.fst_exp, Prod.snd_exp, NormedSpace.exp_zero, ← Complex.exp_eq_exp_ℂ]
  module

/-- The unitary `exp (i t P)`. -/
def propagator (t : ℝ) : unitary A :=
  ⟨1 + (Complex.exp (Complex.I * t) - 1) • P, by
    have hPP : P * P = P := hP.isIdempotentElem.eq
    have hc : starRingEnd ℂ (Complex.exp (Complex.I * t)) * Complex.exp (Complex.I * t) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      simp
    have hc' := mul_comm (starRingEnd ℂ (Complex.exp (Complex.I * t))) _ ▸ hc
    rw [Unitary.mem_iff, star_add, star_one, star_smul, hP.isSelfAdjoint.star_eq]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP,
      star_sub, star_one, Complex.star_def]
    constructor
    · linear_combination (norm := module) congrArg (fun r : ℂ => r • P) hc
    · linear_combination (norm := module) congrArg (fun r : ℂ => r • P) hc'⟩

/-- The evolution by the projection. -/
def evolution (t : ℝ) : A ≃⋆ₐ[ℂ] A := Unitary.conjStarAlgAut ℂ A (propagator hP t)

theorem propagator_add (s t : ℝ) : propagator hP (s + t) = propagator hP s * propagator hP t := by
  ext
  show 1 + (Complex.exp (Complex.I * (s + t : ℝ)) - 1) • P =
    (1 + (Complex.exp (Complex.I * s) - 1) • P) * (1 + (Complex.exp (Complex.I * t) - 1) • P)
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    hP.isIdempotentElem.eq]
  module

theorem evolution_add (s t : ℝ) (a : A) :
    evolution hP (s + t) a = evolution hP s (evolution hP t a) := by
  simp [evolution, propagator_add, Unitary.conjStarAlgAut_apply, mul_assoc]

theorem evolution_apply (t : ℝ) (a : A) :
    evolution hP t a = (1 + (Complex.exp (Complex.I * t) - 1) • P) * a *
      (1 + (Complex.exp (-(Complex.I * t)) - 1) • P) := by
  rw [evolution, Unitary.conjStarAlgAut_apply]
  show _ * a * star (1 + (Complex.exp (Complex.I * t) - 1) • P) = _
  rw [star_add, star_one, star_smul, hP.isSelfAdjoint.star_eq, star_sub, star_one, Complex.star_def,
    ← Complex.exp_conj]
  simp [propagator]

theorem continuous_evolution (a : A) : Continuous fun t => evolution hP t a := by
  simp only [evolution_apply]
  fun_prop

/-- The average of a current `i [P, k]` against a weight with transform `i / ω` at `ω = ±1`. -/
theorem integral_evolution_current {W : ℝ → ℝ} (hW : Integrable W)
    (htr : ∀ ω : ℝ, 1 ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) (k : A) :
    ∫ t, (W t : ℂ) • evolution hP t (Complex.I • (P * k - k * P)) =
      -(P * k + k * P - (2 : ℂ) • (P * k * P)) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  set a := P * k - P * k * P with ha
  set b := k * P - P * k * P with hb
  have h1 : ∀ t, evolution hP t (Complex.I • (P * k - k * P)) =
      Complex.I • (Complex.exp (Complex.I * t) • a - Complex.exp (-(Complex.I * t)) • b) := by
    intro t
    have hPa : P * a = a := by rw [ha, mul_sub, ← mul_assoc, hPP, ← mul_assoc, ← mul_assoc, hPP]
    have haP : a * P = 0 := by rw [ha, sub_mul, mul_assoc (P * k) P P, hPP, sub_self]
    have hPb : P * b = 0 := by
      rw [hb, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, hPP, sub_self]
    have hbP : b * P = b := by rw [hb, sub_mul, mul_assoc k, hPP, mul_assoc (P * k) P P, hPP]
    rw [show P * k - k * P = a - b by rw [ha, hb]; abel, map_smul, map_sub, evolution_apply,
      evolution_apply]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPa, haP, hPb,
      hbP, smul_zero, add_zero]
    module
  have hi : ∀ ω : ℝ, Integrable fun t : ℝ => (W t : ℂ) * Complex.exp (Complex.I * ω * t) :=
    fun ω => hW.ofReal.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => le_of_eq (by
      rw [Complex.norm_exp]; simp))
  have hp := hi 1
  have hm := hi (-1)
  have tp := htr 1 (by norm_num)
  have tm := htr (-1) (by norm_num)
  simp only [Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul] at hp hm tp tm
  simp only [h1]
  simp only [smul_sub, smul_smul, mul_left_comm _ Complex.I]
  rw [integral_sub ((hp.const_mul Complex.I).smul_const a) ((hm.const_mul Complex.I).smul_const b),
    integral_smul_const, integral_smul_const, integral_const_mul, integral_const_mul, tp, tm,
    ha, hb]
  simp only [div_one, div_neg, Complex.I_mul_I, mul_neg, neg_neg, one_smul, neg_smul]
  module

end Evolution

section Lattice

variable {V : Type} [DecidableEq V]

/-- A qubit at every site. -/
abbrev Qubits (V : Type) : V → ℕ := fun _ => 2

/-- The operators of one site from the matrices. -/
def siteHom (j : V) : M₂ →⋆ₐ[ℂ] VolumeOp (Qubits V) {j} :=
  let e : (∀ x : ({j} : Finset V), Fin (Qubits V x)) ≃ Fin 2 :=
    { toFun := fun u => u ⟨j, Finset.mem_singleton_self j⟩
      invFun := fun a _ => a
      left_inv := fun u => funext fun ⟨x, hx⟩ => by cases Finset.mem_singleton.1 hx; rfl
      right_inv := fun _ => rfl }
  (Matrix.toEuclideanCLM (n := ∀ x : ({j} : Finset V), Fin (Qubits V x)) (𝕜 := ℂ) :
      Matrix _ _ ℂ →⋆ₐ[ℂ] VolumeOp (Qubits V) {j}).comp
    { toFun := fun M => M.submatrix e e
      map_one' := Matrix.submatrix_one_equiv e
      map_mul' := fun M N => (Matrix.submatrix_mul_equiv M N e e e).symm
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_smul, Matrix.submatrix_one_equiv]
      map_star' := fun M => Matrix.conjTranspose_submatrix M e e |>.symm }

theorem siteHom_injective (j : V) : Function.Injective (siteHom (V := V) j) := fun M N h => by
  refine Matrix.ext fun a b => ?_
  exact congrFun (congrFun ((Matrix.toEuclideanCLM (n := ∀ x : ({j} : Finset V), Fin (Qubits V x))
    (𝕜 := ℂ)).injective h) fun _ => a) fun _ => b

/-- The interaction with one term: the projection of the sites `r`, `u` on `p ⊗ p`. -/
def pairTerm (r u : V) (X : Finset V) : VolumeOp (Qubits V) X :=
  if h : {r, u} = X then
    h ▸ (includeOp (Finset.singleton_subset_iff.2 (Finset.mem_insert_self r {u}))
        (siteHom r plusMatrix) *
      includeOp (Finset.subset_insert r {u}) (siteHom u plusMatrix))
  else 0

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp (Qubits V) X →⋆ₐ[ℂ] A}

/-- The operators of one site in the algebra. -/
def atSite (ι : ∀ X : Finset V, VolumeOp (Qubits V) X →⋆ₐ[ℂ] A) (j : V) : M₂ →⋆ₐ[ℂ] A :=
  (ι {j}).comp (siteHom j)

/-- The commutator of the averaged currents of the numbers of `r` and `u`. -/
def responseOperator (ι : ∀ X : Finset V, VolumeOp (Qubits V) X →⋆ₐ[ℂ] A) (r u : V) : A :=
  atSite ι r (centredMatrix * plusMatrix) * atSite ι u (plusMatrix * centredMatrix) -
    atSite ι r (plusMatrix * centredMatrix) * atSite ι u (centredMatrix * plusMatrix)

variable (hι : IsQuasiLocalAlgebra (Qubits V) ι) {r u : V} (hru : r ≠ u)

include hι

theorem apply_pairTerm :
    ι {r, u} (pairTerm r u {r, u}) = atSite ι r plusMatrix * atSite ι u plusMatrix := by
  rw [pairTerm, dif_pos rfl, map_mul, hι.apply_includeOp, hι.apply_includeOp]
  rfl

theorem apply_volume {Λ : Finset V} (h : {r, u} ⊆ Λ) :
    ι Λ (volumeHamiltonian (pairTerm r u) Λ) = atSite ι r plusMatrix * atSite ι u plusMatrix := by
  rw [hι.apply_volumeHamiltonian, Finset.sum_eq_single_of_mem _ (Finset.mem_powerset.2 h)
    (fun X _ hX => by rw [pairTerm, dif_neg (Ne.symm hX), map_zero]), apply_pairTerm hι]

include hru

theorem commute_atSite (a b : M₂) : Commute (atSite ι r a) (atSite ι u b) :=
  hι.commute_apply (by simpa using hru) _ _

theorem isSelfAdjoint_pairTerm (X : Finset V) : IsSelfAdjoint (pairTerm r u X) := by
  refine hι.injective X ?_
  by_cases h : {r, u} = X
  · subst h
    rw [map_star, apply_pairTerm hι]
    exact (isStarProjection_plus (commute_atSite hι hru)).isSelfAdjoint
  · rw [pairTerm, dif_neg h]; exact congrArg (ι X) (star_zero (VolumeOp (Qubits V) X))

theorem single_mul_single_ne_zero :
    atSite ι r (Matrix.single 0 0 1) * atSite ι u (Matrix.single 0 0 1) ≠ 0 := by
  intro h
  have h1 : atSite ι r (Matrix.single (0 : Fin 2) 0 (1 : ℂ)) = 0 :=
    calc atSite ι r (Matrix.single (0 : Fin 2) 0 (1 : ℂ))
        = ∑ k : Fin 2, atSite ι u (Matrix.single k 0 1) *
            (atSite ι r (Matrix.single 0 0 1) * atSite ι u (Matrix.single 0 0 1)) *
            atSite ι u (Matrix.single 0 k 1) := by
          simp only [← mul_assoc, ← (commute_atSite hι hru _ _).eq]
          simp only [mul_assoc, ← map_mul, Matrix.single_mul_single_same, mul_one]
          rw [← Finset.mul_sum, ← map_sum]
          rw [show ∑ k : Fin 2, Matrix.single k k (1 : ℂ) = 1 by
            ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two], map_one, mul_one]
      _ = 0 := by simp [h]
  have h2 := siteHom_injective r ((hι.injective _ (h1.trans (map_zero (ι {r})).symm)).trans
    (map_zero (siteHom r)).symm)
  simpa using congrFun (congrFun h2 0) 0

/-- A state of value zero on the projection is a ground state. -/
theorem isGroundState_of_apply_eq_zero {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ)
    (h0 : ψ (atSite ι r plusMatrix * atSite ι u plusMatrix) = 0) :
    IsGroundState ι (pairTerm r u) ψ := by
  refine ⟨hι, hψ, isSelfAdjoint_pairTerm hι hru, fun X a => ?_⟩
  set P := atSite ι r plusMatrix * atSite ι u plusMatrix
  have hP : IsStarProjection P := isStarProjection_plus (commute_atSite hι hru)
  refine ⟨P * ι X a - ι X a * P, tendsto_const_nhds.congr'
    ((eventually_ge_atTop {r, u}).mono fun Λ hΛ => by beta_reduce; rw [apply_volume hι hΛ]), ?_⟩
  let φ : StrongDual ℂ A := ψ.mkContinuous 1 fun x => by rw [one_mul]; exact hψ.norm_apply_le x
  have hz : φ (star P * P) = 0 := by
    rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]; exact h0
  have h2 : ψ (star (ι X a) * (ι X a * P)) = 0 := by
    rw [← mul_assoc]
    exact CStarAlgebra.IsState.mul_eq_zero (φ := φ) hψ hz _
  rw [mul_sub, map_sub, h2, sub_zero, show star (ι X a) * (P * ι X a) =
      star (P * ι X a) * (P * ι X a) by
    rw [star_mul, hP.isSelfAdjoint.star_eq, mul_assoc (star _) P, ← mul_assoc P P,
      hP.isIdempotentElem.eq]]
  exact hψ.apply_star_mul_self_nonneg _

/-- The finite-volume evolutions tend to the evolution by the projection. -/
theorem tendsto_evolution (t : ℝ) (X : Finset V) (a : VolumeOp (Qubits V) X) :
    Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) •
        ι Λ (volumeHamiltonian (pairTerm r u) Λ)) * ι X a *
      NormedSpace.exp (-((Complex.I * t) • ι Λ (volumeHamiltonian (pairTerm r u) Λ)))) atTop
      (𝓝 (evolution (isStarProjection_plus (commute_atSite hι hru)) t (ι X a))) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop {r, u}).mono fun Λ hΛ => ?_)
  beta_reduce
  rw [apply_volume hι hΛ, ← neg_smul,
    exp_smul_projection (isStarProjection_plus (commute_atSite hι hru)),
    exp_smul_projection (isStarProjection_plus (commute_atSite hι hru)), evolution_apply]

/-- In a state of value `i/4` on `responseOperator` the currents of the numbers of the two sites,
averaged over the dynamics against a weight with transform `i / ω` at `ω = ±1`, have the response
`-1/4`. -/
theorem response_eq {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : ∀ (t : ℝ) (X : Finset V) (a : VolumeOp (Qubits V) X),
      Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) •
          ι Λ (volumeHamiltonian (pairTerm r u) Λ)) * ι X a *
        NormedSpace.exp (-((Complex.I * t) • ι Λ (volumeHamiltonian (pairTerm r u) Λ))))
        atTop (𝓝 (τ t (ι X a))))
    {ψ : A →ₗ[ℂ] ℂ} (hψ : ψ (responseOperator ι r u) = Complex.I / 4) {W : ℝ → ℝ}
    (hW : Integrable W) (htr : ∀ ω : ℝ, 1 ≤ |ω| →
      ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω) :
    let J : V → A := fun j => ∫ t, (W t : ℂ) • τ t
      (Complex.I • (ι {r, u} (pairTerm r u {r, u}) * ι {j} (siteHom j numberMatrix) -
        ι {j} (siteHom j numberMatrix) * ι {r, u} (pairTerm r u {r, u})))
    Complex.I * ψ (J r * J u - J u * J r) = -1 / 4 := by
  intro J
  have hc := commute_atSite hι hru
  set P := atSite ι r plusMatrix * atSite ι u plusMatrix with hPdef
  have hP : IsStarProjection P := isStarProjection_plus hc
  have hev : ∀ (t : ℝ) (X : Finset V) (a : VolumeOp (Qubits V) X),
      τ t (ι X a) = evolution hP t (ι X a) := fun t X a =>
    tendsto_nhds_unique (hτ t X a) (tendsto_evolution hι hru t X a)
  have hJ : ∀ j, j = r ∨ j = u → J j =
      -(P * atSite ι j numberMatrix + atSite ι j numberMatrix * P -
        (2 : ℂ) • (P * atSite ι j numberMatrix * P)) := by
    intro j hj
    have hjs : ({j} : Finset V) ⊆ {r, u} := by simpa [eq_comm] using hj
    have hloc : Complex.I • (P * atSite ι j numberMatrix - atSite ι j numberMatrix * P) =
        ι {r, u} (Complex.I • (pairTerm r u {r, u} * includeOp hjs (siteHom j numberMatrix) -
          includeOp hjs (siteHom j numberMatrix) * pairTerm r u {r, u})) := by
      rw [map_smul, map_sub, map_mul, map_mul, hι.apply_includeOp, apply_pairTerm hι]
      rfl
    rw [← integral_evolution_current hP hW htr, hloc]
    simp only [J, ← hev]
    rw [← hloc, apply_pairTerm hι]
    rfl
  rw [hJ r (Or.inl rfl), hJ u (Or.inr rfl), plus_current_left hc, hPdef,
    (hc plusMatrix plusMatrix).eq, plus_current_left (fun a b => (hc b a).symm),
    ← (hc plusMatrix centredMatrix).eq, commutator_currents hc]
  rw [responseOperator] at hψ
  rw [hψ]
  linear_combination (1 / 4 : ℂ) * Complex.I_mul_I

omit hι in
/-- **The model.** On a quasi-local algebra of qubits the one projection term has a dynamics and a
ground state with the value `i/4` on the operator of the response. -/
theorem exists_model :
    ∃ (A : Type) (_ : CStarAlgebra A) (ι : ∀ X : Finset V, VolumeOp (Qubits V) X →⋆ₐ[ℂ] A)
      (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (ψ : A →ₗ[ℂ] ℂ),
      IsQuasiLocalAlgebra (Qubits V) ι ∧ (∀ X, IsSelfAdjoint (pairTerm r u X)) ∧
        (∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a)) ∧
        (∀ a : A, Continuous fun t => τ t a) ∧
        (∀ (t : ℝ) (X : Finset V) (a : VolumeOp (Qubits V) X),
          Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) •
              ι Λ (volumeHamiltonian (pairTerm r u) Λ)) * ι X a *
            NormedSpace.exp (-((Complex.I * t) • ι Λ (volumeHamiltonian (pairTerm r u) Λ))))
            atTop (𝓝 (τ t (ι X a)))) ∧
        IsGroundState ι (pairTerm r u) ψ ∧ ψ (responseOperator ι r u) = Complex.I / 4 := by
  obtain ⟨A, _, ι, hι⟩ := exists_isQuasiLocalAlgebra (Qubits V) fun _ => one_le_two
  have hc := commute_atSite hι hru
  have hP := isStarProjection_plus hc
  obtain ⟨ψ, hψ, h0, hD⟩ := exists_ground_vector hc (single_mul_single_ne_zero hι hru)
  exact ⟨A, _, ι, evolution hP, ψ, hι, isSelfAdjoint_pairTerm hι hru, evolution_add hP,
    continuous_evolution hP, tendsto_evolution hι hru,
    isGroundState_of_apply_eq_zero hι hru hψ h0, hD⟩

end Lattice

end Quantum.Lattice.TwoSiteResponse
