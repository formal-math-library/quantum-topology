import Canon.Other.Proofs.Lemmas.Analysis.SimplePole
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# The parameters at which the multiples of a residue are non-resonant

For an element `A` of a Banach algebra the `z` at which `z • A` is non-resonant form an open set
containing zero. In a finite-dimensional algebra its complement is countable, so finitely many
such sets meet in a connected set; and it contains every irrational `z` when the spectrum of `A` is
rational, the eigenvalues of the bracket with `A` being differences of points of that spectrum.

## Main definitions

* `Canon.SimplePole.nonResonantSet`: the parameters `z` with `z • A` non-resonant.
-/

noncomputable section

open Set Filter Topology Polynomial

namespace Canon.SimplePole

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The parameters `z` at which `z • A` is non-resonant. -/
def nonResonantSet (A : 𝔸) : Set ℂ := {z | IsNonResonant (z • A)}

/-- The bracket is linear in the element. -/
theorem bracket_smul (z : ℂ) (A : 𝔸) : bracket (z • A) = z • bracket A :=
  ContinuousLinearMap.ext fun X => by simp [bracket_apply, smul_sub]

section Complete

variable [CompleteSpace 𝔸]

/-- The parameters of non-resonance form an open set. -/
theorem isOpen_nonResonantSet (A : 𝔸) : IsOpen (nonResonantSet A) :=
  isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨K, hK⟩ := exists_eventually_norm_inverse_shifted_le (D := fun w : ℂ => w • A)
      (z₀ := z) (by fun_prop) hz
    exact hK.mono fun w hw => hw.1

/-- Zero is a parameter of non-resonance. -/
theorem zero_mem_nonResonantSet (A : 𝔸) : (0 : ℂ) ∈ nonResonantSet A := fun m hm =>
  isUnit_shifted_of_norm_lt (by
    rw [bracket_smul, zero_smul ℂ (bracket A), norm_zero]
    exact_mod_cast hm)

end Complete

variable [FiniteDimensional ℂ 𝔸]

/-- A resonance gives an eigenvector of the bracket with eigenvalue a positive integer over the
parameter. -/
theorem exists_eigenvalue_of_not_mem {A : 𝔸} {z : ℂ} (hz : z ∉ nonResonantSet A) :
    ∃ m : ℕ, 0 < m ∧ ∃ μ : ℂ, Module.End.HasEigenvalue (bracket A).toLinearMap μ ∧
      z * μ = m := by
  simp only [nonResonantSet, mem_ofPred_eq, IsNonResonant, not_forall] at hz
  obtain ⟨m, hm, hu⟩ := hz
  obtain ⟨X, hX, hX0⟩ : ∃ X : 𝔸, shifted (z • A) m X = 0 ∧ X ≠ 0 := by
    by_contra! h
    have hinj : Function.Injective (shifted (z • A) m).toLinearMap :=
      (injective_iff_map_eq_zero _).2 h
    refine hu ⟨(ContinuousLinearEquiv.unitsEquiv ℂ 𝔸).symm
      (LinearEquiv.ofBijective (shifted (z • A) m).toLinearMap
        ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv, rfl⟩
  simp only [shifted, bracket_smul] at hX
  have hX' : (m : ℂ) • X = z • bracket A X := sub_eq_zero.1 (by simpa using hX)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero] at hX'
    exact hX'.elim hm' hX0
  refine ⟨m, hm, z⁻¹ * m, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul]⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hX0⟩
  rw [ContinuousLinearMap.coe_coe, mul_smul, hX', smul_smul, inv_mul_cancel₀ hz0, one_smul]

/-- In finite dimension only countably many parameters are resonant. -/
theorem countable_compl_nonResonantSet (A : 𝔸) : (nonResonantSet A)ᶜ.Countable := by
  refine Set.Countable.mono (fun z hz => ?_)
    ((((Module.End.finite_spectrum (bracket A).toLinearMap).subset
      (fun μ h => Module.End.hasEigenvalue_iff_mem_spectrum.1 h :
        {μ | Module.End.HasEigenvalue (bracket A).toLinearMap μ} ⊆ _)).countable.prod
      (countable_univ (α := ℕ))).image fun p => (p.2 : ℂ) / p.1)
  obtain ⟨m, hm, μ, hμ, e⟩ := exists_eigenvalue_of_not_mem hz
  refine ⟨(μ, m), ⟨hμ, mem_univ m⟩, ?_⟩
  have hμ0 : μ ≠ 0 := fun h => by
    rw [h, mul_zero] at e
    exact hm.ne (by exact_mod_cast e)
  dsimp only
  rw [← e, mul_div_assoc, div_self hμ0, mul_one]

/-- An open set of parameters with countable complement is connected. -/
theorem isPreconnected_iInter_nonResonantSet {ι : Type*} [Countable ι] (A : ι → 𝔸) :
    IsPreconnected (⋂ i, nonResonantSet (A i)) := by
  rw [← compl_compl (⋂ i, nonResonantSet (A i)), compl_iInter]
  refine (Set.Countable.isConnected_compl_of_one_lt_rank ?_
    (countable_iUnion fun i => countable_compl_nonResonantSet (A i))).isPreconnected
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

omit [FiniteDimensional ℂ 𝔸] in
/-- A root of the minimal polynomial lies in the spectrum. -/
theorem mem_spectrum_of_isRoot_minpoly {A : 𝔸} (hA : IsIntegral ℂ A) {r : ℂ}
    (hr : (minpoly ℂ A).IsRoot r) : r ∈ spectrum ℂ A := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.2 hr
  refine spectrum.mem_iff.2 fun hu => ?_
  have hq0 : q ≠ 0 := fun h => minpoly.ne_zero hA (by rw [hq, h, mul_zero])
  have e := minpoly.aeval ℂ A
  rw [hq, map_mul, aeval_sub, aeval_X, aeval_C] at e
  have hq' : aeval A q = 0 :=
    (by simpa using hu.neg : IsUnit (A - algebraMap ℂ 𝔸 r)).mul_right_eq_zero.1 e
  have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℂ A hq0 hq')
  rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq0,
    Polynomial.natDegree_X_sub_C] at this
  omega

/-- An eigenvalue of the bracket is a difference of two points of the spectrum. -/
theorem exists_spectrum_sub_eq {A : 𝔸} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (bracket A).toLinearMap μ) :
    ∃ r ∈ spectrum ℂ A, ∃ s ∈ spectrum ℂ A, μ = r - s := by
  obtain ⟨X, hX, hX0⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, bracket_apply] at hX
  by_contra! h
  set B := A + algebraMap ℂ 𝔸 μ
  have hAX : A * X = X * B := by
    rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def, ← hX]
    abel
  have hp : ∀ p : ℂ[X], aeval A p * X = X * aeval B p := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
    | monomial k a =>
      have hk : A ^ k * X = X * B ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, mul_assoc, hAX, ← mul_assoc, ih, mul_assoc, ← pow_succ]
      rw [aeval_monomial, aeval_monomial, mul_assoc, hk, ← mul_assoc,
        Algebra.commutes a X, mul_assoc]
  have hA : IsIntegral ℂ A := Algebra.IsIntegral.isIntegral A
  have hu : IsUnit (aeval B (minpoly ℂ A)) := by
    by_contra hnu
    rw [(IsAlgClosed.splits (minpoly ℂ A)).eq_prod_roots_of_monic (minpoly.monic hA)] at hnu
    obtain ⟨r, hr, hroot⟩ := spectrum.exists_mem_of_not_isUnit_aeval_prod hnu
    refine h r (mem_spectrum_of_isRoot_minpoly hA hroot) (r - μ) ?_ (sub_sub_cancel r μ).symm
    rw [spectrum.mem_iff] at hr ⊢
    convert hr using 2
    rw [map_sub]
    simp only [B]
    abel
  refine hX0 ?_
  have := hp (minpoly ℂ A)
  rw [minpoly.aeval, zero_mul] at this
  exact (hu.mul_left_eq_zero).1 this.symm

/-- With rational spectrum every irrational parameter is non-resonant. -/
theorem mem_nonResonantSet_of_spectrum {A : 𝔸}
    (hA : spectrum ℂ A ⊆ range ((↑) : ℚ → ℂ)) {z : ℂ} (hz : z ∉ range ((↑) : ℚ → ℂ)) :
    z ∈ nonResonantSet A := by
  by_contra hz'
  obtain ⟨m, hm, μ, hμ, e⟩ := exists_eigenvalue_of_not_mem hz'
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_spectrum_sub_eq hμ
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := hA hr, hA hs
  refine hz ⟨(m : ℚ) / (a - b), ?_⟩
  have h0 : (a : ℂ) - b ≠ 0 := fun h => by
    rw [h, mul_zero] at e
    exact hm.ne (by exact_mod_cast e)
  push_cast
  rw [← e, mul_div_assoc, div_self h0, mul_one]

end Canon.SimplePole
