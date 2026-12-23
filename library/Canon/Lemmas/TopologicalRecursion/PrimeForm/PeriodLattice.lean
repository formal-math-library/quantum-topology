/-
Functions without zero on a compact Riemann surface and the lattice of periods.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking

/-!
# The lattice of periods

Let `η k` be the holomorphic forms dual to the cycles `A i` of a symplectic basis and `τ` their
periods along the cycles `B i`.  The logarithmic `∂̄` of a smooth function without zero pairs with
the forms `η k` to `π` times a vector of `ℤ^g + τ ℤ^g`.

## Main definition

* `TopologicalRecursion.periodLattice τ`: the lattice.

## Main result

* `TopologicalRecursion.exists_mem_periodLattice`: the pairings with a weak solution of the zero
  divisor.
-/

noncomputable section

open Set Filter StableMappingClass.Moduli RiemannSurface CurveField.Complex
open FurtherTheory.RiemannRelations
open scoped Topology Manifold ComplexConjugate Real

namespace TopologicalRecursion

variable {g : ℕ}

/-- The lattice `ℤ^g + τ ℤ^g`. -/
def periodLattice (τ : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) where
  carrier := {w | ∃ m n : Fin g → ℤ, w = (fun k => (m k : ℂ)) + τ.mulVec fun k => (n k : ℂ)}
  zero_mem' := ⟨0, 0, by ext; simp [Matrix.mulVec, dotProduct]⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
    refine ⟨m + m', n + n', ?_⟩
    have h : (fun k => ((n + n') k : ℂ)) = (fun k => (n k : ℂ)) + fun k => (n' k : ℂ) := by
      ext; simp
    rw [h, Matrix.mulVec_add]
    ext k
    simp only [Pi.add_apply, Int.cast_add]
    ring
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    refine ⟨-m, -n, ?_⟩
    have h : (fun k => ((-n) k : ℂ)) = -fun k => (n k : ℂ) := by
      ext; simp
    rw [h, Matrix.mulVec_neg]
    ext k
    simp only [Pi.add_apply, Pi.neg_apply, Int.cast_neg]
    ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- The integral along a loop of a holomorphic form `ξ` has an imaginary part in `π ℤ` if the
conjugate of `ξ` is the logarithmic `∂̄` of a function without zero. -/
theorem exists_im_loopIntegral_eq {f : X → ℂ} {ξ : atlas ℂ X → ℂ → ℂ}
    (hf : IsWeakSolution (0 : X →₀ ℤ) f fun e z => conj (ξ e z)) (hξ : ξ ∈ holomorphicOneForms X)
    {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hγ1 : γ 1 = γ 0) :
    ∃ n : ℤ, (loopIntegral ξ γ).im = π * n := by
  obtain ⟨v, hv, hv0, hvd, -⟩ := hf.exists_unit_eq
  have h := mul_exp_eq_mul_exp hv hvd hξ hγ.continuous (isPrimitiveAlong_integral hξ hγ) 1 0
  rw [hγ1, intervalIntegral.integral_same, map_zero, sub_zero, Complex.exp_zero] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (mul_left_cancel₀ (hv0 _) h)
  refine ⟨n, ?_⟩
  have h1 := congrArg Complex.im hn
  simp only [Complex.sub_im, Complex.conj_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat] at h1
  rw [loopIntegral]
  linarith

variable {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}

/-- **Periods.** The logarithmic `∂̄` of a function without zero pairs with the normalised forms to
`π` times a vector of the lattice of periods. -/
theorem exists_mem_periodLattice (h : IsPeriodData A B η τ) {f : X → ℂ}
    {σ : atlas ℂ X → ℂ → ℂ} (hf : IsWeakSolution (0 : X →₀ ℤ) f σ) :
    ∃ w ∈ periodLattice τ, ∀ k, formPairing σ (formOf (η k)) = π * w k := by
  have hg := FurtherTheory.Marking.finrank_eq h.isMarking
  have hc := FurtherTheory.Marking.isCanonicalLoopSystem h.isMarking
  have hη : ∀ k, formOf (η k) ∈ holomorphicOneForms X := fun k => formOf_mem (h.holomorphic k)
  obtain ⟨ξ, hξ⟩ := formToDual_surjective (dualPairing X ⟨σ, hf.mem⟩)
  have hξσ : ∀ θ ∈ holomorphicOneForms X, formPairing (fun e z => conj (ξ.1 e z)) θ =
      formPairing σ θ := fun θ hθ => LinearMap.congr_fun hξ ⟨θ, hθ⟩
  have hcξ := conjForm_mem ξ.2
  obtain ⟨u, hu, hud⟩ := (exists_dbar_eq_iff (sub_mem hcξ hf.mem)).2 fun θ hθ => by
    rw [sub_eq_add_neg, formPairing_add_left hcξ (neg_mem hf.mem) hθ,
      formPairing_neg_left hf.mem hθ, hξσ θ hθ, add_neg_cancel]
  have hf' := hf.exp_smul hu
  rw [hud, add_sub_cancel] at hf'
  have hper : ∀ {γ : ℝ → X}, Function.Periodic γ 1 → γ 1 = γ 0 := fun h => by simpa using h 0
  choose m hm using fun i => exists_im_loopIntegral_eq hf' ξ.2 (hc.isSimpleLoop_B i).contMDiff
    (hper (hc.isSimpleLoop_B i).periodic)
  choose n hn using fun i => exists_im_loopIntegral_eq hf' ξ.2 (hc.isSimpleLoop_A i).contMDiff
    (hper (hc.isSimpleLoop_A i).periodic)
  refine ⟨_, ⟨m, -n, rfl⟩, fun k => ?_⟩
  obtain ⟨h1, h2⟩ := riemann_bilinear hg hc ξ.2 (hη k)
  rw [hξσ _ (hη k)] at h2
  have h3 := congrArg₂ (· - ·) h1 h2
  simp only [← Finset.sum_sub_distrib, loopIntegral_formOf, h.periodA, h.periodB] at h3
  have h4 : ∀ w : ℂ, w - conj w = 2 * Complex.I * (w.im : ℂ) := fun w => by
    apply Complex.ext <;> simp
    ring
  have h5 : ∑ i, ((loopIntegral ξ.1 (A i) - conj (loopIntegral ξ.1 (A i))) * τ k i -
      (loopIntegral ξ.1 (B i) - conj (loopIntegral ξ.1 (B i))) * if k = i then 1 else 0) =
        -(2 * Complex.I * formPairing σ (formOf (η k))) := by
    rw [← zero_sub, ← h3]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h4, hm, hn, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true] at h5
  refine mul_left_cancel₀ (show (2 * Complex.I : ℂ) ≠ 0 by simp) ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Pi.neg_apply, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib]
  rw [← neg_eq_iff_eq_neg] at h5
  rw [← h5, neg_sub, ← sub_eq_add_neg, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end TopologicalRecursion

end
