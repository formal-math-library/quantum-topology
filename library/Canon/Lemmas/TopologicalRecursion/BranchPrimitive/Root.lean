/-
The non-perturbative root with its base point at a branchpoint of any curve.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Iterated
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Kernel

/-!
# The root with its base point at a branchpoint

The integrals of the forms of the topological recursion from a branchpoint are the values of their
primitives with the constant zero.  With these integrals the kernel `ψ^[2|2]` has the square root
that Borot and Eynard compare with the coloured Jones polynomials.

## Main result

* `TopologicalRecursion.isRamifiedRoot_iff_branchIntegral`
-/

noncomputable section

open Filter Set FurtherTheory Supplements.RamifiedRoot
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}
  {S : EynardOrantin.SpectralCurve x ℓ A B} {σ : X → X} {γ : ℝ → X} {z : ℝ → ℂ}

/-- The integrals of the forms of the recursion over a path from a branchpoint, its image under the
involution and the cycles. -/
theorem iteratedBranchIntegral_comp (hσ : IsInversion x ℓ σ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ)
    (h0 : γ 0 ∈ S.ramification) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hB : ∀ i s, B i s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) {h n : ℕ}
    (hn : 2 < 2 * h + n) (e : Fin n → Fin 2 ⊕ Fin g) :
    iteratedBranchIntegral S n (Sum.elim ![γ, σ ∘ γ] B ∘ e) (S.form h n) =
      iteratedFinitePart z n (Sum.elim ![γ, σ ∘ γ] B ∘ e) (S.form h n) := by
  obtain ⟨hz0, h2⟩ := exists_hasFinitePart_of_mem_ramification hσ hγ h0 h1 (fun i s _ => hB i s) hz
    hz2
  have hσγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
    ((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1,
      -1 * z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du (σ ∘ γ) t := fun s hs => by
    simp only [formAlong_du_comp hσ hγ, Pi.neg_apply, intervalIntegral.integral_neg, ← hz2 s hs,
      neg_one_mul]
  refine iteratedBranchIntegral_form hn (fun j => ?_) (fun j => (h2 (e j)).1) hz0 fun j hj i => ?_
  · rcases h4 : e j with k | k
    · fin_cases k <;> simpa [h4]
    · simpa [h4] using (S.isMarking.contMDiff k).2
  · rcases h4 : e j with k | k
    · fin_cases k
      · simpa [h4] using exists_hasBranchIntegral_evenForm i hγ h0 h1 hz one_ne_zero
          (by simpa only [one_mul] using hz2)
      · simpa [h4] using exists_hasBranchIntegral_evenForm i hσγ
          ((involution_mem_ramification hσ).2 h0)
          (fun s hs h => h1 s hs ((involution_mem_ramification hσ).1 h)) hz
          (neg_ne_zero.2 one_ne_zero) h3
    · exact (hB k 0 (by simpa [h4] using hj)).elim

/-- **The base point at a branchpoint of any A-spectral curve.**  Let the path `γ` lead from a
branchpoint `o` to the point `p`.  Then `J^np(p) = r T` is the square root of the kernel
`ψ^[2|2](p, o; σ p, σ o)` with the primitives of p.46 whose constants `C_i` are zero: the integrals
of the forms `ω^h_n` from `o` and `σ o` are the values at `p` and `σ p` of the primitives `Q` whose
values at two conjugate points near the branchpoint have a sum that tends to zero.  On the curves of
p.45 these are the right side of the formula that contains `C_i`, with `C_i = 0`:
`TopologicalRecursion.PalindromicCurve.branchIntegral_add_branchIntegral_comp`.  Every form has
exactly one such integral: `TopologicalRecursion.existsUnique_hasBranchIntegral_form`.  Integrals
that converge are the ordinary ones: `TopologicalRecursion.hasBranchIntegral_integralAlong`.

The number of the kernel grows like `1 / z` at the branchpoint, where `z = √(u - u(o))`, and a
factor of it is free in the conjecture of p.35.  So `E` is the limit of the product of `z` and the
factor made of prime forms.  The cycles `B` meet no branchpoint, as the forms have poles there. -/
theorem isRamifiedRoot_iff_branchIntegral {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ} {μ ν : Fin g → ℂ}
    {v : ℝ → ℂ} {ħ r : ℂ} {T : PowerSeries ℂ} (h0 : γ 0 ∈ S.ramification)
    (hB : ∀ i s, B i s ∉ S.ramification) :
    IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔
      (∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) ∧ IsLogBranch ℓ γ v ∧
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
        r ≠ 0 ∧ PowerSeries.constantCoeff T = 1 ∧
        ∃ E, Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
          (r, T) ^ 2 =
            kernelWith S (iteratedBranchIntegral S) E vA vB μ ν ħ ![γ, σ ∘ γ] ![v, -v] := by
  have key (h : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
      (hv : IsLogBranch ℓ γ v) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ)
      (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) (hz : ContinuousOn z (Icc 0 1))
      (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) :
      IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T ↔ r ≠ 0 ∧ PowerSeries.constantCoeff T = 1 ∧
        ∃ E, Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
          (r, T) ^ 2 =
            kernelWith S (iteratedBranchIntegral S) E vA vB μ ν ħ ![γ, σ ∘ γ] ![v, -v] := by
    rw [isRamifiedRoot_iff_kernelWith h hv hγ h0 h1 (fun i s _ => hB i s) hz hz2]
    simp only [kernelWith_congr fun h n hn e =>
      iteratedBranchIntegral_comp hσ (hγ.of_le (by simp)) h0 h1 hB hz hz2 hn e]
  constructor
  · intro H
    obtain ⟨h, hv, hγ, h1, hz, hz2, -⟩ := isRamifiedRoot_and_mem_iff.1 ⟨H, h0⟩
    have h2 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification := fun s hs hs' =>
      hs.1.ne' ((h1 s (Ioc_subset_Icc_self hs)).1 hs')
    exact ⟨h, hv, hγ, h2, hz, hz2, (key h hv hγ h2 hz hz2).1 H⟩
  · rintro ⟨h, hv, hγ, h1, hz, hz2, H⟩
    exact (key h hv hγ h1 hz hz2).2 H

end TopologicalRecursion

end
