/-
The residue as a Laurent coefficient.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# The residue of a meromorphic function is its Laurent coefficient

## Main results

* `TopologicalRecursion.hasResidue_of_eq_principal_add`: the residue is the coefficient of
  `(z - a)⁻¹`.
* `TopologicalRecursion.hasResidue_iff_laurentCoefficient`: for a meromorphic function the
  residue is this coefficient and nothing else.
* `TopologicalRecursion.hasResidue_div_pow`: the residue of `g z / (z - a)^(n + 1)`.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology Nat

variable {f g h : ℂ → ℂ} {a v : ℂ}

/-- The residue of `Σ c k (z - a)^(-(k + 1)) + h z` is `c 0`. -/
theorem hasResidue_of_eq_principal_add (N : ℕ) (c : ℕ → ℂ) (hh : AnalyticAt ℂ h a)
    (he : ∀ᶠ z in 𝓝[≠] a,
      f z = (∑ k ∈ Finset.range (N + 1), c k * ((z - a) ^ (k + 1))⁻¹) + h z) :
    HasResidue f a (c 0) := by
  have := ((hasCircleResidue_sum (Finset.range (N + 1)) fun k _ =>
    (hasCircleResidue_pow_inv a (k + 1)).const_mul (c k)).add
      (hasCircleResidue_analytic hh)).congr he
  simpa using this.hasResidue

/-- **The residue is the Laurent coefficient**: a function meromorphic at `a` is a principal part
plus an analytic function, and the coefficient of `(z - a)⁻¹` is its only residue. -/
theorem hasResidue_iff_laurentCoefficient (hf : MeromorphicAt f a) :
    ∃ (N : ℕ) (c : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h a ∧
      (∀ᶠ z in 𝓝[≠] a,
        f z = (∑ k ∈ Finset.range (N + 1), c k * ((z - a) ^ (k + 1))⁻¹) + h z) ∧
      ∀ v, HasResidue f a v ↔ v = c 0 := by
  obtain ⟨N, c, h, hh, he⟩ := exists_eq_sum_add_analyticAt hf
  refine ⟨N, fun k => if k < N then c k else 0, h, hh, ?_, ?_⟩
  · filter_upwards [he] with z hz
    rw [hz, Finset.sum_range_succ, if_neg (lt_irrefl N), zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (Finset.mem_range.1 hk)]
  · have hc := hasResidue_of_eq_principal_add (f := f) N
      (fun k => if k < N then c k else 0) hh (by
        filter_upwards [he] with z hz
        rw [hz, Finset.sum_range_succ, if_neg (lt_irrefl N), zero_mul, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [if_pos (Finset.mem_range.1 hk)])
    exact fun v => ⟨fun hv => hv.unique hc, fun hv => hv ▸ hc⟩

/-- The residue of `g z / (z - a)^(n + 1)` is the `n`th Taylor coefficient of `g`. -/
theorem hasResidue_div_pow (hg : AnalyticAt ℂ g a) (n : ℕ) :
    HasResidue (fun z => g z / (z - a) ^ (n + 1)) a (iteratedDeriv n g a / n !) :=
  (hasCircleResidue_div_pow hg n).hasResidue

/-- Residues of meromorphic functions are linear. -/
theorem hasResidue_add_const_mul (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) (b : ℂ)
    {w : ℂ} (hv : HasResidue f a v) (hw : HasResidue g a w) :
    HasResidue (fun z => f z + b * g z) a (v + b * w) := by
  rw [hv.unique (hasResidue_residue hf), hw.unique (hasResidue_residue hg)]
  exact ((hasCircleResidue_residue hf).add
    ((hasCircleResidue_residue hg).const_mul b)).hasResidue

end TopologicalRecursion
