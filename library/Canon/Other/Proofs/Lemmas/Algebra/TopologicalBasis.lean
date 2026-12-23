import Canon.Other.Proofs.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.Algebra.Adic.Parameter
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Finset.Lattice.Basic

/-!
# A criterion for topological bases

A family in a module over `k[[ℏ]]` is a topological basis as soon as every element is a convergent
combination of it and some `k[[ℏ]]`-linear functionals are, modulo `ℏ`, linearly independent on
it; conversely the coordinates of a topological basis are functionals.
-/

open PowerSeries

noncomputable section

namespace Canon

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M]
  {ι Ω : Type*} {b : ι → M}

/-- If functionals are linearly independent modulo `ℏ` on a family, a combination of finitely many
members which they send into the multiples of `ℏ ^ N` has coefficients divisible by `ℏ ^ N`. -/
theorem dvd_coefficient_of_separates (f : Ω → M →ₗ[PowerSeries k] PowerSeries k)
    (hind : LinearIndependent k fun σ ω ↦ constantCoeff (f ω (b σ))) :
    ∀ (N : ℕ) (e : ι → PowerSeries k) (s : Finset ι),
      (∀ ω, (X : PowerSeries k) ^ N ∣ f ω (∑ σ ∈ s, e σ • b σ)) →
        ∀ σ ∈ s, (X : PowerSeries k) ^ N ∣ e σ
  | 0, e, _, _, σ, _ => by rw [pow_zero]; exact one_dvd _
  | N + 1, e, s, h, σ, hσ => by
    classical
    have ih := dvd_coefficient_of_separates f hind N e s
      fun ω ↦ (pow_dvd_pow X N.le_succ).trans (h ω)
    choose e' he' using ih
    have h₀ := linearIndependent_iff'.1 hind s
      (fun σ ↦ if hσ : σ ∈ s then constantCoeff (e' σ hσ) else 0) ?_ σ hσ
    · rw [he' σ hσ, pow_succ]
      exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simpa [hσ] using h₀))
    · funext ω
      obtain ⟨z, hz⟩ := h ω
      have e₁ : f ω (∑ σ ∈ s, e σ • b σ) =
          X ^ N * ∑ σ ∈ s.attach, e' σ.1 σ.2 * f ω (b σ.1) := by
        rw [← Finset.sum_attach, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [map_smul, smul_eq_mul, he' σ.1 σ.2, mul_assoc]
      have e₂ : constantCoeff (∑ σ ∈ s.attach, e' σ.1 σ.2 * f ω (b σ.1)) = 0 := by
        have := congrArg (coeff (0 + N)) (e₁.symm.trans hz)
        rw [coeff_X_pow_mul, pow_succ, mul_assoc, coeff_X_pow_mul] at this
        simpa using this
      rw [map_sum] at e₂
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← Finset.sum_attach]
      refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_) e₂
      rw [dif_pos σ.2, map_mul]

/-- A family is a topological basis if every element is a convergent combination of it and some
functionals are linearly independent modulo `ℏ` on it. -/
theorem IsTopologicalBasis.of_separates
    (hM : IsAdicComplete (Ideal.span {(X : PowerSeries k)}) M)
    (hex : ∀ x : M, ∃ c : ι → PowerSeries k, ∀ N : ℕ, ∃ s : Finset ι,
      (∀ σ ∉ s, (X : PowerSeries k) ^ N ∣ c σ) ∧
        ∃ y : M, x - ∑ σ ∈ s, c σ • b σ = (X : PowerSeries k) ^ N • y)
    (f : Ω → M →ₗ[PowerSeries k] PowerSeries k)
    (hind : LinearIndependent k fun σ ω ↦ constantCoeff (f ω (b σ))) :
    IsTopologicalBasis (k := k) b := ⟨hM, fun x ↦ by
  classical
  obtain ⟨c, hc⟩ := hex x
  refine ⟨c, hc, fun c' hc' ↦ funext fun σ ↦ PowerSeries.ext fun m ↦ ?_⟩
  obtain ⟨s, hs, y, hy⟩ := hc (m + 1)
  obtain ⟨s', hs', y', hy'⟩ := hc' (m + 1)
  set t := insert σ (s ∪ s')
  have key : ∀ (c : ι → PowerSeries k) (u : Finset ι) (y : M), u ⊆ t →
      (∀ τ ∉ u, (X : PowerSeries k) ^ (m + 1) ∣ c τ) →
      x - ∑ τ ∈ u, c τ • b τ = (X : PowerSeries k) ^ (m + 1) • y →
      ∀ ω, (X : PowerSeries k) ^ (m + 1) ∣ f ω x - f ω (∑ τ ∈ t, c τ • b τ) := by
    intro c u y hu hdvd hy ω
    rw [← Finset.sum_sdiff hu, map_add, ← sub_sub, sub_right_comm]
    refine dvd_sub ?_ ?_
    · rw [← map_sub, hy, map_smul, smul_eq_mul]
      exact dvd_mul_right _ _
    · rw [map_sum]
      refine Finset.dvd_sum fun τ hτ ↦ ?_
      rw [map_smul, smul_eq_mul]
      exact dvd_mul_of_dvd_left (hdvd τ (Finset.mem_sdiff.1 hτ).2) _
  have hd := dvd_coefficient_of_separates f hind (m + 1) (fun τ ↦ c' τ - c τ) t (fun ω ↦ by
    have h1 := key c s y (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hs hy ω
    have h2 := key c' s' y' (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hs' hy' ω
    simp only [sub_smul, Finset.sum_sub_distrib, map_sub]
    simpa using dvd_sub h1 h2) σ (Finset.mem_insert_self _ _)
  exact sub_eq_zero.1 (by simpa using X_pow_dvd_iff.1 hd m m.lt_succ_self)⟩

open Finset in
/-- A topological basis has linear coordinates. -/
theorem IsTopologicalBasis.exists_coordinate [DecidableEq ι]
    (hb : IsTopologicalBasis (k := k) b)
    (σ : ι) :
    ∃ χ : M →ₗ[PowerSeries k] PowerSeries k, ∀ τ, χ (b τ) = if τ = σ then 1 else 0 := by
  choose c hc using fun x ↦ (hb.existsUnique x).exists
  refine ⟨{ toFun := fun x ↦ c x σ, map_add' := fun x y ↦ ?_, map_smul' := fun r x ↦ ?_ },
    fun τ ↦ ?_⟩
  · refine congrFun ((hb.existsUnique (x + y)).unique (hc _) (y₂ := c x + c y) fun N ↦ ?_) σ
    obtain ⟨s, hs, u, hu⟩ := hc x N
    obtain ⟨t, ht, v, hv⟩ := hc y N
    have ext_sum : ∀ (e : ι → PowerSeries k) (s t : Finset ι), s ⊆ t →
        (∀ i ∉ s, (X : PowerSeries k) ^ N ∣ e i) →
        ∃ z : M, ∑ i ∈ t, e i • b i - ∑ i ∈ s, e i • b i = (X : PowerSeries k) ^ N • z := by
      intro e s t hst he
      choose g hg using he
      refine ⟨∑ i ∈ t \ s, (if h : i ∉ s then g i h else 0) • b i, ?_⟩
      rw [← Finset.sum_sdiff_eq_sub hst, smul_sum]
      exact sum_congr rfl fun i hi ↦ by rw [dif_pos (mem_sdiff.1 hi).2, smul_smul, ← hg]
    obtain ⟨p, hp⟩ := ext_sum (c x) s (s ∪ t) subset_union_left hs
    obtain ⟨p', hp'⟩ := ext_sum (c y) t (s ∪ t) subset_union_right ht
    refine ⟨s ∪ t, fun i hi ↦ ?_, u + v - p - p', ?_⟩
    · rw [notMem_union] at hi
      exact dvd_add (hs i hi.1) (ht i hi.2)
    · simp only [Pi.add_apply, add_smul, sum_add_distrib, smul_add, smul_sub, ← hu, ← hv, ← hp,
        ← hp']
      abel
  · refine congrFun ((hb.existsUnique (r • x)).unique (hc _) (y₂ := r • c x) fun N ↦ ?_) σ
    obtain ⟨s, hs, u, hu⟩ := hc x N
    refine ⟨s, fun i hi ↦ dvd_mul_of_dvd_right (hs i hi) r, r • u, ?_⟩
    rw [smul_comm, ← hu, smul_sub, smul_sum]
    simp [smul_smul]
  · have h : c (b τ) = Pi.single τ 1 := (hb.existsUnique (b τ)).unique (hc _) fun N ↦
      ⟨{τ}, fun i hi ↦ by simp [Pi.single_eq_of_ne (notMem_singleton.1 hi)], 0, by simp⟩
    change c (b τ) σ = _
    rw [h, Pi.single_apply]
    simp [eq_comm]

end Canon

end
