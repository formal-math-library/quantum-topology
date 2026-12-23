import Canon.Topology.Algebra.Module.TopologicallyFree

universe u v

noncomputable section

namespace PowerSeriesModuleToSeries

open PowerSeries

variable {k : Type u} [Field k]

/-- The action of `k⟦h⟧` on `A[[h]]` is the Cauchy product:
`(c • x)ₙ = ∑_{i + j = n} cᵢ • xⱼ`, for every `k`-vector space `A`.

See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.1.2, prose.
Catalogue: none; auxiliary to qt-def-hopf-subalgebra-topological. -/
theorem coeff_smul {A : Type v} [AddCommGroup A] [Module k A] (c : PowerSeries k)
    (x : PowerSeriesModule k A) (n : ℕ) :
    PowerSeriesModule.coeff n (c • x) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff ij.1 c • PowerSeriesModule.coeff ij.2 x := by
  unfold PowerSeriesModule.coeff
  show ((HahnModule.of k).symm
    (HahnSeries.ofPowerSeries ℕ k c • HahnModule.of k ((HahnModule.of k).symm x))).coeff n = _
  have hc : ∀ i, (HahnSeries.ofPowerSeries ℕ k c).coeff i = coeff i c := fun i =>
    HahnSeries.ofPowerSeries_apply_coeff c i
  rw [HahnModule.coeff_smul]
  apply Finset.sum_subset_zero_on_sdiff
  · intro ij hij
    rw [Finset.mem_vaddAntidiagonal] at hij
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 hij.2.2
  · intro ij hij
    simp only [Finset.mem_sdiff, Finset.mem_vaddAntidiagonal, HahnSeries.mem_support,
      Finset.HasAntidiagonal.mem_antidiagonal, not_and, Equiv.symm_apply_apply] at hij
    by_cases h1 : coeff ij.1 c = 0
    · rw [h1, zero_smul]
    · have h2 := hij.2 (by rwa [hc])
      by_contra h3
      exact h2 (fun h4 => h3 (by rw [h4, smul_zero])) hij.1
  · intro ij _
    rw [hc]
    rfl

variable {A : Type v} [Ring A] [Algebra k A]

/-- The power series `∑ hⁿ aₙ ∈ A⟦h⟧` of `∑ aₙ hⁿ ∈ A[[h]]`, coefficient by coefficient.

See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.1.2, prose.
Catalogue: none; auxiliary to qt-def-hopf-subalgebra-topological. -/
def toSeries (x : PowerSeriesModule k A) : PowerSeries A :=
  PowerSeries.mk fun n => PowerSeriesModule.coeff n x

/-- `toSeries` is additive.

See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.1.2, prose.
Catalogue: none; auxiliary to qt-def-hopf-subalgebra-topological. -/
theorem toSeries_add (x y : PowerSeriesModule k A) :
    toSeries (x + y) = toSeries x + toSeries y := by
  refine PowerSeries.ext fun n => ?_
  simp only [toSeries, coeff_mk, map_add]
  rfl

/-- `toSeries (c • x) = c · toSeries x`, the scalar `c ∈ k⟦h⟧` read in `A⟦h⟧`.

See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.1.2, prose.
Catalogue: none; auxiliary to qt-def-hopf-subalgebra-topological. -/
theorem toSeries_smul (c : PowerSeries k) (x : PowerSeriesModule k A) :
    toSeries (c • x) = PowerSeries.map (algebraMap k A) c * toSeries x := by
  refine PowerSeries.ext fun n => ?_
  simp only [toSeries, coeff_mk, PowerSeries.coeff_mul, coeff_map]
  rw [coeff_smul]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Algebra.smul_def]

/-- `toSeries` is injective.

See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.1.2, prose.
Catalogue: none; auxiliary to qt-def-hopf-subalgebra-topological. -/
theorem toSeries_injective : Function.Injective (toSeries (k := k) (A := A)) := by
  intro x y hxy
  apply (HahnModule.of k).symm.injective
  refine HahnSeries.ext (funext fun n => ?_)
  have h := congrArg (coeff n) hxy
  rwa [toSeries, toSeries, coeff_mk, coeff_mk] at h

/-- Every `p ∈ A⟦h⟧` is `toSeries` of the element of `A[[h]]` with the same coefficients.

See more: Habiro–Lê, *Unified quantum invariants for integral homology spheres associated with
simple Lie algebras*, §2.1.2, prose.
Catalogue: none; auxiliary to qt-def-hopf-subalgebra-topological. -/
theorem toSeries_of (p : PowerSeries A) :
    toSeries (k := k) (HahnModule.of k (HahnSeries.ofPowerSeries ℕ A p)) = p := by
  refine PowerSeries.ext fun n => ?_
  simp only [toSeries, coeff_mk]
  show ((HahnModule.of k).symm
    (HahnModule.of k (HahnSeries.ofPowerSeries ℕ A p))).coeff n = _
  rw [Equiv.symm_apply_apply]
  simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) p n

end PowerSeriesModuleToSeries
