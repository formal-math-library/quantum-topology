/-
Triangular matrices on the generators of a graded complex.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel

/-!
# Triangular maps are bijective

Let a matrix on graded generators, finitely many below each degree, lower the degree by two.  If in
high degrees it is triangular with units on the diagonal for an order of the generators, then it is
bijective there.

## Main result

* `MonopoleFloer.bijOn_matrixEndomorphism`
-/

open Finsupp Set

namespace MonopoleFloer

/-- **Triangular maps are bijective.** -/
theorem bijOn_matrixEndomorphism {R G : Type*} [CommRing R] {deg : G → ℤ} {L : G → ℝ} {p : G → G}
    {v : G → G → R} {M : ℤ} (hfin : ∀ n, {x | deg x ≤ n}.Finite)
    (hv : ∀ x y, v x y ≠ 0 → deg y = deg x - 2)
    (hL : ∀ x y, M + 2 ≤ deg x → v x y ≠ 0 → y = p x ∨ L y < L x)
    (hp : ∀ x, M + 2 ≤ deg x → deg (p x) = deg x - 2 ∧ L (p x) = L x ∧ IsUnit (v x (p x)))
    (hp' : ∀ y, M ≤ deg y → ∃! x, deg x = deg y + 2 ∧ p x = y) :
    ∀ n ≥ M, BijOn (matrixEndomorphism v) (supported R R {x | deg x = n + 2})
      (supported R R {x | deg x = n}) := by
  classical
  intro n hn
  have hs (x) : (Function.support (v x)).Finite :=
    (hfin (deg x - 2)).subset fun y hy => (hv x y hy).le
  have hT (f : G →₀ R) (y : G) : matrixEndomorphism v f y = f.sum fun x c => c * v x y := by
    conv_lhs => rw [← f.sum_single, map_finsuppSum, Finsupp.sum_apply]
    refine sum_congr fun x _ => ?_
    rw [← mul_one (f x), ← smul_eq_mul, ← smul_single, map_smul, Finsupp.smul_apply, smul_eq_mul,
      matrixEndomorphism_single_apply (hs x), smul_eq_mul, mul_one]
  refine ⟨fun f hf => ?_, LinearMap.injOn_of_disjoint_ker le_rfl
    (LinearMap.disjoint_ker.2 fun f hf h0 => ?_), ?_⟩
  · refine (mem_supported' R _).2 fun y hy => ?_
    rw [hT]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' : deg x = n + 2 := hf hx
    refine mul_eq_zero_of_right _ (not_not.1 fun h => hy (show deg y = n from ?_))
    have := hv x y h
    omega
  · by_contra hf0
    obtain ⟨x, hx, hmax⟩ := f.support.exists_max_image L (support_nonempty_iff.2 hf0)
    have hx' : deg x = n + 2 := hf hx
    obtain ⟨hd, hLx, hu⟩ := hp x (by omega)
    refine mem_support_iff.1 hx (hu.mul_left_eq_zero.1 ?_)
    have h1 := hT f (p x)
    rw [h0, Finsupp.sum, Finset.sum_eq_single_of_mem x hx fun z hz hzx => ?_] at h1
    · exact h1.symm
    have hz' : deg z = n + 2 := hf hz
    refine mul_eq_zero_of_right _ (not_not.1 fun h => ?_)
    rcases hL z (p x) (by omega) h with h2 | h2
    · exact hzx ((hp' (p x) (by omega)).unique ⟨by omega, h2.symm⟩ ⟨by omega, rfl⟩)
    · exact (hmax z hz).not_gt (hLx ▸ h2)
  · suffices h : supported R R {x | deg x = n} ≤
        (supported R R {x | deg x = n + 2}).map (matrixEndomorphism v) from fun g hg => h hg
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    have hZ : {y | deg y = n}.WellFoundedOn (L ⁻¹'o (· < ·)) :=
      ((hfin n).subset fun y hy => le_of_eq hy).wellFoundedOn
    refine hZ.induction (P := fun y => single y (1 : R) ∈
      (supported R R {x | deg x = n + 2}).map (matrixEndomorphism v)) hy
      fun y (hy : deg y = n) ih => ?_
    obtain ⟨x, ⟨hx, rfl⟩, -⟩ := hp' y (by omega)
    obtain ⟨hd, hLx, hu⟩ := hp x (by omega)
    set g := matrixEndomorphism v (single x 1)
    have hgv (y) : g y = v x y := matrixEndomorphism_single_apply (hs x) y
    have h1 : g ∈ (supported R R {x | deg x = n + 2}).map (matrixEndomorphism v) :=
      Submodule.mem_map_of_mem (single_mem_supported R _ (show deg x = n + 2 by omega))
    have h2 : g.erase (p x) ∈ (supported R R {x | deg x = n + 2}).map (matrixEndomorphism v) := by
      rw [← (g.erase (p x)).sum_single]
      refine Submodule.sum_mem _ fun z hz => ?_
      rw [support_erase, Finset.mem_erase, mem_support_iff, hgv] at hz
      have hz' := hv x z hz.2
      rw [← mul_one ((g.erase (p x)) z), ← smul_eq_mul, ← smul_single]
      exact Submodule.smul_mem _ _ (ih z (show deg z = n by omega)
        (show L z < L (p x) from hLx ▸ (hL x z (by omega) hz.2).resolve_left hz.1))
    have h3 : single (p x) (1 : R) = (↑hu.unit⁻¹ : R) • (g - g.erase (p x)) := by
      rw [← eq_sub_of_add_eq (single_add_erase (p x) g), hgv, smul_single, smul_eq_mul,
        hu.val_inv_mul]
    rw [h3]
    exact Submodule.smul_mem _ _ (sub_mem h1 h2)

end MonopoleFloer
