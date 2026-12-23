import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Spanning from independence in the residue field

If `d` elements span a module over a ring with a local homomorphism to a field, then any `d`
elements whose images under a semilinear map to a vector space are independent span it too: the
matrix that expresses the latter in the former has a unit as its determinant.

## Main results

* `Canon.span_eq_top_of_linearIndependent_semilinear`
-/

namespace Canon

open Matrix

/-- Elements with independent semilinear images in a vector space over the residue field span a
module that as many elements span. -/
theorem span_eq_top_of_linearIndependent_semilinear {O k S R ι : Type*} [Fintype ι]
    [CommRing O] [Field k] [AddCommGroup S] [Module O S] [AddCommGroup R] [Module k R]
    (φ : O →+* k) [IsLocalHom φ] (ψ : S →+ R) (hψ : ∀ a x, ψ (a • x) = φ a • ψ x)
    {g v : ι → S} (hg : Submodule.span O (Set.range g) = ⊤)
    (hv : LinearIndependent k fun i => ψ (v i)) :
    Submodule.span O (Set.range v) = ⊤ := by
  classical
  have hmem : ∀ j, ∃ c : ι → O, ∑ i, c i • g i = v j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun O).1 (hg ▸ Submodule.mem_top)
  choose T hT using hmem
  have hdet : IsUnit (Matrix.of T).det := by
    rw [← isUnit_map_iff φ, RingHom.map_det, isUnit_iff_ne_zero]
    intro h
    obtain ⟨r, hr, hrT⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine hr (funext fun j => Fintype.linearIndependent_iff.1 hv r ?_ j)
    have hrT' : ∀ i, ∑ j, r j * φ (T j i) = 0 := fun i => by
      simpa [Matrix.vecMul, dotProduct] using congrFun hrT i
    calc ∑ j, r j • ψ (v j)
        = ∑ j, ∑ i, (r j * φ (T j i)) • ψ (g i) := by
          simp only [← hT, map_sum, hψ, Finset.smul_sum, smul_smul]
      _ = 0 := by
          rw [Finset.sum_comm]
          simp [← Finset.sum_smul, hrT']
  rw [eq_top_iff, ← hg, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hinv : (Matrix.of T)⁻¹ * Matrix.of T = 1 := Matrix.nonsing_inv_mul _ hdet
  have hi : g i = ∑ j, (Matrix.of T)⁻¹ i j • v j := by
    simp only [← hT, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rw [Finset.sum_eq_single i]
    · have h := congrFun (congrFun hinv i) i
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq] at h
      rw [h, one_smul]
    · intro i' _ hne
      have h := congrFun (congrFun hinv i) i'
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_ne hne.symm] at h
      rw [h, zero_smul]
    · simp
  rw [hi]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Canon
