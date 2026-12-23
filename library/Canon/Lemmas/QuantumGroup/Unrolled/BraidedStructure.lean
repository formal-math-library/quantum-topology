/-
The braided structure of the weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.Checks.UnrolledSl2.RMatrixUnique

/-!
# The braiding of `U_q^H sl(2)`, characterised among all braidings

A braided structure on the tensor category of weight modules is given by isomorphisms
`c : V ⊗ W ≅ W ⊗ V`. This file says which of all these structures is the one of the library: the
one with `c (v ⊗ w) = τ (R (v ⊗ w))`, where `R` is the R-matrix and `τ` the flip; and the only one
that comes from any operator of the shape `q ^ (H ⊗ H / 2) ∑ a_n E ^ n ⊗ F ^ n` with `a_0 = 1`.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.eq_instBraidedCategory_iff`: the flip after the
  R-matrix.
* `QuantumGroup.UnrolledSl2.WeightModuleB.eq_instBraidedCategory_iff_exists`: the shape of the
  operator is enough.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable {r : ℕ} [NeZero r]

/-- A braided structure on a monoidal category is determined by its isomorphisms
`X ⊗ Y ≅ Y ⊗ X`. -/
private theorem braidedCategory_ext {C : Type*} [Category C] [MonoidalCategory C]
    {B B' : BraidedCategory C} (h : ∀ X Y, (B.braiding X Y).hom = (B'.braiding X Y).hom) :
    B = B' := by
  cases B
  cases B'
  congr
  funext X Y
  exact Iso.ext (h X Y)

/-- **The braiding of the unrolled quantum group.** A braided structure on the tensor category of
weight modules is the one of the library if and only if `c (v ⊗ w) = τ (R (v ⊗ w))` for all weight
modules `V` and `W`, where `R` is the R-matrix and `τ (x ⊗ y) = y ⊗ x`. -/
theorem eq_instBraidedCategory_iff (B : BraidedCategory (WeightModuleB r)) :
    B = instBraidedCategory ↔ ∀ (V W : WeightModuleB r) (x : V.obj.V ⊗[ℂ] W.obj.V),
      (B.braiding V W).hom.hom.1 x = TensorProduct.comm ℂ V.obj.V W.obj.V (rMatrix V W x) := by
  refine ⟨by rintro rfl V W x; rfl, fun h => braidedCategory_ext fun V W => ?_⟩
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact LinearMap.ext (h V W)

/-- **The braiding of the unrolled quantum group, by its shape.** A braided structure on the tensor
category of weight modules is the one of the library if and only if there are numbers `a_n` with
`a_0 = 1` such that, for all weight modules, a weight vector `v` of weight `μ` and a weight vector
`w` of weight `ν`,
`c (v ⊗ w) = ∑_{n < r} a_n q ^ ((μ + 2 n) (ν - 2 n) / 2) F ^ n w ⊗ E ^ n v`. -/
theorem eq_instBraidedCategory_iff_exists (B : BraidedCategory (WeightModuleB r)) :
    B = instBraidedCategory ↔ ∃ a : ℕ → ℂ, a 0 = 1 ∧
      ∀ (V W : WeightModuleB r) (μ ν : ℂ) (v : V.obj.V) (w : W.obj.V),
        V.obj.ρ H v = μ • v → W.obj.ρ H w = ν • w →
          (B.braiding V W).hom.hom.1 (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
            (a n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
              ((W.obj.ρ F ^ n) w ⊗ₜ[ℂ] (V.obj.ρ E ^ n) v) := by
  refine ⟨?_, fun ⟨a, ha, h⟩ => braidedCategory_ext fun V W =>
    Checks.UnrolledSl2.eq_braiding_hom ha (c := fun V W => (B.braiding V W).hom) h V W⟩
  rintro rfl
  refine ⟨rCoeff r, rCoeff_zero r, fun V W μ ν v w hv hw => ?_⟩
  rw [(eq_instBraidedCategory_iff _).1 rfl, rMatrix_apply_tmul hv hw, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [map_smul, TensorProduct.comm_tmul]

end QuantumGroup.UnrolledSl2.WeightModuleB
