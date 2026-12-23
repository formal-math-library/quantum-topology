/-
Operators that act on the weight spaces of a module by elements of an algebra.
-/
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Operators given by elements of an algebra on the weight spaces

## Main results

* `Published5.QCharacterTrace.finsum_projection_mul`: the action on one weight space.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine TensorProduct

namespace Published5.QCharacterTrace

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]
  [FiniteDimensional ℂ V]

/-- The sum of the projections to the weight spaces `V_y`, with coefficients `f y` in an algebra,
acts on `V_y` as `f y`. -/
theorem finsum_projection_mul (hq : ¬ IsOfFinOrder q) (hV : IsTypeOne C q V) {A : Type*} [Ring A]
    [Algebra ℂ A] (f : (I → ℤ) → A) {y : I → ℤ} {g : End ℂ V}
    (hg : LinearMap.range g ≤ weightSpace C q V y) :
    (∑ᶠ z, (((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z : End ℂ V))
      ⊗ₜ[ℂ] f z) * (g ⊗ₜ 1) = g ⊗ₜ f y := by
  have hind : iSupIndep (weightSpace C q V) :=
    iSupIndep_weightSpace fun i h => hq (h.of_pow (C.d_pos i).ne')
  have hfin : {z | weightSpace C q V z ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  have hcompl : ∀ z, IsCompl (weightSpace C q V z) (⨆ j ≠ z, weightSpace C q V j) := fun z =>
    ⟨hind z, codisjoint_iff_le_sup.2 <| hV.2.ge.trans <| iSup_le fun j => by
      rcases eq_or_ne j z with rfl | hj
      exacts [le_sup_left, le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)]⟩
  have hproj : ∀ z, componentProjection (weightSpace C q V) z =
      (weightSpace C q V z).projectionOnto _ (hcompl z) := fun z => dif_pos (hcompl z)
  have hg' : ∀ v, g v ∈ weightSpace C q V y := fun v => hg ⟨v, rfl⟩
  rw [finsum_mul' _ _ (hfin.subset fun z hz h0 => hz ?_), finsum_eq_single _ y fun z hz => ?_]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 1
    ext v
    change ((componentProjection (weightSpace C q V) y (g v) : weightSpace C q V y) : V) = g v
    rw [hproj, Submodule.projectionOnto_apply_of_mem_left (hcompl y) (hg' v)]
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    have h0 : ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z :
        End ℂ V) * g = 0 := by
      ext v
      change ((componentProjection (weightSpace C q V) z (g v) : weightSpace C q V z) : V) = 0
      rw [hproj, (Submodule.projectionOnto_apply_eq_zero_iff (hcompl z)).2
        (Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hz.symm (hg' v))),
        Submodule.coe_zero]
    rw [h0, zero_tmul]
  · have h1 : ((weightSpace C q V z).subtype ∘ₗ componentProjection (weightSpace C q V) z :
        End ℂ V) = 0 := by
      ext v
      exact (Submodule.eq_bot_iff _).1 h0 _ (componentProjection (weightSpace C q V) z v).2
    rw [h1, zero_tmul]

end Published5.QCharacterTrace
