/-
The support of the counit of an adjunction.
-/
import Canon.Lemmas.VonNeumann.AdjunctionBoundedVectors
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible

/-!
# The support of a counit

An element of `M` that kills the range of the counit of an adjunction `X ⊣ Y` acts as zero on `X`.

## Main results

* `VonNeumannAlgebra.Bimodule.Adjunction.left_eq_zero_of_rep_comp_counit`: the statement.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule.Adjunction

open StandardForm

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N}
  {X : Bimodule M N} {Y : Bimodule N M} (a : Adjunction S T X Y)

/-- **What kills the range of the counit kills `X`.** -/
theorem left_eq_zero_of_rep_comp_counit (z : M.toStarSubalgebra)
    (h : S.rep z ∘L a.counit.toCLM = 0) : X.left z = 0 := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
    (topologicalClosure_boundedRange_eq_top T X)) ?_
  rintro _ ⟨ξ, v, rfl⟩
  obtain ⟨Z, hZ, hZv⟩ := a.triangle ξ
  have hzZ : X.left z ∘L Z = 0 := a.fusion'.ext_tmul fun η x => by
    obtain ⟨m, hm⟩ := S.exists_rep_eq_of_commute
      (A := a.counit.toCLM ∘L a.fusion.creation ξ ∘L (η : S.space →L[ℂ] Y.space)) fun y =>
        ContinuousLinearMap.ext fun w => by
          show a.counit.toCLM (a.fusion.creation ξ (η.1 ((S.right y).unop w))) =
            (S.right y).unop (a.counit.toCLM (a.fusion.creation ξ (η.1 w)))
          rw [show η.1 ((S.right y).unop w) = (Y.right y).unop (η.1 w) from
              DFunLike.congr_fun (mem_boundedVectors.1 η.2 y) w,
            RelativeTensorProduct.creation_apply, ← a.fusion.tmul_right,
            RelativeTensorProduct.creation_apply]
          exact DFunLike.congr_fun (a.counit.comp_right y) _
    have h₀ : z * m = 0 := S.rep_injective <| ContinuousLinearMap.ext fun w => by
      rw [map_mul, mul_apply_eq_comp, hm, map_zero, zero_apply]
      exact DFunLike.congr_fun h _
    show X.left z (Z (a.fusion'.tmul η x)) = 0
    rw [hZ η m x fun w => (DFunLike.congr_fun hm w).trans rfl, ← mul_apply_eq_comp, ← map_mul,
      h₀, map_zero, zero_apply]
  rw [zero_apply, ← hZv v]
  exact DFunLike.congr_fun hzZ _

end VonNeumannAlgebra.Bimodule.Adjunction
