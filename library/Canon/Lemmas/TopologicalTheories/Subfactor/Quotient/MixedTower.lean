import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.CentralVectors
import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.ConstantLevel

/-!
# The inclusion `L 0 ⊠ L' 0 ⊆ L 1 ⊠ L' 0`

In the tensor product of two towers `A`, `B` with factors as levels, the algebras `L k ⊠ L' 0` form
the Jones tower of their first two levels. So `L 0 ⊠ L' 0 ⊆ L 1 ⊠ L' 0` is an inclusion of factors
of type II₁ with the index of `L 0 ⊆ L 1`, irreducible when that inclusion is.

## Main results

* `FarTopology.Subfactor.isJonesTower_mixed`
* `FarTopology.Subfactor.jonesIndex_mixed`
-/

open scoped InnerProductSpace
open SmallIndexSubfactors VonNeumannAlgebra

namespace FarTopology.Subfactor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (A : VectorTower E) (B : VectorTower F)

/-- The Jones projection `e ⊠ 1` of the mixed tower. -/
noncomputable def mixedProj (k : ℕ) : (A.tensorData B).alg :=
  A.pure B (A.mem_union (A.algebraic.e_mem k)) (B.mem_union (one_mem (B.level 0)))

/-- The value of `mixedProj`. -/
theorem coe_mixedProj (k : ℕ) :
    (mixedProj A B k : TensorSpace E F →L[ℂ] TensorSpace E F) =
      opTensor (A.proj (k + 1)) ((constantLevel B).proj (k + 1)) := by
  simp [mixedProj, VectorTower.pure, constantLevel]

/-- An operator of `L k ⊠ L' 0` is an element of the mixed level. -/
theorem exists_mem_mixedLevel {k : ℕ} {z : TensorSpace E F →L[ℂ] TensorSpace E F}
    (hz : z ∈ tensorAlg (A.level k).toStarSubalgebra (B.level 0).toStarSubalgebra) :
    ∃ c ∈ mixedLevel A B k 0, (c : TensorSpace E F →L[ℂ] TensorSpace E F) = z :=
  ⟨⟨z, tensorAlg_mono (fun _ h => A.mem_union h) (fun _ h => B.mem_union h) hz⟩, hz, rfl⟩

/-- The bottom level of the mixed tower is infinite-dimensional. -/
theorem not_finiteDimensional_mixed (h : ¬ FiniteDimensional ℂ (A.level 0).toStarSubalgebra) :
    ¬ FiniteDimensional ℂ
      ((A.tensorData B).subAlg (mixedLevel A B 0 0)).toStarSubalgebra :=
  A.not_finiteDimensional_tensorLevel B h

/-- **The mixed tower is a Jones tower.** -/
theorem isJonesTower_mixed (hA : ∀ k, (A.level k).IsFactorB) (hB : (B.level 0).IsFactorB)
    (hinf : ¬ FiniteDimensional ℂ (A.level 0).toStarSubalgebra) :
    _root_.Subfactor.IsJonesTower ((A.tensorData B).subAlg (mixedLevel A B 0 0))
      ((A.tensorData B).subAlg (mixedLevel A B 1 0))
      ((A.tensorData B).level fun k => mixedLevel A B k 0)
      ((A.tensorData B).jonesProj (mixedProj A B)) (A.tensorData B).vecTr := by
  obtain ⟨s, hs, hs'⟩ := A.algebraic.exists_tau_pos
  refine TracialData.isJonesTower_subAlg (t := s) hs
    (fun k => mixedLevel_mono A B k.le_succ le_rfl)
    (fun k => pure_mem_mixedLevel A B (A.algebraic.e_mem k) (one_mem (B.level 0))) (fun k => ?_)
    (fun k x hx => ?_) (fun k x hx => ?_) (fun k x hx => ?_) (fun k z hz => ?_)
    (fun k => isFactor_mixedLevel A B (hA k) hB) (not_finiteDimensional_mixed A B hinf)
  · refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [MulMemClass.coe_mul, coe_mixedProj, opTensor_mul, A.algebraic.e_mul_self,
        (constantLevel B).algebraic.e_mul_self]
    · rw [StarMemClass.coe_star, coe_mixedProj, star_opTensor, A.algebraic.star_e,
        (constantLevel B).algebraic.star_e]
  · refine Subtype.ext (?_ : (mixedProj A B k : TensorSpace E F →L[ℂ] TensorSpace E F) * x =
      x * mixedProj A B k)
    rw [coe_mixedProj]
    refine tensorAlg_induction (P := fun z =>
      opTensor (A.proj (k + 1)) ((constantLevel B).proj (k + 1)) * z =
        z * opTensor (A.proj (k + 1)) ((constantLevel B).proj (k + 1)))
      (fun a ha b hb => ?_) (fun u v hu hv => by rw [mul_add, add_mul, hu, hv])
      ((mem_mixedLevel A B).1 hx)
    rw [opTensor_mul, opTensor_mul, A.algebraic.e_commute k ha,
      (constantLevel B).algebraic.e_commute k hb]
  · obtain ⟨y, hy, hyb, hye⟩ := A.exists_opTensor_mul_mul (constantLevel B) k
      ((mem_mixedLevel A B).1 hx)
    obtain ⟨c, hc, rfl⟩ := exists_mem_mixedLevel A B hy
    exact ⟨c, hc, fun b hb => hyb _ ((mem_mixedLevel A B).1 hb),
      Subtype.ext (by rw [MulMemClass.coe_mul, MulMemClass.coe_mul, MulMemClass.coe_mul,
        coe_mixedProj]; exact hye)⟩
  · rw [A.tensorData_tr B, A.tensorData_tr B, MulMemClass.coe_mul, coe_mixedProj]
    refine tensorAlg_induction (P := fun z =>
        ⟪A.tensorVecTrace B, (z * opTensor (A.proj (k + 1)) ((constantLevel B).proj (k + 1)))
          (A.tensorVecTrace B)⟫_ℂ = (s : ℂ) * ⟪A.tensorVecTrace B, z (A.tensorVecTrace B)⟫_ℂ)
      (fun a ha b hb => ?_) (fun u v hu hv => by
        rw [add_mul, add_apply, add_apply, inner_add_right, inner_add_right, hu, hv, mul_add])
      ((mem_mixedLevel A B).1 hx)
    rw [opTensor_mul, A.inner_opTensor B, A.inner_opTensor B, A.algebraic.markov k a ha,
      show (constantLevel B).proj (k + 1) = 1 by simp [constantLevel], mul_one, hs']
    ring
  · obtain ⟨y, hy, hye⟩ := A.exists_mul_opTensor_eq (constantLevel B) k
      ((mem_mixedLevel A B).1 hz)
    obtain ⟨c, hc, rfl⟩ := exists_mem_mixedLevel A B hy
    exact ⟨c, hc, Subtype.ext (by rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_mixedProj];
                                  exact hye)⟩

/-- **The index of `L 0 ⊠ L' 0 ⊆ L 1 ⊠ L' 0`** is that of `L 0 ⊆ L 1`. -/
theorem jonesIndex_mixed (hA : ∀ k, (A.level k).IsFactorB) (hB : (B.level 0).IsFactorB)
    (hinf : ¬ FiniteDimensional ℂ (A.level 0).toStarSubalgebra) :
    jonesIndex ((A.tensorData B).subAlg (mixedLevel A B 0 0))
      ((A.tensorData B).subAlg (mixedLevel A B 1 0)) =
        ENNReal.ofReal (A.tr (A.proj 1)).re⁻¹ := by
  rw [(isJonesTower_mixed A B hA hB hinf).jonesIndex_eq, TracialData.jonesProj_succ,
    TracialData.vecTr_apply, TracialData.inner_Ω_rep, A.tensorData_tr B, coe_mixedProj]
  rw [show (constantLevel B).proj (0 + 1) = 1 by simp [constantLevel], A.inner_opTensor B,
    B.algebraic.tr_one, mul_one]

end FarTopology.Subfactor
