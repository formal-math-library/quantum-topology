/-
The coefficients of a loop family on pulled back representations.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopLift
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.SurfaceModel

/-!
# The coefficients of a loop family on pulled back representations

The R-matrices are `1` on the pull-backs under the quantum Frobenius map.  So the coefficients of a
loop family on them multiply as the functions on `G` do.

* `QuantumGroup.ReflectionCoend.exists_pulledFunctions`: the map of algebras out of `O(G)`.
-/

open CategoryTheory MonoidalCategory TensorProduct ChainFactorization
open ChainFactorization.IsFrobeniusMap (pullFree)
open ShortProofs.CharacterVariety.Model
open QuantumGroup.ReductiveDatum.envelopingAlgebra (mem_weightSpace)

noncomputable section

namespace QuantumGroup.ReflectionCoend

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (hq : G.IsFrobeniusOrder q)
  {R : RFamily G ℂ q} {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- A loop family is `1` on the pull-back of the unit representation. -/
theorem loop_pullUnit (hX : IsLoopFamily R X) :
    X (pullObj hq (𝟙_ (Hopf.FDRep ℂ (G.envelopingAlgebra ℂ))) ((isGroupRep G).prop_unit)) = 1 := by
  refine hX.eq_one_of_trivial _ (fun a v => ?_) (eq_top_iff.2 fun v _ => ?_)
  · exact (congrArg (fun c : ℂ => @HMul.hMul ℂ ℂ ℂ _ c v)
      (CoalgHomClass.counit_comp_apply (G.quantumFrobenius q) a) :)
  · revert v
    suffices h : ∀ v : ℂ, v ∈ ReductiveDatum.IsQuantumFrobenius.pullbackWeight q
        (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)) 0 from fun v _ => h v
    intro v
    have h0 := ReductiveDatum.IsQuantumFrobenius.weightSpace_le_pullbackWeight (q := q)
      (Hopf.trivialRep ℂ (G.envelopingAlgebra ℂ)) (0 : Λ)
    rw [nsmul_zero] at h0
    refine h0 (mem_weightSpace.2 fun μ => ?_)
    rw [Hopf.trivialRep_apply, ReductiveDatum.envelopingAlgebra.counit_ι, zero_mul, map_zero,
      Int.cast_zero]
    exact (zero_smul ℂ v).symm

/-- **The functions on `G` as coefficients of pull-backs.** -/
theorem exists_pulledFunctions (hR : ∀ V W : FreeLusztigRep G ℂ q,
      V.obj.smallInvariants = ⊤ → R V W = 1) (hX : IsLoopFamily R X) :
    ∃ L : ClassicalFunctions G →ₐ[ℂ] B,
      ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V),
        L (ClassicalFunctions.coeff V v φ) = coef (X (pullFree hq V)) v φ := by
  suffices h : ∃ L : ClassicalFunctions G →ₐ[ℂ] B,
      ∀ M (hM : isGroupRep G M) (v : M.V) (φ : Module.Dual ℂ M.V),
        L ⟨WithConv.toConv (M.coeff v φ), Hopf.FDRep.toConv_coeff_mem_coeffSpan hM v φ⟩ =
          coefLin (X (pullObj hq M hM)) v φ by
    obtain ⟨L, hL⟩ := h
    exact ⟨L, fun V _ v φ => hL ⟨V.V, V.ρ⟩ (isGroupRep_of_classicalRep G V) v φ⟩
  refine exists_algHom_classicalFunctions G (fun M hM => coefLin (X (pullObj hq M hM)))
    (fun M N hM hN f v φ => (hX.natural (pullHom hq hM hN f)).coef_eq v φ) ?_ ?_
  · refine (congrArg (fun X => coef X _ _) (loop_pullUnit hq hX)).trans ?_
    exact (coef_one _ _).trans (map_one _)
  · intro M N hM hN v φ w ψ
    change coef _ _ _ = coef _ v φ * coef _ w ψ
    refine ((hX.natural (pullTensorHom hq hM hN)).coef_eq (v ⊗ₜ[ℂ] w) _).trans ?_
    have h := hX.fusion (pullObj hq M hM) (pullObj hq N hN)
    have h1 : Slot.sc B (R (pullObj hq M hM) (pullObj hq N hN)).1 = 1 :=
      (congrArg (fun r => Slot.sc B r.1) (hR _ _ (smallInvariants_pullObj hq M hM))).trans
        (Slot.sc B).map_one
    rw [h1, one_mul, mul_one] at h
    refine (congrArg (fun X => coef X (v ⊗ₜ[ℂ] w) _) h).trans ?_
    exact coef_leftFactor_mul_rightFactor _ _ v w φ ψ

end QuantumGroup.ReflectionCoend
