/-
The dimension of the Lie algebra of the derived group.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.Independence
import Canon.Lemmas.StatementNotions.QuantumReduction.Conjugation
import Canon.Lemmas.StatementNotions.SurfaceRelations.ReductiveGroup

/-!
# The number of central parameters

Serre's Lie algebra acts on the functions on a connected reductive group by point derivations.  It
is spanned by brackets, so they kill the characters, and it acts faithfully.  So the kernel of the
characters has at least as many dimensions as there are central parameters of the quantum group.

## Main results

* `StatementNotions.Thickening.evalAt_serreMap_eq_zero`: the characters are killed.
* `StatementNotions.Thickening.card_le_finrank_characterKernel`: the dimensions.
-/

open Module WithConv QuantumGroup ReductiveDatum envelopingAlgebra Canon.SerreAlgebra
open ChainFactorization ShortProofs.GoodLocus StatementNotions.AzumayaFibre
open StatementNotions.SurfaceRelations

noncomputable section

namespace StatementNotions.Thickening

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false in
/-- A character is multiplicative on the enveloping algebra. -/
theorem evalAt_mul_of_isGroupLikeElem {χ : ClassicalFunctions G} (hχ : IsGroupLikeElem ℂ χ)
    (a b : G.envelopingAlgebra ℂ) : evalAt G (a * b) χ = evalAt G a χ * evalAt G b χ := by
  have h : translate G b χ = evalAt G b χ • χ := by
    change (RightComodule.self ℂ (ClassicalFunctions G)).reynolds (evalAt G b) χ = _
    rw [RightComodule.reynolds_apply]
    change TensorProduct.rid ℂ _ ((evalAt G b).lTensor _ (Coalgebra.comul χ)) = _
    rw [hχ.comul_eq_tmul_self, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [evalAt_apply, ← functional_translate, h, map_smul, LinearMap.smul_apply, smul_eq_mul,
    mul_comm]
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The kernel of the characters of a connected reductive group has finite dimension. -/
theorem moduleFinite_characterKernel :
    Module.Finite ℂ (characterKernel ℂ (ClassicalFunctions G)) := by
  have := finiteType_classicalFunctions G
  let f : characterKernel ℂ (ClassicalFunctions G) →ₗ[ℂ]
      HopfAlgebra.PointDerivation ℂ (ClassicalFunctions G) :=
    { toFun := fun δ => ⟨δ, δ.2.1⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f fun δ δ' h => Subtype.ext (congrArg (fun x => x.1) h)

variable [DecidableEq I]

/-- Serre's Lie algebra kills the characters. -/
theorem evalAt_serreMap_eq_zero {χ : ClassicalFunctions G} (hχ : IsGroupLikeElem ℂ χ)
    (x : Matrix.ToLieAlgebra ℂ G.cartan.cartan) : evalAt G (ι G ℂ (serreMap G x)) χ = 0 := by
  let m : Matrix.ToLieAlgebra ℂ G.cartan.cartan →ₗ[ℂ] ℂ :=
    functional G χ ∘ₗ ιLinear G ℂ ∘ₗ (serreMap G).toLinearMap
  have hm (x y : Matrix.ToLieAlgebra ℂ G.cartan.cartan) : m ⁅x, y⁆ = 0 := by
    change functional G χ (ι G ℂ (serreMap G ⁅x, y⁆)) = 0
    rw [LieHom.map_lie, ι_lie, map_sub, ← evalAt_apply, ← evalAt_apply,
      evalAt_mul_of_isGroupLikeElem hχ, evalAt_mul_of_isGroupLikeElem hχ, mul_comm, sub_self]
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ G.cartan.cartan) :=
    { LinearMap.ker m with lie_mem' := fun _ _ => hm _ _ }
  have h := isSerreFamily_gen (k := ℂ) (A := G.cartan.cartan)
  refine eq_top_of_genE_genF_mem G.cartan.cartan S (fun i => ?_) (fun i => ?_) x
  · have h1 := hm (genH ℂ _ i) (genE ℂ G.cartan.cartan i)
    rw [h.lie_H_E, G.cartan.cartan_diag, map_zsmul] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  · have h1 := hm (genH ℂ _ i) (genF ℂ G.cartan.cartan i)
    rw [h.lie_H_F, G.cartan.cartan_diag, map_neg, neg_eq_zero, map_zsmul] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **The kernel of the characters has at least as many dimensions as there are central
parameters.** -/
theorem card_le_finrank_characterKernel {q : ℂˣ} (hq : G.IsFrobeniusOrder q) {w : List I}
    (hw : G.cartan.IsLongestWord w) : Fintype.card ((Fin w.length ⊕ Fin w.length) ⊕ I) ≤
      finrank ℂ (characterKernel ℂ (ClassicalFunctions G)) := by
  have := moduleFinite_characterKernel (G := G)
  let F : Matrix.ToLieAlgebra ℂ G.cartan.cartan →ₗ[ℂ] ClassicalFunctions G →ₗ[ℂ] ℂ :=
    (functional G).flip ∘ₗ ιLinear G ℂ ∘ₗ (serreMap G).toLinearMap
  let f : Matrix.ToLieAlgebra ℂ G.cartan.cartan →ₗ[ℂ]
      characterKernel ℂ (ClassicalFunctions G) :=
    { toFun := fun x => ⟨toConv (F x), QuantumReduction.isPointDerivation_evalAt _,
        fun χ hχ => evalAt_serreMap_eq_zero hχ x⟩
      map_add' := fun x y => Subtype.ext (ofConv_injective (map_add F x y))
      map_smul' := fun c x => Subtype.ext (ofConv_injective (map_smul F c x)) }
  obtain ⟨L, _, -, hL⟩ := exists_injective_serreHom hq
  have hf : Function.Injective f := fun x y h => hL <| LinearMap.ext fun v =>
    eval_apply_injective ℂ <| LinearMap.ext fun φ =>
      LinearMap.congr_fun (congrArg (fun δ => ofConv δ.1) h) (ClassicalFunctions.coeff L v φ)
  refine le_trans (le_of_eq ?_) (LinearMap.finrank_le_finrank_of_injective hf)
  rw [CartanDatum.finrank_toLieAlgebra (k := ℂ) G.isFiniteType hw, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_fin]
  ring

end StatementNotions.Thickening

end
