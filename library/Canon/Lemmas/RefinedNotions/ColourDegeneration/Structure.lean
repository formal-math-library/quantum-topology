/-
The R-matrices and the twists of degenerating weight modules.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Linear
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist

/-!
# Degenerations and the ribbon structure of weight modules

Tensor products and duals of degenerations are degenerations, and isomorphic modules degenerate to
each other.  The R-matrices and the ribbon operators of modules that degenerate converge to those of
their limits.

## Main definitions

* `RefinedNotions.ColourDegeneration.Degeneration.tensor`: the tensor product of two degenerations.
* `RefinedNotions.ColourDegeneration.Degeneration.dual`: the dual of a degeneration.
* `RefinedNotions.ColourDegeneration.Degeneration.ofIso`: the constant degeneration.

## Main results

* `RefinedNotions.ColourDegeneration.convergesTo_rMatrix`: limits of R-matrices.
* `RefinedNotions.ColourDegeneration.convergesTo_ribbonOperator`: limits of ribbon operators.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2 WeightModuleB
open scoped TensorProduct

noncomputable section

namespace RefinedNotions.ColourDegeneration

section Conj

variable {V V' W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (e : V ≃ₗ[ℂ] V') (e' : W ≃ₗ[ℂ] W')

/-- Conjugation respects products. -/
theorem conj_mul (a b : Module.End ℂ V) : e.conj (a * b) = e.conj a * e.conj b := e.conj_comp b a

/-- Conjugation respects powers. -/
theorem conj_pow (a : Module.End ℂ V) (m : ℕ) : e.conj (a ^ m) = e.conj a ^ m := by
  induction m with
  | zero => exact e.conj_id
  | succ m ih => rw [pow_succ, pow_succ, conj_mul, ih]

/-- Conjugation of tensor products. -/
theorem congr_conj_map (a : Module.End ℂ V) (b : Module.End ℂ W) :
    (TensorProduct.congr e e').conj (TensorProduct.map a b) =
      TensorProduct.map (e.conj a) (e'.conj b) :=
  TensorProduct.ext' fun _ _ => rfl

end Conj

variable {r : ℕ} {V V' W W' : WeightModuleB r}

namespace Degeneration

/-- The linear maps of a degeneration keep the weights of vectors. -/
theorem symm_weight (d : Degeneration V W) (n : ℕ) {μ : ℂ} {w : W.obj.V}
    (hw : W.obj.ρ H w = μ • w) : V.obj.ρ H ((d.equiv n).symm w) = μ • (d.equiv n).symm w := by
  have h := LinearMap.congr_fun (d.conj_H n) w
  rwa [hw, LinearEquiv.conj_apply_apply, ← LinearEquiv.eq_symm_apply, map_smul] at h

/-- A degeneration respects the operators that are scalars on the weight spaces. -/
theorem conj_of_weight (d : Degeneration V W) (n : ℕ) {a : Module.End ℂ V.obj.V}
    {b : Module.End ℂ W.obj.V} (φ : ℂ → ℂ) (ha : ∀ μ v, V.obj.ρ H v = μ • v → a v = φ μ • v)
    (hb : ∀ μ w, W.obj.ρ H w = μ • w → b w = φ μ • w) : (d.equiv n).conj a = b := by
  refine Module.End.ext_of_iSup_eigenspace W.iSup_eigenspace fun μ w hw => ?_
  rw [LinearEquiv.conj_apply_apply, ha μ _ (d.symm_weight n hw), map_smul,
    LinearEquiv.apply_symm_apply, hb μ w hw]

/-- A degeneration respects the action of `K`. -/
theorem conj_K (d : Degeneration V W) (n : ℕ) : (d.equiv n).conj (V.obj.ρ K) = W.obj.ρ K :=
  d.conj_of_weight n (CGP.qPow r) (fun _ _ => V.K_apply) fun _ _ => W.K_apply

/-- A degeneration respects the action of the inverse of `K`. -/
theorem conj_Kinv (d : Degeneration V W) (n : ℕ) :
    (d.equiv n).conj (V.obj.ρ Kinv) = W.obj.ρ Kinv :=
  d.conj_of_weight n (fun μ => CGP.qPow r (-μ)) (fun _ _ => V.Kinv_apply) fun _ _ => W.Kinv_apply

/-- The linear isomorphism under an isomorphism of weight modules. -/
def linearEquiv (e : V ≅ W) : V.obj.V ≃ₗ[ℂ] W.obj.V :=
  LinearEquiv.ofLinearMap e.hom.hom.1 e.inv.hom.1
    (congrArg (fun f : W ⟶ W => f.hom.1) e.inv_hom_id)
    (congrArg (fun f : V ⟶ V => f.hom.1) e.hom_inv_id)

/-- An isomorphism of weight modules carries the action to the action. -/
theorem linearEquiv_conj (e : V ≅ W) (x : UnrolledSl2 ℂ (rootQ r)) :
    (linearEquiv e).conj (V.obj.ρ x) = W.obj.ρ x :=
  LinearMap.ext fun v => (LinearMap.congr_fun (e.hom.hom.2 x) (e.inv.hom.1 v)).trans
    (congrArg (W.obj.ρ x) ((linearEquiv e).apply_symm_apply v))

/-- The constant degeneration along an isomorphism. -/
def ofIso (e : V ≅ W) : Degeneration V W where
  equiv _ := linearEquiv e
  conj_H _ := linearEquiv_conj e H
  tendsto_E := by simpa only [linearEquiv_conj] using ConvergesTo.const _
  tendsto_F := by simpa only [linearEquiv_conj] using ConvergesTo.const _

variable [NeZero r]

/-- The tensor product of two degenerations. -/
def tensor (d : Degeneration V W) (d' : Degeneration V' W') : Degeneration (V ⊗ V') (W ⊗ W') where
  equiv n := TensorProduct.congr (d.equiv n) (d'.equiv n)
  conj_H n := by
    change LinearEquiv.conj _ (Hopf.tensorRep V.obj.ρ V'.obj.ρ H) =
      Hopf.tensorRep W.obj.ρ W'.obj.ρ H
    rw [tensorRep_H, tensorRep_H, map_add, congr_conj_map, congr_conj_map, d.conj_H, d'.conj_H,
      LinearEquiv.conj_id, LinearEquiv.conj_id]
  tendsto_E := by
    change ConvergesTo (fun n => LinearEquiv.conj _ (Hopf.tensorRep V.obj.ρ V'.obj.ρ E))
      (Hopf.tensorRep W.obj.ρ W'.obj.ρ E)
    simp only [tensorRep_E, map_add, congr_conj_map, LinearEquiv.conj_id, d'.conj_K]
    exact ((ConvergesTo.const _).map d'.tendsto_E).add (d.tendsto_E.map (.const _))
  tendsto_F := by
    change ConvergesTo (fun n => LinearEquiv.conj _ (Hopf.tensorRep V.obj.ρ V'.obj.ρ F))
      (Hopf.tensorRep W.obj.ρ W'.obj.ρ F)
    simp only [tensorRep_F, map_add, congr_conj_map, LinearEquiv.conj_id, d.conj_Kinv]
    exact ((ConvergesTo.const _).map d'.tendsto_F).add (d.tendsto_F.map (.const _))

/-- The dual of a degeneration. -/
def dual (d : Degeneration V W) : Degeneration (Vᘁ : WeightModuleB r) (Wᘁ : WeightModuleB r) where
  equiv n := (d.equiv n).symm.dualMap
  conj_H n := by
    have h (X : WeightModuleB r) : Hopf.dualRep X.obj.ρ H = -(X.obj.ρ H).dualMap :=
      LinearMap.ext fun φ => dualRep_H _ φ
    change LinearEquiv.conj _ (Hopf.dualRep V.obj.ρ H) = Hopf.dualRep W.obj.ρ H
    rw [h, h, map_neg, ← d.conj_H n]
    rfl
  tendsto_E := by
    have h (X : WeightModuleB r) : Hopf.dualRep X.obj.ρ E =
        -(X.obj.ρ E * X.obj.ρ Kinv).dualMap := LinearMap.ext fun φ => dualRep_E _ φ
    have h' (n : ℕ) : (d.equiv n).symm.dualMap.conj (Hopf.dualRep V.obj.ρ E) =
        -((d.equiv n).conj (V.obj.ρ E) * W.obj.ρ Kinv).dualMap := by
      rw [h, map_neg, ← d.conj_Kinv n, ← conj_mul]
      rfl
    change ConvergesTo (fun n => (d.equiv n).symm.dualMap.conj (Hopf.dualRep V.obj.ρ E))
      (Hopf.dualRep W.obj.ρ E)
    simp only [h']
    rw [h]
    exact (d.tendsto_E.comp (.const (W.obj.ρ Kinv))).apply (-Module.Dual.transpose)
  tendsto_F := by
    have h (X : WeightModuleB r) : Hopf.dualRep X.obj.ρ F =
        -(X.obj.ρ K * X.obj.ρ F).dualMap := LinearMap.ext fun φ => dualRep_F _ φ
    have h' (n : ℕ) : (d.equiv n).symm.dualMap.conj (Hopf.dualRep V.obj.ρ F) =
        -(W.obj.ρ K * (d.equiv n).conj (V.obj.ρ F)).dualMap := by
      rw [h, map_neg, ← d.conj_K n, ← conj_mul]
      rfl
    change ConvergesTo (fun n => (d.equiv n).symm.dualMap.conj (Hopf.dualRep V.obj.ρ F))
      (Hopf.dualRep W.obj.ρ F)
    simp only [h']
    rw [h]
    exact ((ConvergesTo.const (W.obj.ρ K)).comp d.tendsto_F).apply (-Module.Dual.transpose)

end Degeneration

/-- **The R-matrices of the modules converge to the R-matrix of their limits.** -/
theorem convergesTo_rMatrix (d : Degeneration V W) (d' : Degeneration V' W') :
    ConvergesTo (fun n => (TensorProduct.congr (d.equiv n) (d'.equiv n)).conj (rMatrix V V'))
      (rMatrix W W') := by
  have hc (n : ℕ) : (TensorProduct.congr (d.equiv n) (d'.equiv n)).conj (cartanPart V V') =
      cartanPart W W' := by
    refine Module.End.ext_tmul_of_iSup_eigenspace W.iSup_eigenspace W'.iSup_eigenspace
      fun μ ν w w' hw hw' => ?_
    rw [LinearEquiv.conj_apply_apply, TensorProduct.congr_symm_tmul,
      cartanPart_apply_tmul (d.symm_weight n hw) (d'.symm_weight n hw'), map_smul,
      TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      cartanPart_apply_tmul hw hw']
  have hr (X Y : WeightModuleB r) : rMatrix X Y = cartanPart X Y * quasiR X Y := rfl
  simp only [hr, conj_mul, hc]
  refine (ConvergesTo.const _).comp ?_
  simp only [quasiR, map_sum, map_smul, congr_conj_map, conj_pow]
  exact ConvergesTo.sum _ fun m _ =>
    ((d.tendsto_E.pow m).map (d'.tendsto_F.pow m)).smul tendsto_const_nhds

/-- **The ribbon operators of the modules converge to the ribbon operator of their limit.** -/
theorem convergesTo_ribbonOperator (d : Degeneration V W) :
    ConvergesTo (fun n => (d.equiv n).conj (ribbonOperator V)) (ribbonOperator W) := by
  have hH (n : ℕ) (φ : ℂ → ℂ) : (d.equiv n).conj (Module.End.spectralFun (V.obj.ρ H) φ) =
      Module.End.spectralFun (W.obj.ρ H) φ :=
    d.conj_of_weight n φ (fun _ _ => Module.End.spectralFun_apply_of_apply_eq_smul _ _)
      fun _ _ => Module.End.spectralFun_apply_of_apply_eq_smul _ _
  have hS (X : WeightModuleB r) (m : ℕ) : X.obj.ρ (HopfAlgebra.antipode ℂ (F ^ m)) =
      (-(X.obj.ρ K * X.obj.ρ F)) ^ m := by
    rw [antipode_F_pow, map_pow, map_neg, map_mul]
  simp only [ribbonOperator, hS, conj_mul, conj_pow, map_sum, map_smul, map_neg, hH, d.conj_K]
  refine (ConvergesTo.const _).comp (ConvergesTo.sum _ fun m _ => ConvergesTo.smul
    tendsto_const_nhds ?_)
  have hF := ((ConvergesTo.const (W.obj.ρ K)).comp d.tendsto_F).apply (-LinearMap.id)
  exact ((hF.pow m).comp (.const _)).comp (d.tendsto_E.pow m)

end RefinedNotions.ColourDegeneration
