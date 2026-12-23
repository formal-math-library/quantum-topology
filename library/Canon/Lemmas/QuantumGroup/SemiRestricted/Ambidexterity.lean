/-
Ambidexterity of the modified dimension for maps that commute with `E`, `F` and `K` only.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.WeightPart
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink

/-!
# The modified dimension and endomorphisms over `U_q sl(2)`

For `α`, `β` not integers let `f` be an endomorphism of the space `V_α ⊗ V_β` that commutes with
`E`, `F` and `K`, but perhaps not with `H`.  If its right partial trace, with the pivot
`K ^ (1 - r)`, is the scalar `a` and its left one the scalar `c`, then `d(α) a = d(β) c`: the part
of weight zero of `f` is a morphism of weight modules with the same partial traces, so the trace on
the projective weight modules applies.

## Main results

* `ModifiedTrace.IsRightTrace.apply_leftPartialTrace`: a trace is compatible with the left
  partial trace.
* `QuantumGroup.SemiRestricted.twistedCoevaluation_hom_val`: the coevaluation on the other side.
* `QuantumGroup.SemiRestricted.leftPartialTrace_hom_val_apply`: the left partial trace in a basis.
* `QuantumGroup.SemiRestricted.modifiedDim_mul_eq_of_commute`: the ambidexterity.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace ModifiedTrace

variable {k : Type*} [CommRing k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A trace on an ideal of a ribbon category is compatible with the left partial trace:
`t_{V ⊗ W} (f) = t_W (tr_l^V (f))` for `W` in the ideal. -/
theorem IsRightTrace.apply_leftPartialTrace {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (ht : IsRightTrace θ I t)
    (W : I.FullSubcategory) (V : C) (h : I (V ⊗ W.obj)) (f : V ⊗ W.obj ⟶ V ⊗ W.obj) :
    t ⟨V ⊗ W.obj, h⟩ f = t W (leftPartialTrace θ V f) := by
  have h' : I (W.obj ⊗ V) := (ht.2.1.2 W.obj V W.property).1
  rw [← rightPartialTrace_braiding_conj, ← ht.2.2.2 W V h']
  have h2 := ht.2.2.1 ⟨W.obj ⊗ V, h'⟩ ⟨V ⊗ W.obj, h⟩ ((β_ W.obj V).hom ≫ f)
    (β_ W.obj V).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h2
  exact h2.symm

end ModifiedTrace

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2 UnrolledSl2.WeightModuleB Module.End

variable {r : ℕ} [NeZero r]

/-- The coevaluation on the other side of a weight module `W` is `∑ bⱼ* ⊗ K ^ (r - 1) bⱼ`. -/
theorem twistedCoevaluation_hom_val (W : WeightModuleB r) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ W.obj.V) :
    (ModifiedTrace.twistedCoevaluation (twist r) W).hom.1 (1 : ℂ) =
      ∑ j, b.coord j ⊗ₜ[ℂ] (W.obj.ρ K ^ (r - 1)) (b j) := by
  classical
  have hrib : TensorCat.IsRibbon (twist r) := isRibbon_of_ribbonSum _ CGP.ribbonSum_twist
  let P := TensorCat.twistedPairing (twist r) W
  obtain ⟨T, hT⟩ : ∃ T : Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V,
      (ModifiedTrace.twistedCoevaluation (twist r) W).hom.1 (1 : ℂ) = T := ⟨_, rfl⟩
  rw [hT]
  have hev : ∀ (v : W.obj.V) (φ : Module.Dual ℂ W.obj.V),
      (ModifiedTrace.twistedEvaluation (twist r) W).hom.1 (v ⊗ₜ[ℂ] φ) =
        φ ((W.obj.ρ Kinv ^ (r - 1)) v) :=
    twistedEvaluation_apply_of_ribbonSum W (twist r) CGP.ribbonSum_twist
  have hzz := P.evaluation_coevaluation'
  have hA : ∀ (S : Module.Dual ℂ W.obj.V ⊗[ℂ] W.obj.V) (φ : Module.Dual ℂ W.obj.V)
      (v : W.obj.V),
      (show Module.Dual ℂ W.obj.V from
        ((α_ (Wᘁ : WeightModuleB r) W (Wᘁ : WeightModuleB r)).hom ≫
          (Wᘁ : WeightModuleB r) ◁ ModifiedTrace.twistedEvaluation (twist r) W ≫
          (ρ_ (Wᘁ : WeightModuleB r)).hom).hom.1 (S ⊗ₜ[ℂ] φ)) v =
        φ ((W.obj.ρ Kinv ^ (r - 1)) (dualTensorHom ℂ W.obj.V W.obj.V S v)) := by
    intro S φ v
    induction S using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply]
    | add a b ha hb =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ← ha, ← hb]
      rfl
    | tmul ψ w =>
      rw [dualTensorHom_apply, map_smul, map_smul, smul_eq_mul]
      change ((show ℂ from (ModifiedTrace.twistedEvaluation (twist r) W).hom.1 (w ⊗ₜ[ℂ] φ)) •
        ψ) v = _
      rw [hev, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  have key : dualTensorHom ℂ W.obj.V W.obj.V T = W.obj.ρ K ^ (r - 1) := by
    refine LinearMap.ext fun v => ?_
    have hinv : W.obj.ρ Kinv ^ (r - 1) * W.obj.ρ K ^ (r - 1) = 1 := by
      rw [← Commute.mul_pow (by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Kinv_mul_K, K_mul_Kinv]),
        ← map_mul, Kinv_mul_K, map_one, one_pow]
    have hinj : Function.Injective (W.obj.ρ Kinv ^ (r - 1)) := by
      have h2 : W.obj.ρ K ^ (r - 1) * W.obj.ρ Kinv ^ (r - 1) = 1 := by
        rw [← Commute.mul_pow (by
          rw [Commute, SemiconjBy, ← map_mul, ← map_mul, Kinv_mul_K, K_mul_Kinv]),
          ← map_mul, K_mul_Kinv, map_one, one_pow]
      exact Function.LeftInverse.injective (g := W.obj.ρ K ^ (r - 1))
        fun x => LinearMap.congr_fun h2 x
    apply hinj
    rw [← Module.End.mul_apply (W.obj.ρ Kinv ^ (r - 1)) (W.obj.ρ K ^ (r - 1)), hinv,
      Module.End.one_apply]
    refine Module.eval_apply_injective ℂ (LinearMap.ext fun φ => ?_)
    rw [Module.Dual.eval_apply, Module.Dual.eval_apply, ← hA T φ v, ← hT]
    have h := congrArg (fun g => (show Module.Dual ℂ W.obj.V from
      (g ≫ (ρ_ (Wᘁ : WeightModuleB r)).hom).hom.1 ((1 : ℂ) ⊗ₜ[ℂ] φ)) v) hzz
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [ModifiedTrace.twistedEvaluation_eq_evaluation,
      ModifiedTrace.twistedCoevaluation_eq_coevaluation hrib]
    refine Eq.trans h ?_
    change ((1 : ℂ) • φ) v = _
    rw [one_smul]
  apply (dualTensorHomEquivOfBasis b (N := W.obj.V)).injective
  simp only [dualTensorHomEquivOfBasis_apply, map_sum, key]
  refine b.ext fun i => ?_
  simp [dualTensorHom_apply, Finsupp.single_apply]

/-- The left partial trace of a morphism of weight modules in a basis `b` of the module that is
closed off: `x ↦ ∑ⱼ (bⱼ* ⊗ id) (f (K ^ (r - 1) bⱼ ⊗ x))`. -/
theorem leftPartialTrace_hom_val_apply (W : WeightModuleB r) {V V' : WeightModuleB r}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W.obj.V) (f : W ⊗ V ⟶ W ⊗ V') (x : V.obj.V) :
    (ModifiedTrace.leftPartialTrace (twist r) W f).hom.1 x =
      ∑ j, TensorProduct.lid ℂ V'.obj.V
        (TensorProduct.map (b.coord j) LinearMap.id
          (f.hom.1 ((W.obj.ρ K ^ (r - 1)) (b j) ⊗ₜ[ℂ] x))) := by
  have h1 : (ModifiedTrace.leftPartialTrace (twist r) W f).hom.1 x =
      ((α_ (Wᘁ : WeightModuleB r) W V).hom ≫ (Wᘁ : WeightModuleB r) ◁ f ≫
        (α_ (Wᘁ : WeightModuleB r) W V').inv ≫ ε_ W (Wᘁ : WeightModuleB r) ▷ V' ≫
        (λ_ V').hom).hom.1
        ((ModifiedTrace.twistedCoevaluation (twist r) W).hom.1 (1 : ℂ) ⊗ₜ[ℂ] x) := rfl
  rw [h1, twistedCoevaluation_hom_val W b, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ∀ (y : (W ⊗ V').obj.V) (φ : Module.Dual ℂ W.obj.V),
      ((α_ (Wᘁ : WeightModuleB r) W V').inv ≫ ε_ W (Wᘁ : WeightModuleB r) ▷ V' ≫
        (λ_ V').hom).hom.1 (φ ⊗ₜ[ℂ] y) =
      TensorProduct.lid ℂ V'.obj.V (TensorProduct.map φ LinearMap.id y) := by
    intro y φ
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul a w => rfl
  exact h2 _ _

/-- **Ambidexterity over `U_q sl(2)`.**  Let `α`, `β` not be integers and `f` an endomorphism of
`V_α ⊗ V_β` commuting with `E`, `F` and `K`.  If the right partial trace of `f` over `V_β` is the
scalar `a` and its left partial trace over `V_α` the scalar `c`, then `d(α) a = d(β) c`. -/
theorem modifiedDim_mul_eq_of_commute {α β : ℂ} (hα : ∀ n : ℤ, α ≠ n) (hβ : ∀ n : ℤ, β ≠ n)
    (f : Module.End ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)))
    (hE : f * Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ E =
      Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ E * f)
    (hF : f * Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ F =
      Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ F * f)
    (hK : f * Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ K =
      Hopf.tensorRep (typicalModule r α).obj.ρ (typicalModule r β).obj.ρ K * f)
    (a c : ℂ)
    (ha : ∀ x : Fin r → ℂ, ∑ j, TensorProduct.rid ℂ (Fin r → ℂ)
      (TensorProduct.map LinearMap.id
        ((Pi.basisFun ℂ (Fin r)).coord j ∘ₗ ((typicalModule r β).obj.ρ Kinv ^ (r - 1)))
        (f (x ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) j))) = a • x)
    (hc : ∀ y : Fin r → ℂ, ∑ j, TensorProduct.lid ℂ (Fin r → ℂ)
      (TensorProduct.map ((Pi.basisFun ℂ (Fin r)).coord j) LinearMap.id
        (f (((typicalModule r α).obj.ρ K ^ (r - 1)) (Pi.basisFun ℂ (Fin r) j) ⊗ₜ[ℂ] y))) =
        c • y) :
    CGP.modifiedDim r α * a = CGP.modifiedDim r β * c := by
  classical
  let e := Pi.basisFun ℂ (Fin r)
  let w : ℂ → Fin r → ℂ := fun γ i => γ + r - 1 - 2 * (i : ℕ)
  have he : ∀ γ i, (typicalModule r γ).obj.ρ H (e i) = w γ i • e i := fun γ i => by
    rw [Pi.basisFun_apply]
    exact highestWeightRep_H_single _ i
  let X := typicalModule r α
  let Y := typicalModule r β
  let wt' : Fin r × Fin r → ℂ := fun p => w α p.1 + w β p.2
  have het : ∀ p, (X ⊗ Y).obj.ρ H (e.tensorProduct e p) = wt' p • e.tensorProduct e p := fun p => by
    rw [Module.Basis.tensorProduct_apply']
    exact H_apply_tmul X Y (he α p.1) (he β p.2)
  obtain ⟨f₀, hf₀⟩ := exists_weightPart (X := X ⊗ Y) (Y := X ⊗ Y) f hE hF hK
    (e.tensorProduct e) wt' het
  -- the partial traces of the part of weight zero
  have hright : ModifiedTrace.rightPartialTrace (twist r) Y f₀ = a • 𝟙 X := by
    ext1
    refine Subtype.ext (e.ext fun i => ?_)
    change (ModifiedTrace.rightPartialTrace (twist r) Y f₀).hom.1 (e i) = a • e i
    rw [rightPartialTrace_hom_val_apply_of_ribbonSum (twist r) CGP.ribbonSum_twist Y e f₀ (e i)]
    have hj : ∀ j, TensorProduct.rid ℂ (Fin r → ℂ)
        (TensorProduct.map LinearMap.id (e.coord j ∘ₗ (Y.obj.ρ Kinv ^ (r - 1)))
          (f₀.hom.1 (e i ⊗ₜ[ℂ] e j))) =
        classProj e (w α) id (w α i) (TensorProduct.rid ℂ (Fin r → ℂ)
          (TensorProduct.map LinearMap.id (e.coord j ∘ₗ (Y.obj.ρ Kinv ^ (r - 1)))
            (f (e i ⊗ₜ[ℂ] e j)))) := by
      intro j
      rw [hf₀ _ _ (H_apply_tmul X Y (he α i) (he β j))]
      refine LinearMap.congr_fun
        (f := ((TensorProduct.rid ℂ (Fin r → ℂ)).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (e.coord j ∘ₗ (Y.obj.ρ Kinv ^ (r - 1)))) ∘ₗ
          classProj (e.tensorProduct e) wt' id (w α i + w β j))
        (g := classProj e (w α) id (w α i) ∘ₗ (TensorProduct.rid ℂ (Fin r → ℂ)).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (e.coord j ∘ₗ (Y.obj.ρ Kinv ^ (r - 1)))) ?_ _
      refine (e.tensorProduct e).ext fun p => ?_
      simp only [LinearMap.comp_apply, classProj_basis, LinearEquiv.coe_coe]
      rw [Module.Basis.tensorProduct_apply', apply_ite (TensorProduct.map _ _),
        apply_ite (TensorProduct.rid ℂ (Fin r → ℂ))]
      simp only [map_zero, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        TensorProduct.rid_tmul, map_smul, classProj_basis]
      rw [Kinv_pow_apply (he β p.2), map_smul, e.coord_apply, e.repr_self]
      by_cases hpj : p.2 = j
      · subst hpj
        simp [wt']
      · simp [hpj]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    rw [← map_sum, ha, map_smul, classProj_basis]
    simp
  have hleft : ModifiedTrace.leftPartialTrace (twist r) X f₀ = c • 𝟙 Y := by
    ext1
    refine Subtype.ext (e.ext fun i => ?_)
    change (ModifiedTrace.leftPartialTrace (twist r) X f₀).hom.1 (e i) = c • e i
    rw [leftPartialTrace_hom_val_apply X e f₀ (e i)]
    have hj : ∀ j, TensorProduct.lid ℂ (Fin r → ℂ)
        (TensorProduct.map (e.coord j) LinearMap.id
          (f₀.hom.1 ((X.obj.ρ K ^ (r - 1)) (e j) ⊗ₜ[ℂ] e i))) =
        classProj e (w β) id (w β i) (TensorProduct.lid ℂ (Fin r → ℂ)
          (TensorProduct.map (e.coord j) LinearMap.id
            (f ((X.obj.ρ K ^ (r - 1)) (e j) ⊗ₜ[ℂ] e i)))) := by
      intro j
      have hKj : X.obj.ρ H ((X.obj.ρ K ^ (r - 1)) (e j)) =
          w α j • (X.obj.ρ K ^ (r - 1)) (e j) := by
        rw [K_pow_apply (he α j), map_smul, he α j, smul_comm]
      rw [hf₀ _ _ (H_apply_tmul X Y hKj (he β i))]
      refine LinearMap.congr_fun
        (f := ((TensorProduct.lid ℂ (Fin r → ℂ)).toLinearMap ∘ₗ
          TensorProduct.map (e.coord j) LinearMap.id) ∘ₗ
          classProj (e.tensorProduct e) wt' id (w α j + w β i))
        (g := classProj e (w β) id (w β i) ∘ₗ (TensorProduct.lid ℂ (Fin r → ℂ)).toLinearMap ∘ₗ
          TensorProduct.map (e.coord j) LinearMap.id) ?_ _
      refine (e.tensorProduct e).ext fun p => ?_
      simp only [LinearMap.comp_apply, classProj_basis, LinearEquiv.coe_coe]
      rw [Module.Basis.tensorProduct_apply', apply_ite (TensorProduct.map _ _),
        apply_ite (TensorProduct.lid ℂ (Fin r → ℂ))]
      simp only [map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, map_smul, classProj_basis]
      rw [e.coord_apply, e.repr_self]
      by_cases hpj : p.1 = j
      · subst hpj
        simp [wt']
      · simp [hpj]
    refine (Finset.sum_congr rfl fun j _ => hj j).trans ?_
    rw [← map_sum, hc, map_smul, classProj_basis]
    simp
  -- the trace on the projective weight modules
  obtain ⟨t, ht, hval⟩ := CGP.exists_isRightTrace_modifiedDim r
  have hPX : isProjective (WeightModuleB r) X := projective_typicalModule (Or.inl hα)
  have hPY : isProjective (WeightModuleB r) Y := projective_typicalModule (Or.inl hβ)
  have hXY : isProjective (WeightModuleB r) (X ⊗ Y) := (ht.2.1.2 X Y hPX).1
  have h1 := ht.2.2.2 ⟨X, hPX⟩ Y hXY f₀
  have h2 := ht.apply_leftPartialTrace ⟨Y, hPY⟩ X hXY f₀
  rw [hright, map_smul, hval α hPX (Or.inl hα), smul_eq_mul] at h1
  rw [hleft, map_smul, hval β hPY (Or.inl hβ), smul_eq_mul] at h2
  rw [mul_comm, ← h1, h2, mul_comm]

end SemiRestricted

end QuantumGroup
