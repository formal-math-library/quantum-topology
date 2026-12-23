/-
The quantum dimension of the modules `V_α` of the unrolled quantum group of `sl(2)` vanishes,
and with it every right trace on an ideal of weight modules that contains the unit object.
-/
import Canon.Lemmas.CGP.ModifiedTrace

/-!
# The quantum dimension of `V_α` is zero

At `q = exp (π i / r)` with `r ≥ 2` the pivot `K ^ (1 - r)` has trace zero on every module
`V_α`: the right partial trace over `V_α` of an identity morphism vanishes.  So a right trace on
an ideal of weight modules that contains the unit object takes the value `0` on the identity of
`V_α`, whereas the right trace on the projective weight modules takes the value `d(α)` there:
the unit object is not projective, and the trace on the projective modules is not the
restriction of a right trace on all weight modules.

* `QuantumGroup.UnrolledSl2.WeightModuleB.sum_qPow_neg_mul_pred_eq_zero`: the sum of the
  eigenvalues of `K ^ (1 - r)` on `V_α`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.rightPartialTrace_id_typicalModule`: the right partial
  trace over `V_α` of the identity of `V ⊗ V_α` is zero.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isRightTrace_apply_id_typicalModule_eq_zero`: a right
  trace on an ideal that contains the unit object vanishes on the identity of `V_α`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.not_isProjective_tensorUnit`: the unit object is not
  projective.
* `QuantumGroup.UnrolledSl2.WeightModuleB.not_isRightTrace_linearTrace`: the trace of the
  underlying linear maps is cyclic and is not a right trace on the projective weight modules.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup.UnrolledSl2.WeightModuleB

variable {r : ℕ}

/-- For `r ≥ 2` the sum `∑_{j < r} q ^ (-(α + r - 1 - 2 j) (r - 1))` of the eigenvalues of
`K ^ (1 - r)` on `V_α` is zero. -/
theorem sum_qPow_neg_mul_pred_eq_zero (hr : 2 ≤ r) (α : ℂ) :
    ∑ j : Fin r, CGP.qPow r (-((α + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ))) = 0 := by
  have hr0 : r ≠ 0 := by omega
  have h2 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have h1 : ∀ j : Fin r, CGP.qPow r (-((α + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ))) =
      CGP.qPow r ((1 - (r : ℂ)) * (α + r - 1 - 2 * (j : ℕ))) := fun j => by
    rw [h2]
    apply CGP.QPow.congr
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, sum_qPow_mul_add_eq]
  have h3 := sum_qPow_mul_qBrace (r := r) (1 - (r : ℂ))
  have h4 : CGP.qBrace r (r * (1 - (r : ℂ))) = 0 :=
    (CGP.QBrace.eq_zero_iff hr0 _).2 ⟨1 - r, by push_cast; ring⟩
  have h5 : CGP.qBrace r (1 - (r : ℂ)) ≠ 0 := by
    rw [Ne, CGP.QBrace.eq_zero_iff hr0]
    rintro ⟨n, hn⟩
    have h6 : ((1 : ℤ) : ℂ) = (((n + 1) * r : ℤ) : ℂ) := by
      push_cast
      linear_combination hn
    have h7 : (1 : ℤ) = (n + 1) * r := by exact_mod_cast h6
    have h8 : (r : ℤ) ∣ 1 := Dvd.intro_left (n + 1) h7.symm
    have h9 := Int.eq_one_of_dvd_one (by positivity) h8
    omega
  rw [h4] at h3
  rw [(mul_eq_zero.1 h3).resolve_right h5, mul_zero]

variable [NeZero r]

/-- For `r ≥ 2` the quantum dimension of `V_α` is zero: the right partial trace over `V_α` of
the identity of `V ⊗ V_α` vanishes, for a natural automorphism `θ` of the identity functor whose
components are inverse to the ribbon operator. -/
theorem rightPartialTrace_id_typicalModule (θ : 𝟭 (WeightModuleB r) ≅ 𝟭 (WeightModuleB r))
    (hθ : ∀ (W : WeightModuleB r) (w : W.obj.V), ribbonSum W ((θ.hom.app W).hom.1 w) = w)
    (hr : 2 ≤ r) (V : WeightModuleB r) (α : ℂ) :
    ModifiedTrace.rightPartialTrace θ (typicalModule r α) (𝟙 (V ⊗ typicalModule r α)) = 0 := by
  ext1
  refine Hopf.FDRep.hom_ext (LinearMap.ext fun x => ?_)
  rw [rightPartialTrace_hom_val_apply_of_ribbonSum θ hθ (typicalModule r α)
    (Pi.basisFun ℂ (Fin r))]
  have hcoord : ∀ j : Fin r, (Pi.basisFun ℂ (Fin r)).coord j = LinearMap.proj j := fun j => by
    refine LinearMap.ext fun w => ?_
    rw [Module.Basis.coord_apply, Pi.basisFun_repr, LinearMap.proj_apply]
  have h : ∀ j : Fin r, TensorProduct.rid ℂ V.obj.V
      (TensorProduct.map LinearMap.id
        ((Pi.basisFun ℂ (Fin r)).coord j ∘ₗ ((typicalModule r α).obj.ρ Kinv ^ (r - 1)))
        ((𝟙 (V ⊗ typicalModule r α) : V ⊗ typicalModule r α ⟶ V ⊗ typicalModule r α).hom.1
          (x ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) j))) =
      CGP.qPow r (-((α + r - 1 - 2 * (j : ℕ)) * ((r - 1 : ℕ) : ℂ))) • x := by
    intro j
    have h1 : (𝟙 (V ⊗ typicalModule r α) : V ⊗ typicalModule r α ⟶ V ⊗ typicalModule r α).hom.1
        (x ⊗ₜ[ℂ] Pi.basisFun ℂ (Fin r) j) = x ⊗ₜ[ℂ] (Pi.single j 1 : Fin r → ℂ) := by
      rw [Pi.basisFun_apply]
      rfl
    have h2 := typicalModule_Kinv_pow_E_pow_single_apply α j (r - 1) 0
    rw [if_pos rfl, pow_zero, Module.End.one_apply] at h2
    rw [h1, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, hcoord, LinearMap.proj_apply, h2]
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.sum_smul, sum_qPow_neg_mul_pred_eq_zero hr,
    zero_smul]
  rfl

/-- For `r ≥ 2`, a right trace on an ideal of weight modules that contains the unit object
takes the value `0` on the identity of every module `V_α` of the ideal: this value is the image
of the quantum dimension of `V_α`, which is zero. -/
theorem isRightTrace_apply_id_typicalModule_eq_zero (hr : 2 ≤ r)
    {I : ObjectProperty (WeightModuleB r)}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : ModifiedTrace.IsRightTrace (WeightModuleB.twist r) I t)
    (h1 : I (𝟙_ (WeightModuleB r))) (α : ℂ) (hα : I (typicalModule r α)) :
    t ⟨typicalModule r α, hα⟩ (𝟙 (typicalModule r α)) = 0 := by
  have hU : I (𝟙_ (WeightModuleB r) ⊗ typicalModule r α) := (ht.2.1.2 _ _ h1).1
  have h2 := ht.2.2.2 ⟨𝟙_ (WeightModuleB r), h1⟩ (typicalModule r α) hU (𝟙 _)
  rw [rightPartialTrace_id_typicalModule _ CGP.ribbonSum_twist hr, map_zero] at h2
  have h3 := ht.2.2.1 ⟨typicalModule r α, hα⟩ ⟨_, hU⟩ (λ_ (typicalModule r α)).inv
    (λ_ (typicalModule r α)).hom
  rw [Iso.inv_hom_id, Iso.hom_inv_id] at h3
  rw [h3, h2]

/-- For `r ≥ 2` the unit object of the weight modules is not projective: the right trace on the
projective weight modules does not vanish on the identity of `V_0`. -/
theorem not_isProjective_tensorUnit (hr : 2 ≤ r) :
    ¬ isProjective (WeightModuleB r) (𝟙_ (WeightModuleB r)) := by
  intro h1
  obtain ⟨t, ht, hval⟩ := CGP.exists_isRightTrace_modifiedDim r
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  have hP : isProjective (WeightModuleB r) (typicalModule r 0) := projective_typicalModule h0
  have h2 := isRightTrace_apply_id_typicalModule_eq_zero hr ht h1 0 hP
  rw [hval 0 hP h0] at h2
  exact CGP.ModifiedDim.ne_zero (by omega) h0 h2

/-- The trace of the underlying linear maps, as a family of linear forms on the endomorphisms
of the weight modules of a class `I`. -/
noncomputable def linearTrace (I : ObjectProperty (WeightModuleB r)) (P : I.FullSubcategory) :
    (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ where
  toFun f := LinearMap.trace ℂ P.obj.obj.V f.hom.1
  map_add' f g := by
    rw [← map_add]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply, ← map_smul]
    rfl

omit [NeZero r] in
/-- The trace of the underlying linear maps is cyclic. -/
theorem linearTrace_comp_comm (I : ObjectProperty (WeightModuleB r)) (V W : I.FullSubcategory)
    (f : V.obj ⟶ W.obj) (g : W.obj ⟶ V.obj) :
    linearTrace I V (f ≫ g) = linearTrace I W (g ≫ f) :=
  LinearMap.trace_comp_comm' f.hom.1 g.hom.1

/-- For `r ≥ 2` the trace of the underlying linear maps is not a right trace on the projective
weight modules, although it is cyclic: on the identity of `V_0 ⊗ V_0` it takes the value `r²`,
and the right partial trace of this identity over `V_0` is zero. -/
theorem not_isRightTrace_linearTrace (hr : 2 ≤ r) :
    ¬ ModifiedTrace.IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r))
      (linearTrace (isProjective (WeightModuleB r))) := by
  intro ht
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  have hP : isProjective (WeightModuleB r) (typicalModule r 0) := projective_typicalModule h0
  have hPP : isProjective (WeightModuleB r) (typicalModule r 0 ⊗ typicalModule r 0) :=
    (ht.2.1.2 _ _ hP).1
  have h1 := ht.2.2.2 ⟨typicalModule r 0, hP⟩ (typicalModule r 0) hPP (𝟙 _)
  rw [rightPartialTrace_id_typicalModule _ CGP.ribbonSum_twist hr, map_zero] at h1
  have h2 : linearTrace (isProjective (WeightModuleB r))
      ⟨typicalModule r 0 ⊗ typicalModule r 0, hPP⟩ (𝟙 _) = (r : ℂ) * r := by
    change LinearMap.trace ℂ ((Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)) LinearMap.id = _
    rw [LinearMap.trace_id, Module.finrank_tensorProduct, Module.finrank_fin_fun]
    push_cast
    rfl
  rw [h2] at h1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact mul_ne_zero hr0 hr0 h1

end QuantumGroup.UnrolledSl2.WeightModuleB
