/-
The Drinfeld tensor products and a simultaneous shift of both factors.
-/
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.QuantumGroup.GTL.Tensor.ModuleTensor
import Canon.StatementNotions.ShiftAutomorphism

/-!
# Shifted modules and simultaneous shifts of a Drinfeld tensor product

The poles of `V(a)` are those of `V` moved by `a`, and `V(a) ⊗_s W(a) = (V ⊗_s W)(a)`: the deformed
Drinfeld coproduct commutes with a simultaneous shift of both factors.

## Main results

* `StatementNotions.MeromorphicTensor.poleSet_shiftedModule`
* `StatementNotions.MeromorphicTensor.isNonCongruentModule_shiftedModule`
* `StatementNotions.MeromorphicTensor.isDrinfeldTensor_shiftedModule`
-/

noncomputable section

open Finset TensorProduct
open scoped ModuleCat

namespace StatementNotions.MeromorphicTensor

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u v

section Series

open LinearRecurrence Polynomial

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M} {a : ℂ}

/-- A polynomial generates a shifted series when its translate generates the series. -/
theorem isGeneratingPoly_shiftedSeq {g : ℂ[X]} :
    IsGeneratingPoly g (shiftedSeq c a) ↔ IsGeneratingPoly (g.comp (X + C a)) c := by
  rw [isGeneratingPoly_iff, isGeneratingPoly_iff]
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have := h (k.comp (X - C a))
    rwa [evalSeq_shiftedSeq, mul_comp, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right,
      comp_X] at this
  · rw [evalSeq_shiftedSeq, mul_comp, h]

/-- The poles of a shifted series. -/
theorem poles_shiftedSeq (c : ℕ → M) (a : ℂ) :
    RationalSeries.poles (shiftedSeq c a) = (· + a) '' RationalSeries.poles c := by
  refine Set.ext fun z => ⟨fun hz => ⟨z - a, fun g hg => ?_, sub_add_cancel z a⟩, ?_⟩
  · have h := hz (g.comp (X - C a)) (isGeneratingPoly_shiftedSeq.2 (by simpa [comp_assoc] using hg))
    simpa [eval_comp] using h
  · rintro ⟨w, hw, rfl⟩ g hg
    simpa [eval_comp] using hw _ (isGeneratingPoly_shiftedSeq.1 hg)

/-- The values of a shifted series. -/
theorem value_shiftedSeq {u : ℂ} (hu : u ∉ RationalSeries.poles c) :
    RationalSeries.value (shiftedSeq c a) (u + a) = RationalSeries.value c u := by
  obtain ⟨g, hg, hgu⟩ : ∃ g, IsGeneratingPoly g c ∧ g.eval u ≠ 0 := by
    simpa only [RationalSeries.poles, Set.mem_ofPred_eq, not_forall, exists_prop] using hu
  obtain ⟨P, K, hc, hP⟩ := exists_isAdapted ⟨g, fun h => hgu (by rw [h, eval_zero]), hg⟩
  have huP : u ∉ P := fun h => hu (hP ▸ mem_coe.2 h)
  have hu' : u + a ∉ P.image (· + a) := by simpa using huP
  set S := resolvent P K u
  set T := resolvent (P.image (· + a)) K (u + a)
  have h₁ := (hc.shiftedSeq a).evalSeq_resolvent_mul hu' (S.comp (X - C a))
  have h₂ := hc.evalSeq_resolvent_mul huP (T.comp (X + C a))
  have e : ((T * (C (u + a) - X) * S.comp (X - C a)).comp (X + C a)) =
      S * (C u - X) * T.comp (X + C a) := by
    rw [mul_comp, mul_comp, comp_assoc, sub_comp, sub_comp, C_comp, C_comp, X_comp,
      add_sub_cancel_right, comp_X, C_add]
    ring
  rw [(hc.shiftedSeq a).value_eq hu', hc.value_eq huP, evalSeq_shiftedSeq, ← h₂, ← e,
    ← evalSeq_shiftedSeq, h₁, evalSeq_shiftedSeq, comp_assoc, sub_comp, C_comp, X_comp,
    add_sub_cancel_right, comp_X]

end Series

section Hom

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [Ring R] [Algebra ℂ R]
  {ρ ρ₁ ρ₂ : Yangian C ħ →ₐ[ℂ] R} {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- The operators `ξ_{i,r}` of a representation pulled back along a shift. -/
theorem xiSeq_comp_shiftHom (ρ : Yangian C ħ →ₐ[ℂ] R) (a : ℂ) (i : I) :
    xiSeq (ρ.comp (shiftHom C ħ a)) i = shiftedSeq (xiSeq ρ i) a := funext fun r => by
  change ρ (shiftHom C ħ a (Yangian.xi C ħ i r)) = _
  rw [shiftHom_xi, shiftedOp_eq]
  exact map_shiftedSeq ρ _ a r

/-- The operators `x^±_{i,r}` of a representation pulled back along a shift. -/
theorem xSeq_comp_shiftHom (ρ : Yangian C ħ →ₐ[ℂ] R) (a : ℂ) (ε : Bool) (i : I) :
    xSeq (ρ.comp (shiftHom C ħ a)) ε i = shiftedSeq (xSeq ρ ε i) a := funext fun r => by
  change ρ (shiftHom C ħ a (Yangian.x C ħ ε i r)) = _
  rw [shiftHom_x, shiftedOp_eq]
  exact map_shiftedSeq ρ _ a r

/-- The pole bounds of a representation pulled back along a shift. -/
theorem isPoleBound_comp_shiftHom (h : IsPoleBound ρ P K) (a : ℂ) :
    IsPoleBound (ρ.comp (shiftHom C ħ a)) (fun i => (P i).image (· + a)) K := fun ε i => by
  rw [xSeq_comp_shiftHom]
  exact (h ε i).shiftedSeq a

/-- Commuting representations pulled back along a shift commute. -/
theorem commute_comp_shiftHom (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (a : ℂ)
    (y z : Yangian C ħ) :
    Commute (ρ₁.comp (shiftHom C ħ a) y) (ρ₂.comp (shiftHom C ħ a) z) :=
  hcomm _ _

/-- A simultaneous translation keeps shifts generic. -/
theorem isGenericShift_image (hs : IsGenericShift P Q s) (a : ℂ) :
    IsGenericShift (fun i => (P i).image (· + a)) (fun i => (Q i).image (· + a)) s := by
  intro i j p hp hpq
  obtain ⟨p, hp', rfl⟩ := mem_image.1 hp
  obtain ⟨q, hq, hqe⟩ := mem_image.1 hpq
  exact hs i j p hp' ((by linear_combination hqe : q = p + s) ▸ hq)

variable [FiniteDimensional ℂ R] (hħ : ħ ≠ 0) (h₁ : IsPoleBound ρ₁ P K) (h₂ : IsPoleBound ρ₂ Q K)
  (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (hs : IsGenericShift P Q s) (a : ℂ)

/-- **The tensor product of two shifted representations is the shifted tensor product.** -/
theorem tensorHom_comp_shiftHom :
    tensorHom hħ (isPoleBound_comp_shiftHom h₁ a) (isPoleBound_comp_shiftHom h₂ a)
        (commute_comp_shiftHom hcomm a) (isGenericShift_image hs a) =
      (tensorHom hħ h₁ h₂ hcomm hs).comp (shiftHom C ħ a) := by
  have hc : ∀ i r t, Commute (shiftedSeq (xiSeq ρ₁ i) s r) (xiSeq ρ₂ i t) :=
    fun i r t => (isCommutingData_shiftedSeq hcomm s).xi_xi i i r t
  refine algHom_ext_seq (funext fun i => ?_) (funext fun ε => funext fun i => ?_)
  · simp only [tensorHom_xi, xiSeq_comp_shiftHom]
    rw [shiftedSeq_tensorXi ((h₁.xiSeq_adapted i).shiftedSeq s) (h₂.xiSeq_adapted i)
        (hs.disjoint i i) (hc i), shiftedSeq_shiftedSeq, shiftedSeq_shiftedSeq,
      add_comm s a]
  · rw [xSeq_comp_shiftHom, tensorHom_x, tensorHom_x, tensorXSeq, tensorXSeq,
      funext (xiSeq_comp_shiftHom ρ₂ a), funext fun ε => funext (xSeq_comp_shiftHom ρ₂ a ε)]
    simp only [shiftedSeq_tensorX (fun i => (h₁.xiSeq_adapted i).shiftedSeq s) h₂.xiSeq_adapted
        (fun ε i => (h₁ ε i).shiftedSeq s) h₂ fun i => hs.disjoint i i,
      xiSeq_comp_shiftHom, xSeq_comp_shiftHom, shiftedSeq_shiftedSeq, image_image,
      Function.comp_def, add_assoc, add_comm s a]

end Hom

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} (a : ℂ)

section Module

variable (V : ModuleCat.{v} (Yangian C ħ))

/-- The identity of the space of a module over the Yangian, as a map to the shifted module. -/
def shiftEquiv : V ≃ₗ[ℂ] (shiftedModule C ħ a).obj V where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c v := by
    change algebraMap ℂ (Yangian C ħ) c • v = yangianShift C ħ a (algebraMap ℂ (Yangian C ħ) c) • v
    rw [AlgEquiv.commutes]

/-- The operators of the Yangian on the shifted module. -/
theorem lsmul_shiftedModule (y : Yangian C ħ) :
    (Algebra.lsmul ℂ ℂ ((shiftedModule C ħ a).obj V) y : Module.End ℂ _) =
      (shiftEquiv a V).conjAlgEquiv ℂ (Algebra.lsmul ℂ ℂ V (shiftHom C ħ a y)) :=
  rfl

/-- The operators `ξ_{i,r}` on the shifted module. -/
theorem xiOp_shiftedModule (i : I) (r : ℕ) : xiOp C ħ ((shiftedModule C ħ a).obj V) i r =
    (shiftEquiv a V).conjAlgEquiv ℂ (shiftedSeq (xiOp C ħ V i) a r) := by
  rw [xiOp, lsmul_shiftedModule, shiftHom_xi, shiftedOp_eq]
  exact congrArg _ (map_shiftedSeq (Algebra.lsmul ℂ ℂ V) _ a r)

/-- The operators `x^±_{i,r}` on the shifted module. -/
theorem xOp_shiftedModule (s : Bool) (i : I) (r : ℕ) :
    xOp C ħ ((shiftedModule C ħ a).obj V) s i r =
      (shiftEquiv a V).conjAlgEquiv ℂ (shiftedSeq (xOp C ħ V s i) a r) := by
  rw [xOp, lsmul_shiftedModule, shiftHom_x, shiftedOp_eq]
  exact congrArg _ (map_shiftedSeq (Algebra.lsmul ℂ ℂ V) _ a r)

/-- The poles of a series of operators of the shifted module. -/
theorem poles_smul_conj_shiftedSeq (c : ℕ → Module.End ℂ V) :
    RationalSeries.poles (fun r => ħ • (shiftEquiv a V).conjAlgEquiv ℂ (shiftedSeq c a r)) =
      (· + a) '' RationalSeries.poles (fun r => ħ • c r) := by
  rw [← poles_shiftedSeq, ← poles_map (L := ((shiftEquiv a V).conjAlgEquiv ℂ).toLinearMap)
    ((shiftEquiv a V).conjAlgEquiv ℂ).injective]
  congr 1
  funext r
  rw [← map_smul]
  exact congrArg _ (map_evalSeq (ħ • LinearMap.id) c _)

/-- The poles of `ξ_i(u)` on the shifted module. -/
theorem xiPoles_shiftedModule (i : I) :
    xiPoles C ħ ((shiftedModule C ħ a).obj V) i = (· + a) '' xiPoles C ħ V i := by
  simp only [xiPoles, xiOp_shiftedModule, poles_smul_conj_shiftedSeq]

/-- The poles of `x^±_i(u)` on the shifted module. -/
theorem xPoles_shiftedModule (s : Bool) (i : I) :
    xPoles C ħ ((shiftedModule C ħ a).obj V) s i = (· + a) '' xPoles C ħ V s i := by
  simp only [xPoles, xOp_shiftedModule, poles_smul_conj_shiftedSeq]

variable {V} in
/-- **A shift of a non-congruent module is non-congruent.** -/
theorem isNonCongruentModule_shiftedModule (h : IsNonCongruentModule C ħ V) :
    IsNonCongruentModule C ħ ((shiftedModule C ħ a).obj V) := by
  have := h.1
  refine ⟨Module.Finite.equiv (shiftEquiv a V), fun s i => ?_⟩
  rw [xPoles_shiftedModule]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ n hn
  exact h.2 s i x hx y hy n (by linear_combination hn)

/-- Where `ξ_i(u)` is invertible on the shifted module. -/
theorem isUnit_xiField_shiftedModule (hħ : ħ ≠ 0) (i : I) {u : ℂ} (hu : u ∉ xiPoles C ħ V i) :
    IsUnit (xiField C ħ ((shiftedModule C ħ a).obj V) i (u + a)) ↔ IsUnit (xiField C ħ V i u) := by
  rw [xiPoles, RationalSeries.poles_const_smul hħ] at hu
  have h : xiField C ħ ((shiftedModule C ħ a).obj V) i (u + a) =
      (shiftEquiv a V).conjAlgEquiv ℂ (xiField C ħ V i u) := by
    have h1 := value_map (L := ((shiftEquiv a V).conjAlgEquiv ℂ).toLinearMap)
      ((shiftEquiv a V).conjAlgEquiv ℂ).injective (shiftedSeq (xiOp C ħ V i) a) (u + a)
    rw [xiField, xiField, map_add, map_one, map_smul, ← value_shiftedSeq hu]
    simp only [funext (xiOp_shiftedModule a V i)]
    exact congrArg (fun z => 1 + ħ • z) h1
  rw [h, MulEquiv.isUnit_map]

/-- **The poles of the shifted module.** -/
theorem poleSet_shiftedModule [FiniteDimensional ℂ V] (hħ : ħ ≠ 0) :
    poleSet C ħ ((shiftedModule C ħ a).obj V) = (· + a) '' poleSet C ħ V := by
  have := Module.Finite.equiv (shiftEquiv a V)
  simp only [poleSet, Set.image_iUnion, Set.image_union, xPoles_shiftedModule]
  refine Set.iUnion_congr fun i => congrArg (· ∪ _) (Set.ext fun z => ?_)
  rw [Set.mem_union, xiPoles_shiftedModule, Set.mem_union]
  refine or_congr_right' fun hz => ?_
  have hz' : z - a ∉ xiPoles C ħ V i := fun h => hz ⟨_, h, sub_add_cancel z a⟩
  have h1 := isUnit_xiField_iff_notMem_poles hħ i (V := (shiftedModule C ħ a).obj V) (u := z)
    (by rwa [xiPoles_shiftedModule])
  have h2 := isUnit_xiField_shiftedModule a V hħ i hz'
  rw [sub_add_cancel, h1, isUnit_xiField_iff_notMem_poles hħ i hz', not_iff_not] at h2
  rw [h2]
  exact ⟨fun h => ⟨_, h, sub_add_cancel z a⟩, fun ⟨w, hw, h⟩ => by rwa [← h, add_sub_cancel_right]⟩

end Module

section Tensor

variable (V W : ModuleCat.{v} (Yangian C ħ))

/-- The identity of the tensor product of two spaces, as a map to that of the shifted modules. -/
def shiftTensorEquiv :
    V ⊗[ℂ] W ≃ₗ[ℂ] (shiftedModule C ħ a).obj V ⊗[ℂ] (shiftedModule C ħ a).obj W :=
  TensorProduct.congr (shiftEquiv a V) (shiftEquiv a W)

/-- The action on the first of two shifted factors. -/
theorem conj_leftAction_shiftedModule :
    ((shiftTensorEquiv a V W).symm.conjAlgEquiv ℂ).toAlgHom.comp
        (leftAction C ħ ((shiftedModule C ħ a).obj V) ((shiftedModule C ħ a).obj W)) =
      (leftAction C ħ V W).comp (shiftHom C ħ a) :=
  AlgHom.ext fun _ => TensorProduct.ext' fun _ _ => rfl

/-- The action on the second of two shifted factors. -/
theorem conj_rightAction_shiftedModule :
    ((shiftTensorEquiv a V W).symm.conjAlgEquiv ℂ).toAlgHom.comp
        (rightAction C ħ ((shiftedModule C ħ a).obj V) ((shiftedModule C ħ a).obj W)) =
      (rightAction C ħ V W).comp (shiftHom C ħ a) :=
  AlgHom.ext fun _ => TensorProduct.ext' fun _ _ => rfl

variable {V W} {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}

/-- The pole bounds of a shifted module. -/
theorem isPoleBound_shiftedModule
    (h : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K) :
    IsPoleBound (Algebra.lsmul ℂ ℂ ((shiftedModule C ħ a).obj V) : Yangian C ħ →ₐ[ℂ] _)
      (fun i => (P i).image (· + a)) K :=
  (isPoleBound_comp_shiftHom h a).comp ((shiftEquiv a V).conjAlgEquiv ℂ).toAlgHom

/-- The action on the tensor product of two shifted modules. -/
theorem conj_tensorAction_shiftedModule [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hħ : ħ ≠ 0) (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s) :
    have := Module.Finite.equiv (shiftEquiv a V)
    have := Module.Finite.equiv (shiftEquiv a W)
    ((shiftTensorEquiv a V W).symm.conjAlgEquiv ℂ).toAlgHom.comp
        (tensorAction hħ (isPoleBound_shiftedModule a hV) (isPoleBound_shiftedModule a hW)
          (isGenericShift_image hs a)) =
      (tensorAction hħ hV hW hs).comp (shiftHom C ħ a) := by
  intro _ _
  unfold tensorAction
  rw [tensorHom_natural, ← tensorHom_comp_shiftHom hħ (isPoleBound_leftAction hV)
    (isPoleBound_rightAction hW) commute_leftAction_rightAction hs a]
  exact tensorHom_congr hħ (conj_leftAction_shiftedModule a V W)
    (conj_rightAction_shiftedModule a V W) _ _ _ _ _ _ _ _

/-- **The Drinfeld tensor product commutes with a simultaneous shift of both factors**:
`V(a) ⊗_s W(a) = (V ⊗_s W)(a)`. -/
theorem isDrinfeldTensor_shiftedModule [Fintype I] (hħ : ħ ≠ 0) {U : ModuleCat.{v} (Yangian C ħ)}
    {e : V ⊗[ℂ] W ≃ₗ[ℂ] U} (he : IsDrinfeldTensor C ħ s e) :
    IsDrinfeldTensor C ħ s ((shiftTensorEquiv a V W).symm.trans (e.trans (shiftEquiv a U))) := by
  have := he.finiteDimensional.1
  have := he.finiteDimensional.2
  have := Module.Finite.equiv (shiftEquiv a V)
  have := Module.Finite.equiv (shiftEquiv a W)
  obtain ⟨P, Q, K, hV, hW, hP, hQ⟩ := exists_isPoleBound_pair hħ V W
  have hsub : ∀ (M : ModuleCat.{v} (Yangian C ħ)) i, xiPoles C ħ M i ⊆ poleSet C ħ M :=
    fun M i z hz => Set.mem_iUnion.2 ⟨i, Or.inl (Or.inl hz)⟩
  have hs : IsGenericShift P Q s := fun i j p hp hpq => Set.disjoint_left.1 he.disjoint_poleSet
    ⟨p, hsub V i (hP i hp), rfl⟩ (hsub W j (hQ j hpq))
  refine (isDrinfeldTensor_iff hħ (isPoleBound_shiftedModule a hV) (isPoleBound_shiftedModule a hW)
    (isGenericShift_image hs a) _).2 ⟨?_, fun y t => ?_⟩
  · rw [poleSet_shiftedModule a V hħ, poleSet_shiftedModule a W hħ, Set.image_image]
    have h := (Set.disjoint_image_iff (add_left_injective a)).2 he.disjoint_poleSet
    rw [Set.image_image] at h
    simpa only [add_right_comm] using h
  · obtain ⟨t, rfl⟩ := (shiftTensorEquiv a V W).surjective t
    have h1 := ((isDrinfeldTensor_iff hħ hV hW hs e).1 he).2 (shiftHom C ħ a y) t
    have h2 := LinearMap.congr_fun (DFunLike.congr_fun
      (conj_tensorAction_shiftedModule a hħ hV hW hs) y) t
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact congrArg (shiftEquiv a U) (h1.trans (congrArg e h2.symm))

end Tensor

end StatementNotions.MeromorphicTensor

end
