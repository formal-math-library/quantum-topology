/-
The matrices of a loop family are invertible.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Extension
import Canon.Lemmas.QuantumGroup.QuantumDModule.DualContraction

/-!
# The matrices of a loop family are invertible

At the evaluation, fusion and naturality give a left inverse.  At the coevaluation they give a
right inverse, as the contraction `u` of `R` with the coevaluation is invertible: `u` factors
through a morphism `V** → V`, which passes the R-matrix and is onto as twisting by it is
bijective.

* `ShortProofs.CharacterVariety.Model.IsLoopFamily.isUnit`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

universe u

noncomputable section

namespace ShortProofs.CharacterVariety.Model

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  {R : RFamily G k q} (hR : IsRMatrixFamily R) (V : FreeLusztigRep G k q)

variable {M : Type*} [AddCommGroup M] [Module k M]

omit hR in
/-- Straightening `eval w ⊗ comm t` gives the endomorphism of `t` at `w`. -/
theorem lid_rTensor_contractLeft (t : M ⊗[k] Module.Dual k M) (w : M) :
    TensorProduct.lid k M ((contractLeft k (Module.Dual k M)).rTensor M
      ((TensorProduct.assoc k _ (Module.Dual k M) M).symm
        (Module.Dual.eval k M w ⊗ₜ[k] TensorProduct.comm k M (Module.Dual k M) t))) =
      LinearMap.tensorDualToEnd k M t w := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v φ =>
    rw [TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul]
    rfl
  | add a b ha hb =>
    simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, ha, hb]

omit hR in
/-- Restricting an operator valued in an algebra along a vector is evaluating it there. -/
theorem rTensor_applyₗ_beforeMap (B : Type*) [Ring B] [Algebra k B] (f : k →ₗ[k] M)
    (m : Module.End k M ⊗[k] B) :
    (LinearMap.applyₗ (1 : k)).rTensor B (beforeMap B f m) =
      QuantumDModule.applyVec (f 1) m := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul g b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit hR in
/-- A scalar factor on the left acts after evaluation at a vector. -/
theorem applyVec_sc_mul (B : Type*) [Ring B] [Algebra k B] (w : M) (T : Module.End k M)
    (m : Module.End k M ⊗[k] B) :
    QuantumDModule.applyVec w (Slot.sc B T * m) = T.rTensor B (QuantumDModule.applyVec w m) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => simp [QuantumDModule.applyVec]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]

/-- The dual of an object of finite rank. -/
abbrev dualObj : FreeLusztigRep G k q :=
  ⟨V.obj.dual, Module.dual_finite, Module.dual_free⟩

instance dualPairing : ExactPairing V (dualObj V) :=
  inferInstanceAs (ExactPairing V (Vᘁ : FreeLusztigRep G k q))

omit hR in
/-- The element of the coevaluation of `V` is Mathlib's. -/
theorem coevaluation_one :
    (η_ V (dualObj V) : 𝟙_ (FreeLusztigRep G k q) ⟶ V ⊗ dualObj V).hom.1 (1 : k) =
      coevaluation k V.obj.V 1 := by
  have : Module.Finite k V.obj.V := V.property.1
  exact LinearMap.congr_fun (Module.projectiveCoevaluation_eq_coevaluation k V.obj.V) 1

include hR

/-- **The contraction of `R` with the coevaluation is invertible.** -/
theorem isUnit_coevContract :
    IsUnit (QuantumDModule.coevContract k V.obj.V (R V (dualObj V)).1) := by
  have : Module.Finite k V.obj.V := V.property.1
  set u := QuantumDModule.coevContract k V.obj.V (R V (dualObj V)).1 with hu
  obtain ⟨c, hc⟩ := hR.exists_iso V (dualObj V)
  let Vd := dualObj V
  let Vdd := dualObj Vd
  have : Module.Finite k Vd.obj.V := Vd.property.1
  have : Module.Finite k Vdd.obj.V := Vdd.property.1
  let ω : 𝟙_ (FreeLusztigRep G k q) ⟶ Vd ⊗ V := η_ V (dualObj V) ≫ c.hom
  let : ExactPairing Vd Vdd := dualPairing Vd
  let h : Vdd ⟶ V := (ρ_ Vdd).inv ≫ Vdd ◁ ω ≫ (α_ Vdd Vd V).inv ≫ ε_ Vd Vdd ▷ V ≫ (λ_ V).hom
  let ev : V.obj.V →ₗ[k] Vdd.obj.V := Module.Dual.eval k V.obj.V
  have hev : h.hom.1 ∘ₗ ev = u := by
    refine LinearMap.ext fun w => ?_
    have hω : ω.hom.1 (1 : k) = TensorProduct.comm k V.obj.V Vd.obj.V
        ((R V Vd).1 (coevaluation k V.obj.V 1)) := by
      change c.hom.hom.1 ((η_ V (dualObj V)).hom.1 (1 : k)) = _
      rw [coevaluation_one, hc]
      rfl
    change TensorProduct.lid k V.obj.V ((contractLeft k Vd.obj.V).rTensor V.obj.V
      ((TensorProduct.assoc k Vdd.obj.V Vd.obj.V V.obj.V).symm
        (ev w ⊗ₜ[k] ω.hom.1 (1 : k)))) = _
    rw [hω]
    change _ = LinearMap.tensorDualToEnd k V.obj.V
      ((R V Vd).1 (coevaluation k V.obj.V 1)) w
    exact lid_rTensor_contractLeft _ w
  -- naturality of `R` along `h`
  let μ := homTensorHomEquiv k Vdd.obj.V V.obj.V V.obj.V V.obj.V
  let a := IsRMatrixFamily.element R V V
  let a' := IsRMatrixFamily.element R Vdd V
  have hn : afterMap (Module.End k V.obj.V) h.hom.1 a' =
      beforeMap (Module.End k V.obj.V) h.hom.1 a := μ.injective (by
    have h₁ : ∀ x, μ (afterMap (Module.End k V.obj.V) h.hom.1 x) =
        h.hom.1.rTensor V.obj.V ∘ₗ endTensor k Vdd.obj.V V.obj.V x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.rTensor]
      | add a b ha hb => simp only [map_add, LinearMap.comp_add, ha, hb]
    have h₂ : ∀ x, μ (beforeMap (Module.End k V.obj.V) h.hom.1 x) =
        endTensor k V.obj.V V.obj.V x ∘ₗ h.hom.1.rTensor V.obj.V := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [μ, ← TensorProduct.map_comp, LinearMap.rTensor]
      | add a b ha hb => simp only [map_add, LinearMap.add_comp, ha, hb]
    rw [h₁, h₂]
    refine (congrArg (h.hom.1.rTensor V.obj.V ∘ₗ ·) (LinearEquiv.apply_symm_apply _ _)).trans
      ((hR.natural h (𝟙 V)).trans ?_)
    exact (congrArg (· ∘ₗ h.hom.1.rTensor V.obj.V) (LinearEquiv.apply_symm_apply _ _)).symm)
  -- `∑ x u y = 1`
  let L : (Vdd.obj.V →ₗ[k] V.obj.V) ⊗[k] Module.End k V.obj.V →ₗ[k] Module.End k V.obj.V :=
    TensorProduct.lift (LinearMap.mk₂ k (fun g y => (g ∘ₗ ev) * y)
      (fun g g' y => by simp [LinearMap.add_comp, add_mul])
      (fun r g y => by simp [LinearMap.smul_comp])
      (fun g y y' => by simp [mul_add]) (fun r g y => by simp))
  let L' : Module.End k Vdd.obj.V ⊗[k] Module.End k V.obj.V →ₗ[k] V.obj.V →ₗ[k] Vdd.obj.V :=
    TensorProduct.lift (LinearMap.mk₂ k (fun e y => e ∘ₗ ev ∘ₗ y)
      (fun g g' y => by simp [LinearMap.add_comp])
      (fun r g y => by simp [LinearMap.smul_comp])
      (fun g y y' => by simp [LinearMap.comp_add]) (fun r g y => by simp [LinearMap.comp_smul]))
  have hL' : ∀ x, L (afterMap (Module.End k V.obj.V) h.hom.1 x) = h.hom.1 ∘ₗ L' x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e y => simp [L, L', LinearMap.comp_assoc, Module.End.mul_eq_comp]
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, ha, hb]
  let b := IsRMatrixFamily.dualElement R V V
  let m := LinearMap.mul' k (Module.End k V.obj.V)
  have hu' : u = m b := by
    have e : ∀ t : Module.End k V.obj.V ⊗[k] Module.End k (Module.Dual k V.obj.V),
        QuantumDModule.coevContract k V.obj.V (endTensor k V.obj.V (Module.Dual k V.obj.V) t) =
          m (TensorProduct.map LinearMap.id (untranspose k V.obj.V) t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        have hg : QuantumDModule.untranspose k V.obj.V g = untranspose k V.obj.V g :=
          LinearMap.ext fun v => (Module.evalEquiv k V.obj.V).injective <| LinearMap.ext fun φ => by
            simp [QuantumDModule.apply_untranspose, apply_untranspose]
        have h0 := QuantumDModule.coevContract_map_mul f g (1 : Module.End k _)
        rw [mul_one, QuantumDModule.coevContract_one, mul_one, hg] at h0
        simpa [m] using h0
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hu]
    refine (congrArg _ (LinearEquiv.apply_symm_apply
      (endTensor k V.obj.V (Module.Dual k V.obj.V)) _).symm).trans (e _)
  have h1 : ∀ x, L (beforeMap (Module.End k V.obj.V) h.hom.1 x) =
      m (twistMul b x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul p r =>
      simp only [L, beforeMap_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        LinearMap.comp_assoc, hev, hu', ← Module.End.mul_eq_comp]
      generalize b = s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul p' r' => simp [m, mul_assoc]
      | add s t hs ht => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, hs, ht]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hone : h.hom.1 ∘ₗ L' a' = 1 := by
    rw [← hL', hn, h1, twistMul_eq_one_symm (hR.twistMul_dualElement V V),
      Algebra.TensorProduct.one_def]
    simp [m]
  have hsurj : Function.Surjective u := by
    intro v
    obtain ⟨w, hw⟩ := (Module.evalEquiv k V.obj.V).surjective (L' a' v)
    refine ⟨w, ?_⟩
    rw [← hev]
    exact (congrArg h.hom.1 hw).trans (LinearMap.congr_fun hone v)
  exact (Module.End.isUnit_iff u).2
    ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩

variable {B : Type*} [Ring B] [Algebra k B]
  {X : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V ⊗[k] B}

/-- **The matrices of a loop family are invertible.** -/
theorem IsLoopFamily.isUnit (hX : IsLoopFamily R X) : IsUnit (X V) := by
  have : Module.Finite k V.obj.V := V.property.1
  let Vd := dualObj V
  have hr : ∃ b, X V * b = 1 := by
    refine QuantumDModule.exists_right_inverse_of_coevaluation (X V) (X Vd) (R V Vd).1 ?_
      (isUnit_coevContract hR V)
    change QuantumDModule.applyVec _
      (leftFactor Vd.obj.V (X V) * Slot.sc B (R V Vd).1 * rightFactor V.obj.V (X Vd)) = _
    rw [← hX.fusion V Vd]
    have hη := hX.natural (η_ V (dualObj V) : 𝟙_ _ ⟶ V ⊗ dualObj V)
    rw [hX.unit] at hη
    have hv : QuantumDModule.applyVec (coevaluation k V.obj.V 1) (tensorValue X V Vd) =
        coevaluation k V.obj.V 1 ⊗ₜ[k] (1 : B) := by
      rw [← coevaluation_one V]
      refine (rTensor_applyₗ_beforeMap B _ _).symm.trans ((congrArg _ hη.symm).trans ?_)
      rw [Algebra.TensorProduct.one_def, afterMap_tmul]
      rfl
    refine (applyVec_sc_mul B _ _ _).trans ((congrArg _ hv).trans ?_)
    simp [QuantumDModule.applyVec]
    rfl
  have hl : ∃ b, b * X V = 1 := by
    refine QuantumDModule.exists_left_inverse_of_evaluation (X V)
      (Slot.sc B (R Vd V)⁻¹.1 * leftFactor V.obj.V (X Vd) * Slot.sc B (R Vd V).1) ?_
    change QuantumDModule.postForm _
      (Slot.sc B (R Vd V)⁻¹.1 * leftFactor V.obj.V (X Vd) * Slot.sc B (R Vd V).1 *
        rightFactor Vd.obj.V (X V)) = _
    rw [mul_assoc, mul_assoc, ← mul_assoc (leftFactor V.obj.V (X Vd)), ← hX.fusion Vd V,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    have hε := hX.natural (ε_ V (dualObj V) : dualObj V ⊗ V ⟶ 𝟙_ _)
    rw [hX.unit] at hε
    refine hε.trans ?_
    rw [Algebra.TensorProduct.one_def, Algebra.TensorProduct.one_def]
    rfl
  obtain ⟨b, hb⟩ := hr
  obtain ⟨b', hb'⟩ := hl
  obtain rfl : b' = b := left_inv_eq_right_inv hb' hb
  exact ⟨⟨X V, b', hb, hb'⟩, rfl⟩

end ShortProofs.CharacterVariety.Model

end
