import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonBasics

/-!
# Ribbon completions of a finite-dimensional Hopf algebra

If the Hopf algebra `U` is finite-dimensional, its completion by all finite-dimensional modules is
`U` itself: natural operators on the modules are given by their values on `1` in the module `U`.
So a ribbon completion of `U` on all modules is the same as a universal R-matrix in `U ⊗ U`
together with a ribbon element.

## Main statements

* `Hopf.RibbonCompletion.bijective_ofRibbonElement`.
-/

universe u

open TensorProduct

noncomputable section

namespace Hopf.RibbonCompletion

open OfRibbonElement

variable {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]

/-- A completion on all modules is determined by its operators. -/
theorem eq_of_forall_category {𝓡 𝓢 : RibbonCompletion k U} (h𝓡 : ∀ V, 𝓡.category V)
    (h𝓢 : ∀ V, 𝓢.category V)
    (hR : ∀ V W, 𝓡.rMatrix V W (h𝓡 V) (h𝓡 W) = 𝓢.rMatrix V W (h𝓢 V) (h𝓢 W))
    (hν : ∀ V, 𝓡.ribbon V (h𝓡 V) = 𝓢.ribbon V (h𝓢 V)) : 𝓡 = 𝓢 := by
  have hC : 𝓡.category = 𝓢.category := funext fun V => propext ⟨fun _ => h𝓢 V, fun _ => h𝓡 V⟩
  obtain ⟨C, _, _, _, _, _, R, ν⟩ := 𝓡
  obtain ⟨C', _, _, _, _, _, R', ν'⟩ := 𝓢
  obtain rfl : C = C' := hC
  obtain rfl : R = R' := funext fun V => funext fun W => funext fun _ => funext fun _ => hR V W
  obtain rfl : ν = ν' := funext fun V => funext fun _ => hν V
  rfl

variable [Module.Finite k U]

variable (k U) in
/-- The module `U`. -/
private abbrev regular : FDRep k U where
  V := U
  ρ := Algebra.lmul k U

/-- A two-tensor is its value on `1 ⊗ 1`. -/
private theorem tensorAction_one (r : U ⊗[k] U) :
    FDRep.tensorAction (regular k U) (regular k U) r ((1 : U) ⊗ₜ[k] (1 : U)) = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b => exact congrArg₂ (· ⊗ₜ[k] ·) (mul_one a) (mul_one b)

/-- On the module `U` different two-tensors act differently. -/
private theorem tensorAction_injective :
    Function.Injective (FDRep.tensorAction (regular k U) (regular k U)) := fun r s h => by
  rw [← tensorAction_one r, h, tensorAction_one]

/-- A three-tensor is its value on `(1 ⊗ 1) ⊗ 1`. -/
private theorem leftTriple_one (t : (U ⊗[k] U) ⊗[k] U) :
    leftTriple (regular k U) (regular k U) (regular k U) t
      (((1 : U) ⊗ₜ[k] (1 : U)) ⊗ₜ[k] (1 : U)) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | tmul r c => exact congrArg₂ (· ⊗ₜ[k] ·) (tensorAction_one r) (mul_one c)

/-- A three-tensor is its value on `1 ⊗ (1 ⊗ 1)`. -/
private theorem rightTriple_one (t : U ⊗[k] (U ⊗[k] U)) :
    rightTriple (regular k U) (regular k U) (regular k U) t
      ((1 : U) ⊗ₜ[k] ((1 : U) ⊗ₜ[k] (1 : U))) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | tmul a r => exact congrArg₂ (· ⊗ₜ[k] ·) (mul_one a) (tensorAction_one r)

/-- **Ribbon structures of a finite-dimensional Hopf algebra.** The ribbon completions of `U` on
the class of all finite-dimensional modules are exactly the universal R-matrices in `U ⊗ U` with a
ribbon element, acting on the modules. -/
theorem bijective_ofRibbonElement :
    Function.Bijective fun x : {x : (U ⊗[k] U) × U // IsRibbonElement k x.1 x.2} =>
      (⟨ofRibbonElement x.2, fun _ => trivial⟩ :
        {𝓡 : RibbonCompletion k U // ∀ V, 𝓡.category V}) := by
  refine ⟨fun x y h => ?_, fun ⟨𝓡, hall⟩ => ?_⟩
  · have h₁ := congrArg (fun 𝓡 : {𝓡 : RibbonCompletion k U // ∀ V, 𝓡.category V} =>
      (𝓡.1.rMatrix (regular k U) (regular k U) (𝓡.2 _) (𝓡.2 _) : Module.End k (U ⊗[k] U))
        (1 ⊗ₜ[k] 1)) h
    have h₂ := congrArg (fun 𝓡 : {𝓡 : RibbonCompletion k U // ∀ V, 𝓡.category V} =>
      (𝓡.1.ribbon (regular k U) (𝓡.2 _) : Module.End k U) 1) h
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (tensorAction_one _).symm.trans (h₁.trans (tensorAction_one _))
    · exact (mul_one _).symm.trans (h₂.trans (mul_one _))
  · -- the values on `1` in the module `U`
    set R : U ⊗[k] U := (𝓡.rMatrix (regular k U) (regular k U) (hall _) (hall _) :
      Module.End k (U ⊗[k] U)) (1 ⊗ₜ[k] 1) with hR₀
    set v : U := (𝓡.ribbon (regular k U) (hall _) : Module.End k U) 1 with hv₀
    have horbit : ∀ (V : FDRep k U) (x : V.V), IsRepHom (regular k U).ρ V.ρ
        (V.ρ.toLinearMap.flip x) := fun V x a => LinearMap.ext fun b =>
      LinearMap.congr_fun (map_mul V.ρ a b) x
    have hone : ∀ (V : FDRep k U) (x : V.V), V.ρ.toLinearMap.flip x 1 = x := fun V x =>
      LinearMap.congr_fun (map_one V.ρ) x
    have hR : ∀ V W, (𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) =
        FDRep.tensorAction V W R := fun V W => TensorProduct.ext' fun x y => by
      have h₁ := LinearMap.congr_fun (𝓡.rMatrix_natural _ _ V W (hall _) (hall _) (hall _)
        (hall _) _ _ (horbit V x) (horbit W y)) ((1 : U) ⊗ₜ[k] (1 : U))
      have h₂ := LinearMap.congr_fun (map_comp_tensorAction (horbit V x) (horbit W y) R)
        ((1 : U) ⊗ₜ[k] (1 : U))
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hone] at h₁ h₂
      exact h₁.symm.trans ((congrArg _ (tensorAction_one R).symm).trans h₂)
    have hν : ∀ V, (𝓡.ribbon V (hall V) : Module.End k V.V) = V.ρ v := fun V =>
      LinearMap.ext fun x => by
        have h := LinearMap.congr_fun
          (𝓡.ribbon_natural _ V (hall _) (hall _) _ (horbit V x)) (1 : U)
        simp only [LinearMap.comp_apply, hone] at h
        exact h.symm
    have : IsArtinianRing U := .of_finite k U
    have : IsArtinianRing (U ⊗[k] U) := .of_finite k _
    have hRu : IsUnit R := .of_mul_eq_one ((𝓡.rMatrix (regular k U) (regular k U) (hall _)
        (hall _))⁻¹.val (1 ⊗ₜ[k] 1)) <| by
      rw [← tensorAction_one (R * _), map_mul, Module.End.mul_apply, tensorAction_one, ← hR]
      exact LinearMap.congr_fun (Units.mul_inv (𝓡.rMatrix (regular k U) (regular k U) (hall _)
        (hall _))) ((1 : U) ⊗ₜ[k] (1 : U))
    have hvu : IsUnit v := .of_mul_eq_one ((𝓡.ribbon (regular k U) (hall _))⁻¹.val 1) <|
      (LinearMap.congr_fun (hν (regular k U)) _).symm.trans
        (LinearMap.congr_fun (Units.mul_inv (𝓡.ribbon (regular k U) (hall _))) (1 : U))
    have hR' : IsUniversalRMatrix k R :=
      { isUnit := hRu
        mul_comul := fun x => tensorAction_injective <| by
          rw [map_mul, map_mul, ← hR]
          exact 𝓡.rMatrix_mul_tensorRep _ _ (hall _) (hall _) x
        comul_fst := by
          have h := 𝓡.rMatrix_tensor_left (regular k U) (regular k U) (regular k U) (hall _)
            (hall _) (hall _)
          rw [hR, hR, tensorAction_eq_leftTriple, ← leftTriple_mul] at h
          rw [← leftTriple_one (LinearMap.rTensor _ _ _), h, leftTriple_one]
        comul_snd := by
          have h := 𝓡.rMatrix_tensor_right (regular k U) (regular k U) (regular k U) (hall _)
            (hall _) (hall _)
          rw [hR, hR, tensorAction_eq_rightTriple, ← rightTriple_mul] at h
          rw [LinearEquiv.symm_apply_eq, ← rightTriple_one (LinearMap.lTensor _ _ _), h,
            rightTriple_one] }
    have hv : IsRibbonElement k R v := by
      refine hR'.isRibbonElement_of_antipode_eq hvu (fun x => ?_) (tensorAction_injective ?_) ?_
      · have h := LinearMap.congr_fun (𝓡.ribbon_isRepHom (regular k U) (hall _) x) (1 : U)
        simpa [hν] using h
      · have h := 𝓡.ribbon_tensor (regular k U) (regular k U) (hall _) (hall _)
        rw [hν, hν, hR, conj_tensorAction] at h
        rw [map_mul, map_mul]
        exact h
      · have h := 𝓡.ribbon_dual (regular k U) (hall _)
        rw [hν, hν] at h
        refine Module.eval_apply_injective k (LinearMap.ext fun φ => ?_)
        have h' : φ (HopfAlgebra.antipode k v * 1) = φ (v * 1) :=
          LinearMap.congr_fun (LinearMap.congr_fun h φ) (1 : U)
        rwa [mul_one, mul_one] at h'
    exact ⟨⟨(R, v), hv⟩, Subtype.ext (eq_of_forall_category (fun _ => trivial) hall
      (fun V W => Units.ext (hR V W).symm) fun V => Units.ext (hν V).symm)⟩

end Hopf.RibbonCompletion

end
