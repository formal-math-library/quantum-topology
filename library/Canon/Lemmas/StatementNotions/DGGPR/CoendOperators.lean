import Canon.Lemmas.Hopf.CoendProduct
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.FactorizableFirstLeg
import Canon.Lemmas.Hopf.ModuleCoend
import Canon.TensorCat.CoendHopfPairing
import Canon.Lyubashenko.HandleOperators
import Canon.Hopf.FDRep.RibbonTwist

/-!
# The torus operators of the coend of a ribbon Hopf algebra

For modules of a finite-dimensional ribbon Hopf algebra `A`, with the coend identified with the dual
space of `A`, a morphism `ψ : F ⟶ 𝟙` is evaluation at an element `z` of `A`.  This file reads the
operators `T` and `S` of the torus on these elements.

## Main results

* `StatementNotions.DGGPR.exists_element`: the element of a morphism `F ⟶ 𝟙`.
* `StatementNotions.DGGPR.twist_inv_apply`: `T⁻¹` multiplies the element by the ribbon element.
* `StatementNotions.DGGPR.transform_element`: `S` contracts the integral and the monodromy.
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat Hopf

noncomputable section

namespace StatementNotions.DGGPR

attribute [local instance] FDRep.rigidCategory

universe u

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A] {R : A ⊗[k] A}
  {hR : IsUniversalRMatrix k R} {F : FDRep k A}
  {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F} {e : F.V ≃ₗ[k] Module.Dual k A}
  (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)

/-- A morphism out of the coend is evaluation at an element of the algebra. -/
theorem exists_element (ψ : F ⟶ 𝟙_ (FDRep k A)) : ∃ z : A, ∀ a, ψ.1 a = e a z := by
  obtain ⟨z, hz⟩ := (Module.evalEquiv k A).surjective (ψ.1 ∘ₗ e.symm.toLinearMap)
  refine ⟨z, fun a => ?_⟩
  have h := LinearMap.congr_fun hz (e a)
  exact ((congrArg ψ.1 (e.symm_apply_apply a)).symm.trans h.symm)

omit [Module.Finite k A] in
/-- The element of a morphism is unique. -/
theorem element_unique {z z' : A} (h : ∀ a, e a z = e a z') : z = z' := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  obtain ⟨a, rfl⟩ := e.surjective f
  rw [map_sub, h, sub_self]

include he in
/-- The coproduct of the coend evaluates `e a` on the product of two elements in reversed order. -/
theorem dualEquiv_comul {Δ : F ⟶ F ⊗ F} (hΔ : IsCoendComul (𝟭 (FDRep k A)) F i Δ) (a : F.V)
    (p q : A) :
    TensorProduct.dualDistrib k A A (TensorProduct.map e.toLinearMap e.toLinearMap (Δ.1 a))
      (p ⊗ₜ[k] q) = e a (q * p) := by
  obtain ⟨z, rfl⟩ : ∃ z, (i (FDRep.regularModule k A)).1 z = a := ⟨_, FDRep.exists_leg_eq he a⟩
  generalize FDRep.regularModule k A = L at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul l φ =>
    suffices key : ∀ φ : Module.Dual k L.V,
        TensorProduct.dualDistrib k A A
          (TensorProduct.map e.toLinearMap e.toLinearMap (Δ.1 ((i L).1 (l ⊗ₜ[k] φ))))
          (p ⊗ₜ[k] q) = e ((i L).1 (l ⊗ₜ[k] φ)) (q * p) from key φ
    intro φ
    let b := Module.Basis.ofVectorSpace k L.V
    have hleg : (coendComulLeg L).1 (l ⊗ₜ[k] φ) =
        ∑ j, ((l ⊗ₜ[k] b.coord j) ⊗ₜ[k] (b j ⊗ₜ[k] φ) :
          (L.V ⊗[k] Module.Dual k L.V) ⊗[k] (L.V ⊗[k] Module.Dual k L.V)) := by
      change TensorProduct.assoc k (L.V ⊗[k] Module.Dual k L.V) L.V (Module.Dual k L.V)
        (((TensorProduct.assoc k L.V (Module.Dual k L.V) L.V).symm
          (l ⊗ₜ[k] coevaluationFlip k L.V 1)) ⊗ₜ[k] φ) = _
      rw [coevaluationFlip_apply, one_smul, TensorProduct.tmul_sum, map_sum,
        TensorProduct.sum_tmul, map_sum]
      rfl
    rw [show Δ.1 ((i L).1 (l ⊗ₜ[k] φ)) =
        TensorProduct.map (i L).1 (i L).1 ((coendComulLeg L).1 (l ⊗ₜ[k] φ)) from
      LinearMap.congr_fun (congrArg Subtype.val (hΔ.2 L)) (l ⊗ₜ[k] φ), hleg]
    erw [map_sum, map_sum, map_sum]
    rw [LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun j _ => show _ = b.coord j (L.ρ p l) * φ (L.ρ q (b j)) from
      ?_).trans ?_
    · change e ((i L).1 (l ⊗ₜ[k] b.coord j)) p * e ((i L).1 (b j ⊗ₜ[k] φ)) q = _
      rw [he, he]
      rfl
    · rw [he]
      change _ = φ (L.ρ (q * p) l)
      rw [map_mul, Module.End.mul_apply]
      conv_rhs => rw [← b.sum_repr (L.ρ p l)]
      simp [map_sum, b]

omit [Module.Finite k A] in
/-- Two forms on the legs of a two-tensor, evaluated one after the other. -/
theorem mul'_map_eq (f g : Module.Dual k A) (Z : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map f g Z) = g (TensorProduct.lid k A (f.rTensor A Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp
  | add p q hp hq => simp only [map_add, hp, hq]

omit [Module.Finite k A] in
/-- Contracting the pairing into one leg and a form into the other, in either order. -/
theorem apply_rid_map_assoc (ψ : F ⟶ 𝟙_ (FDRep k A)) (ω : F ⊗ F ⟶ 𝟙_ (FDRep k A))
    (t : F.V ⊗[k] F.V) (b : F.V) :
    ψ.1 (TensorProduct.rid k F.V (TensorProduct.map LinearMap.id ω.1
      (TensorProduct.assoc k F.V F.V F.V (t ⊗ₜ[k] b)))) =
      ω.1 (TensorProduct.lid k F.V (TensorProduct.map ψ.1 LinearMap.id t) ⊗ₜ[k] b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a c =>
    change ψ.1 (ω.1 (c ⊗ₜ[k] b) • a) = ω.1 ((ψ.1 a • c) ⊗ₜ[k] b)
    rw [map_smul, ← TensorProduct.smul_tmul', map_smul]
    exact mul_comm _ _
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

include he in
/-- The transform of the morphism of `z`: with `σ` the form `x ↦ Λ (x z)`, which is invariant,
it is the morphism of the contraction of `σ ∘ S⁻¹` with the first leg of the monodromy. -/
theorem transform_element
    {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)}
    (hω : letI := FDRep.braidedCategory hR
      IsPairingOfCoend (𝟭 (FDRep k A)) F i ω)
    {Δ : F ⟶ F ⊗ F} (hΔ : IsCoendComul (𝟭 (FDRep k A)) F i Δ)
    {Λ : 𝟙_ (FDRep k A) ⟶ F} {SL : F ⟶ F}
    (hSL : SL = (λ_ F).inv ≫ ((Λ ≫ Δ) ▷ F) ≫ (α_ F F F).hom ≫ (F ◁ ω) ≫ (ρ_ F).hom)
    {ψ : F ⟶ 𝟙_ (FDRep k A)} {z : A} (hz : ∀ a, ψ.1 a = e a z) :
    IsAdInvariant k (e (Λ.1 (1 : k)) ∘ₗ LinearMap.mulRight k z) ∧
      ∀ b, (SL ≫ ψ).1 b = e b (TensorProduct.lid k A
        (((e (Λ.1 (1 : k)) ∘ₗ LinearMap.mulRight k z) ∘ₗ
            (FDRep.antipodeEquiv (k := k) (A := A)).symm.toLinearMap).rTensor A
          (TensorProduct.comm k A A R * R))) := by
  let a' : F.V := TensorProduct.lid k F.V (TensorProduct.map ψ.1 LinearMap.id (Δ.1 (Λ.1 (1 : k))))
  have ha' : e a' = e (Λ.1 (1 : k)) ∘ₗ LinearMap.mulRight k z := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, ← dualEquiv_comul he hΔ]
    simp only [a']
    generalize Δ.1 (Λ.1 (1 : k)) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [hz]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  refine ⟨?_, fun b => ?_⟩
  · rw [← ha', ← FDRep.exists_unitHom_iff he]
    exact ⟨Λ ≫ Δ ≫ ψ ▷ F ≫ (λ_ F).hom, rfl⟩
  · rw [← ha', hSL]
    refine (apply_rid_map_assoc ψ ω (Δ.1 (Λ.1 (1 : k))) b).trans ?_
    rw [FDRep.pairing_apply_eq he hω, mul'_map_eq]

include he in
/-- Through `T⁻¹` the morphism of `z` becomes that of `v z`. -/
theorem twist_inv_apply {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v) {T : F ≅ F}
    (hT : ∀ X, T.hom.1 ∘ₗ (i X).1 = (i X).1 ∘ₗ (X.ρ (Ring.inverse v)).rTensor _) (a : F.V)
    (x : A) : e (T.inv.1 a) x = e a (v * x) := by
  have hc' : ∀ y : A, Ring.inverse v * y = y * Ring.inverse v := fun y => by
    obtain ⟨w, rfl⟩ := hv
    rw [Ring.inverse_unit, Units.eq_mul_inv_iff_mul_eq, mul_assoc, ← hc,
      ← mul_assoc, Units.inv_mul, one_mul]
  have h := FDRep.twist_apply_eq hc' he hT (T.inv.1 a)
  have e1 : T.hom.1 (T.inv.1 a) = a :=
    LinearMap.congr_fun (congrArg Subtype.val T.inv_hom_id) a
  rw [e1] at h
  rw [h, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    Ring.inverse_mul_cancel _ hv, one_mul]

include he in
/-- A two-sided integral of the coend is an invariant left integral on the algebra. -/
theorem isLeftIntegralOn_integral (hF : IsDualCoend (𝟭 (FDRep k A)) F i) {m : F ⊗ F ⟶ F}
    (hm : letI := FDRep.braidedCategory hR
      IsDualCoendMul (𝟭 (FDRep k A)) hF m)
    {c : F ⟶ 𝟙_ (FDRep k A)} (hc : IsCoendCounit (𝟭 (FDRep k A)) F i c)
    {Λ : 𝟙_ (FDRep k A) ⟶ F} (hΛ : IsTwoSidedIntegral m c Λ) :
    IsLeftIntegralOn k (e (Λ.1 (1 : k))) :=
  (hR.forall_dualBraidedComul_eq_iff ((FDRep.exists_unitHom_iff he _).1 ⟨Λ, rfl⟩)).1
    ((forall_coendMul_eq_iff R _).1 ((FDRep.isTwoSidedIntegral_iff he hm hc Λ).1 hΛ))

include he in
/-- The pairing of a factorizable R-matrix is non-degenerate. -/
theorem isNondegeneratePairing_of_isFactorizable (hf : IsFactorizable k R)
    {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)}
    (hω : letI := FDRep.braidedCategory hR
      IsPairingOfCoend (𝟭 (FDRep k A)) F i ω) : IsNondegeneratePairing ω := by
  have hinj : Function.Injective (pairingTranspose ω).1 := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h0 : ∀ b, ω.1 (a ⊗ₜ[k] b) = 0 := fun b => by
      have law : pairingTranspose ω ▷ F ≫ ε_ F (Fᘁ : FDRep k A) = ω := by
        apply (tensorRightHomEquiv F F (Fᘁ : FDRep k A) (𝟙_ (FDRep k A))).injective
        rw [tensorRightHomEquiv_whiskerRight_comp_evaluation]
        simp [pairingTranspose, tensorRightHomEquiv]
      have h := LinearMap.congr_fun (congrArg Subtype.val law) (a ⊗ₜ[k] b)
      refine h.symm.trans ?_
      change TensorProduct.lift LinearMap.id ((pairingTranspose ω).1 a ⊗ₜ[k] b) = 0
      rw [ha, TensorProduct.zero_tmul, map_zero]
    refine e.map_eq_zero_iff.1 (LinearMap.ext fun x => ?_)
    have hl : (e a ∘ₗ (FDRep.antipodeEquiv (k := k) (A := A)).symm.toLinearMap) = 0 := by
      refine hf.bijective_lid_rTensor.1 ?_
      refine Eq.trans ?_ ((congrArg (TensorProduct.lid k A)
        (LinearMap.congr_fun (LinearMap.rTensor_zero A) _)).trans (map_zero _)).symm
      rw [← Module.forall_dual_apply_eq_zero_iff k, e.surjective.forall]
      intro b
      rw [← mul'_map_eq, ← FDRep.pairing_apply_eq he hω]
      exact h0 b
    simpa using LinearMap.congr_fun hl (FDRep.antipodeEquiv (k := k) (A := A) x)
  exact FDRep.isIso_of_bijective _ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

end StatementNotions.DGGPR
