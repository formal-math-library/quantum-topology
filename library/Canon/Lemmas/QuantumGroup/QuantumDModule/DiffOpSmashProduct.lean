/-
Jordan's algebra of differential operators as a part of a smash product.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpBasis
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpCommutation
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpProduct

/-!
# `D_U` is the part `A ⊗ U ⊗ 1` of the smash product `A ⋊ U^{[2]}`

Let the R-matrix `R = ∑ pᵢ ⊗ qᵢ` of `U` lie in `U ⊗ U`.  The bialgebra `U^{[2]}` is the algebra
`U ⊗ U` with the coproduct `x ↦ R₂₃⁻¹ τ₂₃((Δ ⊗ Δ) x) R₂₃`.  It acts on the matrix coefficients of
`U` by `((x ⊗ y) ▷ f)(u) = f (S(x) u y)`, and with the product `f ⊗ g ↦ μ (R₁₃ R₂₃ ▷ (f ⊗ g))`,
where `μ (f ⊗ g) = (f ⊗ g) ∘ Δ`, they are the reflection equation algebra `A`.  Jordan's algebra
`D_U` is the subalgebra `A ⊗ U ⊗ 1` of the smash product `A ⋊ U^{[2]}`.

## Main result

* `Hopf.RibbonCompletion.DiffOp.exists_algHom_smashProduct`: the embedding of `D_U`, for every
  bialgebra and every module algebra with these structure maps.
-/

open TensorProduct Coalgebra Bialgebra

noncomputable section

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- A property of the matrix coefficients that holds for those of one form and one vector, and
passes to sums, holds for all. -/
theorem coefficient_induction {𝓡 : RibbonCompletion k U} {P : 𝓡.coefficientSpace → Prop}
    (h : ∀ W hW (f : Module.Dual k W.V) (v : W.V), P (𝓡.coefficient W hW (f ∘ₗ LinearMap.applyₗ v)))
    (hadd : ∀ a b, P a → P b → P (a + b)) (c : 𝓡.coefficientSpace) : P c := by
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  obtain ⟨t, ht⟩ := FurtherTheory.exists_coefficient_eq W ω
  have hO : ∀ t, ∃ hc : matrixCoeff W.ρ t ∈ 𝓡.coefficientSpace, P ⟨_, hc⟩ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero =>
      have h0 := h W hW 0 0
      refine ⟨(map_zero (matrixCoeff W.ρ)).symm ▸ zero_mem _, ?_⟩
      convert h0
      simp
    | tmul w φ => exact ⟨(𝓡.coefficient W hW (φ ∘ₗ LinearMap.applyₗ w)).2, h W hW φ w⟩
    | add s t hs ht =>
      obtain ⟨hs, hs'⟩ := hs
      obtain ⟨ht, ht'⟩ := ht
      refine ⟨(map_add (matrixCoeff W.ρ) s t).symm ▸ add_mem hs ht, ?_⟩
      convert hadd _ _ hs' ht'
      exact map_add (matrixCoeff W.ρ) s t
  obtain ⟨hc, hP⟩ := hO t
  exact (Subtype.ext ht.symm : 𝓡.coefficient W hW ω = ⟨_, hc⟩) ▸ hP

namespace DiffOp

open OfRibbonElement

section SmashProduct

variable {H A : Type*} [Ring H] [Bialgebra k H] [Ring A] [Algebra k A] (M : ModuleAlgebra k H A)

/-- The product of two pure tensors of a smash product. -/
theorem mk_mul_mk (a b : A) (h h' : H) : SmashProduct.mk M a h * SmashProduct.mk M b h' =
    TensorProduct.map (LinearMap.mulLeft k a ∘ₗ LinearMap.applyₗ b ∘ₗ M.act.toLinearMap)
      (LinearMap.mulRight k h') (Coalgebra.comul (R := k) h) := by
  change SmashProduct.mulMap M (a ⊗ₜ h) (b ⊗ₜ h') = _
  simp only [SmashProduct.mulMap, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, tmul_add, map_add, hx, hy]
  | tmul x y => simp

end SmashProduct

variable {R : U ⊗[k] U} {ν : U} (hν : IsRibbonElement k R ν) [(ofRibbonElement hν).LOperators]
  {ι : Type*} {s : Finset ι} {p q : ι → U}

/-- The product of two elements of `A` in `D_U`. -/
theorem ofA_mul_ofA (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i)
    (f g : (ofRibbonElement hν).coefficientSpace) :
    ∃ h : (ofRibbonElement hν).coefficientSpace, ofA _ f * ofA _ g = ofA _ h ∧
      ∀ u, (h : Module.Dual k U) u = ∑ i ∈ s, ∑ j ∈ s,
        TensorProduct.dualDistrib k U U ((f : Module.Dual k U) ⊗ₜ[k] (g : Module.Dual k U))
          ((HopfAlgebra.antipode k (p i) ⊗ₜ[k] HopfAlgebra.antipode k (q i * q j)) *
            Coalgebra.comul u * (p j ⊗ₜ[k] 1)) := by
  induction f using coefficient_induction with
  | hadd a b ha hb =>
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    refine ⟨x + y, by rw [map_add, map_add, add_mul, hx, hy], fun u => ?_⟩
    simp only [Submodule.coe_add, LinearMap.add_apply, hx', hy', add_tmul, map_add,
      Finset.sum_add_distrib]
  | h V hV f v =>
    induction g using coefficient_induction with
    | hadd a b ha hb =>
      obtain ⟨x, hx, hx'⟩ := ha
      obtain ⟨y, hy, hy'⟩ := hb
      refine ⟨x + y, by rw [map_add, map_add, mul_add, hx, hy], fun u => ?_⟩
      simp only [Submodule.coe_add, LinearMap.add_apply, hx', hy', tmul_add, map_add,
        Finset.sum_add_distrib]
    | h W hW g w =>
      refine ⟨∑ i ∈ s, ∑ j ∈ s, (ofRibbonElement hν).coefficient (V.tensor W)
        ((ofRibbonElement hν).tensor_mem V W hV hW)
        (TensorProduct.dualDistrib k V.V W.V ((f ∘ₗ V.ρ (HopfAlgebra.antipode k (p i))) ⊗ₜ[k]
          (g ∘ₗ W.ρ (HopfAlgebra.antipode k (q i * q j)))) ∘ₗ
            LinearMap.applyₗ (V.ρ (p j) v ⊗ₜ[k] w)), ?_, fun u => ?_⟩
      · rw [← entry_matA, ← entry_matA, map_sum]
        refine (coefficient_mul_coefficient hν hR V W f v g w).trans
          (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => entry_matA _ _ _ _
      · simp only [Submodule.coe_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change TensorProduct.dualDistrib k V.V W.V _ (Module.endTensorEndAlgHom (R := k) (S := k)
          (A := k) (Algebra.TensorProduct.map V.ρ W.ρ (Coalgebra.comul u)) _) = _
        generalize (Coalgebra.comul u : U ⊗[k] U) = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, add_mul, ha, hb]
        | tmul a b =>
          have e : ∀ (W : FDRep k U) hW (ω : Module.Dual k (Module.End k W.V)) (u : U),
              ((ofRibbonElement hν).coefficient W hW ω : Module.Dual k U) u = ω (W.ρ u) :=
            fun _ _ _ _ => rfl
          simp [Module.endTensorEndAlgHom_apply, e]

/-- The rule for moving an element of `U` past one of `A`, for the action
`((y ⊗ z) ▷ f)(u) = f (S(y) u z)`. -/
theorem ofU_mul_ofA (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i)
    {act : U → U → (ofRibbonElement hν).coefficientSpace →ₗ[k]
      (ofRibbonElement hν).coefficientSpace}
    (hact : ∀ y z f u, (act y z f : Module.Dual k U) u =
      (f : Module.Dual k U) (HopfAlgebra.antipode k y * u * z)) (x : U)
    (f : (ofRibbonElement hν).coefficientSpace) {κ : Type*} (t : Finset κ) (x₁ x₂ : κ → U)
    (hx : Coalgebra.comul x = ∑ c ∈ t, x₁ c ⊗ₜ[k] x₂ c) :
    ofU _ x * ofA _ f = ∑ c ∈ t, ∑ j ∈ s, ∑ i ∈ s,
      ofA _ (act (x₁ c) (HopfAlgebra.antipode k (p j) * p i) f) * ofU _ (q j * x₂ c * q i) := by
  induction f using coefficient_induction with
  | hadd a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb, Finset.sum_add_distrib]
  | h W hW f w =>
    rw [← entry_matA]
    refine (ofU_mul_coefficient hν s p q hR W f w x t x₁ x₂ hx).trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => congrArg (· * _) ((entry_matA _ _ _ _).trans ?_)
    refine congrArg (ofA _) (Subtype.ext (LinearMap.ext fun u => ?_))
    rw [hact]
    change f (W.ρ _ (W.ρ u (W.ρ _ w))) = f (W.ρ _ w)
    simp

variable {H A : Type*} [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]

/-- The coproduct of `x ⊗ 1` in `U^{[2]}`. -/
theorem comul_tmul_one (h : IsUniversalRMatrix k R) (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i)
    (j : U ⊗[k] U ≃ₐ[k] H)
    (hj : ∀ t, (∑ i ∈ s, j (1 ⊗ₜ p i) ⊗ₜ[k] j (q i ⊗ₜ 1)) * Coalgebra.comul (R := k) (j t) =
      TensorProduct.map j.toLinearMap j.toLinearMap (Coalgebra.comul (R := k) t) *
        ∑ i ∈ s, j (1 ⊗ₜ p i) ⊗ₜ[k] j (q i ⊗ₜ 1))
    (x : U) {κ : Type*} (t : Finset κ) (x₁ x₂ : κ → U)
    (hx : Coalgebra.comul x = ∑ c ∈ t, x₁ c ⊗ₜ[k] x₂ c) :
    Coalgebra.comul (R := k) (j (x ⊗ₜ 1)) = ∑ c ∈ t, ∑ m ∈ s, ∑ i ∈ s,
      j (x₁ c ⊗ₜ (HopfAlgebra.antipode k (p m) * p i)) ⊗ₜ[k] j ((q m * x₂ c * q i) ⊗ₜ 1) := by
  let φ : U ⊗[k] U →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.map
    (j.toAlgHom.comp Algebra.TensorProduct.includeRight)
    (j.toAlgHom.comp Algebra.TensorProduct.includeLeft)
  have hφ : ∀ a b, φ (a ⊗ₜ b) = j (1 ⊗ₜ a) ⊗ₜ j (b ⊗ₜ 1) := fun a b => rfl
  have hφR : ∑ i ∈ s, j (1 ⊗ₜ p i) ⊗ₜ[k] j (q i ⊗ₜ 1) = φ R := by
    rw [hR, map_sum]
    rfl
  have e := hj (x ⊗ₜ 1)
  rw [hφR] at e
  have e' := congrArg (φ ((HopfAlgebra.antipode k).rTensor U R) * ·) e
  simp only [← mul_assoc] at e'
  rw [← map_mul, h.antipode_rTensor_mul, map_one, one_mul] at e'
  rw [e', TensorProduct.comul_tmul, hx, Bialgebra.comul_one, Algebra.TensorProduct.one_def, hR]
  simp only [map_sum, sum_tmul, Finset.sum_mul, Finset.mul_sum, hφ, LinearMap.rTensor_tmul,
    AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]

/-- **`D_U` is the subalgebra `A ⊗ U ⊗ 1` of the smash product `A ⋊ U^{[2]}`**, for an R-matrix
`R = ∑ pᵢ ⊗ qᵢ` in `U ⊗ U`.  Here `H = U^{[2]}` is the algebra `U ⊗ U` with the coproduct
`x ↦ R₂₃⁻¹ Δ(x) R₂₃`, where `Δ` is that of `U ⊗ U`, and `A` is the space of matrix coefficients with
the product `f ⊗ g ↦ μ (R₁₃ R₂₃ ▷ (f ⊗ g))` and the action `((x ⊗ y) ▷ f)(u) = f (S(x) u y)`. -/
theorem exists_algHom_smashProduct (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) (M : ModuleAlgebra k H A)
    (j : U ⊗[k] U ≃ₐ[k] H)
    (hj : ∀ t, (∑ i ∈ s, j (1 ⊗ₜ p i) ⊗ₜ[k] j (q i ⊗ₜ 1)) * Coalgebra.comul (R := k) (j t) =
      TensorProduct.map j.toLinearMap j.toLinearMap (Coalgebra.comul (R := k) t) *
        ∑ i ∈ s, j (1 ⊗ₜ p i) ⊗ₜ[k] j (q i ⊗ₜ 1))
    (a : (ofRibbonElement hν).coefficientSpace ≃ₗ[k] A)
    (ha : ∀ f g u, (a.symm (a f * a g) : Module.Dual k U) u = ∑ i ∈ s, ∑ j ∈ s,
        TensorProduct.dualDistrib k U U ((f : Module.Dual k U) ⊗ₜ[k] (g : Module.Dual k U))
          ((HopfAlgebra.antipode k (p i) ⊗ₜ[k] HopfAlgebra.antipode k (q i * q j)) *
            Coalgebra.comul u * (p j ⊗ₜ[k] 1)))
    (hM : ∀ x y f u, (a.symm (M.act (j (x ⊗ₜ[k] y)) (a f)) : Module.Dual k U) u =
      (f : Module.Dual k U) (HopfAlgebra.antipode k x * u * y)) :
    ∃ e : (ofRibbonElement hν).DiffOp →ₐ[k] SmashProduct M, Function.Injective e ∧
      LinearMap.range e.toLinearMap =
        Submodule.span k {z | ∃ b x, SmashProduct.mk M b (j (x ⊗ₜ 1)) = z} ∧
      (∀ f, e (ofA _ f) = SmashProduct.mk M (a f) 1) ∧
      ∀ x, e (ofU _ x) = SmashProduct.mk M 1 (j (x ⊗ₜ 1)) := by
  let iU : U →ₐ[k] H := j.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let L : (ofRibbonElement hν).coefficientSpace ⊗[k] U →ₗ[k] SmashProduct M :=
    TensorProduct.map a.toLinearMap iU.toLinearMap
  have hL : ∀ f x, L (f ⊗ₜ x) = SmashProduct.mk M (a f) (j (x ⊗ₜ 1)) := fun f x => rfl
  have hiU : Function.Injective iU := fun x y h => by
    have h' : x ⊗ₜ[k] (1 : U) = y ⊗ₜ[k] (1 : U) := j.injective h
    simpa using congrArg (TensorProduct.rid k U ∘ (Coalgebra.counit (R := k) (A := U)).lTensor U) h'
  have hLi : Function.Injective L :=
    TensorProduct.map_injective_of_flat_flat _ _ a.injective hiU
  let B := LinearEquiv.ofBijective _ (bijective_mul_ofA_ofU (ofRibbonElement hν))
  have hB : ∀ f x, B (f ⊗ₜ x) = ofA _ f * ofU _ x := fun f x => rfl
  have hA : ∀ f g, ofA (ofRibbonElement hν) f * ofA _ g = ofA _ (a.symm (a f * a g)) :=
    fun f g => by
      obtain ⟨h, hh, hu⟩ := ofA_mul_ofA hν hR f g
      rw [hh]
      refine congrArg _ (Subtype.ext (LinearMap.ext fun u => ?_))
      rw [hu, ha]
  -- the two products agree
  have key : ∀ z z', ∃ z'', B z * B z' = B z'' ∧ L z * L z' = L z'' := fun z z' => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add z w hz hw =>
      obtain ⟨t, h₁, h₂⟩ := hz
      obtain ⟨t', h₁', h₂'⟩ := hw
      exact ⟨t + t', by rw [map_add, add_mul, h₁, h₁', map_add],
        by rw [map_add, add_mul, h₂, h₂', map_add]⟩
    | tmul f x =>
      induction z' using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | add z w hz hw =>
        obtain ⟨t, h₁, h₂⟩ := hz
        obtain ⟨t', h₁', h₂'⟩ := hw
        exact ⟨t + t', by rw [map_add, mul_add, h₁, h₁', map_add],
          by rw [map_add, mul_add, h₂, h₂', map_add]⟩
      | tmul g y =>
        let 𝓢 := ℛ k x
        refine ⟨∑ c ∈ 𝓢.index, ∑ m ∈ s, ∑ i ∈ s, a.symm (a f * M.act (j (𝓢.left c ⊗ₜ
          (HopfAlgebra.antipode k (p m) * p i))) (a g)) ⊗ₜ ((q m * 𝓢.right c * q i) * y), ?_, ?_⟩
        · rw [hB, hB, mul_assoc, ← mul_assoc (ofU _ x), ofU_mul_ofA hν hR (act := fun x y =>
            a.symm.toLinearMap ∘ₗ M.act (j (x ⊗ₜ y)) ∘ₗ a.toLinearMap) hM x g 𝓢.index 𝓢.left
              𝓢.right 𝓢.eq.symm]
          simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun i _ => ?_
          rw [hB, map_mul _ _ y, mul_assoc, ← mul_assoc (ofA _ f), hA]
          simp
        · rw [hL, hL, mk_mul_mk, comul_tmul_one hν.1 hR j hj x 𝓢.index 𝓢.left 𝓢.right 𝓢.eq.symm]
          simp only [map_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun i _ => ?_
          rw [hL, a.apply_symm_apply]
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
            ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rfl
  have hone : ofA (ofRibbonElement hν) (a.symm 1) = 1 := by
    obtain ⟨e, he⟩ : ∃ e, ofA (ofRibbonElement hν) e = 1 :=
      ⟨(ofRibbonElement hν).coefficient _ (ofRibbonElement hν).trivial_mem (LinearMap.applyₗ 1), by
        rw [← entry_matA, (isFusionFamily_matA (ofRibbonElement hν)).trivial]
        simp [entry, Algebra.TensorProduct.one_def]⟩
    have h := hA e (a.symm 1)
    rw [he, one_mul, a.apply_symm_apply, mul_one, a.symm_apply_apply] at h
    rw [h, he]
  have hLB : ∀ f x, L (B.symm (ofA _ f * ofU _ x)) = SmashProduct.mk M (a f) (j (x ⊗ₜ 1)) :=
    fun f x => by rw [← hB, B.symm_apply_apply, hL]
  refine ⟨AlgHom.ofLinearMap (L ∘ₗ B.symm.toLinearMap) ?_ fun x y => ?_,
    hLi.comp B.symm.injective, ?_, fun f => ?_, fun x => ?_⟩
  · have h := hLB (a.symm 1) 1
    rw [hone, one_mul, map_one (ofU _), a.apply_symm_apply] at h
    exact h.trans (congrArg _ (map_one j))
  · obtain ⟨z, h₁, h₂⟩ := key (B.symm x) (B.symm y)
    rw [B.apply_symm_apply, B.apply_symm_apply] at h₁
    change L (B.symm (x * y)) = L (B.symm x) * L (B.symm y)
    rw [h₁, h₂, B.symm_apply_apply]
  · refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨d, rfl⟩
      change L (B.symm d) ∈ _
      induction B.symm d using TensorProduct.induction_on with
      | zero => exact (map_zero L).symm ▸ zero_mem _
      | tmul f x => exact Submodule.subset_span ⟨a f, x, rfl⟩
      | add y z hy hz => exact (map_add L y z).symm ▸ add_mem hy hz
    · rintro _ ⟨b, x, rfl⟩
      exact ⟨_, (hLB (a.symm b) x).trans (by rw [a.apply_symm_apply])⟩
  · have h := hLB f 1
    rw [map_one, mul_one] at h
    exact h.trans (congrArg _ (map_one j))
  · have h := hLB (a.symm 1) x
    rwa [hone, one_mul, a.apply_symm_apply] at h

end DiffOp

end Hopf.RibbonCompletion

end
