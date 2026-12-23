/-
The kernel of the quantum moment map of the elliptic double.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.AdjointMap
import Canon.Lemmas.Supplements.QuantumDModule.MomentForm
import Canon.Lemmas.Supplements.RossoMap
import Canon.Lemmas.FurtherNotions.QuantumDModule.MomentMapCommute

/-!
# The kernel of the quantum moment map

Let the modules of the class of a ribbon completion separate the elements of `U`, let Rosso's map be
a bijection of the matrix coefficients with a subalgebra `U'`, and let `μ : U' → D_q(U)` be the
quantum moment map with values `ν² B A⁻¹ B⁻¹ A`.

* An element of the kernel of `μ` acts as zero on `U`, by the adjoint action
  (`Supplements.QuantumDModule.adjointAction_eq_zero`).
* So `μ` is injective if no non-zero element of `U'` acts as zero on `U`
  (`Supplements.QuantumDModule.momentMap_injective`).
* It is not injective if the class contains a module of dimension one other than the trivial one
  (`Supplements.QuantumDModule.momentMap_not_injective`).
-/

open TensorProduct Coalgebra Hopf Hopf.RibbonCompletion QuantumDModule FurtherNotions.QuantumDModule
open FurtherTheory

noncomputable section

namespace Supplements.QuantumDModule

section Comodule

variable {k U U' D E : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring U'] [Algebra k U']
  [Ring D] [Algebra k D] [Ring E] [Algebra k E]

/-- The map `x ⊗ y ↦ ρ(y) T σ(x)`. -/
def turned (ρ : U →ₐ[k] E) (σ : U →ₗ[k] E) (T : E) : U ⊗[k] U →ₗ[k] E :=
  LinearMap.mul' k E ∘ₗ TensorProduct.map (LinearMap.mulRight k T ∘ₗ ρ.toLinearMap) σ ∘ₗ
    (TensorProduct.comm k U U).toLinearMap

theorem turned_tmul (ρ : U →ₐ[k] E) (σ : U →ₗ[k] E) (T : E) (x y : U) :
    turned ρ σ T (x ⊗ₜ[k] y) = ρ y * T * σ x := rfl

/-- Let `t` in `E ⊗ D` commute with `x₁ ⊗ μ(x₂)` for all `x` in `U'`, let `l` be a linear form with
`l(μ(y) d) = ε(y) l(d)`, and `σ` a linear map with `∑ ρ(x₂) σ(x₁) = ε(x)`. Then `l` takes
`t (1 ⊗ μ(x))` to `∑ ρ(x₂) l(t) σ(x₁)`. -/
theorem rid_lTensor_mul (δ : Bialgebra.ComoduleAlgebra k U U') {μ : U' →ₐ[k] D} {ρ : U →ₐ[k] E}
    {σ : U →ₗ[k] E} (hσ : ∀ x : U, turned ρ σ 1 (comul x) = counit (R := k) x • (1 : E))
    {t : E ⊗[k] D} (ht : ∀ x, Commute (Algebra.TensorProduct.map ρ μ (δ.coact x)) t)
    {l : D →ₗ[k] k} {v : U' →ₗ[k] U} (hv : ∀ y, v.lTensor U (δ.coact y) = comul (v y))
    (hl : ∀ y d, l (μ y * d) = counit (R := k) (v y) * l d) (x : U') :
    TensorProduct.rid k E (l.lTensor E (t * 1 ⊗ₜ[k] μ x)) =
      turned ρ σ (TensorProduct.rid k E (l.lTensor E t)) (comul (v x)) := by
  let T := TensorProduct.rid k E (l.lTensor E t)
  -- `u ⊗ y ↦ (y₁ ⊗ μ(y₂)) (σ(u) ⊗ 1)`
  let Φ : U ⊗[k] U' →ₗ[k] E ⊗[k] D := LinearMap.mul' k _ ∘ₗ
    TensorProduct.map ((Algebra.TensorProduct.map ρ μ).comp δ.coact).toLinearMap
      ((TensorProduct.mk k E D).flip 1 ∘ₗ σ) ∘ₗ (TensorProduct.comm k U U').toLinearMap
  have hΦ : ∀ u y, Φ (u ⊗ₜ[k] y) = Algebra.TensorProduct.map ρ μ (δ.coact y) * σ u ⊗ₜ[k] 1 :=
    fun u y => rfl
  have h₁ : Φ (δ.coact x) = 1 ⊗ₜ[k] μ x := by
    let G : U ⊗[k] (U ⊗[k] U') →ₗ[k] E ⊗[k] D :=
      TensorProduct.map (turned ρ σ 1) μ.toLinearMap ∘ₗ
        (TensorProduct.assoc k U U U').symm.toLinearMap
    have e₁ : ∀ z, Φ z = G (δ.coact.toLinearMap.lTensor U z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul u y =>
        rw [hΦ, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
        induction δ.coact y using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, add_mul, tmul_add, hp, hq]
        | tmul u' y' => simp [G, turned_tmul]
    have e₂ : ∀ z, G (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' z)) =
        1 ⊗ₜ[k] μ (TensorProduct.lid k U' ((counit (R := k) (A := U)).rTensor U' z)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
      | tmul u y => simp [G, hσ, TensorProduct.smul_tmul]
    have h := LinearMap.congr_fun δ.coassoc x
    have h' := LinearMap.congr_fun δ.counit_coact x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
      LinearMap.id_apply] at h h'
    rw [e₁, ← h, e₂, h']
  have h₂ : ∀ z, TensorProduct.rid k E (l.lTensor E (t * Φ z)) =
      turned ρ σ T (v.lTensor U z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]
    | tmul u y =>
      have e₁ : ∀ Y (g : E), TensorProduct.rid k E (l.lTensor E (Y * g ⊗ₜ[k] 1)) =
          TensorProduct.rid k E (l.lTensor E Y) * g := fun Y g => by
        induction Y using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, add_mul, hp, hq]
        | tmul f d => simp
      have e₂ : ∀ s Y, TensorProduct.rid k E (l.lTensor E (Algebra.TensorProduct.map ρ μ s * Y)) =
          ρ (TensorProduct.rid k U ((counit (R := k) (A := U)).lTensor U (v.lTensor U s))) *
            TensorProduct.rid k E (l.lTensor E Y) := fun s Y => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add p q hp hq => simp only [map_add, add_mul, hp, hq]
        | tmul a b =>
          induction Y using TensorProduct.induction_on with
          | zero => simp
          | add p q hp hq => simp only [map_add, mul_add, hp, hq]
          | tmul f d => simpa [hl, mul_smul] using smul_comm _ _ _
      rw [hΦ, ← mul_assoc, ← (ht y).eq, e₁, e₂, hv]
      simp [turned_tmul, T]
  rw [← h₁, h₂, hv]

end Comodule


section Kernel

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- The antipode is onto the image of a module of the class. -/
theorem exists_map_antipode_eq (V : Hopf.FDRep k U) (hV : 𝓡.category V) (u : U) :
    ∃ t : U, V.ρ (HopfAlgebra.antipode k t) = V.ρ u := by
  have hV' := 𝓡.dual_mem V hV
  have hR := 𝓡.rMatrix_mul_tensorRep V V.dual hV hV'
  have hK : IsUnit (coevContract k V.V (𝓡.rMatrix V V.dual hV hV').val) := by
    obtain ⟨t, ht⟩ := 𝓡.exists_map_eq_of_natural
      (fun W hW => ((𝓡.rMatrix W V.dual hW hV')⁻¹).val)
      (fun W W' hW hW' f hf => 𝓡.rMatrix_inv_natural_left W V.dual hW hV' hW' hf) V hV
    refine isUnit_coevContract V.ρ _ hR (TensorProduct.comm k U _ t) ((congrArg (fun t =>
      Module.endTensorEndAlgHom (Algebra.TensorProduct.map V.ρ (AlgHom.id k _) t) * _)
        ((TensorProduct.comm k U _).symm_apply_apply t)).trans ?_)
    exact (congrArg (· * (𝓡.rMatrix V V.dual hV hV').val) ht).trans (Units.inv_mul _)
  obtain ⟨K, hK⟩ := hK
  have h : ∀ x, (K⁻¹).val * (V.ρ x * K.val) =
      V.ρ (HopfAlgebra.antipode k (HopfAlgebra.antipode k x)) := fun x => by
    rw [hK, mul_coevContract_eq V.ρ _ hR, ← hK, ← mul_assoc, Units.inv_mul, one_mul]
  let S := LinearMap.range V.ρ.toLinearMap
  let T : Module.End k (Module.End k V.V) :=
    LinearMap.mulLeft k (K⁻¹).val ∘ₗ LinearMap.mulRight k K.val
  have hT : ∀ z ∈ S, T z ∈ S := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (h x).symm⟩
  have hi : Function.Injective (T.restrict hT) := fun x y hxy => Subtype.ext
    (K.isUnit.mul_right_cancel ((K⁻¹).isUnit.mul_left_cancel (congrArg Subtype.val hxy)))
  obtain ⟨⟨_, x, rfl⟩, hx⟩ :=
    (LinearMap.injective_iff_surjective (K := k) (V := S)).1 hi ⟨V.ρ u, u, rfl⟩
  exact ⟨_, (h x).symm.trans (congrArg Subtype.val hx)⟩

variable {U' : Subalgebra k U} {e : 𝓡.coefficientSpace ≃ₗ[k] U'}
  (he : 𝓡.IsRossoMap (U'.val.toLinearMap ∘ₗ e.toLinearMap))

include he

/-- The counit of a value of Rosso's map is the value of the matrix coefficient at `1`. -/
theorem counit_rossoMap (c : 𝓡.coefficientSpace) :
    counit (R := k) (e c : U) = (c : Module.Dual k U) 1 := by
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have h := he W (FDRep.trivial k U) hW 𝓡.trivial_mem
  have e₁ : ∀ Y : Module.End k W.V ⊗[k] U, counit (R := k) (TensorProduct.lid k U (ω.rTensor U Y)) =
      ω ((TensorProduct.rid k W.V).conj (actOn k W.V U (FDRep.trivial k U).ρ Y)) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul f x =>
      have e : (TensorProduct.rid k W.V).conj (actOn k W.V U (FDRep.trivial k U).ρ (f ⊗ₜ[k] x)) =
          (counit (R := k) x) • f := LinearMap.ext fun w => by
        refine (TensorProduct.rid_tmul (f w) ((FDRep.trivial k U).ρ x (1 : k))).trans ?_
        exact congrArg (· • f w) (mul_one (counit (R := k) x))
      rw [e]
      simp [mul_comm]
  have e₂ : ((e (𝓡.coefficient W hW ω) : U') : U) = TensorProduct.lid k U (ω.rTensor U
      ((U'.val.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW))) :=
    (lid_rTensor_canonicalElement 𝓡 (U'.val.toLinearMap ∘ₗ e.toLinearMap) W hW ω).symm
  rw [e₂, e₁, h, rMatrixSwap_trivial_right, rMatrix_trivial_right, mul_one]
  refine congrArg ω (Eq.trans ?_ (map_one W.ρ).symm)
  exact LinearEquiv.conj_id _

variable {μ : U' →ₐ[k] 𝓡.EllipticDouble} (hv : ∀ W hW,
  (μ.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) =
    𝓡.momentMatrix W hW (EllipticDouble.matA 𝓡 W hW) (EllipticDouble.matB 𝓡 W hW))

include hv

/-- A linear form on `D_q(U)` that does not see the `B_W` sees `μ(y)` from the left as `ε(y)`. -/
theorem form_momentMap_mul {l : 𝓡.EllipticDouble →ₗ[k] k}
    (hl : ∀ (W : Hopf.FDRep k U) (hW : 𝓡.category W) Y,
      l.lTensor _ (EllipticDouble.matB 𝓡 W hW * Y) = l.lTensor _ Y) (y : U')
    (d : 𝓡.EllipticDouble) : l (μ y * d) = counit (R := k) (y : U) * l d := by
  obtain ⟨c, rfl⟩ := e.surjective y
  rw [counit_rossoMap he]
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have e₁ : ∀ Y : Module.End k W.V ⊗[k] 𝓡.EllipticDouble,
      l (TensorProduct.lid k _ (ω.rTensor _ Y) * d) =
        TensorProduct.lid k k (ω.rTensor k (l.lTensor _ (Y * 1 ⊗ₜ[k] d))) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul f x => simp
  have e₂ := lid_rTensor_canonicalElement 𝓡 (μ.toLinearMap ∘ₗ e.toLinearMap) W hW ω
  rw [hv] at e₂
  refine (congrArg (fun z => l (z * d)) e₂.symm).trans ?_
  rw [e₁, lTensor_momentMatrix_mul (EllipticDouble.isFusionFamily_matA 𝓡)
    (EllipticDouble.isFusionFamily_matB 𝓡)
    (fun V W hV hW => EllipticDouble.cross_matB_matA 𝓡 V W hV hW) hl]
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  exact congrArg (ω · * l d) (map_one W.ρ).symm

/-- **The kernel of the quantum moment map acts as zero on `U`**, by the adjoint action. -/
theorem adjointAction_eq_zero (hU : 𝓡.HasEnoughModules) {δ : Bialgebra.ComoduleAlgebra k U U'}
    {ad : Bialgebra.ModuleAlgebra k U U'}
    (hδ : ∀ y : U', U'.val.toLinearMap.lTensor U (δ.coact y) = comul (y : U))
    (hμ : IsQuantumMomentMap δ ad 𝓡.EllipticDouble.2.1 μ) {x : U'} (hx : μ x = 0) (u : U) :
    HopfAlgebra.adjointAction (k := k) (x : U) u = 0 := by
  refine hU _ fun V hV => ?_
  have hd := 𝓡.dual_mem V hV
  obtain ⟨t, ht⟩ := exists_map_antipode_eq V hV u
  obtain ⟨l, hB, hA⟩ := exists_form_eq 𝓡 V.dual hd t
  let σ : U →ₗ[k] Module.End k (Module.Dual k V.V) :=
    Module.Dual.transpose (R := k) ∘ₗ V.ρ.toLinearMap
  have e : ∀ (T : Module.End k V.V) (x : U),
      turned V.dual.ρ σ (Module.Dual.transpose (R := k) T) (comul x) =
        Module.Dual.transpose (R := k) (∑ i ∈ (ℛ k x).index, V.ρ ((ℛ k x).left i) * T *
          V.ρ (HopfAlgebra.antipode k ((ℛ k x).right i))) := fun T x => by
    conv_lhs => rw [← (ℛ k x).eq]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hσ : ∀ x : U, turned V.dual.ρ σ 1 (comul x) = counit (R := k) x • 1 := fun x => by
    refine (e 1 x).trans ?_
    simp only [mul_one, ← map_mul, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_smul]
    rw [map_smul, map_smul, map_one]
    rfl
  have h := rid_lTensor_mul δ hσ (fun x => commute_map_coact 𝓡.EllipticDouble.2.1 δ μ hμ.mul_eq
    V.dual.ρ (EllipticAction.isConjugated_matA V.dual hd) x) (v := U'.val.toLinearMap) hδ
      (form_momentMap_mul he hv hB) x
  rw [hx, tmul_zero, mul_zero, map_zero, map_zero, hA, TensorProduct.rid_tmul, one_smul] at h
  have h' := h.trans ((congrArg (fun T => turned V.dual.ρ σ (Module.Dual.transpose (R := k) T)
    (comul (x : U))) ht).trans (e _ _))
  have h'' := congrArg (untranspose k V.V) h'
  rw [untranspose_transpose, map_zero] at h''
  rw [HopfAlgebra.adjointAction_eq_hopfAdjoint, Hopf.adjoint_eq_sum, map_sum, h'']
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

/-- **The quantum moment map is injective** if no non-zero element of `U'` acts as zero on `U`, by
the adjoint action. -/
theorem momentMap_injective (hU : 𝓡.HasEnoughModules) {δ : Bialgebra.ComoduleAlgebra k U U'}
    {ad : Bialgebra.ModuleAlgebra k U U'}
    (hδ : ∀ y : U', U'.val.toLinearMap.lTensor U (δ.coact y) = comul (y : U))
    (hμ : IsQuantumMomentMap δ ad 𝓡.EllipticDouble.2.1 μ)
    (h : ∀ x : U', (∀ u, HopfAlgebra.adjointAction (k := k) (x : U) u = 0) → x = 0) :
    Function.Injective μ :=
  (injective_iff_map_eq_zero μ).2 fun x hx => h x (adjointAction_eq_zero he hv hU hδ hμ hx)

/-- **The quantum moment map is not injective** if a module of dimension one of the class is not the
trivial one. -/
theorem momentMap_not_injective (hU : 𝓡.HasEnoughModules) {V : Hopf.FDRep k U} (hV : 𝓡.category V)
    (h₁ : Module.finrank k V.V = 1) {u : U} (hu : V.ρ u ≠ counit (R := k) u • 1) :
    ¬ Function.Injective μ := fun hi => hu <| by
  have ht : LinearMap.trace k V.V 1 = 1 := by rw [LinearMap.trace_one, h₁, Nat.cast_one]
  have h₂ : μ (e (𝓡.coefficient V hV (LinearMap.trace k V.V))) = 1 := by
    have h := lid_rTensor_canonicalElement 𝓡 (μ.toLinearMap ∘ₗ e.toLinearMap) V hV
      (LinearMap.trace k V.V)
    rw [hv, momentMatrix_of_finrank_eq_one (EllipticDouble.isFusionFamily_matA 𝓡)
      (EllipticDouble.isFusionFamily_matB 𝓡)
      (fun V W hV hW => EllipticDouble.cross_matB_matA 𝓡 V W hV hW) hV h₁,
      Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ht,
      one_smul] at h
    exact h.symm
  have h₃ := congrArg Subtype.val (e.injective (hi (h₂.trans (map_one μ).symm) |>.trans
    (Subtype.ext (rossoMap_counit hU he).symm)))
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h₁ (V.ρ u)
  have h₄ : LinearMap.trace k V.V (V.ρ u) = counit (R := k) u :=
    (LinearMap.congr_fun h₃ u).trans (mul_one _)
  rw [hc, ← Module.End.one_eq_id, map_smul, ht, smul_eq_mul, mul_one] at h₄
  rw [hc, h₄]
  rfl

end Kernel

end Supplements.QuantumDModule
