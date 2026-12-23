import Canon.Models.QuantumSl2H.CompletedMul

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

/-- `(U ⊗ U)⟦h⟧`, the model of `𝕌 ⊗̂ 𝕌`. -/
abbrev UU2 : Type := PowerSeries (U ⊗[ℚ] U)

/-- `((U ⊗ U) ⊗ U)⟦h⟧`, the model of `𝕌^{⊗̂ 3}`. -/
abbrev UU3 : Type := PowerSeries ((U ⊗[ℚ] U) ⊗[ℚ] U)

/-- `(U ⊗ U)⟦h⟧` as a `ℚ⟦h⟧`-algebra, coefficientwise. -/
scoped instance : Algebra ℚ⟦X⟧ UU2 := Completed.psAlgebra _

/-- `((U ⊗ U) ⊗ U)⟦h⟧` as a `ℚ⟦h⟧`-algebra, coefficientwise. -/
scoped instance : Algebra ℚ⟦X⟧ UU3 := Completed.psAlgebra _

scoped instance : IsAdicComplete 𝔥 UU2 := Completed.isAdicComplete

scoped instance : IsAdicComplete 𝔥 UU3 := Completed.isAdicComplete

/-- `U(sl₂)⟦h⟧` is h-adically complete (`isAdicComplete`). -/
theorem isAdicComplete_UU : IsAdicComplete 𝔥 UU := Completed.isAdicComplete

theorem psAlgebra_U : Completed.psAlgebra U = UniversalEnvelopingAlgebra.powerSeriesAlgebra ℚ L :=
  rfl

namespace Completed

attribute [local instance] psAlgebra

variable {B : Type*} [Ring B] [Algebra ℚ B] {C' : Type*} [Ring C'] [Algebra ℚ C']
  {A₁ A₂ : Type*} [Ring A₁] [Algebra ℚ⟦X⟧ A₁] [Ring A₂] [Algebra ℚ⟦X⟧ A₂]

theorem Approx.tensor_toFun_mul (D₁ : Approx B A₁) (D₂ : Approx C' A₂)
    (h₁ : ∀ a b, D₁.toFun (a * b) = D₁.toFun a * D₁.toFun b)
    (h₂ : ∀ a b, D₂.toFun (a * b) = D₂.toFun a * D₂.toFun b) (s t : A₁ ⊗[ℚ⟦X⟧] A₂) :
    (D₁.tensor D₂).toFun (s * t) = (D₁.tensor D₂).toFun s * (D₁.tensor D₂).toFun t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => rw [add_mul, map_add, map_add, hs, hs', add_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => rw [mul_add, map_add, map_add, ht, ht', mul_add]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [Approx.tensor_toFun_tmul, h₁, h₂, conv_mul]

variable {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M]

/-- Two elements of `M̂` agree at level `n` iff their images in `B⟦h⟧` agree below `hⁿ`. -/
theorem Approx.eval_eq_iff (D : Approx B M) {n : ℕ} {x y : AdicCompletion 𝔥 M} :
    AdicCompletion.eval 𝔥 M n x = AdicCompletion.eval 𝔥 M n y ↔
      ∀ k < n, coeff k (D.equiv x) = coeff k (D.equiv y) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _)]
  constructor
  · intro h k hk
    have := map_mem_pow_smul_top D.equiv.toLinearMap h
    rw [LinearEquiv.coe_coe, map_sub] at this
    exact coeff_eq_of_sub_mem this hk
  · intro h
    have h' : D.equiv x - D.equiv y ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧) :=
      mem_pow_smul_top_iff.2 fun k hk => by rw [map_sub, h k hk, sub_self]
    have := map_mem_pow_smul_top D.equiv.symm.toLinearMap h'
    rwa [LinearEquiv.coe_coe, map_sub, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply] at this

/-- Linear maps `M̂ → B⟦h⟧` agreeing on `M` are equal. -/
theorem linearMap_ext_of {F G : AdicCompletion 𝔥 M →ₗ[ℚ⟦X⟧] B⟦X⟧}
    (h : ∀ m, F (AdicCompletion.of 𝔥 M m) = G (AdicCompletion.of 𝔥 M m)) : F = G := by
  have := isAdicComplete (B := B)
  refine LinearMap.ext fun x => eq_of_sub_mem fun n => ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hx := sub_of_mem hm.symm
  have e : F x - G x = F (x - AdicCompletion.of 𝔥 M m) - G (x - AdicCompletion.of 𝔥 M m) := by
    rw [map_sub, map_sub, h]; abel
  rw [e]
  exact sub_mem (map_mem_pow_smul_top F hx) (map_mem_pow_smul_top G hx)

/-- `PowerSeries.map φ` of a `ℚ`-algebra map, as a `ℚ⟦h⟧`-linear map. -/
def mapLin {B' : Type*} [Ring B'] [Algebra ℚ B'] (φ : B →ₐ[ℚ] B') : B⟦X⟧ →ₗ[ℚ⟦X⟧] B'⟦X⟧ where
  toFun := PowerSeries.map φ.toRingHom
  map_add' := map_add _
  map_smul' c y := by
    simp only [smul_def', map_mul, RingHom.id_apply]
    congr 1
    ext n
    simp

theorem mapLin_apply {B' : Type*} [Ring B'] [Algebra ℚ B'] (φ : B →ₐ[ℚ] B') (y : B⟦X⟧) :
    mapLin φ y = PowerSeries.map φ.toRingHom y :=
  rfl

theorem map_comm_conv (a : B⟦X⟧) (b : C'⟦X⟧) :
    PowerSeries.map (Algebra.TensorProduct.comm ℚ B C').toRingHom (conv B C' a b) =
      conv C' B b a := by
  ext n
  rw [coeff_map, coeff_conv, coeff_conv, map_sum, ← Finset.Nat.sum_antidiagonal_swap]
  simp

/-- For `H ≈ B⟦h⟧` multiplicatively, `((H ⊗ H) ⊗ H)^ ≃ ((B ⊗ B) ⊗ B)⟦h⟧` carries
`completedMul` to the product. Stated for a general `H`, so that the instances of
`completedMul` are those of the library's `IsUniversalRMatrix`; `tensorEquiv3` is the case
`D = Approx.self U`. -/
theorem Approx.equiv3_completedMul {H : Type*} [Ring H] [Algebra ℚ⟦X⟧ H] (D : Approx B H)
    (hD : ∀ a b, D.toFun (a * b) = D.toFun a * D.toFun b)
    (x y : AdicCompletion 𝔥 ((H ⊗[ℚ⟦X⟧] H) ⊗[ℚ⟦X⟧] H)) :
    ((D.tensor D).tensor D).equiv (completedMul _ x y) =
      ((D.tensor D).tensor D).equiv x * ((D.tensor D).tensor D).equiv y :=
  ((D.tensor D).tensor D).equiv_completedMul
    (Approx.tensor_toFun_mul _ _ (Approx.tensor_toFun_mul _ _ hD hD) hD) x y

end Completed

open Completed

/-- `𝕌 ⊗ 𝕌 ≈ (U ⊗ U)⟦h⟧`, `a ⊗ b ↦ Σ hⁱ⁺ʲ aᵢ ⊗ bⱼ`. -/
def approx2 : Approx (U ⊗[ℚ] U) (UU ⊗[ℚ⟦X⟧] UU) := (Approx.self U).tensor (Approx.self U)

/-- `(𝕌 ⊗ 𝕌) ⊗ 𝕌 ≈ ((U ⊗ U) ⊗ U)⟦h⟧`. -/
def approx3 : Approx ((U ⊗[ℚ] U) ⊗[ℚ] U) ((UU ⊗[ℚ⟦X⟧] UU) ⊗[ℚ⟦X⟧] UU) :=
  approx2.tensor (Approx.self U)

theorem approx2_toFun_mul (s t : UU ⊗[ℚ⟦X⟧] UU) :
    approx2.toFun (s * t) = approx2.toFun s * approx2.toFun t :=
  Approx.tensor_toFun_mul _ _ (fun _ _ => rfl) (fun _ _ => rfl) s t

theorem approx3_toFun_mul (s t : (UU ⊗[ℚ⟦X⟧] UU) ⊗[ℚ⟦X⟧] UU) :
    approx3.toFun (s * t) = approx3.toFun s * approx3.toFun t :=
  Approx.tensor_toFun_mul _ _ approx2_toFun_mul (fun _ _ => rfl) s t

/-- `𝕌 ⊗̂ 𝕌 ≃ (U ⊗ U)⟦h⟧`, `a ⊗ b ↦ Σ hⁱ⁺ʲ aᵢ ⊗ bⱼ`. -/
def tensorEquiv : UU ⊗̂[ℚ] UU ≃ₗ[ℚ⟦X⟧] UU2 := approx2.equiv

/-- `𝕌^{⊗̂ 3} = ((𝕌 ⊗ 𝕌) ⊗ 𝕌)^ ≃ ((U ⊗ U) ⊗ U)⟦h⟧`. -/
def tensorEquiv3 : AdicCompletion 𝔥 ((UU ⊗[ℚ⟦X⟧] UU) ⊗[ℚ⟦X⟧] UU) ≃ₗ[ℚ⟦X⟧] UU3 :=
  approx3.equiv

theorem tensorEquiv_of (a b : UU) : tensorEquiv (ιc _ (a ⊗ₜ b)) = conv U U a b :=
  approx2.equiv_of _

theorem coeff_tensorEquiv_of (a b : UU) (n : ℕ) :
    coeff n (tensorEquiv (ιc _ (a ⊗ₜ b))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 a ⊗ₜ[ℚ] coeff p.2 b := by
  rw [tensorEquiv_of, coeff_conv]

theorem tensorEquiv_of_C (a b : U) : tensorEquiv (ιc _ (C a ⊗ₜ C b)) = C (a ⊗ₜ b) := by
  rw [tensorEquiv_of, conv_C]

theorem tensorEquiv3_eq :
    tensorEquiv3 = (((Approx.self U).tensor (Approx.self U)).tensor (Approx.self U)).equiv :=
  rfl

theorem tensorEquiv3_of (a b c : UU) :
    tensorEquiv3 (ιc _ ((a ⊗ₜ b) ⊗ₜ c)) = conv (U ⊗[ℚ] U) U (conv U U a b) c :=
  approx3.equiv_of _

theorem tensorEquiv3_of_C (a b c : U) :
    tensorEquiv3 (ιc _ ((C a ⊗ₜ C b) ⊗ₜ C c)) = (C ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] c) : UU3) := by
  rw [tensorEquiv3_of, conv_C, conv_C]

/-- `completedMul` on `𝕌 ⊗̂ 𝕌` is the product of `(U ⊗ U)⟦h⟧`. -/
theorem tensorEquiv_completedMul (x y : UU ⊗̂[ℚ] UU) :
    tensorEquiv (completedMul _ x y) = tensorEquiv x * tensorEquiv y :=
  approx2.equiv_completedMul approx2_toFun_mul x y

/-- Two elements of `𝕌 ⊗̂ 𝕌` agree mod `hⁿ` iff their images in `(U ⊗ U)⟦h⟧` agree below `hⁿ`. -/
theorem eval_eq_iff_coeff {n : ℕ} {x y : UU ⊗̂[ℚ] UU} :
    AdicCompletion.eval 𝔥 _ n x = AdicCompletion.eval 𝔥 _ n y ↔
      ∀ k < n, coeff k (tensorEquiv x) = coeff k (tensorEquiv y) :=
  approx2.eval_eq_iff

/-- The flip `a ⊗ b ↦ b ⊗ a` of `𝕌 ⊗̂ 𝕌` is the coefficientwise flip of `(U ⊗ U)⟦h⟧`. -/
theorem tensorEquiv_map_comm (x : UU ⊗̂[ℚ] UU) :
    tensorEquiv (map (TensorProduct.comm _ UU UU).toLinearMap x) =
      PowerSeries.map (Algebra.TensorProduct.comm ℚ U U).toRingHom (tensorEquiv x) := by
  have := linearMap_ext_of (F := tensorEquiv.toLinearMap ∘ₗ
      map (TensorProduct.comm _ UU UU).toLinearMap)
    (G := mapLin (Algebra.TensorProduct.comm ℚ U U).toAlgHom ∘ₗ tensorEquiv.toLinearMap)
    fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
        change tensorEquiv (AdicCompletion.of 𝔥 _ (b ⊗ₜ a)) = _
        rw [tensorEquiv_of, tensorEquiv_of, mapLin_apply]
        exact (map_comm_conv a b).symm
      | add s t hs ht => simp only [map_add, hs, ht]
  exact LinearMap.congr_fun this x

section Lift

variable {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] [IsAdicComplete 𝔥 A] (g : U →+* A)
  (hg : ∀ q : ℚ, g (algebraMap ℚ U q) = algebraMap ℚ⟦X⟧ A (C q))

/-- The `ℚ⟦h⟧`-algebra map `𝕌 → A`, `Σ hⁿ uₙ ↦ Σ hⁿ g(uₙ)`, extending `g : U → A`. -/
def liftU : UU →ₐ[ℚ⟦X⟧] A := liftAlg g hg

/-- `liftU g` extends `g`. -/
theorem liftU_C (u : U) : liftU g hg (C u) = g u :=
  liftAlg_C g hg u

/-- A `ℚ⟦h⟧`-algebra map `𝕌 → A` is determined by its values on `U`. -/
theorem liftU_unique (ψ : UU →ₐ[ℚ⟦X⟧] A) (hψ : ∀ u, ψ (C u) = g u) : ψ = liftU g hg :=
  liftAlg_unique g hg ψ hψ

end Lift

/-- A `ℚ`-algebra map `U → (U ⊗ U)⟦h⟧` meets the hypothesis of `liftU`. -/
theorem algHom_UU2_apply_algebraMap (g : U →ₐ[ℚ] UU2) (q : ℚ) :
    g (algebraMap ℚ U q) = algebraMap ℚ⟦X⟧ UU2 (C q) := by
  rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
  change _ = PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) (C q)
  rw [map_C]

/-- A `ℚ`-algebra map `U → ℚ⟦h⟧` meets the hypothesis of `liftU`. -/
theorem algHom_Q_apply_algebraMap (g : U →ₐ[ℚ] ℚ⟦X⟧) (q : ℚ) :
    g (algebraMap ℚ U q) = algebraMap ℚ⟦X⟧ ℚ⟦X⟧ (C q) := by
  rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
  rfl

/-- The `ℚ⟦h⟧`-algebra map `𝕌 → (U ⊗ U)⟦h⟧` extending a `ℚ`-algebra map `U → (U ⊗ U)⟦h⟧`. -/
def liftU2 (g : U →ₐ[ℚ] UU2) : UU →ₐ[ℚ⟦X⟧] UU2 :=
  liftU g.toRingHom (algHom_UU2_apply_algebraMap g)

theorem liftU2_C (g : U →ₐ[ℚ] UU2) (u : U) : liftU2 g (C u) = g u :=
  liftU_C _ _ u

theorem liftU2_unique (g : U →ₐ[ℚ] UU2) (ψ : UU →ₐ[ℚ⟦X⟧] UU2) (hψ : ∀ u, ψ (C u) = g u) :
    ψ = liftU2 g :=
  liftU_unique _ _ ψ hψ

/-- The `ℚ⟦h⟧`-algebra map `𝕌 → ℚ⟦h⟧` extending a `ℚ`-algebra map `U → ℚ⟦h⟧`. -/
def liftUQ (g : U →ₐ[ℚ] ℚ⟦X⟧) : UU →ₐ[ℚ⟦X⟧] ℚ⟦X⟧ :=
  liftU g.toRingHom (algHom_Q_apply_algebraMap g)

theorem liftUQ_C (g : U →ₐ[ℚ] ℚ⟦X⟧) (u : U) : liftUQ g (C u) = g u :=
  liftU_C _ _ u

theorem liftUQ_unique (g : U →ₐ[ℚ] ℚ⟦X⟧) (ψ : UU →ₐ[ℚ⟦X⟧] ℚ⟦X⟧) (hψ : ∀ u, ψ (C u) = g u) :
    ψ = liftUQ g :=
  liftU_unique _ _ ψ hψ

end UhSl2
