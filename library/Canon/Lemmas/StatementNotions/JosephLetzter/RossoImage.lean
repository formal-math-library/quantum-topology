/-
The image of Rosso's map of a ribbon Hopf algebra is an ad-stable subalgebra.
-/
import Canon.Lemmas.FurtherTheory.QuantumDModule.EntrywiseAction
import Canon.Lemmas.Hopf.AdLocallyFinite
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.ProductForm

/-!
# The image of Rosso's map

For a ribbon Hopf algebra `U` the entries of the matrices `(ρ_W ⊗ id)(R₂₁ R)` form a subalgebra
`StatementNotions.rossoImage` of `U`, the image of Rosso's map. The adjoint action of `U` carries
the entries of one matrix to entries of the same matrix (`StatementNotions.adjoint_entry_monodromy`),
so the image lies in the ad-locally finite part of `U`
(`StatementNotions.rossoImage_le_adLocallyFinitePart`).
-/

open TensorProduct Coalgebra WithConv Hopf Hopf.RibbonCompletion

namespace StatementNotions

section Convolution

variable {k U X : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring X] [Algebra k X]

open FurtherTheory QuantumGroup.QuiverFrobenius in
/-- If `a` commutes with the products `ρ(x₁) σ(x₂)`, conjugating it by `σ` is conjugating it by
`ρ ∘ S`. -/
theorem sum_conj_eq {ρ σ : U →ₐ[k] X} {a : X}
    (h : ∀ x, Commute (∑ i ∈ (ℛ k x).index, ρ ((ℛ k x).left i) * σ ((ℛ k x).right i)) a) (x : U) :
    ∑ i ∈ (ℛ k x).index, σ ((ℛ k x).left i) * a * σ (HopfAlgebra.antipode k ((ℛ k x).right i)) =
      ∑ i ∈ (ℛ k x).index, ρ (HopfAlgebra.antipode k ((ℛ k x).left i)) * a *
        ρ ((ℛ k x).right i) := by
  have hc : (convUnit ρ).val * (convUnit σ).val * constHom a =
      constHom a * ((convUnit ρ).val * (convUnit σ).val) := by
    refine WithConv.ext (LinearMap.ext fun y => ?_)
    rw [mul_constHom_apply, constHom_mul_apply, (ℛ k y).convMul_apply]
    exact h y
  have hc' : (convUnit σ).val * constHom a * (convUnit σ)⁻¹.val =
      (convUnit ρ)⁻¹.val * constHom a * (convUnit ρ).val := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, ← hc, ← mul_assoc, ← mul_assoc,
      Units.inv_mul, one_mul]
  rw [← conj_convUnit_apply, ← hc', mul_assoc, (ℛ k x).convMul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, constHom_mul_apply]
  rfl

end Convolution

section Entry

variable {k W X : Type*} [Field k] [AddCommGroup W] [Module k W] [Ring X] [Algebra k X]
  (ω : Module.Dual k (Module.End k W)) (M : Module.End k W ⊗[k] X)

/-- Scalar matrices multiply the entries. -/
theorem entry_one_tmul_mul_mul (a b : X) :
    entry X ω ((1 ⊗ₜ[k] a) * M * (1 ⊗ₜ[k] b)) = a * entry X ω M * b := by
  induction M using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => simp [entry]
  | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]

/-- Constant matrices act on the linear forms at which the entries are taken. -/
theorem entry_tmul_one_mul_mul (f g : Module.End k W) :
    entry X ω ((f ⊗ₜ[k] 1) * M * (g ⊗ₜ[k] 1)) =
      entry X (ω ∘ₗ LinearMap.mulLeft k f ∘ₗ LinearMap.mulRight k g) M := by
  induction M using TensorProduct.induction_on with
  | zero => simp
  | tmul h x => simp [entry, mul_assoc]
  | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]

/-- The entries as a linear map in the linear form. -/
noncomputable def entryMap : Module.Dual k (Module.End k W) →ₗ[k] X where
  toFun ω := entry X ω M
  map_add' ω ψ := by simp [entry, LinearMap.rTensor_add]
  map_smul' c ω := by simp [entry, LinearMap.rTensor_smul]

end Entry

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- The image of Rosso's map: the entries of the matrices `(ρ_W ⊗ id)(R₂₁ R)`. -/
noncomputable def rossoImage : Subalgebra k U where
  carrier := {x | ∃ (W : Hopf.FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
    entry U ω (𝓡.monodromy W hW) = x}
  mul_mem' := by
    rintro _ _ ⟨V, hV, ω, rfl⟩ ⟨W, hW, ψ, rfl⟩
    exact ⟨_, _, _, lid_rTensor_productForm 𝓡 V W hV hW (isFusionFamily_monodromy 𝓡) ω ψ⟩
  add_mem' := by
    obtain ⟨T, hT⟩ := exists_linearMap_of_natural 𝓡.monodromy (isFusionFamily_monodromy 𝓡).natural
    rintro _ _ ⟨V, hV, ω, rfl⟩ ⟨W, hW, ψ, rfl⟩
    obtain ⟨Z, hZ, θ, h⟩ := exists_coefficient (𝓡.coefficient V hV ω + 𝓡.coefficient W hW ψ)
    exact ⟨Z, hZ, θ, (hT Z hZ θ).symm.trans (by rw [h, map_add, hT, hT]; rfl)⟩
  algebraMap_mem' r := ⟨Hopf.FDRep.trivial k U, 𝓡.trivial_mem, r • LinearMap.applyₗ (1 : k), by
    rw [(isFusionFamily_monodromy 𝓡).trivial, entry, LinearMap.rTensor_smul, LinearMap.comp_smul,
      LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    exact congrArg (r • ·) (one_smul k (1 : U))⟩

variable {𝓡}

/-- The elements of the image of Rosso's map. -/
theorem mem_rossoImage {x : U} : x ∈ rossoImage 𝓡 ↔ ∃ (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)), entry U ω (𝓡.monodromy W hW) = x := Iff.rfl

/-- The entries of `(ρ_W ⊗ id)(R₂₁ R)` lie in the image of Rosso's map. -/
theorem entry_mem_rossoImage (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) : entry U ω (𝓡.monodromy W hW) ∈ rossoImage 𝓡 :=
  ⟨W, hW, ω, rfl⟩

/-- **Rosso's map is equivariant**: the adjoint action on the entries of `(ρ_W ⊗ id)(R₂₁ R)` is
conjugation of the linear forms. -/
theorem adjoint_entry_monodromy (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) (x : U) :
    Hopf.adjoint k x (entry U ω (𝓡.monodromy W hW)) = entry U (∑ i ∈ (ℛ k x).index,
      ω ∘ₗ LinearMap.mulLeft k (W.ρ (HopfAlgebra.antipode k ((ℛ k x).left i))) ∘ₗ
        LinearMap.mulRight k (W.ρ ((ℛ k x).right i))) (𝓡.monodromy W hW) := by
  have h := sum_conj_eq (ρ := (Algebra.TensorProduct.includeLeft :
      Module.End k W.V →ₐ[k] Module.End k W.V ⊗[k] U).comp W.ρ)
    (σ := (Algebra.TensorProduct.includeRight : U →ₐ[k] Module.End k W.V ⊗[k] U))
    (a := 𝓡.monodromy W hW) (fun y => by
      have := commute_monodromy_comul W hW y
      rw [← (ℛ k y).eq, map_sum] at this
      simpa using this) x
  have h' := congrArg (entry U ω) h
  simp only [map_sum, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, entry_one_tmul_mul_mul, entry_tmul_one_mul_mul] at h'
  rw [Hopf.adjoint_eq_sum, h']
  exact (map_sum (entryMap (𝓡.monodromy W hW)) _ _).symm

/-- The image of Rosso's map is stable under the adjoint action. -/
theorem adjoint_mem_rossoImage (a : U) {x : U} (hx : x ∈ rossoImage 𝓡) :
    Hopf.adjoint k a x ∈ rossoImage 𝓡 := by
  obtain ⟨W, hW, ω, rfl⟩ := hx
  rw [adjoint_entry_monodromy]
  exact entry_mem_rossoImage W hW _

/-- The image of Rosso's map lies in the ad-locally finite part. -/
theorem rossoImage_le_adLocallyFinitePart :
    Subalgebra.toSubmodule (rossoImage 𝓡) ≤ HopfAlgebra.adLocallyFinitePart k U := by
  rintro _ ⟨W, hW, ω, rfl⟩
  refine HopfAlgebra.mem_adLocallyFinitePart_of_forall
    (LinearMap.range (entryMap (𝓡.monodromy W hW))) fun a => ?_
  rw [adjoint_entry_monodromy]
  exact ⟨_, rfl⟩

/-- Rosso's map as a linear map on the space of matrix coefficients; it is injective if a linear
form at which the entry of `(ρ_V ⊗ id)(R₂₁ R)` vanishes kills the image of `U` in the endomorphisms
of `V`. -/
theorem exists_rossoMap (h : ∀ (V : Hopf.FDRep k U) (hV : 𝓡.category V)
    (ω : Module.Dual k (Module.End k V.V)), entry U ω (𝓡.monodromy V hV) = 0 →
      ∀ u, ω (V.ρ u) = 0) : ∃ T : 𝓡.coefficientSpace →ₗ[k] U, Function.Injective T ∧
        ∀ V hV ω, T (𝓡.coefficient V hV ω) = entry U ω (𝓡.monodromy V hV) := by
  obtain ⟨T, hT⟩ := exists_linearMap_of_natural 𝓡.monodromy (isFusionFamily_monodromy 𝓡).natural
  refine ⟨T, fun f g hfg => Subtype.ext (LinearMap.ext fun u => ?_), hT⟩
  obtain ⟨V, hV, ω, hω⟩ := exists_coefficient (f + (-1 : k) • g)
  have h0 : T (𝓡.coefficient V hV ω) = 0 := by rw [hω, map_add, map_smul, hfg]; simp
  have h1 := congrArg (fun c : 𝓡.coefficientSpace => (c : Module.Dual k U) u) hω
  have h2 := h1.symm.trans (h V hV ω ((hT V hV ω).symm.trans h0) u)
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2)

end StatementNotions
