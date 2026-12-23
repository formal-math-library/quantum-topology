/-
The two L-operators of a module of type one of a quantum group and their laws.
-/
import Canon.Lemmas.QuantumGroup.LegRMatrix
import Canon.Lemmas.QuantumGroup.TorusElement
import Canon.Lemmas.QuantumGroup.Reducibility.Vanishing

/-!
# The L-operators of a module of type one

Let `W` be a finite-dimensional module of type one of `U = Uq k q R`, for root data of finite
type at a parameter that is not a root of unity. The R-matrix of `U` lies in a completion of
`U ⊗ U`, but with one leg on `W` it gives the elements `L⁺ = (π ⊗ 1) R` and `L⁻ = (π ⊗ 1) R₂₁`
of `End W ⊗ U`. We prove that they are invertible, intertwine the coproduct with the opposite
one, and are natural in `W`.

## Main definitions

* `Uq.lPlusOp`, `Uq.lMinusOp`: the two elements.
* `Uq.leftLeg`: the leg `u ↦ π u ⊗ 1`.

## Main results

* `Uq.isUnit_lPlusOp`, `Uq.lPlusOp_mul_comul`, `Uq.lPlusOp_natural`, and the same for
  `Uq.lMinusOp`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ} {χ : Λ → Λ → kˣ}

section legs

variable {T T' : Type*} [Ring T] [Algebra k T] [Ring T'] [Algebra k T']
  {ψ₁ ψ₂ : Uq k q R →ₐ[k] T} {D : T}

/-- Algebra maps carry diagonal factors to diagonal factors. -/
theorem IsLegDiagonal.map (h : IsLegDiagonal ψ₁ ψ₂ D) (Φ : T →ₐ[k] T') :
    IsLegDiagonal (Φ.comp ψ₁) (Φ.comp ψ₂) (Φ D) where
  isUnit := h.isUnit.map Φ
  mul_fst_E i := by simp only [AlgHom.comp_apply, ← map_mul, h.mul_fst_E]
  mul_snd_E i := by simp only [AlgHom.comp_apply, ← map_mul, h.mul_snd_E]
  mul_fst_F i := by simp only [AlgHom.comp_apply, ← map_mul, h.mul_fst_F]
  mul_snd_F i := by simp only [AlgHom.comp_apply, ← map_mul, h.mul_snd_F]
  commute_fst_K μ := (h.commute_fst_K μ).map Φ
  commute_snd_K μ := (h.commute_snd_K μ).map Φ

/-- A diagonal factor for two commuting legs is one for the legs exchanged. -/
theorem IsLegDiagonal.symm (h : IsLegDiagonal ψ₁ ψ₂ D) (hcomm : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) :
    IsLegDiagonal ψ₂ ψ₁ D where
  isUnit := h.isUnit
  mul_fst_E i := by rw [h.mul_snd_E, (hcomm _ _).eq]
  mul_snd_E i := by rw [h.mul_fst_E, (hcomm _ _).eq]
  mul_fst_F i := by rw [h.mul_snd_F, (hcomm _ _).eq]
  mul_snd_F i := by rw [h.mul_fst_F, (hcomm _ _).eq]
  commute_fst_K := h.commute_snd_K
  commute_snd_K := h.commute_fst_K

end legs

section operators

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (π : Uq k q R →ₐ[k] Module.End k W) (σ : Uq k q R →ₐ[k] Module.End k V)

/-- The leg `u ↦ π u ⊗ 1` of `End W ⊗ U`. -/
noncomputable def leftLeg : Uq k q R →ₐ[k] Module.End k W ⊗[k] Uq k q R :=
  (Algebra.TensorProduct.includeLeft (S := k)).comp π

/-- The value of the left leg. -/
@[simp]
theorem leftLeg_apply (u : Uq k q R) : leftLeg π u = π u ⊗ₜ[k] 1 :=
  rfl

/-- The two legs of `End W ⊗ U` commute. -/
theorem commute_leftLeg (x y : Uq k q R) :
    Commute (leftLeg π x) (Algebra.TensorProduct.includeRight y) := by
  simp [commute_iff_eq, Algebra.TensorProduct.includeRight_apply]

variable [DecidableEq Λ] [FiniteDimensional k W]

/-- The diagonal factor of the L-operators. -/
noncomputable def torusFactor (hχ : IsTorusForm q R χ) {π : Uq k q R →ₐ[k] Module.End k W}
    (hπ : IsTypeOne χ π) : Module.End k W ⊗[k] Uq k q R :=
  torusElement hχ hπ (K k q R)

variable {π σ} (hχ : IsTorusForm q R χ) (hπ : IsTypeOne χ π)
include hχ hπ

/-- The diagonal factor for the legs of `End W ⊗ U`. -/
theorem isLegDiagonal_torusFactor :
    IsLegDiagonal (leftLeg π) (Algebra.TensorProduct.includeRight)
      (torusFactor hχ hπ) where
  isUnit := isUnit_torusElement hχ hπ fun x => isUnit_iff_exists.mpr
    ⟨K k q R (-x), by rw [K_mul_K, add_neg_cancel, K_zero],
      by rw [K_mul_K, neg_add_cancel, K_zero]⟩
  mul_fst_E i := ext_legEval hχ hπ fun x v hv u => by
    simp only [map_mul, Module.End.mul_apply, leftLeg_apply,
      Algebra.TensorProduct.includeRight_apply, torusFactor, legEval_tmul,
      legEval_torusElement hχ hπ _ hv, one_mul, Module.End.one_apply,
      legEval_torusElement hχ hπ _ (E_mem_torusWeightSpace hχ i hv)]
    rw [add_comm x, ← K_mul_K, mul_assoc]
  mul_snd_E i := ext_legEval hχ hπ fun x v hv u => by
    simp only [map_mul, Module.End.mul_apply, leftLeg_apply,
      Algebra.TensorProduct.includeRight_apply, torusFactor, legEval_tmul,
      legEval_torusElement hχ hπ _ hv, one_mul, Module.End.one_apply,
      K_apply_of_mem hv]
    rw [← mul_assoc, K_mul_E, hχ.root_left, smul_mul_assoc, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', mul_assoc]
  mul_fst_F i := ext_legEval hχ hπ fun x v hv u => by
    simp only [map_mul, Module.End.mul_apply, leftLeg_apply,
      Algebra.TensorProduct.includeRight_apply, torusFactor, legEval_tmul,
      legEval_torusElement hχ hπ _ hv, one_mul, Module.End.one_apply,
      legEval_torusElement hχ hπ _ (F_mem_torusWeightSpace hχ i hv)]
    rw [sub_eq_add_neg, add_comm x, ← K_mul_K, mul_assoc]
  mul_snd_F i := ext_legEval hχ hπ fun x v hv u => by
    simp only [map_mul, Module.End.mul_apply, leftLeg_apply,
      Algebra.TensorProduct.includeRight_apply, torusFactor, legEval_tmul,
      legEval_torusElement hχ hπ _ hv, one_mul, Module.End.one_apply,
      K_apply_of_mem hv]
    rw [← mul_assoc, K_mul_F, hχ.neg_left, hχ.root_left, ← zpow_neg, smul_mul_assoc,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', mul_assoc]
  commute_fst_K μ := ext_legEval hχ hπ fun x v hv u => by
    simp only [map_mul, Module.End.mul_apply, leftLeg_apply, torusFactor, legEval_tmul,
      legEval_torusElement hχ hπ _ hv, one_mul, K_apply_of_mem hv, ← TensorProduct.smul_tmul',
      map_smul]
  commute_snd_K μ := ext_legEval hχ hπ fun x v hv u => by
    simp only [map_mul, Module.End.mul_apply, Algebra.TensorProduct.includeRight_apply,
      torusFactor, legEval_tmul, legEval_torusElement hχ hπ _ hv, Module.End.one_apply]
    rw [← mul_assoc, K_mul_K, add_comm, ← K_mul_K, mul_assoc]

variable [Fintype I] [DecidableEq I]

/-- The L-operator `(π ⊗ 1) R` of a module of type one. -/
noncomputable def lPlusOp : Module.End k W ⊗[k] Uq k q R :=
  legRMatrix (leftLeg π) Algebra.TensorProduct.includeRight (torusFactor hχ hπ)

/-- The L-operator `(π ⊗ 1) R₂₁` of a module of type one. -/
noncomputable def lMinusOp : Module.End k W ⊗[k] Uq k q R :=
  legRMatrix Algebra.TensorProduct.includeRight (leftLeg π) (torusFactor hχ hπ)

end operators

section laws

variable [Fintype I] [DecidableEq I] [DecidableEq Λ] (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsTorusForm q R χ)
include hC hq

omit [DecidableEq I] [DecidableEq Λ] in
/-- For large `N` the long words in the `E_i` and in the `F_i` act by zero. -/
theorem exists_word_bound {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Uq k q R →ₐ[k] Module.End k W) :
    ∃ N : ℕ, ∀ w : List I, N ≤ w.length →
      (w.map fun i => π (E k q R i)).prod = 0 ∧ (w.map fun i => π (F k q R i)).prod = 0 := by
  obtain ⟨N, hN⟩ :=
    Words.exists_length_bound hC hq (Words.isPreRep_map π isPreRep_generators)
  exact ⟨N, fun w hw => ⟨(hN w hw).1, (hN w hw).2.1⟩⟩

omit [DecidableEq I] [DecidableEq Λ] in
/-- The legs of `End W ⊗ U` are nilpotent, in either order. -/
theorem exists_isLegNilpotent {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (π : Uq k q R →ₐ[k] Module.End k W) :
    ∃ N : ℕ, IsLegNilpotent (leftLeg π) Algebra.TensorProduct.includeRight N ∧
      IsLegNilpotent Algebra.TensorProduct.includeRight (leftLeg π) N := by
  obtain ⟨N, hN⟩ := exists_word_bound hC hq π
  refine ⟨N, Or.inl fun w hw => ?_, Or.inr fun w hw => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.includeLeft (S := k) (R := k)
      (B := Uq k q R)) (hN w hw).1
    rw [map_list_prod, List.map_map, map_zero] at h
    exact h
  · have h := congrArg (Algebra.TensorProduct.includeLeft (S := k) (R := k)
      (B := Uq k q R)) (hN w hw).2
    rw [map_list_prod, List.map_map, map_zero] at h
    exact h

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  {π : Uq k q R →ₐ[k] Module.End k W} (hπ : IsTypeOne χ π)
include hχ hπ

/-- `L⁺` is invertible. -/
theorem isUnit_lPlusOp : IsUnit (lPlusOp hχ hπ) :=
  isUnit_legRMatrix hC hq (commute_leftLeg π) (exists_isLegNilpotent hC hq π).choose_spec.1
    (isLegDiagonal_torusFactor hχ hπ).isUnit

/-- `L⁻` is invertible. -/
theorem isUnit_lMinusOp : IsUnit (lMinusOp hχ hπ) :=
  isUnit_legRMatrix hC hq (fun x y => (commute_leftLeg π y x).symm)
    (exists_isLegNilpotent hC hq π).choose_spec.2
    (isLegDiagonal_torusFactor hχ hπ).isUnit

omit hC hq hχ hπ [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k W] in
/-- The map given by the two legs of `End W ⊗ U`. -/
private theorem lift_leftLeg (hcomm : ∀ x y,
    Commute (leftLeg π x) (Algebra.TensorProduct.includeRight y)) :
    Algebra.TensorProduct.lift (leftLeg π) Algebra.TensorProduct.includeRight hcomm =
      Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R)) :=
  Algebra.TensorProduct.ext (by ext; simp)
    (by ext; simp)

omit hC hq hχ hπ [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k W] in
/-- The map given by the two legs of `End W ⊗ U` in the other order. -/
private theorem lift_leftLeg_swap (hcomm : ∀ x y,
    Commute (Algebra.TensorProduct.includeRight x : Module.End k W ⊗[k] Uq k q R) (leftLeg π y))
    (z : Uq k q R ⊗[k] Uq k q R) :
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeRight (leftLeg π) hcomm z =
      Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R))
        (TensorProduct.comm k (Uq k q R) (Uq k q R) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.includeRight_apply]
  | add a b ha hb => simp [ha, hb]

/-- `L⁺ Δ(x) = Δᵒᵖ(x) L⁺`. -/
theorem lPlusOp_mul_comul (x : Uq k q R) :
    lPlusOp hχ hπ *
        Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R)) (Coalgebra.comul x) =
      Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R))
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (Coalgebra.comul x)) *
        lPlusOp hχ hπ := by
  have h := legRMatrix_mul_lift_comul hC hq (commute_leftLeg π)
    (exists_isLegNilpotent hC hq π).choose_spec.1 (isLegDiagonal_torusFactor hχ hπ) x
  rwa [lift_leftLeg] at h

/-- `L⁻ Δᵒᵖ(x) = Δ(x) L⁻`. -/
theorem lMinusOp_mul_comul (x : Uq k q R) :
    lMinusOp hχ hπ *
        Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R))
          (TensorProduct.comm k (Uq k q R) (Uq k q R) (Coalgebra.comul x)) =
      Algebra.TensorProduct.map π (AlgHom.id k (Uq k q R)) (Coalgebra.comul x) *
        lMinusOp hχ hπ := by
  have h := legRMatrix_mul_lift_comul hC hq (fun a b => (commute_leftLeg π b a).symm)
    (exists_isLegNilpotent hC hq π).choose_spec.2
    ((isLegDiagonal_torusFactor hχ hπ).symm (commute_leftLeg π)) x
  rw [lift_leftLeg_swap, lift_leftLeg_swap, TensorProduct.comm_comm] at h
  exact h

end laws

section natural

variable [Fintype I] [DecidableEq I] {V W X : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [Ring X] [Algebra k X]

/-- A linear map `f : V → W` that intertwines the actions on `V ⊗ X` and `W ⊗ X` of the
generators of two pairs of legs and of their diagonal factors intertwines their R-matrices. -/
theorem rTensor_comp_legEval_legRMatrix (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {ψ₁ ψ₂ : Uq k q R →ₐ[k] Module.End k V ⊗[k] X}
    {φ₁ φ₂ : Uq k q R →ₐ[k] Module.End k W ⊗[k] X}
    (hψ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (hφ : ∀ x y, Commute (φ₁ x) (φ₂ y)) {N : ℕ}
    (hN : IsLegNilpotent (ψ₁.prod φ₁) (ψ₂.prod φ₂) N) {D : Module.End k V ⊗[k] X}
    {D' : Module.End k W ⊗[k] X} (f : V →ₗ[k] W)
    (h₁ : ∀ i, f.rTensor X ∘ₗ legEval k V X (ψ₁ (E k q R i)) =
      legEval k W X (φ₁ (E k q R i)) ∘ₗ f.rTensor X)
    (h₂ : ∀ i, f.rTensor X ∘ₗ legEval k V X (ψ₂ (F k q R i)) =
      legEval k W X (φ₂ (F k q R i)) ∘ₗ f.rTensor X)
    (hD : f.rTensor X ∘ₗ legEval k V X D = legEval k W X D' ∘ₗ f.rTensor X) :
    f.rTensor X ∘ₗ legEval k V X (legRMatrix ψ₁ ψ₂ D) =
      legEval k W X (legRMatrix φ₁ φ₂ D') ∘ₗ f.rTensor X := by
  have hp : ∀ x y, Commute ((ψ₁.prod φ₁) x) ((ψ₂.prod φ₂) y) :=
    fun x y => Prod.ext (hψ x y) (hφ x y)
  have hR : legRMatrix (ψ₁.prod φ₁) (ψ₂.prod φ₂) (D, D') =
      (legRMatrix ψ₁ ψ₂ D, legRMatrix φ₁ φ₂ D') :=
    Prod.ext (map_legRMatrix hC hq hp hN (AlgHom.fst k _ _))
      (map_legRMatrix hC hq hp hN (AlgHom.snd k _ _))
  set Ψ : (Module.End k V ⊗[k] X) × (Module.End k W ⊗[k] X) →ₐ[k]
      Module.End k ((V ⊗[k] X) × (W ⊗[k] X)) :=
    (LinearMap.prodMapAlgHom k (V ⊗[k] X) (W ⊗[k] X)).comp
      (((legEval k V X).comp (AlgHom.fst k _ _)).prod
        ((legEval k W X).comp (AlgHom.snd k _ _))) with hΨ
  let Z : Module.End k ((V ⊗[k] X) × (W ⊗[k] X)) :=
    LinearMap.inr k _ _ ∘ₗ f.rTensor X ∘ₗ LinearMap.fst k _ _
  have hZ : ∀ a b, f.rTensor X ∘ₗ legEval k V X a = legEval k W X b ∘ₗ f.rTensor X →
      Commute Z (Ψ (a, b)) := fun a b hab => LinearMap.ext fun p => by
    simpa [Z, hΨ] using LinearMap.congr_fun hab p.1
  have h := commute_legRMatrix hC hq (ψ₁ := Ψ.comp (ψ₁.prod φ₁)) (ψ₂ := Ψ.comp (ψ₂.prod φ₂))
    (fun x y => (hp x y).map Ψ) (hN.map Ψ) (D := Ψ (D, D')) (z := Z)
    (fun i => hZ _ _ (h₁ i)) (fun i => hZ _ _ (h₂ i)) (hZ _ _ hD)
  rw [← map_legRMatrix hC hq hp hN Ψ, hR] at h
  refine LinearMap.ext fun a => ?_
  simpa [Z, hΨ] using congrArg Prod.snd (LinearMap.congr_fun h (a, 0))

omit [Fintype I] [DecidableEq I] in
/-- Intertwining of the actions on the tensors gives equality in `Hom(V, W) ⊗ X`. -/
theorem rTensor_llcomp_eq_lcomp [FiniteDimensional k V] {f : V →ₗ[k] W}
    {a : Module.End k V ⊗[k] X} {b : Module.End k W ⊗[k] X}
    (h : f.rTensor X ∘ₗ legEval k V X a = legEval k W X b ∘ₗ f.rTensor X) :
    (LinearMap.llcomp k V V W f).rTensor X a = (LinearMap.lcomp k W f).rTensor X b := by
  refine (rTensorHomEquivHomRTensor k V W X).injective (LinearMap.ext fun v => ?_)
  have hL : ∀ z : Module.End k V ⊗[k] X,
      rTensorHomEquivHomRTensor k V W X ((LinearMap.llcomp k V V W f).rTensor X z) v =
        f.rTensor X (legEval k V X z (v ⊗ₜ 1)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g c => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have hR : ∀ z : Module.End k W ⊗[k] X,
      rTensorHomEquivHomRTensor k V W X ((LinearMap.lcomp k W f).rTensor X z) v =
        legEval k W X z (f v ⊗ₜ 1) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g c => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [hL, hR]
  simpa using LinearMap.congr_fun h (v ⊗ₜ 1)

end natural

section naturalOp

variable [Fintype I] [DecidableEq I] [DecidableEq Λ] (hC : C.IsFiniteType)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hχ : IsTorusForm q R χ)
  {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k W] {σ : Uq k q R →ₐ[k] Module.End k V}
  {π : Uq k q R →ₐ[k] Module.End k W} (hσ : IsTypeOne χ σ) (hπ : IsTypeOne χ π) {f : V →ₗ[k] W}
  (hf : ∀ a, f ∘ₗ σ a = π a ∘ₗ f)
include hC hq hf

omit hC hq hχ [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] in
/-- An intertwiner intertwines the left legs. -/
private theorem rTensor_comp_leftLeg (a : Uq k q R) :
    f.rTensor (Uq k q R) ∘ₗ legEval k V (Uq k q R) (leftLeg σ a) =
      legEval k W (Uq k q R) (leftLeg π a) ∘ₗ f.rTensor (Uq k q R) :=
  TensorProduct.ext' fun v u => by
    have h : f (σ a v) = π a (f v) := LinearMap.congr_fun (hf a) v
    simp [h]

omit hC hq hχ hf [Fintype I] [DecidableEq I] [DecidableEq Λ] [FiniteDimensional k V]
  [FiniteDimensional k W] in
/-- Any linear map intertwines the right legs. -/
private theorem rTensor_comp_rightLeg (a : Uq k q R) :
    f.rTensor (Uq k q R) ∘ₗ legEval k V (Uq k q R) (Algebra.TensorProduct.includeRight a) =
      legEval k W (Uq k q R) (Algebra.TensorProduct.includeRight a) ∘ₗ
        f.rTensor (Uq k q R) :=
  TensorProduct.ext' fun v u => by simp

omit hC hq [Fintype I] [DecidableEq I] in
include hχ hσ hπ in
/-- An intertwiner intertwines the diagonal factors. -/
private theorem rTensor_comp_torusFactor :
    f.rTensor (Uq k q R) ∘ₗ legEval k V (Uq k q R) (torusFactor hχ hσ) =
      legEval k W (Uq k q R) (torusFactor hχ hπ) ∘ₗ f.rTensor (Uq k q R) := by
  refine TensorProduct.ext ((hσ.isInternal hχ).linearMap_ext fun x v hv => LinearMap.ext fun u => ?_)
  simp [torusFactor, legEval_torusElement hχ hσ _ hv,
    legEval_torusElement hχ hπ _ (map_mem_torusWeightSpace hf hv)]

omit hf [DecidableEq I] [DecidableEq Λ] in
/-- A common word bound for two modules makes the product legs nilpotent. -/
private theorem exists_isLegNilpotent_prod :
    ∃ N, IsLegNilpotent ((leftLeg σ).prod (leftLeg π))
        ((Algebra.TensorProduct.includeRight : Uq k q R →ₐ[k] _).prod
          Algebra.TensorProduct.includeRight) N ∧
      IsLegNilpotent ((Algebra.TensorProduct.includeRight : Uq k q R →ₐ[k] _).prod
          Algebra.TensorProduct.includeRight) ((leftLeg σ).prod (leftLeg π)) N := by
  obtain ⟨N₁, h₁⟩ := exists_word_bound hC hq σ
  obtain ⟨N₂, h₂⟩ := exists_word_bound hC hq π
  let incl : Module.End k V × Module.End k W →ₐ[k]
      (Module.End k V ⊗[k] Uq k q R) × (Module.End k W ⊗[k] Uq k q R) :=
    ((Algebra.TensorProduct.includeLeft (S := k)).comp (AlgHom.fst k _ _)).prod
      ((Algebra.TensorProduct.includeLeft (S := k)).comp (AlgHom.snd k _ _))
  refine ⟨max N₁ N₂, Or.inl fun w hw => ?_, Or.inr fun w hw => ?_⟩
  · have e := congrArg incl (Prod.ext (x := (w.map fun i => (σ.prod π) (E k q R i)).prod)
      (y := 0) ((map_list_prod (AlgHom.fst k _ _) _).trans
        (by rw [List.map_map]; exact (h₁ w (le_of_max_le_left hw)).1))
      ((map_list_prod (AlgHom.snd k _ _) _).trans
        (by rw [List.map_map]; exact (h₂ w (le_of_max_le_right hw)).1)))
    rw [map_list_prod, List.map_map, map_zero] at e
    exact e
  · have e := congrArg incl (Prod.ext (x := (w.map fun i => (σ.prod π) (F k q R i)).prod)
      (y := 0) ((map_list_prod (AlgHom.fst k _ _) _).trans
        (by rw [List.map_map]; exact (h₁ w (le_of_max_le_left hw)).2))
      ((map_list_prod (AlgHom.snd k _ _) _).trans
        (by rw [List.map_map]; exact (h₂ w (le_of_max_le_right hw)).2)))
    rw [map_list_prod, List.map_map, map_zero] at e
    exact e

/-- `L⁺` is natural. -/
theorem lPlusOp_natural :
    (LinearMap.llcomp k V V W f).rTensor (Uq k q R) (lPlusOp hχ hσ) =
      (LinearMap.lcomp k W f).rTensor (Uq k q R) (lPlusOp hχ hπ) := by
  obtain ⟨N, hN, -⟩ := exists_isLegNilpotent_prod hC hq (σ := σ) (π := π)
  exact rTensor_llcomp_eq_lcomp (rTensor_comp_legEval_legRMatrix hC hq (commute_leftLeg σ)
    (commute_leftLeg π) hN f (fun i => rTensor_comp_leftLeg hf _)
    (fun i => rTensor_comp_rightLeg _) (rTensor_comp_torusFactor hχ hσ hπ hf))

/-- `L⁻` is natural. -/
theorem lMinusOp_natural :
    (LinearMap.llcomp k V V W f).rTensor (Uq k q R) (lMinusOp hχ hσ) =
      (LinearMap.lcomp k W f).rTensor (Uq k q R) (lMinusOp hχ hπ) := by
  obtain ⟨N, -, hN⟩ := exists_isLegNilpotent_prod hC hq (σ := σ) (π := π)
  exact rTensor_llcomp_eq_lcomp (rTensor_comp_legEval_legRMatrix hC hq
    (fun x y => (commute_leftLeg σ y x).symm) (fun x y => (commute_leftLeg π y x).symm) hN f
    (fun i => rTensor_comp_rightLeg _) (fun i => rTensor_comp_leftLeg hf _)
    (rTensor_comp_torusFactor hχ hσ hπ hf))

end naturalOp

end Uq

end QuantumGroup
