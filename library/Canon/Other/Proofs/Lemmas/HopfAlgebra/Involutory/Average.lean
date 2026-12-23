import Canon.Other.Proofs.HopfAlgebra.Involutory
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Averaging over an involutory Hopf algebra

The theorem of Larson and Radford in the form needed for state sums: the character of the regular
representation of the dual of an involutory Hopf algebra is an integral with counit the dimension.
Averaging over it turns linear maps between representations into equivariant ones without changing
their traces against equivariant maps, so when the dimension is invertible the algebra is
semisimple and no non-zero equivariant map has all its traces zero.
-/

open Coalgebra HopfAlgebra TensorProduct

namespace Canon.InvolutoryHopf

noncomputable section

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

variable (k A) in
/-- The map `a ⊗ b ↦ S(b) a`. -/
def antipodeOpMul : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ (antipode k).lTensor A

@[simp]
theorem antipodeOpMul_tmul (a b : A) : antipodeOpMul k A (a ⊗ₜ b) = antipode k b * a := by
  simp [antipodeOpMul]

/-- For an involutory antipode, `Σ S(h'') h'` is the counit. -/
theorem antipodeOpMul_comul [IsInvolutoryHopf k A] (h : A) :
    antipodeOpMul k A (comul h) = counit (R := k) h • (1 : A) := by
  have key := congrArg (antipode k) (sum_antipode_mul_eq_smul (R := k) (ℛ k h))
  rw [map_sum, map_smul, antipode_one] at key
  rw [← key, ← (ℛ k h).eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [antipodeOpMul_tmul, antipode_mul_antidistrib, IsInvolutoryHopf.antipode_antipode]

omit [Field k] [Ring A] [HopfAlgebra k A] in
/-- The counit absorbs the second tensor factor of the comultiplication. -/
theorem sum_smul_counit {R B : Type*} [CommSemiring R] [AddCommMonoid B] [Module R B]
    [Coalgebra R B] (b : B) :
    ∑ i ∈ (ℛ R b).index, counit (R := R) ((ℛ R b).right i) • (ℛ R b).left i = b := by
  have := congrArg (TensorProduct.rid R B) (Coalgebra.lTensor_counit_comul (R := R) b)
  rw [← (ℛ R b).eq, map_sum, map_sum] at this
  simpa only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] using this

/-- The map `φ ↦ (a ↦ Σ φ(a') a'')`, transpose of the multiplication of the dual algebra. -/
def coregular : Module.Dual k A →ₗ[k] Module.End k A where
  toFun φ := (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ comul
  map_add' φ ψ := by simp [LinearMap.rTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c φ := by simp [LinearMap.rTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]

theorem coregular_apply (φ : Module.Dual k A) (a : A) :
    coregular φ a = TensorProduct.lid k A (φ.rTensor A (comul a)) :=
  rfl

/-- Composing a functional with a left multiplication conjugates its coregular map. -/
theorem coregular_comp_mulLeft [IsInvolutoryHopf k A] (φ : Module.Dual k A) (h : A) :
    coregular (φ ∘ₗ LinearMap.mulLeft k h) =
      ∑ i ∈ (ℛ k h).index, LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ coregular φ ∘ₗ
        LinearMap.mulLeft k ((ℛ k h).left i) := by
  refine LinearMap.ext fun a => ?_
  let P : A ⊗[k] A →ₗ[k] A :=
    (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ LinearMap.mulRight k (comul a)
  have hP : ∀ z, P z = TensorProduct.lid k A (φ.rTensor A (z * comul a)) := fun _ => rfl
  let K : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    TensorProduct.lift ((LinearMap.lcomp k A (antipodeOpMul k A)).comp
      ((TensorProduct.mk k A A).compr₂ P))
  have hK : ∀ (l : A) (z : A ⊗[k] A), K (l ⊗ₜ z) = P (l ⊗ₜ antipodeOpMul k A z) := fun _ _ => rfl
  have hK' : ∀ (x : A ⊗[k] A) (r : A),
      K (TensorProduct.assoc k A A A (x ⊗ₜ r)) = antipode k r * P x := fun x r => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy, mul_add]
    | tmul p q =>
      rw [TensorProduct.assoc_tmul, hK, antipodeOpMul_tmul, hP, hP]
      induction comul (R := k) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul b c => simp [mul_assoc]
  have hco := congrArg K (Coalgebra.coassoc_apply (R := k) h)
  rw [← (ℛ k h).eq] at hco
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hK', hK,
    antipodeOpMul_comul] at hco
  have hL : ∀ x : A, comul (R := k) (x * a) = comul x * comul a := fun x => Bialgebra.comul_mul x a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, coregular_apply,
    hL, ← hP, hco]
  rw [← map_sum, Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul
    (counit (R := k) ((ℛ k h).right i)) ((ℛ k h).left i) (1 : A)).symm,
    ← TensorProduct.sum_tmul]
  rw [sum_smul_counit h, hP]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul b c => simp

variable [FiniteDimensional k A]

variable (k A) in
/-- The element on which a functional takes the trace of its coregular map: the regular character
of the dual algebra. -/
def characterIntegral : A :=
  (Module.evalEquiv k A).symm (LinearMap.trace k A ∘ₗ coregular)

@[simp]
theorem apply_characterIntegral (φ : Module.Dual k A) :
    φ (characterIntegral k A) = LinearMap.trace k A (coregular φ) :=
  Module.apply_evalEquiv_symm_apply _ _ _ _

/-- The character integral is a left integral. -/
theorem mul_characterIntegral [IsInvolutoryHopf k A] (h : A) :
    h * characterIntegral k A = counit (R := k) h • characterIntegral k A := by
  refine (Module.evalEquiv k A).injective (LinearMap.ext fun φ => ?_)
  change (φ ∘ₗ LinearMap.mulLeft k h) (characterIntegral k A) = _
  rw [apply_characterIntegral, Module.evalEquiv_apply, Module.Dual.eval_apply, map_smul,
    apply_characterIntegral, coregular_comp_mulLeft, map_sum]
  have : ∀ i ∈ (ℛ k h).index, LinearMap.trace k A
      (LinearMap.mulLeft k (antipode k ((ℛ k h).right i)) ∘ₗ coregular φ ∘ₗ
        LinearMap.mulLeft k ((ℛ k h).left i)) =
      LinearMap.trace k A (coregular φ ∘ₗ
        LinearMap.mulLeft k ((ℛ k h).left i * antipode k ((ℛ k h).right i))) := fun i _ => by
    rw [LinearMap.mulLeft_mul, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  rw [Finset.sum_congr rfl this, ← map_sum]
  have hsum : ∑ i ∈ (ℛ k h).index, coregular φ ∘ₗ
      LinearMap.mulLeft k ((ℛ k h).left i * antipode k ((ℛ k h).right i)) =
      counit (R := k) h • coregular φ := LinearMap.ext fun a => by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← map_sum, ← Finset.sum_mul, sum_mul_antipode_eq_smul, smul_mul_assoc, one_mul, map_smul]
    rfl
  rw [hsum, map_smul]

/-- Its counit is the dimension. -/
@[simp]
theorem counit_characterIntegral :
    counit (R := k) (characterIntegral k A) = (Module.finrank k A : k) := by
  rw [apply_characterIntegral]
  have : coregular (k := k) (A := A) counit = LinearMap.id := LinearMap.ext fun a => by
    rw [coregular_apply, rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, LinearMap.id_apply]
  rw [this, LinearMap.trace_id]

section Average

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)

/-- The average of a linear map between two representations over the character integral. -/
def average (g : V →ₗ[k] W) : V →ₗ[k] W :=
  (Module.finrank k A : k)⁻¹ • twist ρ σ g (comul (characterIntegral k A))
where
  /-- The map `a ⊗ b ↦ σ(a) g ρ(S b)`. -/
  twist (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) (g : V →ₗ[k] W) :
      A ⊗[k] A →ₗ[k] V →ₗ[k] W :=
    TensorProduct.lift ((LinearMap.llcomp k V W W ∘ₗ σ.toLinearMap).compl₂
      (LinearMap.llcomp k V V W g ∘ₗ ρ.toLinearMap ∘ₗ antipode k))

omit [FiniteDimensional k A] in
@[simp]
theorem twist_tmul (g : V →ₗ[k] W) (a b : A) :
    average.twist ρ σ g (a ⊗ₜ b) = σ a ∘ₗ g ∘ₗ ρ (antipode k b) :=
  rfl

omit [FiniteDimensional k A] in
theorem twist_mul (g : V →ₗ[k] W) (a b : A) (z : A ⊗[k] A) :
    average.twist ρ σ g ((a ⊗ₜ b) * z) =
      σ a ∘ₗ average.twist ρ σ g z ∘ₗ ρ (antipode k b) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy, LinearMap.add_comp, LinearMap.comp_add]
  | tmul c d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, twist_tmul, twist_tmul, antipode_mul_antidistrib,
      map_mul, map_mul]
    rfl

/-- The average commutes with the two actions. -/
theorem average_comm [IsInvolutoryHopf k A] (g : V →ₗ[k] W) (h : A) :
    σ h ∘ₗ average ρ σ g = average ρ σ g ∘ₗ ρ h := by
  let Λ := characterIntegral k A
  let P := average.twist ρ σ g (comul Λ)
  let G : A ⊗[k] (A ⊗[k] A) →ₗ[k] V →ₗ[k] W :=
    TensorProduct.lift ((LinearMap.llcomp k V W W ∘ₗ σ.toLinearMap).compl₂
      (LinearMap.llcomp k V V W P ∘ₗ ρ.toLinearMap ∘ₗ
        (LinearMap.mul' k A ∘ₗ (antipode k).rTensor A)))
  have hG : ∀ (l : A) (z : A ⊗[k] A), G (l ⊗ₜ z) =
      σ l ∘ₗ P ∘ₗ ρ (LinearMap.mul' k A ((antipode k).rTensor A z)) := fun _ _ => rfl
  have hG' : ∀ (x : A ⊗[k] A) (r : A),
      G (TensorProduct.assoc k A A A (x ⊗ₜ r)) = average.twist ρ σ g (x * comul Λ) ∘ₗ ρ r :=
    fun x r => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy, LinearMap.add_comp]
      | tmul p q =>
        rw [TensorProduct.assoc_tmul, hG, twist_mul]
        simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul, P]
        rfl
  have hco := congrArg G (Coalgebra.coassoc_apply (R := k) h)
  rw [← (ℛ k h).eq] at hco
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hG', hG,
    mul_antipode_rTensor_comul_apply, ← Bialgebra.comul_mul, Λ, mul_characterIntegral, map_smul,
    AlgHom.commutes] at hco
  have h1 : ∑ i ∈ (ℛ k h).index, (counit (R := k) ((ℛ k h).left i) • P) ∘ₗ ρ ((ℛ k h).right i) =
      P ∘ₗ ρ h := by
    conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ k h)]
    exact LinearMap.ext fun v => by simp
  have h2 : ∑ i ∈ (ℛ k h).index, σ ((ℛ k h).left i) ∘ₗ P ∘ₗ
      algebraMap k (Module.End k V) (counit (R := k) ((ℛ k h).right i)) = σ h ∘ₗ P := by
    conv_rhs => rw [← sum_smul_counit (R := k) h]
    exact LinearMap.ext fun v => by simp [Algebra.algebraMap_eq_smul_one]
  change σ h ∘ₗ ((Module.finrank k A : k)⁻¹ • P) = ((Module.finrank k A : k)⁻¹ • P) ∘ₗ ρ h
  rw [LinearMap.comp_smul, LinearMap.smul_comp, ← h1, ← h2, hco]

omit [FiniteDimensional k A] in
theorem twist_comp {U : Type*} [AddCommGroup U] [Module k U] (τ : A →ₐ[k] Module.End k U)
    (g : V →ₗ[k] W) (ι : U →ₗ[k] V) (hι : ∀ a, ρ a ∘ₗ ι = ι ∘ₗ τ a) (z : A ⊗[k] A) :
    average.twist ρ σ g z ∘ₗ ι = average.twist τ σ (g ∘ₗ ι) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]
  | tmul a b => simp only [twist_tmul, LinearMap.comp_assoc, hι]

/-- Averaging commutes with restriction along an equivariant map. -/
theorem average_comp {U : Type*} [AddCommGroup U] [Module k U] (τ : A →ₐ[k] Module.End k U)
    (g : V →ₗ[k] W) (ι : U →ₗ[k] V) (hι : ∀ a, ρ a ∘ₗ ι = ι ∘ₗ τ a) :
    average ρ σ g ∘ₗ ι = average τ σ (g ∘ₗ ι) := by
  rw [average, average, LinearMap.smul_comp, twist_comp ρ σ τ g ι hι]

variable [NeZero (Module.finrank k A : k)]

/-- An equivariant map is its own average. -/
theorem average_eq_self (g : V →ₗ[k] W) (hg : ∀ a, σ a ∘ₗ g = g ∘ₗ ρ a) :
    average ρ σ g = g := by
  have h : ∀ z : A ⊗[k] A, average.twist ρ σ g z =
      g ∘ₗ ρ (LinearMap.mul' k A ((antipode k).lTensor A z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, hx, hy]
    | tmul a b =>
      rw [twist_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul,
        ← LinearMap.comp_assoc, hg]
      rfl
  rw [average, h, mul_antipode_lTensor_comul_apply, AlgHom.commutes, counit_characterIntegral,
    Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, LinearMap.comp_smul, LinearMap.comp_id,
    inv_smul_smul₀ (NeZero.ne _)]

/-- Averaging keeps the trace against an equivariant map. -/
theorem trace_comp_average [IsInvolutoryHopf k A] [FiniteDimensional k V] [FiniteDimensional k W]
    (f : W →ₗ[k] V) (hf : ∀ a, f ∘ₗ σ a = ρ a ∘ₗ f) (g : V →ₗ[k] W) :
    LinearMap.trace k V (f ∘ₗ average ρ σ g) = LinearMap.trace k V (f ∘ₗ g) := by
  have h : ∀ z : A ⊗[k] A, LinearMap.trace k V (f ∘ₗ average.twist ρ σ g z) =
      LinearMap.trace k V (ρ (antipodeOpMul k A z) ∘ₗ f ∘ₗ g) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | tmul a b =>
      rw [twist_tmul, antipodeOpMul_tmul, map_mul, ← LinearMap.comp_assoc, hf,
        ← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
      rfl
  rw [average, LinearMap.comp_smul, map_smul, h, antipodeOpMul_comul, map_smul, map_one,
    counit_characterIntegral, Module.End.one_eq_id, LinearMap.smul_comp, LinearMap.id_comp,
    map_smul, inv_smul_smul₀ (NeZero.ne _)]

/-- A non-zero equivariant map has trace one against some equivariant map. -/
theorem exists_trace_comp_eq_one [IsInvolutoryHopf k A] [FiniteDimensional k V]
    [FiniteDimensional k W] (f : W →ₗ[k] V) (hf : ∀ a, f ∘ₗ σ a = ρ a ∘ₗ f) (hne : f ≠ 0) :
    ∃ g : V →ₗ[k] W, (∀ a, σ a ∘ₗ g = g ∘ₗ ρ a) ∧ LinearMap.trace k V (f ∘ₗ g) = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hw
  let g : V →ₗ[k] W := ((φ (f w))⁻¹ • φ).smulRight w
  refine ⟨average ρ σ g, average_comm ρ σ g, ?_⟩
  rw [trace_comp_average ρ σ f hf,
    show f ∘ₗ g = ((φ (f w))⁻¹ • φ).smulRight (f w) from LinearMap.ext fun v => by simp [g],
    LinearMap.trace_smulRight]
  simp [inv_mul_cancel₀ hφ]

end Average

/-- An involutory Hopf algebra of invertible dimension is semisimple. -/
theorem isSemisimpleModule [IsInvolutoryHopf k A] [NeZero (Module.finrank k A : k)]
    {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] :
    IsSemisimpleModule A M := by
  refine { exists_isCompl := fun N => ?_ }
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (N.subtype.restrictScalars k) (LinearMap.ker_eq_bot_of_injective Subtype.val_injective)
  let ρ := Algebra.lsmul k k (A := A) M
  let σ := Algebra.lsmul k k (A := A) N
  have hι : ∀ a, ρ a ∘ₗ N.subtype.restrictScalars k = N.subtype.restrictScalars k ∘ₗ σ a :=
    fun a => LinearMap.ext fun _ => rfl
  have hcomm := average_comm ρ σ g
  let p : M →ₗ[A] N :=
    { toFun := average ρ σ g
      map_add' := map_add _
      map_smul' := fun a x => (LinearMap.congr_fun (hcomm a) x).symm }
  refine ⟨LinearMap.ker p, LinearMap.isCompl_of_proj fun x => ?_⟩
  have := LinearMap.congr_fun (average_comp ρ σ σ g _ hι) x
  rw [hg, average_eq_self σ σ _ fun a => by rw [LinearMap.comp_id, LinearMap.id_comp]] at this
  exact this

/-- As a ring, it is semisimple. -/
theorem isSemisimpleRing [IsInvolutoryHopf k A] [NeZero (Module.finrank k A : k)] :
    IsSemisimpleRing A :=
  isSemisimpleModule (k := k) (M := A)

end

end Canon.InvolutoryHopf
