/-
The moment ideal lies in the ideal of the counit of half of the loops.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Counit
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Invertible
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation

/-!
# The moment ideal is proper

Suppose that `R₂₁ R` sends the coevaluation `η` of each object `V` to `θ⁻² η`, with `θ⁻²` on `V`,
as in a ribbon category.  Modulo the left ideal `J` of the loops `a i` at the counit the relation
of a handle says `A R B_* ≡ R B_* R₂₁ R`, next to `η` this is `A B⁻¹ ≡ θ⁻² B⁻¹`, and so the factor
`θ⁻² B A⁻¹ B⁻¹ A` of each handle in the boundary matrix is `1` modulo `J`: the moment ideal lies
in `J`, so it is proper and the quantised character variety is not zero.

* `ShortProofs.CharacterVariety.Vacuum.IsDoubleBraidingTwist`: the supposition.
* `ShortProofs.CharacterVariety.Vacuum.momentIdeal_le_counitIdeal`: the inclusion.
* `ShortProofs.CharacterVariety.Vacuum.nontrivial_quantumCharacterVariety`: `A_S` is not zero.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators (positiveLoops)
open ShortProofs.CharacterVariety.Model (dualObj)

noncomputable section

-- the ring structures of the matrices agree only after unfolding that of the moduli algebra
set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.CharacterVariety.Vacuum

/-- The matrices all of whose entries lie in a left ideal form a left ideal that is stable under
constants on the right. -/
theorem entriesOf_mul_const_mem {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (J : Ideal A) {M : Module.End ℂ V ⊗[ℂ] A} (hM : ∀ ξ, entriesOf M ξ ∈ J) (c : Module.End ℂ V)
    (ξ : Module.Dual ℂ (Module.End ℂ V)) : entriesOf (M * c ⊗ₜ[ℂ] (1 : A)) ξ ∈ J := by
  have h : ∀ M : Module.End ℂ V ⊗[ℂ] A, entriesOf (M * c ⊗ₜ[ℂ] (1 : A)) ξ =
      entriesOf M (ξ ∘ₗ LinearMap.mulRight ℂ c) := fun M => by
    induction M using TensorProduct.induction_on with
    | zero => simp
    | tmul f b => simp [entriesOf_tmul]
    | add s t hs ht => simp only [add_mul, map_add, LinearMap.add_apply, hs, ht]
  rw [h]
  exact hM _

theorem prod_ofFn_sub_one_mem {A V : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    (J : Ideal A) {n : ℕ} (f : Fin n → Module.End ℂ V ⊗[ℂ] A)
    (hf : ∀ i ξ, entriesOf (f i - 1) ξ ∈ J) (ξ : Module.Dual ℂ (Module.End ℂ V)) :
    entriesOf ((List.ofFn f).prod - 1) ξ ∈ J := by
  induction n generalizing ξ with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons,
      show f 0 * (List.ofFn fun i => f i.succ).prod - 1 =
        f 0 * ((List.ofFn fun i => f i.succ).prod - 1) + (f 0 - 1) by
          rw [mul_sub, mul_one]; abel, map_add, LinearMap.add_apply]
    exact add_mem (entriesOf_mul_mem J _ (ih _ fun i => hf i.succ) ξ) (hf 0 ξ)

/-- The algebra of the rearrangement: if `t` commutes with `B` and `A'`, then
`t B A' C A - 1 = t B A' C (A - 1) + B A' (t C - A C)`. -/
theorem handle_sub_one {S : Type*} [Ring S] {t B A' C A : S} (hA : A' * A = 1) (hB : B * C = 1)
    (hc : Commute t (B * A')) :
    t * B * A' * C * A - 1 = t * B * A' * C * (A - 1) + B * A' * (t * C - A * C) := by
  have e : B * A' * (t * C) = t * B * A' * C := by
    rw [← mul_assoc, ← hc.eq]
    simp only [mul_assoc]
  have e' : B * A' * (A * C) = 1 := by
    rw [mul_assoc, ← mul_assoc A', hA, one_mul, hB]
  rw [mul_sub, mul_sub, mul_one, e, e']
  abel

theorem mul_sub_eq {S : Type*} [Ring S] (a x c : S) :
    a * x * c - a * c = a * (x - 1) * c := by
  rw [mul_sub, sub_mul, mul_one]

/-- A constant on the right of a matrix moves the vector at which it is evaluated. -/
theorem applyVec_mul_const {A M : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup M] [Module ℂ M]
    (η : M) (c : Module.End ℂ M) (Z : Module.End ℂ M ⊗[ℂ] A) :
    QuantumDModule.applyVec η (Z * c ⊗ₜ[ℂ] (1 : A)) = QuantumDModule.applyVec (c η) Z := by
  induction Z using TensorProduct.induction_on with
  | zero => simp
  | tmul f b => simp [QuantumDModule.applyVec, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The double braiding at the coevaluation of each object is the inverse square of the twist. -/
def IsDoubleBraidingTwist (D : RibbonDatum G ℂ q) : Prop :=
  ∀ V : FreeLusztigRep G ℂ q, haveI : Module.Finite ℂ V.obj.V := V.property.1
    rMatrixOp D V (dualObj V) (rMatrix D V (dualObj V) (coevaluation ℂ V.obj.V 1)) =
      (twistSqInv D V).rTensor (Module.Dual ℂ V.obj.V) (coevaluation ℂ V.obj.V 1)

variable {D : RibbonDatum G ℂ q} {g : ℕ}

/-- An endomorphism in `Rep_q(G)` commutes with the matrices of the loops. -/
theorem commute_twist_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    Commute (twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) (loopMatrix D g l V) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  have h := intertwines_loopMatrix (D := D) l f
  have h1 : ∀ X : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g,
      afterMap (moduliAlgebra D g) f.hom.1 X = f.hom.1 ⊗ₜ[ℂ] 1 * X ∧
        beforeMap (moduliAlgebra D g) f.hom.1 X = X * f.hom.1 ⊗ₜ[ℂ] 1 := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [Algebra.TensorProduct.tmul_mul_tmul, Module.End.mul_eq_comp]
    | add x y hx hy => simp only [map_add, mul_add, add_mul, hx.1, hx.2, hy.1, hy.2, and_self]
  rw [← hf]
  exact ((h1 _).1.symm.trans (h.trans (h1 _).2))

/-- Next to the coevaluation a matrix that commutes with `θ⁻²` on the first factor takes the
double braiding to `θ⁻²`. -/
theorem coevContract_mul_double (hθ : IsDoubleBraidingTwist D) (V : FreeLusztigRep G ℂ q)
    (Y : Module.End ℂ (V.obj.V ⊗[ℂ] (dualObj V).obj.V) ⊗[ℂ] moduliAlgebra D g)
    (hY : Commute (leftFactor (dualObj V).obj.V (twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)))
      Y) :
    (QuantumDModule.coevContract ℂ V.obj.V).rTensor (moduliAlgebra D g)
        (Y * rMatrixOp D V (dualObj V) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) *
          rMatrix D V (dualObj V) ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) =
      twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g) *
        (QuantumDModule.coevContract ℂ V.obj.V).rTensor (moduliAlgebra D g) Y := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let η : V.obj.V ⊗[ℂ] (dualObj V).obj.V := coevaluation ℂ V.obj.V 1
  have key : QuantumDModule.applyVec η
      (Y * rMatrixOp D V (dualObj V) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) *
        rMatrix D V (dualObj V) ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) =
      QuantumDModule.applyVec η
        (leftFactor (dualObj V).obj.V (twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) * Y) := by
    rw [hY.eq, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      show leftFactor (dualObj V).obj.V (twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) =
        (twistSqInv D V).rTensor (dualObj V).obj.V ⊗ₜ[ℂ] (1 : moduliAlgebra D g) from rfl,
      applyVec_mul_const, applyVec_mul_const]
    exact congrArg (fun v => QuantumDModule.applyVec v Y) (hθ V)
  refine Eq.trans ?_ (QuantumDModule.coevContract_rTensor_firstLeg_mul _ _)
  simp only [QuantumDModule.coevContract, LinearMap.rTensor_comp, LinearMap.comp_apply]
  exact congrArg _ key

/-- `θ⁻²` on the first factor commutes with `R B₂`. -/
theorem commute_twist_pushed (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    Commute (leftFactor (dualObj V).obj.V (twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)))
      (rMatrix D V (dualObj V) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) *
        rightFactor V.obj.V (loopMatrix D g (.b i) (dualObj V))) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  have hn := rMatrix_natural (D := D) f (𝟙 (dualObj V))
  rw [hf] at hn
  refine Commute.mul_right ?_ ?_
  · simp only [Commute, SemiconjBy, leftFactor, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg (· ⊗ₜ[ℂ] _) hn
  · generalize loopMatrix D g (.b i) (dualObj V) = X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      simp only [Commute, SemiconjBy, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[ℂ] a) (TensorProduct.ext' fun _ _ => rfl)
    | add x y hx hy => rw [map_add]; exact hx.add_right hy

/-- The relation of fusion, solved for the matrix of the tensor product. -/
theorem leftFactor_mul_rMatrix_mul {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (V W : FreeLusztigRep G ℂ q) : leftFactor W.obj.V (loopMatrix D g l V) *
      (rMatrix D V W ⊗ₜ[ℂ] 1 * rightFactor V.obj.V (loopMatrix D g l W)) =
        rMatrix D V W ⊗ₜ[ℂ] 1 *
          (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
            loopMatrix D g l (ModuliGenerators.tensorObj V W)) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Finite ℂ W.obj.V := W.property.1
  rw [loopMatrix_fusion hl V W]
  simp only [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    Ring.mul_inverse_cancel _ (isUnit_rMatrix D V W), ← Algebra.TensorProduct.one_def, one_mul]

/-- Next to the coevaluation a loop on the dual object is the inverse loop. -/
theorem coevContract_rMatrix_mul {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    (V : FreeLusztigRep G ℂ q) :
    (QuantumDModule.coevContract ℂ V.obj.V).rTensor (moduliAlgebra D g)
        (rMatrix D V (dualObj V) ⊗ₜ[ℂ] 1 *
          rightFactor V.obj.V (loopMatrix D g l (dualObj V))) =
      loopMatrix D g l.inv V *
        QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V (dualObj V)) ⊗ₜ[ℂ] 1 := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  let W := dualObj V
  let η := coevaluation ℂ V.obj.V 1
  let B := loopMatrix D g l V
  let sR : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g := rMatrix D V W ⊗ₜ[ℂ] 1
  let X : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
    loopMatrix D g l (ModuliGenerators.tensorObj V W)
  let Y := sR * rightFactor V.obj.V (loopMatrix D g l W)
  let K := (QuantumDModule.coevContract ℂ V.obj.V).rTensor (moduliAlgebra D g)
  have hX : QuantumDModule.applyVec η X = η ⊗ₜ[ℂ] (1 : moduliAlgebra D g) := by
    have hη := intertwines_loopMatrix (D := D) (g := g) l
      (η_ V (dualObj V) : 𝟙_ (FreeLusztigRep G ℂ q) ⟶ V ⊗ dualObj V)
    rw [show loopMatrix D g l (𝟙_ (FreeLusztigRep G ℂ q)) = 1 from
      loopMatrix_trivialFree _] at hη
    simp only [η, ← Model.coevaluation_one V]
    refine (Model.rTensor_applyₗ_beforeMap _ _ _).symm.trans ((congrArg _ hη.symm).trans ?_)
    rw [Algebra.TensorProduct.one_def, afterMap_tmul]
    rfl
  have hR : QuantumDModule.applyVec η (sR * X) = QuantumDModule.applyVec η sR := by
    refine (Model.applyVec_sc_mul _ _ _ _).trans ((congrArg _ hX).trans ?_)
    simp [sR, QuantumDModule.applyVec]
  have hu : B * K Y = QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V W) ⊗ₜ[ℂ] 1 := by
    refine (QuantumDModule.coevContract_rTensor_firstLeg_mul B Y).symm.trans ?_
    refine (congrArg K (leftFactor_mul_rMatrix_mul hl V W)).trans ?_
    simp only [K, QuantumDModule.coevContract, LinearMap.rTensor_comp, LinearMap.comp_apply]
    exact congrArg _ hR
  have h : loopMatrix D g l.inv V * B = 1 := loopMatrix_inv_mul_loopMatrix (D := D) l V
  calc K Y = loopMatrix D g l.inv V * B * K Y := by rw [h, one_mul]
    _ = _ := by rw [mul_assoc, hu]

/-- Modulo `J`, `A B⁻¹ ≡ θ⁻² B⁻¹` in each handle. -/
theorem loop_mul_inv_sub_mem (hθ : IsDoubleBraidingTwist D) (i : Fin g)
    (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (loopMatrix D g (.a i) V * loopMatrix D g (.bInv i) V -
      twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g) * loopMatrix D g (.bInv i) V) ξ ∈
        counitIdeal D g := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  set J := counitIdeal D g
  let W := dualObj V
  have : Module.Finite ℂ W.obj.V := W.property.1
  let A := loopMatrix D g (.a i) V
  let t := twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)
  let sR : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
    rMatrix D V W ⊗ₜ[ℂ] 1
  let sO : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
    rMatrixOp D V W ⊗ₜ[ℂ] 1
  let Y : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
    sR * rightFactor V.obj.V (loopMatrix D g (.b i) W)
  let K : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g →ₗ[ℂ]
      Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g :=
    (QuantumDModule.coevContract ℂ V.obj.V).rTensor (moduliAlgebra D g)
  have hK : K (leftFactor W.obj.V A * Y) = A * K Y :=
    QuantumDModule.coevContract_rTensor_firstLeg_mul A Y
  obtain ⟨u', hu'⟩ : ∃ u', QuantumDModule.coevContract ℂ V.obj.V (rMatrix D V W) * u' = 1 :=
    (Model.isUnit_coevContract (isRMatrixFamily_rFamily D) V).exists_right_inv
  have hB' : K Y * u' ⊗ₜ[ℂ] (1 : moduliAlgebra D g) = loopMatrix D g (.bInv i) V := by
    rw [show K Y = _ from coevContract_rMatrix_mul (l := .b i) ⟨i, .inr rfl⟩ V, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, hu', mul_one, ← Algebra.TensorProduct.one_def, mul_one]
    rfl
  have key := map_mk_eq (E := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
    fun ξ => ModuliGenerators.Relator.handle (D := D) i V W ξ
  simp only [map_mul, map_mk_const, map_leftFactor, map_rightFactor] at key
  have key' : leftFactor W.obj.V A * Y = Y * sO * leftFactor W.obj.V A * sR := by
    rw [← mul_assoc]; exact key
  have hE : ∀ ξ, entriesOf (leftFactor W.obj.V A * Y - Y * sO * sR) ξ ∈ J := fun ξ => by
    rw [key', show Y * sO * leftFactor W.obj.V A * sR - Y * sO * sR =
      Y * sO * leftFactor W.obj.V (A - 1) * sR by
        rw [leftFactor_sub_one]
        exact mul_sub_eq (S := Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)
          (Y * sO) (leftFactor W.obj.V A) sR]
    refine entriesOf_mul_const_mem J (entriesOf_mul_mem J _ fun ζ => ?_) _ ξ
    obtain ⟨ζ', hζ'⟩ := entrySpan_leftFactor_le (A - 1) (LinearMap.mem_range_self _ ζ)
    exact hζ' ▸ Ideal.subset_span ⟨i, V, ζ', rfl⟩
  have hKY : K (Y * sO * sR) = t * K Y :=
    coevContract_mul_double hθ V Y (commute_twist_pushed i V)
  have hAC : ∀ ξ, entriesOf (A * K Y - t * K Y) ξ ∈ J := fun ξ => by
    rw [← hKY, ← hK, ← map_sub]
    have := entriesOf_map_left (QuantumDModule.coevContract ℂ V.obj.V)
      (leftFactor W.obj.V A * Y - Y * sO * sR) ξ
    exact this.symm ▸ hE _
  have h := entriesOf_mul_const_mem J hAC u' ξ
  rwa [sub_mul, mul_assoc, mul_assoc, hB'] at h

/-- **The factor of a handle in the boundary matrix is `1` modulo `J`.** -/
theorem handleMatrix_sub_one_mem (hθ : IsDoubleBraidingTwist D) (i : Fin g)
    (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (handleMatrix D g i V - 1) ξ ∈ counitIdeal D g := by
  rw [handleMatrix, handle_sub_one (S := Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)
    (A' := loopMatrix D g (.aInv i) V) (C := loopMatrix D g (.bInv i) V)
    (loopMatrix_inv_mul_loopMatrix (D := D) (.a i) V)
    (loopMatrix_mul_loopMatrix_inv (D := D) (.b i) V)
    ((commute_twist_loopMatrix (.b i) V).mul_right (commute_twist_loopMatrix (.aInv i) V)),
    map_add, LinearMap.add_apply]
  refine add_mem
    (entriesOf_mul_mem (counitIdeal D g) _ (fun ζ => Ideal.subset_span ⟨i, V, ζ, rfl⟩) ξ)
    (entriesOf_mul_mem _ _ (fun ζ => ?_) ξ)
  rw [← neg_sub, map_neg, LinearMap.neg_apply]
  exact neg_mem (loop_mul_inv_sub_mem hθ i V ζ)

/-- **The moment ideal lies in the ideal of the loops `a i` at the counit.** -/
theorem momentIdeal_le_counitIdeal (hθ : IsDoubleBraidingTwist D) :
    momentIdeal D g ≤ counitIdeal D g := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨V, ξ, rfl⟩
  exact prod_ofFn_sub_one_mem _ _ (fun i ζ => handleMatrix_sub_one_mem hθ i V ζ) ξ

/-- **The quantised character variety is not zero.** -/
theorem nontrivial_quantumCharacterVariety (hθ : IsDoubleBraidingTwist D) :
    Nontrivial (quantumCharacterVariety D g) :=
  ⟨1, 0, fun h => counitIdeal_ne_top ((Ideal.eq_top_iff_one _).2
    (momentIdeal_le_counitIdeal hθ ((Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val h))))⟩

end ShortProofs.CharacterVariety.Vacuum

end
