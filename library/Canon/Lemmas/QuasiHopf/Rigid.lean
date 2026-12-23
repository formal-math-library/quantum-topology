/-
Duals of finite-dimensional representations of a quasi-Hopf algebra.
-/
import Canon.Lemmas.QuasiHopf.Monoidal
import Canon.Lemmas.Hopf.RepCoevaluation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of representations of a quasi-Hopf algebra

For a quasi-bialgebra `Q` on `H` with an antipode `(S, α, β)` and a finite-dimensional
representation `ρ` of `H` on `V`:

* `Hopf.antiDualRep S ρ`: the action of `H` on the dual space `V*` through an
  anti-multiplicative map `S`, with `h` acting by the transpose of `ρ (S h)`;
* `Hopf.QuasiBialgebra.isRepHom_contractLeftEnd`: the evaluation `V* ⊗ V → k`,
  `φ ⊗ v ↦ φ (α v)`, is a homomorphism of representations;
* `Hopf.QuasiBialgebra.isRepHom_coevaluationEnd`: the coevaluation `k → V ⊗ V*`,
  `1 ↦ ∑ β vᵢ ⊗ vᵢ*`, is a homomorphism of representations;
* `Hopf.QuasiBialgebra.zigzag_right`, `Hopf.QuasiBialgebra.zigzag_left`: the two zigzag
  composites, with an arbitrary element of `H ⊗ H ⊗ H` acting in the middle, are the actions
  of `∑ z¹ β S(z²) α z³` on `V` and of `∑ S(z¹) α z² β S(z³)` on `V*`;
* `Hopf.QuasiBialgebra.Rep.rightRigidCategory`: every representation has a right dual;
* `Hopf.QuasiBialgebra.Rep.nonempty_rigidCategory`: for a quasi-Hopf algebra, whose
  antipode is bijective, the category of finite-dimensional representations is rigid.
-/

open TensorProduct

namespace Hopf

section Insert

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The evaluation `V* ⊗ V → k` with an endomorphism inserted: `φ ⊗ v ↦ φ (a v)`. -/
noncomputable def contractLeftEnd (a : Module.End k V) : Module.Dual k V ⊗[k] V →ₗ[k] k :=
  contractLeft k V ∘ₗ TensorProduct.map LinearMap.id a

/-- The value of the evaluation with an endomorphism inserted. -/
@[simp]
theorem contractLeftEnd_tmul (a : Module.End k V) (φ : Module.Dual k V) (v : V) :
    contractLeftEnd a (φ ⊗ₜ[k] v) = φ (a v) := rfl

/-- The coevaluation `k → V ⊗ V*` with an endomorphism inserted: `1 ↦ ∑ b vᵢ ⊗ vᵢ*`. -/
noncomputable def coevaluationEnd [FiniteDimensional k V] (b : Module.End k V) :
    k →ₗ[k] V ⊗[k] Module.Dual k V :=
  TensorProduct.map b LinearMap.id ∘ₗ coevaluation k V

/-- The coevaluation with `b` inserted corresponds to the endomorphism `c • b`. -/
theorem tensorDualToEnd_coevaluationEnd [FiniteDimensional k V] (b : Module.End k V) (c : k) :
    LinearMap.tensorDualToEnd k V (coevaluationEnd b c) = c • b := by
  have h := LinearMap.tensorDualToEnd_map b LinearMap.id (coevaluation k V 1)
  rw [LinearMap.tensorDualToEnd_coevaluation] at h
  have h2 : coevaluationEnd b c = c • TensorProduct.map b
      (Module.Dual.transpose (R := k) LinearMap.id) (coevaluation k V 1) := by
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    rfl
  rw [h2, map_smul, h]
  rfl

/-- Sliding endomorphisms through the first zigzag of a vector space: the composite
`V → (V ⊗ V*) ⊗ V → V ⊗ (V* ⊗ V) → V` with endomorphisms `a`, `b` inserted on `V`, the
transpose of `s` on `V*`, and `e`, `d` in the coevaluation and the evaluation, is
`a ∘ e ∘ s ∘ d ∘ b`. -/
theorem map_contractLeftEnd_assoc_coevaluationEnd [FiniteDimensional k V]
    (a s b d e : Module.End k V) (c : k) (v : V) :
    TensorProduct.map LinearMap.id (contractLeftEnd d)
        (TensorProduct.assoc k V (Module.Dual k V) V
          (TensorProduct.map (TensorProduct.map a (Module.Dual.transpose (R := k) s)) b
            (coevaluationEnd e c ⊗ₜ[k] v))) =
      (c • a (e (s (d (b v))))) ⊗ₜ[k] (1 : k) := by
  have h1 : ∀ (t : V ⊗[k] Module.Dual k V) (w : V),
      TensorProduct.map LinearMap.id (contractLeftEnd d)
        (TensorProduct.assoc k V (Module.Dual k V) V
          (TensorProduct.map (TensorProduct.map a (Module.Dual.transpose (R := k) s)) b
            (TensorProduct.map e LinearMap.id t ⊗ₜ[k] w))) =
      TensorProduct.map (a ∘ₗ e) LinearMap.id
        (TensorProduct.map LinearMap.id (contractLeft k V)
          (TensorProduct.assoc k V (Module.Dual k V) V (t ⊗ₜ[k] s (d (b w))))) := by
    intro t w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u φ => simp [Module.Dual.transpose_apply]
    | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  have h2 := LinearMap.congr_fun (contractLeft_assoc_coevaluation' k V) (c ⊗ₜ[k] s (d (b v)))
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul] at h2
  rw [show coevaluationEnd e c = TensorProduct.map e LinearMap.id (coevaluation k V c) from rfl,
    h1, h2]
  simp [TensorProduct.smul_tmul']

/-- Sliding endomorphisms through the second zigzag of a vector space: the composite
`V* → V* ⊗ (V ⊗ V*) → (V* ⊗ V) ⊗ V* → V*` with the transposes of `a`, `b` inserted on
`V*`, the endomorphism `s` on `V`, and `e`, `d` in the coevaluation and the evaluation, is
the transpose of `a ∘ d ∘ s ∘ e ∘ b`. -/
theorem map_contractLeftEnd_assoc_symm_coevaluationEnd [FiniteDimensional k V]
    (a s b d e : Module.End k V) (φ : Module.Dual k V) (c : k) :
    TensorProduct.map (contractLeftEnd d) LinearMap.id
        (TensorProduct.map (TensorProduct.map (Module.Dual.transpose (R := k) a) s)
          (Module.Dual.transpose (R := k) b)
          ((TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm
            (φ ⊗ₜ[k] coevaluationEnd e c))) =
      (1 : k) ⊗ₜ[k] (c • Module.Dual.transpose (R := k) (a ∘ₗ d ∘ₗ s ∘ₗ e ∘ₗ b) φ) := by
  have h1 : ∀ t : V ⊗[k] Module.Dual k V,
      TensorProduct.map (contractLeftEnd d) LinearMap.id
        (TensorProduct.map (TensorProduct.map (Module.Dual.transpose (R := k) a) s)
          (Module.Dual.transpose (R := k) b)
          ((TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm
            (φ ⊗ₜ[k] TensorProduct.map e LinearMap.id t))) =
      TensorProduct.map LinearMap.id (Module.Dual.transpose (R := k) b)
        (TensorProduct.map (contractLeft k V) LinearMap.id
          ((TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm
            (Module.Dual.transpose (R := k) (a ∘ₗ d ∘ₗ s ∘ₗ e) φ ⊗ₜ[k] t))) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u ψ => simp [Module.Dual.transpose_apply]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  have h2 := LinearMap.congr_fun (contractLeft_assoc_coevaluation k V)
    (Module.Dual.transpose (R := k) (a ∘ₗ d ∘ₗ s ∘ₗ e) φ ⊗ₜ[k] c)
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul] at h2
  rw [show coevaluationEnd e c = TensorProduct.map e LinearMap.id (coevaluation k V c) from rfl,
    h1, h2]
  simp only [TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_smul,
    TensorProduct.tmul_smul]
  rfl

end Insert

section AntiDual

variable {k H V : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  (S : H →ₗ[k] H) (hS₁ : S 1 = 1) (hS : ∀ a b : H, S (a * b) = S b * S a)

/-- The representation on the dual space through a linear map `S` of the algebra that
reverses products: `h` acts by the transpose of `ρ (S h)`. -/
noncomputable def antiDualRep (ρ : H →ₐ[k] Module.End k V) :
    H →ₐ[k] Module.End k (Module.Dual k V) :=
  AlgHom.ofLinearMap (Module.Dual.transpose (R := k) ∘ₗ ρ.toLinearMap ∘ₗ S)
    (by
      ext φ v
      simp [Module.Dual.transpose_apply, hS₁])
    (fun a b => by
      ext φ v
      simp [Module.Dual.transpose_apply, hS])

/-- The action on the dual space through `S`: `h` acts by the transpose of `ρ (S h)`. -/
theorem antiDualRep_apply (ρ : H →ₐ[k] Module.End k V) (h : H) :
    antiDualRep S hS₁ hS ρ h = Module.Dual.transpose (R := k) (ρ (S h)) := rfl

/-- The evaluation with `ρ a` inserted, after the action of `s` on `V* ⊗ V`, is the
evaluation with `ρ (∑ S s¹ * a * s²)` inserted. -/
theorem contractLeftEnd_extTensorRep (ρ : H →ₐ[k] Module.End k V) (a : H) (s : H ⊗[k] H) :
    contractLeftEnd (ρ a) ∘ₗ extTensorRep (antiDualRep S hS₁ hS ρ) ρ s =
      contractLeftEnd (ρ (mulInsertTwo S a LinearMap.id s)) := by
  refine TensorProduct.ext' fun φ v => ?_
  rw [LinearMap.comp_apply, contractLeftEnd_tmul]
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    simp [antiDualRep_apply, Module.Dual.transpose_apply, mulInsertTwo_tmul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The coevaluation with `ρ b` inserted, after the action of `s` on `V ⊗ V*`, corresponds to
the endomorphism `ρ (∑ s¹ * b * S s²)`. -/
theorem tensorDualToEnd_extTensorRep_coevaluationEnd [FiniteDimensional k V]
    (ρ : H →ₐ[k] Module.End k V) (b : H) (s : H ⊗[k] H) (c : k) :
    LinearMap.tensorDualToEnd k V
        (extTensorRep ρ (antiDualRep S hS₁ hS ρ) s (coevaluationEnd (ρ b) c)) =
      c • ρ (mulInsertTwo LinearMap.id b S s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    rw [extTensorRep_tmul, antiDualRep_apply, LinearMap.tensorDualToEnd_map,
      tensorDualToEnd_coevaluationEnd, mulInsertTwo_tmul, LinearMap.id_apply, map_mul, map_mul]
    simp [Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.smul_comp,
      LinearMap.comp_smul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, smul_add]

end AntiDual

namespace QuasiBialgebra

variable {k H V : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  (Q : QuasiBialgebra k H) (S : H →ₗ[k] H) (hS₁ : S 1 = 1)
  (hS : ∀ a b : H, S (a * b) = S b * S a)

/-- The evaluation `V* ⊗ V → k`, `φ ⊗ v ↦ φ (α v)`, is a homomorphism of representations of a
quasi-bialgebra when `∑ S a₁ * α * a₂ = ε a • α`. -/
theorem isRepHom_contractLeftEnd (ρ : H →ₐ[k] Module.End k V) {α : H}
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Q.comul a) = Q.counit a • α) :
    IsRepHom (Q.tensorRep (antiDualRep S hS₁ hS ρ) ρ) Q.trivialRep (contractLeftEnd (ρ α)) := by
  intro h
  rw [tensorRep_apply, contractLeftEnd_extTensorRep, hα]
  refine TensorProduct.ext' fun φ v => ?_
  simp

/-- The coevaluation `k → V ⊗ V*`, `1 ↦ ∑ β vᵢ ⊗ vᵢ*`, is a homomorphism of representations
of a quasi-bialgebra when `∑ a₁ * β * S a₂ = ε a • β`. -/
theorem isRepHom_coevaluationEnd [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) {β : H}
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Q.comul a) = Q.counit a • β) :
    IsRepHom Q.trivialRep (Q.tensorRep ρ (antiDualRep S hS₁ hS ρ)) (coevaluationEnd (ρ β)) := by
  intro h
  refine LinearMap.ext fun c => LinearMap.tensorDualToEnd_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_apply,
    tensorDualToEnd_extTensorRep_coevaluationEnd, hβ, tensorDualToEnd_coevaluationEnd,
    trivialRep_apply, map_smul, smul_smul, mul_comm]

/-- The zigzag composite `V → (V ⊗ V*) ⊗ V → V ⊗ (V* ⊗ V) → V`, made of the coevaluation
with `x` inserted, the action of an element `z` of `H ⊗ H ⊗ H` and the evaluation with `y`
inserted, is the action of `∑ z¹ * x * S z² * y * z³`. -/
theorem zigzag_right [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) (x y : H)
    (z : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map LinearMap.id (contractLeftEnd (ρ y)) ∘ₗ
        ((TensorProduct.assoc k V (Module.Dual k V) V).toLinearMap ∘ₗ
          act₃ ρ (antiDualRep S hS₁ hS ρ) ρ z) ∘ₗ
          TensorProduct.map (coevaluationEnd (ρ x)) LinearMap.id =
      (TensorProduct.rid k V).symm.toLinearMap ∘ₗ
        ρ (mulInsertThree LinearMap.id x S y LinearMap.id z) ∘ₗ
          (TensorProduct.lid k V).toLinearMap := by
  refine TensorProduct.ext' fun c v => ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.rid_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul w r =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [extTensorRep_tmul, extTensorRep_tmul, antiDualRep_apply,
        map_contractLeftEnd_assoc_coevaluationEnd, mulInsertThree_tmul]
      simp
    | add w w' hw hw' =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hw, hw']
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', TensorProduct.add_tmul]

/-- The zigzag composite `V* → V* ⊗ (V ⊗ V*) → (V* ⊗ V) ⊗ V* → V*`, made of the coevaluation
with `x` inserted, the action of an element `z` of `H ⊗ H ⊗ H` and the evaluation with `y`
inserted, is the transpose of the action of `∑ S z¹ * y * z² * x * S z³`. -/
theorem zigzag_left [FiniteDimensional k V] (ρ : H →ₐ[k] Module.End k V) (x y : H)
    (z : (H ⊗[k] H) ⊗[k] H) :
    TensorProduct.map (contractLeftEnd (ρ y)) LinearMap.id ∘ₗ
        (act₃ (antiDualRep S hS₁ hS ρ) ρ (antiDualRep S hS₁ hS ρ) z ∘ₗ
          (TensorProduct.assoc k (Module.Dual k V) V (Module.Dual k V)).symm.toLinearMap) ∘ₗ
          TensorProduct.map LinearMap.id (coevaluationEnd (ρ x)) =
      (TensorProduct.lid k (Module.Dual k V)).symm.toLinearMap ∘ₗ
        Module.Dual.transpose (R := k) (ρ (mulInsertThree S y LinearMap.id x S z)) ∘ₗ
          (TensorProduct.rid k (Module.Dual k V)).toLinearMap := by
  refine TensorProduct.ext' fun φ c => ?_
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.lid_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul w r =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      rw [extTensorRep_tmul, extTensorRep_tmul, antiDualRep_apply, antiDualRep_apply,
        map_contractLeftEnd_assoc_symm_coevaluationEnd, mulInsertThree_tmul]
      simp [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    | add w w' hw hw' =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hw, hw',
        TensorProduct.tmul_add]
  | add z z' hz hz' =>
    simp only [map_add, LinearMap.add_apply, hz, hz', TensorProduct.tmul_add]

namespace Rep

universe u v

open CategoryTheory MonoidalCategory

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] {Q : QuasiBialgebra k H}

/-- The dual of a representation through a linear map `S` of the algebra that reverses
products: the dual space, with `h` acting by the transpose of the action of `S h`. -/
noncomputable def antiDual (S : H →ₗ[k] H) (hS₁ : S 1 = 1)
    (hS : ∀ a b : H, S (a * b) = S b * S a) (M : Rep Q) : Rep Q :=
  ({ V := Module.Dual k M.V, ρ := antiDualRep S hS₁ hS M.ρ } : FDRep k H)

section Antipode

variable {S : H →ₗ[k] H} {α β : H} (hQ : Q.IsAntipode S α β)

/-- The dual of a representation of a quasi-bialgebra with an antipode `(S, α, β)`: the dual
space, with `h` acting by the transpose of the action of `S h`. -/
noncomputable abbrev dual (M : Rep Q) : Rep Q := antiDual S hQ.1 hQ.2.1 M

/-- The evaluation `M* ⊗ M → k`, `φ ⊗ m ↦ φ (α m)`, as a morphism of representations. -/
noncomputable def evaluation (M : Rep Q) : dual hQ M ⊗ M ⟶ 𝟙_ (Rep Q) :=
  homMk (contractLeftEnd (M.ρ α)) (Q.isRepHom_contractLeftEnd S hQ.1 hQ.2.1 M.ρ hQ.2.2.1)

/-- The coevaluation `k → M ⊗ M*`, `1 ↦ ∑ β mᵢ ⊗ mᵢ*`, as a morphism of representations. -/
noncomputable def coevaluation (M : Rep Q) : 𝟙_ (Rep Q) ⟶ M ⊗ dual hQ M :=
  homMk (coevaluationEnd (M.ρ β)) (Q.isRepHom_coevaluationEnd S hQ.1 hQ.2.1 M.ρ hQ.2.2.2.1)

/-- The zigzag identity on the dual, from `∑ S Φ̄¹ * α * Φ̄² * β * S Φ̄³ = 1`. -/
theorem coevaluation_evaluation (M : Rep Q) :
    dual hQ M ◁ coevaluation hQ M ≫ (α_ (dual hQ M) M (dual hQ M)).inv ≫
        evaluation hQ M ▷ dual hQ M =
      (ρ_ (dual hQ M)).hom ≫ (λ_ (dual hQ M)).inv := by
  refine hom_ext ?_
  refine (zigzag_left S hQ.1 hQ.2.1 M.ρ β α Q.associator⁻¹.val).trans ?_
  rw [hQ.2.2.2.2.2, map_one]
  rfl

/-- The zigzag identity on the representation, from `∑ Φ¹ * β * S Φ² * α * Φ³ = 1`. -/
theorem evaluation_coevaluation (M : Rep Q) :
    coevaluation hQ M ▷ M ≫ (α_ M (dual hQ M) M).hom ≫ M ◁ evaluation hQ M =
      (λ_ M).hom ≫ (ρ_ M).inv := by
  refine hom_ext ?_
  refine (zigzag_right S hQ.1 hQ.2.1 M.ρ β α Q.associator.val).trans ?_
  rw [hQ.2.2.2.2.1, map_one]
  rfl

/-- The dual representation is a right dual: evaluation and coevaluation satisfy the two
zigzag identities. -/
@[instance_reducible]
noncomputable def exactPairing (M : Rep Q) : ExactPairing M (dual hQ M) where
  coevaluation' := coevaluation hQ M
  evaluation' := evaluation hQ M
  coevaluation_evaluation' := coevaluation_evaluation hQ M
  evaluation_coevaluation' := evaluation_coevaluation hQ M

/-- Right duals in the monoidal category of finite-dimensional representations of a
quasi-bialgebra with an antipode `(S, α, β)`. -/
@[instance_reducible]
noncomputable def rightRigidCategory : RightRigidCategory (Rep Q) where
  rightDual M := { rightDual := dual hQ M, exact := exactPairing hQ M }

variable {T : H →ₗ[k] H} (hT₁ : T 1 = 1) (hT : ∀ a b : H, T (a * b) = T b * T a)
  (hTS : ∀ a : H, T (S a) = a)

include hTS in
/-- The canonical map to the double dual is a homomorphism of representations from `M` to
the dual, through `S`, of its dual through an inverse `T` of `S`. -/
theorem isRepHom_evalEquiv (M : Rep Q) :
    IsRepHom M.ρ (dual hQ (antiDual T hT₁ hT M)).ρ (Module.evalEquiv k M.V).toLinearMap := by
  intro h
  refine LinearMap.ext fun m => LinearMap.ext fun (φ : Module.Dual k M.V) => ?_
  change φ (M.ρ h m) = φ (M.ρ (T (S h)) m)
  rw [hTS]

/-- A representation is the dual, through `S`, of its dual through an inverse `T` of `S`:
the canonical map to the double dual is an isomorphism of representations. -/
noncomputable def dualAntiDualIso (M : Rep Q) : dual hQ (antiDual T hT₁ hT M) ≅ M :=
  (FDRep.isoOfLinearEquiv (M := M) (N := dual hQ (antiDual T hT₁ hT M))
    (Module.evalEquiv k M.V) (isRepHom_evalEquiv hQ hT₁ hT hTS M)).symm

/-- Left duals in the monoidal category of finite-dimensional representations of a
quasi-bialgebra with an antipode `(S, α, β)` whose map `S` has an inverse `T`: the left dual
of `M` is the dual space with the action through `T`. -/
@[instance_reducible]
noncomputable def leftRigidCategory : LeftRigidCategory (Rep Q) where
  leftDual M :=
    { leftDual := antiDual T hT₁ hT M
      exact :=
        haveI := exactPairing hQ (antiDual T hT₁ hT M)
        exactPairingCongrRight (dualAntiDualIso hQ hT₁ hT hTS M).symm }

end Antipode

/-- The category of finite-dimensional representations of a quasi-Hopf algebra is rigid. -/
theorem nonempty_rigidCategory (hQ : Q.IsQuasiHopf) : Nonempty (RigidCategory (Rep Q)) := by
  obtain ⟨S, α, β, hA, hbij⟩ := hQ
  let e : H ≃ₗ[k] H := LinearEquiv.ofBijective S hbij
  have hT₁ : e.symm.toLinearMap 1 = 1 := by
    change e.symm 1 = 1
    rw [LinearEquiv.symm_apply_eq]
    exact hA.1.symm
  have hT : ∀ a b : H, e.symm.toLinearMap (a * b) = e.symm.toLinearMap b * e.symm.toLinearMap a := by
    intro a b
    change e.symm (a * b) = e.symm b * e.symm a
    rw [LinearEquiv.symm_apply_eq]
    change a * b = S (e.symm b * e.symm a)
    rw [hA.2.1]
    change a * b = e (e.symm a) * e (e.symm b)
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hTS : ∀ a : H, e.symm.toLinearMap (S a) = a := fun a => e.symm_apply_apply a
  exact ⟨{ toRightRigidCategory := rightRigidCategory hA
           toLeftRigidCategory := leftRigidCategory hA hT₁ hT hTS }⟩

end Rep

end QuasiBialgebra

end Hopf
