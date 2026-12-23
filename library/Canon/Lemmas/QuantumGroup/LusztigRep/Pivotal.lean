/-
The pivotal structures of `Rep_q^fd(G)`.
-/
import Canon.QuantumGroup.LusztigRepDual
import Canon.Lemmas.CategoryTheory.ExactPairingHom
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.TensorCat.PivotalOfDuals

/-!
# The pivotal structures of `Rep_q^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, `k` a commutative ring and `q` a
unit of `k`.  A homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots gives a pivotal
structure on the category `Rep_q^fd(G)`: the isomorphism from an object `X` to its double dual
sends a vector `v` of degree `x` to the linear form `f ↦ (-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * f v` on the
dual; it is the action of the pivotal element `K_{2ρ}` of the quantum group, whose conjugation
is the square of the antipode, multiplied by the sign `(-1) ^ φ`, followed by the canonical
isomorphism from a finitely generated projective module to its double dual.

* `FreeLusztigRep.pivotalIso φ hφ X`: the isomorphism `X ≅ Xᘁᘁ`;
* `FreeLusztigRep.rightAdjointMate_apply`: the dual of a morphism is its transpose;
* `FreeLusztigRep.tensor_evaluation_apply`: the evaluation of `(X ⊗ Y)*` on pure tensors;
* `FreeLusztigRep.pivotalCategory φ hφ`: the pivotal structure.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace LusztigRep

/-- The pivotal operator of a tensor product is the tensor product of the pivotal operators. -/
theorem pivot_tensorObj (V W : LusztigRep G k q) (φ : Λ →+ ZMod 2) :
    (tensorObj V W).pivot φ = TensorProduct.map (V.pivot φ) (W.pivot φ) := by
  refine TensorProduct.ext (V.linearMap_ext fun a v hv => W.linearMap_ext fun b w hw => ?_)
  have h : v ⊗ₜ[k] w ∈ (tensorObj V W).weight (a + b) :=
    Submodule.tmul_mem_tensorGrading (P := V.weight) (Q := W.weight) hv hw
  refine ((tensorObj V W).pivot_apply_of_mem φ h).trans ?_
  change _ = V.pivot φ v ⊗ₜ[k] W.pivot φ w
  rw [V.pivot_apply_of_mem φ hv, W.pivot_apply_of_mem φ hw, G.pivotUnit_add, Units.val_mul,
    TensorProduct.smul_tmul_smul]
  rfl

/-- A linear map between objects of `Rep_q(G)` that preserves the degree commutes with the
pivotal operators. -/
theorem comp_pivot {V W : LusztigRep G k q} {f : V.V →ₗ[k] W.V}
    (hf : ∀ x, ∀ v ∈ V.weight x, f v ∈ W.weight x) (φ : Λ →+ ZMod 2) :
    f ∘ₗ V.pivot φ = W.pivot φ ∘ₗ f :=
  V.comp_scale hf _

end LusztigRep

namespace FreeLusztigRep

variable (φ : Λ →+ ZMod 2) (hφ : ∀ i, φ (G.root i) = 0)

/-- The isomorphism from an object `X` of `Rep_q^fd(G)` to its double dual attached to a
homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots: a vector `v` of degree `x` goes to
the linear form `f ↦ (-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * f v` on the dual of `X`. -/
def pivotalIso (X : FreeLusztigRep G k q) :
    X ≅ (((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q)) :=
  ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv (X := X.obj)
    (Y := (((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q)).obj)
    ((X.obj.pivotEquiv φ).trans (Module.evalEquiv k X.obj.V))
    (fun a => X.obj.pivotMap_comp_rho φ hφ a)
    (fun _ _ hv _ hy _ hf => X.obj.pivotMap_apply_eq_zero φ hy hv hf)
    (fun _ _ hw => X.obj.symm_mem_weight
      (W := (((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q)).obj)
      ((X.obj.pivotEquiv φ).trans (Module.evalEquiv k X.obj.V))
      (fun _ _ hv _ hy _ hf => X.obj.pivotMap_apply_eq_zero φ hy hv hf) hw))

/-- The pivotal isomorphism of `X` sends a vector `v` to the linear form on the dual of `X`
whose value at `f` is the value of `f` at the image of `v` under the pivotal operator. -/
theorem pivotalIso_hom_apply (X : FreeLusztigRep G k q) (v : X.obj.V)
    (f : Module.Dual k X.obj.V) :
    (show Module.Dual k (Module.Dual k X.obj.V) from (pivotalIso φ hφ X).hom.hom.1 v) f =
      f (X.obj.pivot φ v) :=
  rfl

/-- The dual of a morphism of `Rep_q^fd(G)` is its transpose. -/
theorem rightAdjointMate_apply {X Y : FreeLusztigRep G k q} (f : X ⟶ Y)
    (g : Module.Dual k Y.obj.V) (x : X.obj.V) :
    (show Module.Dual k X.obj.V from (fᘁ).hom.1 g) x = g (f.hom.1 x) :=
  congrArg (fun u : (Yᘁ : FreeLusztigRep G k q) ⊗ X ⟶ 𝟙_ (FreeLusztigRep G k q) =>
    u.hom.1 (g ⊗ₜ[k] x)) (rightAdjointMate_comp_evaluation f)

/-- The evaluation of the dual `Y* ⊗ X*` of a tensor product `X ⊗ Y` on pure tensors:
`(g ⊗ f) ⊗ (v ⊗ w) ↦ f v * g w`. -/
theorem tensor_evaluation_apply (X Y : FreeLusztigRep G k q) (g : Module.Dual k Y.obj.V)
    (f : Module.Dual k X.obj.V) (v : X.obj.V) (w : Y.obj.V) :
    (ε_ (X ⊗ Y) ((Yᘁ : FreeLusztigRep G k q) ⊗ (Xᘁ : FreeLusztigRep G k q))).hom.1
      ((g ⊗ₜ[k] f) ⊗ₜ[k] (v ⊗ₜ[k] w)) = f v * g w := by
  rw [ExactPairing.tensor_evaluation_eq]
  change g (f v • w) = f v * g w
  rw [map_smul, smul_eq_mul]

/-- The inverse of the comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` carries the evaluation of the chosen
dual of `X ⊗ Y` to the evaluation of the tensor product of the duals. -/
theorem rightDualTensorIso_inv_comp_evaluation (X Y : FreeLusztigRep G k q) :
    (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : FreeLusztigRep G k q) =
      ε_ (X ⊗ Y) ((Yᘁ : FreeLusztigRep G k q) ⊗ (Xᘁ : FreeLusztigRep G k q)) :=
  PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := (Xᘁ : FreeLusztigRep G k q))
      (Y₂ := (Yᘁ : FreeLusztigRep G k q))) HasRightDual.exact

/-- The pivotal isomorphisms are natural. -/
theorem pivotalIso_naturality {X Y : FreeLusztigRep G k q} (f : X ⟶ Y) :
    f ≫ (pivotalIso φ hφ Y).hom = (pivotalIso φ hφ X).hom ≫ (fᘁ)ᘁ := by
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
    (B := (Yᘁ : FreeLusztigRep G k q))
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation]
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (TensorProduct.ext' fun x (g : Module.Dual k Y.obj.V) => ?_))
  change g (Y.obj.pivot φ (f.hom.1 x)) =
    (show Module.Dual k X.obj.V from (fᘁ).hom.1 g) (X.obj.pivot φ x)
  rw [rightAdjointMate_apply]
  exact congrArg g (LinearMap.congr_fun (LusztigRep.comp_pivot f.hom.2.2 φ) x).symm

/-- The pivotal isomorphisms are compatible with the tensor product. -/
theorem pivotalIso_tensor (X Y : FreeLusztigRep G k q) :
    (pivotalIso φ hφ (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y =
      (pivotalIso φ hφ X).hom ⊗ₘ (pivotalIso φ hφ Y).hom := by
  rw [doubleDualTensorHom, ← Category.assoc, ← Iso.eq_comp_inv]
  apply PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
    (B := (Yᘁ : FreeLusztigRep G k q) ⊗ (Xᘁ : FreeLusztigRep G k q))
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, rightDualTensorIso_inv_comp_evaluation]
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext
    (TensorProduct.ext_fourfold' fun x y (g : Module.Dual k Y.obj.V)
      (f : Module.Dual k X.obj.V) => ?_))
  have h := congrArg (fun u : ((Yᘁ : FreeLusztigRep G k q) ⊗ (Xᘁ : FreeLusztigRep G k q)) ⊗
      (X ⊗ Y) ⟶ 𝟙_ (FreeLusztigRep G k q) =>
        u.hom.1 ((g ⊗ₜ[k] f) ⊗ₜ[k] (X.obj.pivot φ x ⊗ₜ[k] Y.obj.pivot φ y)))
    (rightDualTensorIso_inv_comp_evaluation X Y)
  have hp : (X ⊗ Y).obj.pivot φ (x ⊗ₜ[k] y) = X.obj.pivot φ x ⊗ₜ[k] Y.obj.pivot φ y :=
    LinearMap.congr_fun (LusztigRep.pivot_tensorObj X.obj Y.obj φ) (x ⊗ₜ[k] y)
  refine Eq.trans ?_ ((h.trans (tensor_evaluation_apply X Y g f _ _)).trans ?_)
  · change (show Module.Dual k (X ⊗ Y).obj.V from
        (rightDualTensorIso X Y).inv.hom.1 (g ⊗ₜ[k] f)) ((X ⊗ Y).obj.pivot φ (x ⊗ₜ[k] y)) = _
    rw [hp]
    rfl
  · refine Eq.trans ?_ (tensor_evaluation_apply (Yᘁ : FreeLusztigRep G k q)
      (Xᘁ : FreeLusztigRep G k q) ((pivotalIso φ hφ X).hom.hom.1 x)
      ((pivotalIso φ hφ Y).hom.hom.1 y) g f).symm
    exact mul_comm (f (X.obj.pivot φ x)) (g (Y.obj.pivot φ y))

/-- The pivotal structure of `Rep_q^fd(G)` attached to a homomorphism `φ : Λ → ℤ/2` that vanishes
on the simple roots: the isomorphism from an object `X` to its double dual sends a vector `v`
of degree `x` to the linear form `f ↦ (-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * f v`.  It is the action of the
pivotal element `K_{2ρ}` multiplied by the sign `(-1) ^ φ`. -/
@[instance_reducible]
def pivotalCategory : PivotalCategoryB (FreeLusztigRep G k q) where
  pivotalIso X := pivotalIso φ hφ X
  pivotalIso_naturality f := pivotalIso_naturality φ hφ f
  pivotalIso_tensor X Y := pivotalIso_tensor φ hφ X Y

end FreeLusztigRep

end QuantumGroup

end
