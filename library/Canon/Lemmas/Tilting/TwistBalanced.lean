/-
The twist of the R-matrix is balanced: it is the twist of the pivotal structure of `K_{2ρ}`; for
quantum `sl₂` it is a ribbon structure.
-/
import Canon.Tilting.Category
import Canon.QuantumGroup.RestrictedBraiding
import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.Hopf.FDRepPivotal
import Canon.Lemmas.TensorCat.TwistKink
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.Tilting.RankOneBraidingHom
import Canon.Lemmas.Tilting.RankOneHexagon
import Canon.Lemmas.Tilting.RankOneSpherical
import Canon.Lemmas.Tilting.TrivialModule
import Canon.Lemmas.QuantumGroup.RestrictedDual
import Canon.Lemmas.Tilting.RankOneTwistDual
import Canon.Lemmas.Hopf.FDRepDual
import Canon.TensorCat.Ribbon

/-!
# The twist of the R-matrix is balanced

The twist `RestrictedUq.twist` of a module of the restricted quantum group is `∑ β K_{2ρ} α`
for the R-matrix `R = ∑ α ⊗ β` of the module with itself.  In a braided pivotal category the
twist of the pivotal structure at `X` is the right partial trace of the braiding of `X` with
itself (`TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace`), and it satisfies the balancing
axiom (`TensorCat.isTwist_pivotalTwist`).  For representations of a Hopf algebra with a pivotal
element `g`, the right partial trace of the exchange of factors after the action of a two-tensor
`∑ α ⊗ β` is `∑ β g α` (`Hopf.FDRep.rightPartialTrace_val`).  Hence:

* `QuantumGroup.RestrictedUq.pivotalTwist_hom_app_hom_val`: on a class of finite-dimensional
  modules closed under tensor products and duals on which the braiding of the R-matrix is a
  braiding, the twist of the pivotal structure of `K_{2ρ}` is the twist of the R-matrix;
* `QuantumGroup.RestrictedUq.twist_tensorRep_of_braidedCategory`: there the twist of the
  R-matrix is balanced, `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`;
* `QuantumGroup.RestrictedUq.braidedCategoryTypeAOne`: for quantum `sl₂` the braiding of the
  R-matrix is a braiding on every class of finite-dimensional modules of type 1 closed under
  tensor products, at every parameter;
* `QuantumGroup.RestrictedUq.twist_typeA_one_tensorRep`: the twist of quantum `sl₂` is balanced
  on all finite-dimensional modules of type 1, at every unit `s` of a field of characteristic
  zero, roots of unity included;
* `QuantumGroup.RestrictedUq.isRibbon_pivotalTwist_typeA_one`: for quantum `sl₂`, on every class
  of finite-dimensional modules of type 1 closed under tensor products and duals, for instance
  the tilting modules, the twist of the pivotal structure, whose components are the twists of
  the R-matrix, is a ribbon structure: it is balanced, and the twist of a dual is the dual of
  the twist (`RestrictedUq.twist_typeA_one_dualRep`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u v

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory TensorProduct

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- Closing the second strand of the exchange of factors after the action of a two-tensor
`Z = ∑ α ⊗ β` of endomorphisms, through an endomorphism `G`, gives `∑ β G α`. -/
theorem rid_contract_comm_endTensorEnd (G : Module.End k V)
    (Z : Module.End k V ⊗[k] Module.End k V) :
    (TensorProduct.rid k V).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          (TensorProduct.lift (LinearMap.id : Module.Dual k (Module.Dual k V) →ₗ[k] _) ∘ₗ
            TensorProduct.map (Module.Dual.eval k V ∘ₗ G) LinearMap.id) ∘ₗ
        (TensorProduct.assoc k V V (Module.Dual k V)).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.comm k V V).toLinearMap ∘ₗ
          Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z) LinearMap.id ∘ₗ
        (TensorProduct.assoc k V V (Module.Dual k V)).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (_root_.coevaluation k V) ∘ₗ
        (TensorProduct.rid k V).symm.toLinearMap =
      LinearMap.mul' k (Module.End k V)
        (TensorProduct.comm k (Module.End k V) (Module.End k V) ((G ⊗ₜ[k] 1) * Z)) := by
  induction Z using TensorProduct.induction_on with
  | zero =>
    simp
  | tmul a b =>
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.map_tmul, LinearMap.id_apply, coevaluation_apply_one,
      TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
      Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, TensorProduct.lift.tmul,
      Module.Dual.eval_apply, TensorProduct.rid_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, LinearMap.mul'_apply, Module.End.mul_apply]
    have hsum := (Module.Basis.ofVectorSpace k V).sum_repr (G (a x))
    conv_rhs => rw [← hsum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Module.Basis.coord_apply]
  | add Z₁ Z₂ h₁ h₂ =>
    rw [map_add, LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_comp,
      LinearMap.comp_add, LinearMap.comp_add, LinearMap.comp_add, h₁, h₂, mul_add, map_add,
      map_add]

variable {A : Type v} [Ring A] [HopfAlgebra k A] {g : A}

/-- For the pivotal structure of a pivotal element `g`, the right partial trace of a morphism
`M ⊗ M ⟶ M ⊗ M` whose linear map is the action of a two-tensor `Z = ∑ α ⊗ β` of endomorphisms
followed by the exchange of the factors is `∑ β g α`. -/
theorem rightPartialTrace_val (hg : IsPivotalElem k g) (M : FDRep k A) (h : M ⊗ M ⟶ M ⊗ M)
    (Z : Module.End k M.V ⊗[k] Module.End k M.V)
    (hZ : h.1 = (TensorProduct.comm k M.V M.V).toLinearMap ∘ₗ
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) Z) :
    letI := pivotalCategory hg
    (@Pivotal.rightPartialTrace (FDRep k A) _ _ M Mᘁ _ (PivotalCategoryB.leftDualPairing M) M M
      h).1 = LinearMap.mul' k (Module.End k M.V)
        (TensorProduct.comm k (Module.End k M.V) (Module.End k M.V) ((M.ρ g ⊗ₜ[k] 1) * Z)) := by
  let _ := pivotalCategory hg
  dsimp only [Pivotal.rightPartialTrace]
  rw [PivotalCategoryB.leftDualPairing_evaluation]
  simp only [comp_val, rightUnitor_inv_val, rightUnitor_hom_val, associator_inv_val,
    associator_hom_val, whiskerLeft_val, whiskerRight_val, LinearMap.comp_assoc]
  rw [hZ]
  exact rid_contract_comm_endTensorEnd (M.ρ g) Z

end Hopf.FDRep

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
  [P.IsMonoidal] [Fact C.IsFiniteType] [hP : Fact (∀ M, P M → P Mᘁ)]
  [BraidedCategory P.FullSubcategory] (w : List I)

/-- On a class of modules closed under tensor products and duals on which the braiding of the
R-matrix is a braiding, the twist of the pivotal structure of `K_{2ρ}` is the twist of the
R-matrix. -/
theorem pivotalTwist_hom_app_hom_val
    (hβ : ∀ X : P.FullSubcategory, (β_ X X).hom.hom.1 = braiding C s X.obj.ρ X.obj.ρ w)
    (X : P.FullSubcategory) :
    ((TensorCat.pivotalTwist P.FullSubcategory
      pivotalIso pivotalIso_naturality).hom.app X).hom.1 = twist C s X.obj.ρ w := by
  rw [TensorCat.pivotalTwist_hom_app_eq_rightPartialTrace]
  exact Hopf.FDRep.rightPartialTrace_val (isPivotalElem_K_twoRho C (s ^ C.index) Fact.out) X.obj
    (β_ X X).hom.hom (rMatrix C s X.obj.ρ X.obj.ρ w) (hβ X)

/-- **The twist of the R-matrix is balanced.**  On a class of modules closed under tensor
products and duals on which the braiding of the R-matrix is a braiding, the twist of a tensor
product is the double braiding followed by the tensor product of the twists. -/
theorem twist_tensorRep_of_braidedCategory
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom.1 = braiding C s X.obj.ρ Y.obj.ρ w)
    (X Y : P.FullSubcategory) :
    twist C s (Hopf.tensorRep X.obj.ρ Y.obj.ρ) w =
      TensorProduct.map (twist C s X.obj.ρ w) (twist C s Y.obj.ρ w) ∘ₗ
        braiding C s Y.obj.ρ X.obj.ρ w ∘ₗ braiding C s X.obj.ρ Y.obj.ρ w := by
  have h := congrArg (fun f : X ⊗ Y ⟶ X ⊗ Y => f.hom.1)
    (TensorCat.isTwist_pivotalTwist P.FullSubcategory X Y)
  rw [← pivotalTwist_hom_app_hom_val C s P w (fun X => hβ X X) X,
    ← pivotalTwist_hom_app_hom_val C s P w (fun X => hβ X X) Y, ← hβ Y X, ← hβ X Y]
  exact (pivotalTwist_hom_app_hom_val C s P w (fun X => hβ X X) (X ⊗ Y)).symm.trans h

section RankOne

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- The braiding of two finite-dimensional modules of type 1 of quantum `sl₂`, as an
isomorphism of representations `M ⊗ N ≅ N ⊗ M`. -/
noncomputable def braidingIsoTypeAOne
    {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index))} (hM : IsTypeOne M.ρ) (hN : IsTypeOne N.ρ) :
    M ⊗ N ≅ N ⊗ M :=
  Hopf.FDRep.isoOfLinearEquiv
    (LinearEquiv.ofBijective (braiding (CartanDatum.typeA 1) s M.ρ N.ρ [0])
      (bijective_braiding_typeA_one s hM hN))
    (isRepHom_braiding_typeA_one s hM hN)

/-- The braided structure of the R-matrix on a class `P` of finite-dimensional modules of type 1
of quantum `sl₂` that contains the trivial module and the tensor product of any two of its
members: the braiding of `X` and `Y` is `RestrictedUq.braiding` along the one-letter word. -/
@[instance_reducible]
noncomputable def braidedCategoryTypeAOne
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1))
      k (s ^ (CartanDatum.typeA 1).index)))) [P.IsMonoidal] (hP : ∀ M, P M → IsTypeOne M.ρ) :
    BraidedCategory P.FullSubcategory where
  braiding X Y := P.isoMk (braidingIsoTypeAOne s (hP _ X.property) (hP _ Y.property))
  braiding_naturality_right X {Y Z} f :=
    ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (braiding_typeA_one_naturality s
      (hP _ X.property) (hP _ Y.property) (hP _ X.property) (hP _ Z.property)
      (Hopf.IsRepHom.id X.obj.ρ) f.hom.2))
  braiding_naturality_left {X Y} f Z :=
    ObjectProperty.hom_ext _ (Hopf.FDRep.hom_ext (braiding_typeA_one_naturality s
      (hP _ X.property) (hP _ Z.property) (hP _ Y.property) (hP _ Z.property) f.hom.2
      (Hopf.IsRepHom.id Z.obj.ρ)))
  hexagon_forward X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.assoc k Y.obj.V Z.obj.V X.obj.V).toLinearMap ∘ₗ
        braiding (CartanDatum.typeA 1) s X.obj.ρ (Hopf.tensorRep Y.obj.ρ Z.obj.ρ) [0]) ∘ₗ
          (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).toLinearMap =
      ((braiding (CartanDatum.typeA 1) s X.obj.ρ Z.obj.ρ [0]).lTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc k Y.obj.V X.obj.V Z.obj.V).toLinearMap) ∘ₗ
          (braiding (CartanDatum.typeA 1) s X.obj.ρ Y.obj.ρ [0]).rTensor Z.obj.V
    rw [braiding_typeA_one_tensorRep_right s (hP _ X.property) (hP _ Y.property)
      (hP _ Z.property)]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  hexagon_reverse X Y Z := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    change ((TensorProduct.assoc k Z.obj.V X.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        braiding (CartanDatum.typeA 1) s (Hopf.tensorRep X.obj.ρ Y.obj.ρ) Z.obj.ρ [0]) ∘ₗ
          (TensorProduct.assoc k X.obj.V Y.obj.V Z.obj.V).symm.toLinearMap =
      ((braiding (CartanDatum.typeA 1) s X.obj.ρ Z.obj.ρ [0]).rTensor Y.obj.V ∘ₗ
        (TensorProduct.assoc k X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap) ∘ₗ
          (braiding (CartanDatum.typeA 1) s Y.obj.ρ Z.obj.ρ [0]).lTensor X.obj.V
    rw [braiding_typeA_one_tensorRep_left s (hP _ X.property) (hP _ Y.property)
      (hP _ Z.property)]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- The class of the finite-dimensional representations of type 1 of the restricted quantum
group. -/
def typeOne {I : Type*} (C : CartanDatum I) (ζ : kˣ) :
    ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :=
  fun M => IsTypeOne M.ρ

/-- The representations of type 1 contain the trivial representation and the tensor product of
any two of them. -/
instance typeOne_isMonoidal {I : Type*} (C : CartanDatum I) (ζ : kˣ) :
    (typeOne C ζ).IsMonoidal where
  prop_unit := Tilting.isTypeOne_trivialRep C k ζ
  prop_tensor _ _ hX hY := isTypeOne_tensorRep hX hY

/-- The dual of a finite-dimensional representation of type 1 is of type 1, as a fact for
instance arguments. -/
instance fact_typeOne_rightDual {I : Type*} (C : CartanDatum I) (ζ : kˣ) :
    Fact (∀ M, typeOne C ζ M → typeOne C ζ Mᘁ) :=
  ⟨fun _ h => IsTypeOne.dualRep h⟩

/-- **The twist of quantum `sl₂` is balanced.**  For two finite-dimensional modules `U`, `V` of
type 1 of the restricted quantum group of type `A₁` at `q = s ^ 2`, over a field of
characteristic zero and at every unit `s`, the twist of `U ⊗ V` is the braiding of `U` and `V`,
followed by the braiding of `V` and `U`, followed by the tensor product of the twists. -/
theorem twist_typeA_one_tensorRep {U V : Type u} [AddCommGroup U] [Module k U]
    [Module.Finite k U] [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k U}
    {σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k
      (s ^ (CartanDatum.typeA 1).index) →ₐ[k] Module.End k V}
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) :
    twist (CartanDatum.typeA 1) s (Hopf.tensorRep ρ σ) [0] =
      TensorProduct.map (twist (CartanDatum.typeA 1) s ρ [0])
          (twist (CartanDatum.typeA 1) s σ [0]) ∘ₗ
        braiding (CartanDatum.typeA 1) s σ ρ [0] ∘ₗ braiding (CartanDatum.typeA 1) s ρ σ [0] := by
  let _ := braidedCategoryTypeAOne s
    (typeOne (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)) (fun _ h => h)
  exact twist_tensorRep_of_braidedCategory (CartanDatum.typeA 1) s
    (typeOne (CartanDatum.typeA 1) (s ^ (CartanDatum.typeA 1).index)) [0] (fun _ _ => rfl)
    ⟨⟨U, ρ⟩, hρ⟩ ⟨⟨V, σ⟩, hσ⟩

/-- **The modules of quantum `sl₂` form a ribbon category.**  On a class `P` of
finite-dimensional modules of type 1 of quantum `sl₂` at `q = s ^ 2` that contains the trivial
module and is closed under tensor products and duals, with the braiding of the R-matrix, the
twist of the pivotal structure of `K_{2ρ}` is a ribbon structure: a twist whose component at the
dual of a module is the dual of its component at the module. -/
theorem isRibbon_pivotalTwist_typeA_one
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1))
      k (s ^ (CartanDatum.typeA 1).index)))) [P.IsMonoidal] [Fact (∀ M, P M → P Mᘁ)]
    (hP : ∀ M, P M → IsTypeOne M.ρ) :
    letI := braidedCategoryTypeAOne s P hP
    TensorCat.IsRibbon (TensorCat.pivotalTwist P.FullSubcategory
      pivotalIso pivotalIso_naturality) := by
  let _ := braidedCategoryTypeAOne s P hP
  refine ⟨TensorCat.isTwist_pivotalTwist _, fun X => ?_⟩
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  rw [pivotalTwist_hom_app_hom_val (CartanDatum.typeA 1) s P [0] (fun _ => rfl) Xᘁ]
  refine (Hopf.FDRep.rightAdjointMate_val _).trans ?_
  rw [pivotalTwist_hom_app_hom_val (CartanDatum.typeA 1) s P [0] (fun _ => rfl) X]
  exact (twist_typeA_one_dualRep s (hP _ X.property)).symm

end RankOne

end QuantumGroup.RestrictedUq
