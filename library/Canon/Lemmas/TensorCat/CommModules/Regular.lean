/-
The identity bimodule category of the modules over a commutative semisimple algebra, as a
bimodule category of modules.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.TensorCat.TC.Bicategory

/-!
# The identity bimodule category of `commAlg k S`

For a commutative semisimple finite-dimensional algebra `S` over a field `k`, the identity
bimodule category of the finite tensor category `commAlg k S` has the tensor product of
`S`-modules as both actions, `X ⊙ₗ M = X ⊗ M` and `M ⊙ᵣ Y = M ⊗ Y`, whereas the bimodule
category `commBimod k S S S` of modules over the algebra `S` has `X ⊙ₗ M = M ⊗[S] X` and
`M ⊙ᵣ Y = M ⊗[S] Y`. The identity functor, with the symmetry of the tensor product as left
lineator, is a bimodule functor in both directions (`ofRegular`, `toRegular`), and the two
are inverse to each other: `regularEquivalence` is an equivalence in the bicategory of
finite bimodule categories from `commAlg k S` to itself.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open TensorCat.FiniteModules (hom_ext_of_closure closure_image2_tmul leftLinearOfLineator
  rightLinearOfLineator middle_of_lax)

universe w

namespace TensorCat.CommModules

section Compare

variable (S : Type w) [CommRing S]

/-- The tensor product `X ⊗ V` of two finitely generated modules over a commutative ring `S`,
in the monoidal category of such modules, is the module `X ⊗[S] V` over the algebra `S`. -/
noncomputable def tensorIsoAct (X V : FGModuleCat.{w} S) : X ⊗ V ≅ actObj S X V :=
  haveI : Module.Finite S (X ⊗[S] V) := finite_tensor S X V
  let i := LinearEquiv.toFGModuleCatIso (LinearEquiv.refl S (X ⊗[S] V))
  i

/-- The tensor product `V ⊗ X` of two finitely generated modules over a commutative ring `S`
is the module `X ⊗[S] V` over the algebra `S`, by exchanging the factors. -/
noncomputable def tensorSwapIsoAct (X V : FGModuleCat.{w} S) : V ⊗ X ≅ actObj S X V :=
  haveI : Module.Finite S (V ⊗[S] X) := finite_tensor S V X
  haveI : Module.Finite S (X ⊗[S] V) := finite_tensor S X V
  let i := LinearEquiv.toFGModuleCatIso (TensorProduct.comm S V X)
  i

/-- Two morphisms out of a tensor product of modules agree when they agree on pure
tensors. -/
theorem tensor_hom_ext {X V Y : FGModuleCat.{w} S} {φ ψ : X ⊗ V ⟶ Y}
    (h : ∀ (x : X) (v : V), φ.hom.hom (x ⊗ₜ[S] v) = ψ.hom.hom (x ⊗ₜ[S] v)) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul S (S := (Set.univ : Set X))
    (T := (Set.univ : Set V)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ) ?_
  rintro _ ⟨x, -, v, -, rfl⟩
  exact h x v

/-- Two morphisms out of `X ⊗ (V ⊗ W)` agree when they agree on pure tensors. -/
theorem tensor_hom_ext_right {X V W Y : FGModuleCat.{w} S} {φ ψ : X ⊗ (V ⊗ W) ⟶ Y}
    (h : ∀ (x : X) (v : V) (w : W),
      φ.hom.hom (x ⊗ₜ[S] (v ⊗ₜ[S] w)) = ψ.hom.hom (x ⊗ₜ[S] (v ⊗ₜ[S] w))) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul S (S := (Set.univ : Set X))
    AddSubmonoid.closure_univ (closure_image2_tmul S (S := (Set.univ : Set V))
      (T := (Set.univ : Set W)) AddSubmonoid.closure_univ AddSubmonoid.closure_univ)) ?_
  rintro _ ⟨x, -, _, ⟨v, -, w, -, rfl⟩, rfl⟩
  exact h x v w

/-- Two morphisms out of `(V ⊗ W) ⊗ X` agree when they agree on pure tensors. -/
theorem tensor_hom_ext_left {V W X Y : FGModuleCat.{w} S} {φ ψ : (V ⊗ W) ⊗ X ⟶ Y}
    (h : ∀ (v : V) (w : W) (x : X),
      φ.hom.hom ((v ⊗ₜ[S] w) ⊗ₜ[S] x) = ψ.hom.hom ((v ⊗ₜ[S] w) ⊗ₜ[S] x)) : φ = ψ := by
  refine hom_ext_of_closure (closure_image2_tmul S (closure_image2_tmul S
    (S := (Set.univ : Set V)) (T := (Set.univ : Set W)) AddSubmonoid.closure_univ
    AddSubmonoid.closure_univ) (T := (Set.univ : Set X)) AddSubmonoid.closure_univ) ?_
  rintro _ ⟨_, ⟨v, -, w, -, rfl⟩, x, -, rfl⟩
  exact h v w x

end Compare

section Regular

variable (k : Type w) [Field k] (S : Type w) [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S]

/-- The identity functor of the finitely generated `S`-modules, from the objects of the
identity bimodule category of `commAlg k S` to those of `commBimod k S S S`. -/
@[reducible]
noncomputable def ofRegularFunctor :
    (FinBimodCat.regular (commAlg k S)).carrier ⥤ (commBimod k S S S).carrier :=
  𝟭 (FGModuleCat.{w} S)

/-- The identity functor from the identity bimodule category of `commAlg k S` to
`commBimod k S S S` commutes with the left actions, through the symmetry `M ⊗ X ≅ X ⊗ M`. -/
@[reducible]
noncomputable def ofRegularLeftLinear :
    (ofRegularFunctor k S).LeftLinear (commAlg k S).carrier :=
  leftLinearOfLineator (ofRegularFunctor k S) (fun X M => (tensorSwapIsoAct S M X).symm)
    (fun _ _ => actObj_hom_ext S fun _ _ => rfl)
    (fun _ _ _ _ => actObj_hom_ext S fun _ _ => rfl)
    (fun _ _ _ => actObj_hom_ext_tensor S fun _ _ _ => rfl)
    (fun _ => actObj_hom_ext S fun _ _ => rfl)

/-- The identity functor from the identity bimodule category of `commAlg k S` to
`commBimod k S S S` commutes with the right actions, which agree. -/
@[reducible]
noncomputable def ofRegularRightLinear :
    (ofRegularFunctor k S).RightLinear (commAlg k S).carrier :=
  rightLinearOfLineator (ofRegularFunctor k S) (fun M Y => (tensorIsoAct S M Y).symm)
    (fun _ _ _ _ => actObj_hom_ext S fun _ _ => rfl)
    (fun _ _ => actObj_hom_ext S fun _ _ => rfl)
    (fun _ _ _ => actObj_hom_ext_tensor S fun _ _ _ => rfl)
    (fun _ => actObj_hom_ext S fun _ _ => rfl)

/-- The identity functor of the finitely generated `S`-modules, as a bimodule functor from
the identity bimodule category of `commAlg k S` to the bimodule category `commBimod k S S S`
of modules over the algebra `S`. Its left lineator is the symmetry `X ⊗ M ≅ M ⊗ X`. -/
noncomputable def ofRegular : FinBimodCat.regular (commAlg k S) ⟶ commBimod k S S S where
  toFunctor := ofRegularFunctor k S
  leftLinear := ofRegularLeftLinear k S
  rightLinear := ofRegularRightLinear k S
  isRightExactLinear :=
    ⟨inferInstanceAs (𝟭 (FGModuleCat.{w} S)).Additive,
      inferInstanceAs ((𝟭 (FGModuleCat.{w} S)).Linear k),
      inferInstanceAs (PreservesFiniteColimits (𝟭 (FGModuleCat.{w} S)))⟩
  middle :=
    letI := ofRegularLeftLinear k S
    letI := ofRegularRightLinear k S
    middle_of_lax (ofRegularFunctor k S) fun _ _ _ => actObj_hom_ext₂ S S fun _ _ _ => rfl

/-- The identity functor of the finitely generated `S`-modules, from the objects of
`commBimod k S S S` to those of the identity bimodule category of `commAlg k S`. -/
@[reducible]
noncomputable def toRegularFunctor :
    (commBimod k S S S).carrier ⥤ (FinBimodCat.regular (commAlg k S)).carrier :=
  𝟭 (FGModuleCat.{w} S)

/-- The identity functor from `commBimod k S S S` to the identity bimodule category of
`commAlg k S` commutes with the left actions, through the symmetry `X ⊗ M ≅ M ⊗ X`. -/
@[reducible]
noncomputable def toRegularLeftLinear :
    (toRegularFunctor k S).LeftLinear (commAlg k S).carrier :=
  leftLinearOfLineator (toRegularFunctor k S) (fun X M => tensorSwapIsoAct S M X)
    (fun _ _ => tensor_hom_ext S fun _ _ => rfl)
    (fun _ _ _ _ => tensor_hom_ext S fun _ _ => rfl)
    (fun _ _ _ => tensor_hom_ext_left S fun _ _ _ => rfl)
    (fun _ => tensor_hom_ext S fun _ _ => rfl)

/-- The identity functor from `commBimod k S S S` to the identity bimodule category of
`commAlg k S` commutes with the right actions, which agree. -/
@[reducible]
noncomputable def toRegularRightLinear :
    (toRegularFunctor k S).RightLinear (commAlg k S).carrier :=
  rightLinearOfLineator (toRegularFunctor k S) (fun M Y => tensorIsoAct S M Y)
    (fun _ _ _ _ => tensor_hom_ext S fun _ _ => rfl)
    (fun _ _ => tensor_hom_ext S fun _ _ => rfl)
    (fun _ _ _ => tensor_hom_ext_right S fun _ _ _ => rfl)
    (fun _ => tensor_hom_ext S fun _ _ => rfl)

/-- The identity functor of the finitely generated `S`-modules, as a bimodule functor from
`commBimod k S S S` to the identity bimodule category of `commAlg k S`. -/
noncomputable def toRegular : commBimod k S S S ⟶ FinBimodCat.regular (commAlg k S) where
  toFunctor := toRegularFunctor k S
  leftLinear := toRegularLeftLinear k S
  rightLinear := toRegularRightLinear k S
  isRightExactLinear :=
    ⟨inferInstanceAs (𝟭 (FGModuleCat.{w} S)).Additive,
      inferInstanceAs ((𝟭 (FGModuleCat.{w} S)).Linear k),
      inferInstanceAs (PreservesFiniteColimits (𝟭 (FGModuleCat.{w} S)))⟩
  middle :=
    letI := toRegularLeftLinear k S
    letI := toRegularRightLinear k S
    middle_of_lax (toRegularFunctor k S) fun _ _ _ => tensor_hom_ext_right S fun _ _ _ => rfl

/-- The underlying functor of the bimodule functor `ofRegular k S`, the identity functor of the
finitely generated `S`-modules, is an equivalence of categories. -/
instance isEquivalence_ofRegular : (ofRegular k S).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 (FGModuleCat.{w} S)).IsEquivalence

/-- The underlying functor of the bimodule functor `toRegular k S`, the identity functor of the
finitely generated `S`-modules, is an equivalence of categories. -/
instance isEquivalence_toRegular : (toRegular k S).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 (FGModuleCat.{w} S)).IsEquivalence

/-- The composite of the two identity bimodule functors between `commBimod k S S S` and the
identity bimodule category is the identity bimodule functor of `commBimod k S S S`: the two
symmetries cancel. -/
noncomputable def toRegularOfRegularIso :
    𝟙 (commBimod k S S S) ≅ toRegular k S ≫ ofRegular k S where
  hom :=
    ⟨{ app := fun M => 𝟙 M
       naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
      fun _ _ => actObj_hom_ext S fun _ _ => rfl, fun _ _ => actObj_hom_ext S fun _ _ => rfl⟩
  inv :=
    ⟨{ app := fun M => 𝟙 M
       naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
      fun _ _ => actObj_hom_ext S fun _ _ => rfl, fun _ _ => actObj_hom_ext S fun _ _ => rfl⟩
  hom_inv_id := by
    apply BimoduleFunctor.hom_ext
    ext M
    exact Category.comp_id _
  inv_hom_id := by
    apply BimoduleFunctor.hom_ext
    ext M
    exact Category.comp_id _

/-- The composite of the two identity bimodule functors between the identity bimodule
category of `commAlg k S` and `commBimod k S S S` is the identity bimodule functor of the
identity bimodule category. -/
noncomputable def ofRegularToRegularIso :
    ofRegular k S ≫ toRegular k S ≅ 𝟙 (FinBimodCat.regular (commAlg k S)) where
  hom :=
    ⟨{ app := fun M => 𝟙 M
       naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
      fun _ _ => tensor_hom_ext S fun _ _ => rfl, fun _ _ => tensor_hom_ext S fun _ _ => rfl⟩
  inv :=
    ⟨{ app := fun M => 𝟙 M
       naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm },
      fun _ _ => tensor_hom_ext S fun _ _ => rfl, fun _ _ => tensor_hom_ext S fun _ _ => rfl⟩
  hom_inv_id := by
    apply BimoduleFunctor.hom_ext
    ext M
    exact Category.comp_id _
  inv_hom_id := by
    apply BimoduleFunctor.hom_ext
    ext M
    exact Category.comp_id _

/-- The bimodule category `commBimod k S S S` of modules over the algebra `S` is equivalent
to the identity bimodule category of `commAlg k S`, in the bicategory of finite bimodule
categories from `commAlg k S` to itself. -/
noncomputable def regularEquivalence :
    Bicategory.Equivalence (commBimod k S S S) (FinBimodCat.regular (commAlg k S)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (toRegularOfRegularIso k S)
    (ofRegularToRegularIso k S)

end Regular

end TensorCat.CommModules
