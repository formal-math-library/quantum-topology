/-
The representations of a monoid as a central algebra over the vector spaces on both sides.
-/
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.RepUnitProduct
import Canon.Lemmas.PrTensor.TwistedIdHom

/-!
# The representations of a monoid as a central algebra over the vector spaces

The vector spaces with trivial action centralise all representations of a monoid `G`, for the
symmetry of the underlying vector spaces. This makes the tensor category of representations
of `G` a central algebra over the vector spaces on both sides, and for a commutative group
`G` the action of an element of `G` on all representations is a monoidal automorphism of the
identity functor of this algebra that is the identity on the values of the central functor.

* `PrTensorLemmas.repVectCentralAlg k G`: the central algebra, with central functor
  `(V, W) ↦ V ⊗ W` with the trivial action and the flips as half-braidings.
* `PrTensorLemmas.repVectComposite k G`: the algebra as the composite of itself and the
  regular central algebra of the vector spaces.
* `PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg`: the action of a group element
  is the identity on the values of the central functor.
* `PrTensorLemmas.actionCentralAut_hom_app_repVectComposite_ne_id`: for `g ≠ 1` the action of
  `g` is not the identity on an object `x ⊠ k` of the composite.
* `PrTensorLemmas.repVectTwistedIdHom k g`, `PrTensorLemmas.repVectTwistedIdHomRight k g`: the
  identity functor of the algebra, as a centered bimodule functor of its identity centered
  bimodule with the left, or the right, lineator twisted by the action of `g`.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

section Monoid

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The trivial-action functor is braided for the reversed symmetries of the vector spaces
and of the representations. -/
@[instance_reducible]
noncomputable def trivialFunctorReverseBraided :
    @Functor.Braided (ModuleCat.{u} k) _ _ (reverseBraiding (ModuleCat.{u} k))
      (Action (ModuleCat.{u} k) G) _ _ (reverseBraiding (Action (ModuleCat.{u} k) G))
      (trivialFunctor k G) :=
  letI : BraidedCategory (ModuleCat.{u} k) := reverseBraiding (ModuleCat.{u} k)
  letI : BraidedCategory (Action (ModuleCat.{u} k) G) :=
    reverseBraiding (Action (ModuleCat.{u} k) G)
  { braided := fun V W => by
      ext : 1
      change (𝟙 (V ⊗ W) : V ⊗ W ⟶ V ⊗ W) ≫ (β_ W V).inv = (β_ W V).inv ≫ 𝟙 (W ⊗ V)
      rw [Category.id_comp, Category.comp_id] }

/-- The functor `(V, W) ↦ (V, flip) ⊗ (W, flip⁻¹)` from pairs of vector spaces to the Drinfeld
centre of the representations of `G`, both vector spaces with the trivial action. -/
noncomputable def trivRegularFunctor :
    ModuleCat.{u} k × ModuleCat.{u} k ⥤ Center (Action (ModuleCat.{u} k) G) :=
  (trivialFunctor k G).prod (trivialFunctor k G) ⋙ regularFunctor (Action (ModuleCat.{u} k) G)

/-- The functor `trivRegularFunctor k G` is monoidal for the componentwise tensor product. -/
@[instance_reducible]
noncomputable def trivRegularFunctorMonoidal : (trivRegularFunctor k G).Monoidal :=
  letI := regularFunctorMonoidal (Action (ModuleCat.{u} k) G)
  inferInstanceAs ((trivialFunctor k G).prod (trivialFunctor k G) ⋙
    regularFunctor (Action (ModuleCat.{u} k) G)).Monoidal

/-- The functor `trivRegularFunctor k G` is braided, for the flip on the first factor and the
inverse flip on the second. -/
theorem isProdBraided_trivRegularFunctor :
    @TensorCat.IsProdBraided (ModuleCat.{u} k) _ _ _ (ModuleCat.{u} k) _ _
      (reverseBraiding (ModuleCat.{u} k)) (Center (Action (ModuleCat.{u} k) G)) _ _ _
      (trivRegularFunctor k G) (trivRegularFunctorMonoidal k G) :=
  @TensorCat.prod_braided_comp_braiding (Action (ModuleCat.{u} k) G) _ _
    (Action (ModuleCat.{u} k) G) _ _ (Center (Action (ModuleCat.{u} k) G)) _ _ _
    (reverseBraiding (Action (ModuleCat.{u} k) G)) _ (ModuleCat.{u} k) _ _ _ (ModuleCat.{u} k) _ _
    (reverseBraiding (ModuleCat.{u} k)) (trivialFunctor k G) (trivialFunctor k G)
    (trivialFunctorSymmBraided k G) (trivialFunctorReverseBraided k G)
    (regularFunctor (Action (ModuleCat.{u} k) G))
    (regularFunctorMonoidal (Action (ModuleCat.{u} k) G))
    (isProdBraided_regularFunctor (Action (ModuleCat.{u} k) G))

/-- The functor `(V, W) ↦ V ⊗ W` underlying `trivRegularFunctor k G` is cocontinuous and
linear in each variable. -/
theorem isCocontinuousBilinear_trivRegularFunctor :
    IsCocontinuousBilinear k (Functor.curry.obj
      (trivRegularFunctor k G ⋙ Center.forget (Action (ModuleCat.{u} k) G))) := by
  have hR := isCocontinuousBilinear_regularFunctor k (Action (ModuleCat.{u} k) G)
    (isPrTensor_action k G)
  have hT := isCocontinuousLinear_trivialFunctor k G
  refine ⟨fun V => ?_, fun W => ?_⟩
  · refine isCocontinuousLinear_of_iso k ?_ (hT.comp k (hR.1 ((trivialFunctor k G).obj V)))
    exact NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
  · refine isCocontinuousLinear_of_iso k ?_ (hT.comp k (hR.2 ((trivialFunctor k G).obj W)))
    exact NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The tensor category of all representations of a monoid `G` on vector spaces over `k`, as
a central algebra over the vector spaces on both sides: the central functor sends a pair of
vector spaces `(V, W)` to `V ⊗ W` with the trivial action, with the flips as
half-braidings. -/
noncomputable def repVectCentralAlg : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k) where
  toTensCat := (repBrTensCat k G).toTensCat
  functor := trivRegularFunctor k G
  monoidal := trivRegularFunctorMonoidal k G
  isProdBraided := isProdBraided_trivRegularFunctor k G
  isCocontinuousBilinear := isCocontinuousBilinear_trivRegularFunctor k G

/-- The central algebra `repVectCentralAlg k G` as the composite of itself and the regular
central algebra of the vector spaces: the functor `(x, V) ↦ x ⊠ V` is `x ⊗ (k ⊗ V)`, the
vector space `k ⊗ V` with the trivial action. -/
noncomputable def repVectComposite :
    CentralAlg.Composite (repVectCentralAlg k G)
      (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg (repVectCentralAlg k G) :=
  CentralAlg.Composite.rightUnit (repVectCentralAlg k G)
    (CentralAlg.Regular.canonical (BrTensCat.vect k))

end Monoid

section CommGroup

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable (k : Type u) [Field k] {G : Type} [CommGroup G]

/-- The action of an element of a commutative group `G` on all representations of `G` is the
identity on the values of the central functor of `repVectCentralAlg k G`: these carry the
trivial action. -/
theorem actionCentralAut_hom_app_repVectCentralAlg (g : G)
    (p : (BrTensCat.vect k).carrier × (BrTensCat.vect k).bop.carrier) :
    (actionCentralAut (ModuleCat.{u} k) g).hom.app
      ((repVectCentralAlg k G).functor.obj p).1 = 𝟙 _ := by
  ext : 1
  change ((trivialFunctor k G).obj p.1 ⊗ (trivialFunctor k G).obj p.2).ρ g = 𝟙 _
  rw [Action.tensor_ρ]
  exact MonoidalCategory.id_tensorHom_id _ _

/-- For `g ≠ 1` the action of `g` is not the identity on the object `F ⊠ k` of the composite
`repVectComposite k G`, for the representation `F` of `G` on the functions on `G`: this
object is isomorphic to `F`. -/
theorem actionCentralAut_hom_app_repVectComposite_ne_id {g : G} (hg : g ≠ 1) :
    (actionCentralAut (ModuleCat.{u} k) g).hom.app
      (((repVectComposite k G).balanced.functor.obj (functionRep k G)).obj
        (𝟙_ (ModuleCat.{u} k))) ≠ 𝟙 _ := by
  intro h1
  let i : ((repVectComposite k G).balanced.functor.obj (functionRep k G)).obj
      (𝟙_ (ModuleCat.{u} k)) ≅ functionRep k G :=
    MonoidalRightAction.actionUnitIso (C := (BrTensCat.vect k).carrier)
      (D := (repVectCentralAlg k G).carrier) (functionRep k G)
  have h2 : i.hom ≫ (actionCentralAut (ModuleCat.{u} k) g).hom.app (functionRep k G) =
      i.hom ≫ 𝟙 _ :=
    ((actionCentralAut (ModuleCat.{u} k) g).hom.naturality i.hom).trans
      ((congrArg (· ≫ i.hom) h1).trans ((Category.id_comp _).trans (Category.comp_id _).symm))
  exact actionCentralAut_hom_app_functionRep_ne_id k G hg
    ((Iso.cancel_iso_hom_left i _ _).1 h2)

/-- The identity functor of the representations of a commutative group `G`, as a centered
bimodule functor of the identity centered bimodule of `repVectCentralAlg k G`, with the left
lineator twisted by the action of an element `g` of `G`: `δₗ c m = (g · -)_c ▷ m`, and the
right lineator is the identity. -/
noncomputable def repVectTwistedIdHom (g : G) :
    CenteredBimod.regular (repVectCentralAlg k G) ⟶
      CenteredBimod.regular (repVectCentralAlg k G) :=
  @twistedIdHom k _ _ _ (repVectCentralAlg k G) (actionCentralAut (ModuleCat.{u} k) g)
    (isMonoidal_actionCentralAut g) (actionCentralAut_hom_app_repVectCentralAlg k g)

/-- The identity functor of the representations of a commutative group `G`, as a centered
bimodule functor of the identity centered bimodule of `repVectCentralAlg k G`, with the right
lineator twisted by the action of an element `g` of `G`: `δᵣ m d = m ◁ (g · -)_d`, and the
left lineator is the identity. -/
noncomputable def repVectTwistedIdHomRight (g : G) :
    CenteredBimod.regular (repVectCentralAlg k G) ⟶
      CenteredBimod.regular (repVectCentralAlg k G) :=
  @twistedIdHomRight k _ _ _ (repVectCentralAlg k G) (actionCentralAut (ModuleCat.{u} k) g)
    (isMonoidal_actionCentralAut g) (actionCentralAut_hom_app_repVectCentralAlg k g)

end CommGroup

end PrTensorLemmas
