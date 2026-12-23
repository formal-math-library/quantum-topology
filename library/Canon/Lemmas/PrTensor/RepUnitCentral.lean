/-
The representations of a monoid as a central algebra from themselves to the vector spaces.
-/
import Canon.Lemmas.PrTensor.RepVectCentral

/-!
# The representations of a monoid as a central algebra over themselves and the vector spaces

The representations of a monoid `G` on vector spaces form a symmetric tensor category, which
is a central algebra over itself on the left, through its symmetry, and over the vector
spaces on the right, through the representations with trivial action. This is a 1-morphism
of the Morita theory of braided tensor categories from the representations of `G` to the
vector spaces.

* `PrTensorLemmas.repUnitCentralAlg k G`: the central algebra, with central functor
  `(x, W) ↦ x ⊗ W`, the group acting trivially on `W`, with the flips as half-braidings.
* `PrTensorLemmas.repUnitComposite k G`: the algebra as the composite of itself and the
  regular central algebra of the vector spaces.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- The functor `(x, W) ↦ (x, flip) ⊗ (W, flip⁻¹)` from pairs of a representation of `G` and a
vector space to the Drinfeld centre of the representations of `G`, the vector space with the
trivial action. -/
noncomputable def idTrivRegularFunctor :
    Action (ModuleCat.{u} k) G × ModuleCat.{u} k ⥤ Center (Action (ModuleCat.{u} k) G) :=
  (𝟭 (Action (ModuleCat.{u} k) G)).prod (trivialFunctor k G) ⋙
    regularFunctor (Action (ModuleCat.{u} k) G)

/-- The functor `idTrivRegularFunctor k G` is monoidal for the componentwise tensor product. -/
@[instance_reducible]
noncomputable def idTrivRegularFunctorMonoidal : (idTrivRegularFunctor k G).Monoidal :=
  letI := regularFunctorMonoidal (Action (ModuleCat.{u} k) G)
  inferInstanceAs ((𝟭 (Action (ModuleCat.{u} k) G)).prod (trivialFunctor k G) ⋙
    regularFunctor (Action (ModuleCat.{u} k) G)).Monoidal

/-- The functor `idTrivRegularFunctor k G` is braided, for the flip on the first factor and the
inverse flip on the second. -/
theorem isProdBraided_idTrivRegularFunctor :
    @TensorCat.IsProdBraided (Action (ModuleCat.{u} k) G) _ _ _ (ModuleCat.{u} k) _ _
      (reverseBraiding (ModuleCat.{u} k)) (Center (Action (ModuleCat.{u} k) G)) _ _ _
      (idTrivRegularFunctor k G) (idTrivRegularFunctorMonoidal k G) :=
  @TensorCat.prod_braided_comp_braiding (Action (ModuleCat.{u} k) G) _ _
    (Action (ModuleCat.{u} k) G) _ _ (Center (Action (ModuleCat.{u} k) G)) _ _ _
    (reverseBraiding (Action (ModuleCat.{u} k) G)) _ (Action (ModuleCat.{u} k) G) _ _ _
    (ModuleCat.{u} k) _ _ (reverseBraiding (ModuleCat.{u} k))
    (𝟭 (Action (ModuleCat.{u} k) G)) (trivialFunctor k G)
    inferInstance (trivialFunctorReverseBraided k G)
    (regularFunctor (Action (ModuleCat.{u} k) G))
    (regularFunctorMonoidal (Action (ModuleCat.{u} k) G))
    (isProdBraided_regularFunctor (Action (ModuleCat.{u} k) G))

/-- The functor `(x, W) ↦ x ⊗ W` underlying `idTrivRegularFunctor k G` is cocontinuous and
linear in each variable. -/
theorem isCocontinuousBilinear_idTrivRegularFunctor :
    IsCocontinuousBilinear k (Functor.curry.obj
      (idTrivRegularFunctor k G ⋙ Center.forget (Action (ModuleCat.{u} k) G))) := by
  have hR := isCocontinuousBilinear_regularFunctor k (Action (ModuleCat.{u} k) G)
    (isPrTensor_action k G)
  have hT := isCocontinuousLinear_trivialFunctor k G
  refine ⟨fun x => ?_, fun W => ?_⟩
  · refine isCocontinuousLinear_of_iso k ?_ (hT.comp k (hR.1 x))
    exact NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
  · refine isCocontinuousLinear_of_iso k ?_ (hR.2 ((trivialFunctor k G).obj W))
    exact NatIso.ofComponents (fun _ => Iso.refl _)
      (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The tensor category of all representations of a monoid `G` on vector spaces over `k`, as
a central algebra over itself on the left and over the vector spaces on the right: the
central functor sends a representation `x` and a vector space `W` to `x ⊗ W`, the group
acting trivially on `W`, with the flips as half-braidings. -/
noncomputable def repUnitCentralAlg : CentralAlg (repBrTensCat k G) (BrTensCat.vect k) where
  toTensCat := (repBrTensCat k G).toTensCat
  functor := idTrivRegularFunctor k G
  monoidal := idTrivRegularFunctorMonoidal k G
  isProdBraided := isProdBraided_idTrivRegularFunctor k G
  isCocontinuousBilinear := isCocontinuousBilinear_idTrivRegularFunctor k G

/-- The central algebra `repUnitCentralAlg k G` as the composite of itself and the regular
central algebra of the vector spaces. -/
noncomputable def repUnitComposite :
    CentralAlg.Composite (repUnitCentralAlg k G)
      (CentralAlg.Regular.canonical (BrTensCat.vect k)).toCentralAlg (repUnitCentralAlg k G) :=
  CentralAlg.Composite.rightUnit (repUnitCentralAlg k G)
    (CentralAlg.Regular.canonical (BrTensCat.vect k))

end PrTensorLemmas
