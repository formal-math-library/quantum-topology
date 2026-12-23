/-
The regular central algebra of a braided tensor category, and the automorphisms of the
regular central functor of the representations of a commutative group given by its elements.
-/
import Canon.Lemmas.PrTensor.CentralAut
import Canon.Lemmas.PrTensor.RegularAut
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.PrTensor.Central

/-!
# The regular central algebra and its automorphisms

* `PrTensorLemmas.regularCentralAlg A`: a braided tensor category `A` in the presentable
  setting as an `A`–`A`-central algebra, with central functor
  `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)`.
* `PrTensorLemmas.centralAut k g`: for a commutative group `G` and `g` in `G`, the monoidal
  automorphism of the central functor of the regular central algebra of the representations
  of `G` by which `g` acts on the first factor; it is not the identity unless `g = 1`
  (`PrTensorLemmas.centralAut_hom_ne_id`).
* `PrTensorLemmas.not_isZero_tensorUnit_moduleCat`: the unit object of the category of
  vector spaces is not a zero object.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

variable (k : Type u) [Field k]

variable {k} in
/-- The regular central algebra of a braided tensor category `A` in the presentable setting:
the tensor category `A` with the central functor `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)`
from `A × A` to its Drinfeld centre. It is the identity 1-morphism of `A` in the Morita
theory of braided tensor categories. -/
noncomputable def regularCentralAlg (A : BrTensCat k) : CentralAlg A A where
  toTensCat := A.toTensCat
  functor := regularFunctor A.carrier
  monoidal := regularFunctorMonoidal A.carrier
  isProdBraided := isProdBraided_regularFunctor A.carrier
  isCocontinuousBilinear := isCocontinuousBilinear_regularFunctor k A.carrier A.isPrTensor

variable {G : Type} [CommGroup G]

/-- The automorphism of the central functor of the regular central algebra of the
representations of a commutative group `G` given by an element `g` of `G`: at `(a, b)` it is
the action of `g` on `a`, tensored with `b`. -/
noncomputable def centralAut (g : G) :
    (regularCentralAlg (repBrTensCat k G)).functor ≅
      (regularCentralAlg (repBrTensCat k G)).functor :=
  (regularCentralAlg (repBrTensCat k G)).functorAutOfLeft (actionCentralAut (ModuleCat.{u} k) g)

/-- The automorphism of the regular central functor given by a group element is monoidal. -/
theorem isMonoidal_centralAut (g : G) : NatTrans.IsMonoidal (centralAut k g).hom :=
  @CentralAlg.isMonoidal_functorAutOfLeft k _ (repBrTensCat k G) (repBrTensCat k G)
    (regularCentralAlg (repBrTensCat k G)) (actionCentralAut (ModuleCat.{u} k) g)
    (isMonoidal_actionCentralAut g)

/-- The automorphism of the regular central functor given by a group element `g ≠ 1` is not
the identity: at the pair of the representation on the functions on `G` and the unit it is
the action of `g` on these functions. -/
theorem centralAut_hom_ne_id {g : G} (hg : g ≠ 1) :
    (centralAut k g).hom ≠ 𝟙 (regularCentralAlg (repBrTensCat k G)).functor := by
  intro h
  have h1 := congrArg (fun τ => τ.app ((functionRep k G, 𝟙_ (Action (ModuleCat.{u} k) G)) :
    (repBrTensCat k G).carrier × (repBrTensCat k G).bop.carrier)) h
  exact regularFunctor_map_mkHom_ne_id (Action (ModuleCat.{u} k) G)
    ((actionCentralAut (ModuleCat.{u} k) g).hom.app (functionRep k G))
    (actionCentralAut_hom_app_functionRep_ne_id k G hg) h1

/-- The unit object of the category of vector spaces, the field itself, is not a zero
object. -/
theorem not_isZero_tensorUnit_moduleCat : ¬ IsZero (𝟙_ (ModuleCat.{u} k)) := by
  intro h
  have h1 : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 := (IsZero.iff_id_eq_zero _).mp h
  have h2 : (1 : k) = 0 := congrArg (fun f : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) =>
    f.hom (1 : k)) h1
  exact one_ne_zero h2

end PrTensorLemmas
