/-
The representations of the Klein four-group as a central algebra over the representations of
the group of signs in two ways: with the central structure of the flip and with that of the
twisted braiding.
-/
import Canon.Lemmas.PrTensor.InflatedFunctor
import Canon.PrTensor.Central

/-!
# Two central algebras with the same tensor category

* `PrTensorLemmas.inflFlipCentralAlg k`, `PrTensorLemmas.inflKleinCentralAlg k`: the
  representations of the Klein four-group `ℤˣ × ℤˣ` as a central algebra over the
  representations of the group of signs `ℤˣ`, with central functor the regular central
  functor of the flip, respectively of the twisted braiding, restricted along inflation
  along the second projection. The two have the same tensor category, and their central
  functors have the same underlying objects, tensorators and unit maps
  (`inflFlipFunctor_μ_f`, `inflKleinFunctor_μ_f`, `inflFlipFunctor_ε_f`,
  `inflKleinFunctor_ε_f`).
* `PrTensorLemmas.inflKleinCentralAlg_functor_obj_snd`: the half-braidings of the central
  functor of `inflKleinCentralAlg k` are `inflKleinHalfBraiding k`, which differ from the
  half-braidings `inflFlipHalfBraiding k` of the central functor of `inflFlipCentralAlg k`
  (`inflFlipHalfBraiding_β_hom_ne`): the central structure of a central algebra is data.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

universe u

variable (k : Type u) [Field k]

/-- The representations of the Klein four-group as a central algebra over the
representations of the group of signs: the central functor is the regular central functor
of the flip, restricted along inflation along the second projection. -/
noncomputable def inflFlipCentralAlg : CentralAlg (repBrTensCat k ℤˣ) (repBrTensCat k ℤˣ) where
  toTensCat := (repBrTensCat k (ℤˣ × ℤˣ)).toTensCat
  functor := inflFlipFunctor k
  monoidal := inflFlipFunctorMonoidal k
  isProdBraided := isProdBraided_inflFlipFunctor k
  isCocontinuousBilinear := isCocontinuousBilinear_inflFlipFunctor k

variable [NeZero (2 : k)]

/-- The representations of the Klein four-group as a central algebra over the
representations of the group of signs in a second way: the central functor is the regular
central functor of the twisted braiding, restricted along inflation along the second
projection. -/
noncomputable def inflKleinCentralAlg : CentralAlg (repBrTensCat k ℤˣ) (repBrTensCat k ℤˣ) where
  toTensCat := (kleinBrTensCat k).toTensCat
  functor := inflKleinFunctor k
  monoidal := inflKleinFunctorMonoidal k
  isProdBraided := isProdBraided_inflKleinFunctor k
  isCocontinuousBilinear := isCocontinuousBilinear_inflKleinFunctor k

/-- The half-braiding of the central functor of `inflKleinCentralAlg k` at a pair `(x, y)`
is `inflKleinHalfBraiding k x y`. -/
theorem inflKleinCentralAlg_functor_obj_snd (x y : Action (ModuleCat.{u} k) ℤˣ) :
    ((inflKleinCentralAlg k).functor.obj (x, y)).2 = inflKleinHalfBraiding k x y :=
  rfl

end PrTensorLemmas
