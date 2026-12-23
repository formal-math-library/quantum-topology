import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionIdentity
import Canon.Lemmas.StatementNotions.SatakeTorus.StalksConvolution

/-!
# The convolution of stalks is the convolution of D-modules

## Main results

* `StatementNotions.SatakeTorus.nonempty_monoidal_dModuleEquivalence`.
-/

universe u

open CategoryTheory LanglandsSatake.Torus

/-- **Convolution on the Satake category of a torus is the convolution of D-modules**: the
equivalence of the D-modules on `Gr_T` with their stalks is one of monoidal categories, for every
monoidal structure on the D-modules in which `A ⋆ B` is the direct image of the twisted product of
`A` and `B` along the convolution map. -/
theorem StatementNotions.SatakeTorus.nonempty_monoidal_dModuleEquivalence {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (c : ConvolutionStructure k M) :
    Nonempty (@Functor.Monoidal _ _ c.toMonoidalCategory _ _ (convolutionMonoidal k M)
      (dModuleEquivalence k M).functor) :=
  isConvolution_dModuleEquivalence.nonempty_monoidal c
