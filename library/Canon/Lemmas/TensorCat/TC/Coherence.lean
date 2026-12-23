/-
The monoidal categories of endomorphisms in a presentation of the 3-category of finite tensor
categories.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.WitnessCrossing
import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.RegularEnd
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence

/-!
# Presentations determine the associators

A presentation of a functor `A` as the 3-category of finite tensor categories names the cells of `A`
and says what their composites are, up to invertible cells. This determines the associators: in
every presentation the endomorphisms of the regular module category of a finite tensor category `C`
form the monoidal category `C`.

* `TensorCat.LabelComparison.nonempty_endComparisons`
-/

universe w v u

open CategoryTheory HigherCat HigherFusion FurtherTheory.FusionLoops
open FurtherTheory.FusionLoops.HigherFusion (exists_monoidal_regularEnd regularEnd)

namespace TensorCat.LabelComparison

variable {k : Type w} [Field k]

variable (k) in
/-- A finite linear abelian category has a separator. -/
theorem exists_isSeparator (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [IsFiniteAbelian k C] : ∃ X : C, IsSeparator X := by
  obtain ⟨_, h⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst h
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := C)
  obtain ⟨q, _, hq⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := C))
    (IsFiniteAbelian.finite_simples (k := k) (C := C))
  exact ⟨q, isSeparator_of_projective_detecting q hq⟩

variable [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- In every presentation of the 3-category of finite tensor categories the endomorphisms of the
regular module category of `C`, a 1-morphism from `Vect` to `C`, form under composition the monoidal
category `C`, with its associator. -/
theorem nonempty_endComparisons (P : TCPresentation k A) (C : FinTensorCat k) :
    Nonempty (EndComparisons _ (P.one (FusionFieldTheory.vectRegular C)) C.carrier) := by
  have := C.isFiniteAbelian
  obtain ⟨X, hX⟩ := exists_isSeparator k C.carrier
  obtain ⟨hm, -⟩ := exists_monoidal_regularEnd P hX
  let e := (regularEnd P C).asEquivalence
  let : e.functor.Monoidal := hm
  let : e.inverse.Monoidal := e.inverseMonoidal
  exact ⟨(FurtherTheory.FusionLoops.HigherFusion.markedComparisons
    (FurtherTheory.FusionLoops.FusionFieldTheory.isCompleteNFoldSegal_oneHom P _ C) _).push
      e.inverse⟩

end TensorCat.LabelComparison
