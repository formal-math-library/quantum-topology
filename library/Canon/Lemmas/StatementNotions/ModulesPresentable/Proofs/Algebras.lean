import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.FreeAlgebras
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.Presentable
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SiftedAlgebras
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.PreservesLimits
import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.SiftedColimitPreservation
import Canon.Lemmas.InfinityCat.PresentableAlgebras.Quasicategories
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SectionsSmall.Algebras
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Algebras in a presentably symmetric monoidal infinity-category are presentable

The associative and the commutative algebras of a presentably symmetric monoidal
infinity-category form presentable infinity-categories, with forgetful maps that are conservative,
preserve small limits and sifted colimits and have left adjoints (Lurie, *Higher algebra*,
Corollary 3.2.3.5).

## Main results

* `InfinityCat.ModulesPresentable.associativeAlgebras`
* `InfinityCat.ModulesPresentable.commutativeAlgebras`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat.ModulesPresentable

variable (C : SymmetricMonoidalInfinityCategory.{u}) (hC : C.IsPresentablySymmetricMonoidal.{w})

include hC

/-- Associative algebras form a presentable infinity-category; forgetting is conservative,
preserves small limits and sifted colimits and has a left adjoint. -/
theorem associativeAlgebras :
    ∃ (hX : Quasicategory (algebraObjects (associativeMonoidal C.proj)))
        (hC' : Quasicategory (underlying C.proj : SSet.{u}))
        (F : (⟨_, hC'⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      IsPresentable.{w} (algebraObjects (associativeMonoidal C.proj)) ∧
        IsConservative (associativeAlgebraForget C.proj) ∧
        PreservesSmallLimits.{w} (associativeAlgebraForget C.proj) ∧
        PreservesSiftedColimits.{w} (associativeAlgebraForget C.proj) ∧
        Nonempty (InfinityCat.Adjunction F
          (ObjectProperty.homMk (associativeAlgebraForget C.proj))) := by
  obtain ⟨hC', hpC⟩ := hC.1
  have : IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have hdm := isDeltaMonoidal_associativeMonoidal C.proj
  have := hdm.isCoCartesianFibration.1
  have hX : Quasicategory (algebraObjects (associativeMonoidal C.proj)) :=
    quasicategory_algebraObjects
  obtain ⟨_, _, F, ⟨adj⟩⟩ := exists_adjunction_associativeAlgebraForget hC
  have hc := isConservative_associativeAlgebraForget (q := C.proj)
  exact ⟨hX, hC', F, adj.isPresentable_of_conservative hpC hc
    (hasSmallFillers_associativeAlgebras (hasSmallFillers_of_locallySmall hpC.2.1))
    (fun K hK hs => (associativeAlgebras_siftedColimits hC hK hs).1)
    (fun K hK hs => (associativeAlgebras_siftedColimits hC hK hs).2), hc,
    adj.preservesSmallLimits, preservesSiftedColimits_associativeAlgebraForget hC hX, ⟨adj⟩⟩

/-- Commutative algebras form a presentable infinity-category; forgetting is conservative,
preserves small limits and sifted colimits and has a left adjoint. -/
theorem commutativeAlgebras :
    ∃ (hX : Quasicategory (InfinityCat.commutativeAlgebras C.proj))
        (hC' : Quasicategory (underlying C.proj : SSet.{u}))
        (F : (⟨_, hC'⟩ : QCat.{u}) ⟶ ⟨_, hX⟩),
      IsPresentable.{w} (InfinityCat.commutativeAlgebras C.proj) ∧
        IsConservative (commutativeAlgebraForget C.proj) ∧
        PreservesSmallLimits.{w} (commutativeAlgebraForget C.proj) ∧
        PreservesSiftedColimits.{w} (commutativeAlgebraForget C.proj) ∧
        Nonempty (InfinityCat.Adjunction F
          (ObjectProperty.homMk (commutativeAlgebraForget C.proj))) := by
  obtain ⟨hC', hpC⟩ := hC.1
  have hsm : IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have := hsm.isCoCartesianFibration.1
  have hX : Quasicategory (InfinityCat.commutativeAlgebras C.proj) :=
    quasicategory_commutativeAlgebras
  obtain ⟨_, _, F, ⟨adj⟩⟩ := exists_adjunction_commutativeAlgebraForget hC
  have hc := isConservative_commutativeAlgebraForget (q := C.proj)
  exact ⟨hX, hC', F, adj.isPresentable_of_conservative hpC hc
    (hasSmallFillers_commutativeAlgebras (hasSmallFillers_of_locallySmall hpC.2.1))
    (fun K hK hs => (commutativeAlgebras_siftedColimits hC hK hs).1)
    (fun K hK hs => (commutativeAlgebras_siftedColimits hC hK hs).2), hc,
    adj.preservesSmallLimits, preservesSiftedColimits_commutativeAlgebraForget hC hX, ⟨adj⟩⟩

end InfinityCat.ModulesPresentable
