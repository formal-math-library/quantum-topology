/-
Alternating Čech complexes of systems that agree on cohomology.
-/
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Derived
import Canon.Lemmas.Algebra.Homology.AlternatingCech.Natural

/-!
# Alternating Čech complexes of systems that agree on cohomology

A transformation of exact systems induces a quasi-isomorphism of alternating Čech complexes at each
complex at whose cohomology it is invertible.

## Main results

* `StatementNotions.EquivariantSheaf.quasiIso_totalOnMap_app`
-/

open CategoryTheory Limits AlternatingCech

universe w v v' u u'

namespace StatementNotions.EquivariantSheaf

/-- A transformation of functors that keep homology is a quasi-isomorphism at a complex if it is
invertible at its homology. -/
theorem quasiIso_mapHomologicalComplex_app {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] [CategoryWithHomology A] [CategoryWithHomology B]
    {F G : A ⥤ B} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [F.PreservesHomology]
    [G.PreservesHomology] (α : F ⟶ G) (K : CochainComplex A ℤ)
    (h : ∀ n, IsIso (α.app (K.homology n))) :
    QuasiIso ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app K) where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (α.app (K.sc n).homology) := h n
    show IsIso (ShortComplex.homologyMap ((K.sc n).mapNatTrans α))
    rw [ShortComplex.homologyMap_mapNatTrans]
    infer_instance

variable {ι : Type w} [LinearOrder ι] {E : Type u'} [Category.{v'} E] [Abelian E]
  {A : Type u} [Category.{v} A] [Abelian A] {Φ Φ' : E ⥤ Finset ι ⥤ A} [Φ.Additive] [Φ'.Additive]
  {U : Finset (Finset ι)} (hU : IsUpperFamily U)
  [∀ s, PreservesFiniteLimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteLimits (Φ' ⋙ (evaluation (Finset ι) A).obj s)]
  [∀ s, PreservesFiniteColimits (Φ' ⋙ (evaluation (Finset ι) A).obj s)]

/-- A transformation of exact systems is a quasi-isomorphism of total complexes at a complex if it
is invertible at its cohomology. -/
theorem quasiIso_totalOnMap_app (τ : Φ ⟶ Φ') (K : CochainComplex E ℤ)
    (h : ∀ s ∈ U, ∀ n, IsIso ((τ.app (K.homology n)).app s)) :
    QuasiIso ((totalOnMap hU τ).app K) :=
  quasiIso_mapTotal hU _ fun s hs =>
    quasiIso_mapHomologicalComplex_app
      (Functor.whiskerRight τ ((evaluation (Finset ι) A).obj s)) K (h s hs)

end StatementNotions.EquivariantSheaf
