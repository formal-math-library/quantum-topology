import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.IteratedExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.StratumVanishing
import Canon.StatementNotions.WebsterWilliamson.Charts.Strata

/-!
# Maps between complexes and their parts on the strata

Semi-invariant functions cut a quotient stack into strata. Let `i` be the inclusion of a stratum. If
a power of `ℓ` kills all maps from `i^* K` to `i^! L`, for every stratum, then a power of `ℓ` kills
all maps from `K` to `L`.

## Main results

* `WebsterWilliamson.QuotientStack.exists_isTorsionBetween_of_partOn`: from the strata to the stack.
* `WebsterWilliamson.QuotientStack.nonempty_closedPart_iso`: the restriction of a constant sheaf to
  the zeros of a function.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts

/-- The derived functor of an exact functor on the cohomology. -/
def homologyRightDerivedIso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] (n : ℤ) :
    T.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor B n ≅ Plus.homologyFunctor A n ⋙ T :=
  Functor.isoWhiskerRight T.rightDerivedPlusIsoOfExact _ ≪≫ T.mapDerivedPlusHomologyIso n

/-- A functor that kills the cohomology of a complex kills the cohomology of its restriction to the
closed part. -/
theorem isZero_homology_closed {A B B' : Type*} [Category* A] [Category* B] [Category* B']
    [Abelian A] [Abelian B] [Abelian B'] {E R : B ⥤ A} {L : A ⥤ B} (adj : E ⊣ L) (adj' : L ⊣ R)
    [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit] [E.Additive] [L.Additive]
    [HasDerivedCategory A] [EnoughInjectives A] {G : A ⥤ B'} [G.PreservesEpimorphisms]
    [G.PreservesZeroMorphisms] {X : Plus A} {n : ℤ}
    (h : IsZero (G.obj ((Plus.homologyFunctor A n).obj X))) :
    IsZero (G.obj ((Plus.homologyFunctor A n).obj
      ((cokernel adj.counit).rightDerivedFunctorPlus.obj X))) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit adj adj'
  have : Epi ((cokernel.π adj.counit).app ((Plus.homologyFunctor A n).obj X)) :=
    epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
  exact (h.of_epi (G.map ((cokernel.π adj.counit).app _))).of_iso
    (G.mapIso ((homologyRightDerivedIso (cokernel adj.counit) n).app X))

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

section Maps

variable {ι : Type*} [DecidableEq ι] {c : ι → SemiInvariant S} {l : List ι}

/-- Powers of `ℓ` kill the maps between two complexes, if they kill the maps between their parts on
the strata. -/
theorem exists_isTorsionBetween_of_partOn (hl : l.Nodup) {ℓ : ℕ}
    {X X' X'' Y Y' : DerivedCategory.Plus (WeilSheaf S F R)}
    (H : ∀ J, ∃ m, IsTorsionBetween ℓ m
      (partOn (fun a ↦ extension F R (c a).openPart false)
        (fun a ↦ closedPart F R (c a).openPart false) l J X)
      (partOn (fun a ↦ extension F R (c a).openPart false)
        (fun a ↦ closedPart F R (c a).openPart false) l J X')
      (partOn (fun a ↦ extension F R (c a).openPart false)
        (fun a ↦ closedPart F R (c a).openPart false) l J X'')
      (partOn (fun a ↦ extension F R (c a).openPart false)
        (fun a ↦ closedPart F R (c a).openPart true) l J Y)
      (partOn (fun a ↦ extension F R (c a).openPart false)
        (fun a ↦ closedPart F R (c a).openPart true) l J Y')) :
    ∃ m, IsTorsionBetween ℓ m X X' X'' Y Y' := by
  let _ (G : WeilSheaf S F R ⥤ WeilSheaf S F R) [G.Additive] := G.rightDerivedPlusCommShift
  have (G : WeilSheaf S F R ⥤ WeilSheaf S F R) [G.Additive] :=
    G.isTriangulated_rightDerivedFunctorPlus
  let adj (a : ι) := extensionByZeroAdjunction F R (c a).openPart
  let adj' (a : ι) := restrictionAdjunction F R (c a).openPart
  let U (a : ι) := (restriction F R (c a).openPart ⋙
    extensionByZero F R (c a).openPart).rightDerivedFunctorPlus
  let C (a : ι) := (cokernel (adj a).counit).rightDerivedFunctorPlus
  refine StatementNotions.WebsterWilliamson.exists_isTorsionBetween_of_partOn (U := U) (R := C)
    (K := fun a ↦ (kernel (adj' a).unit).rightDerivedFunctorPlus)
    (J := fun a ↦ (restriction F R (c a).openPart ⋙
      directImage F R (c a).openPart).rightDerivedFunctorPlus)
    (fun a ↦ isLocalisation_extension (adj a) (adj' a)) ?_ ?_
    (fun a ↦ isLocalisation_directImage (adj a) (adj' a)) ?_ hl H
  · intro a b X hX
    obtain ⟨_, _⟩ := exact_cokernel_counit (adj a) (adj' a)
    rw [isZero_rightDerived_iff] at hX ⊢
    exact fun n ↦ isZero_homology_extension (adj b) (adj' b) (hX n)
  · intro a b X hX
    obtain ⟨_, _⟩ := exact_comp_extension (adj a) (adj' a)
    rw [isZero_rightDerived_iff] at hX ⊢
    rw [isZero_rightDerived_iff]
    exact ⟨fun n ↦ isZero_homology_extension (adj b) (adj' b) (hX n),
      fun n ↦ isZero_homology_closed (adj b) (adj' b) (hX n)⟩
  · intro a X hX
    obtain ⟨e⟩ := (nonempty_openExtension_comp_iso (adj a) (adj' a)).2.1
    exact (Functor.map_isZero _ hX).of_iso (e.symm.app X)

end Maps

/-- The restriction of the locally constant functions to the zeros of a semi-invariant function. -/
theorem nonempty_closedPart_iso (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M) (Z : Set (SemiInvariant S))
    (c : SemiInvariant S) : Nonempty ((closedPart F R c.openPart false).obj
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ Z)) ≅
      (Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ (insert c Z))) := by
  let U := cokernel (extensionByZeroAdjunction F R c.openPart).counit
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F R c.openPart)
    (restrictionAdjunction F R c.openPart)
  have h₁ := isIso_cokernel_map (F := F) M θ Z c
  have h₂ := isIso_cokernel_π_app (F := F) M θ c (Set.mem_insert c Z)
  obtain ⟨e⟩ : Nonempty (U.obj (locallyConstantSheaf F M θ Z) ≅
    locallyConstantSheaf F M θ (insert c Z)) :=
      ⟨@asIso _ _ _ _ _ h₁ ≪≫ (@asIso _ _ _ _ _ h₂).symm⟩
  exact ⟨(rightDerivedSingleIso U).app _ ≪≫ (Plus.singleFunctor _ 0).mapIso e⟩

end QuotientStack

end WebsterWilliamson
