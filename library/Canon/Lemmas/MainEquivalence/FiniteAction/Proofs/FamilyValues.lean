import Canon.Lemmas.MainEquivalence.Families.Proofs.PerfectFamilies
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.IdealBaseChange

/-!
# Finite values of families that are perfect in a larger stack

Let `i : W ⟶ Y` be an affine map of perfect stacks, with a connective ideal that has a dual, and `H`
a homological functor on sheaves on `W` that is finite on pullbacks of compact sheaves and vanishes
on connective sheaves in high degrees. Let `S` be the affine scheme of an algebra `R` and `N` a
sheaf on `S × W`, for example the graph of a map to `W`. If the pushforward of `N` to `S × Y` is
connective and has a dual, the values of `H` on the pushforward of `N` to `W` are finite over `R`
and the coefficients.

## Main results

* `SatakeTheory.MainEquivalence.isIso_projectionMap_of_isPerfectArtinStack`: the projection formula.
* `SatakeTheory.MainEquivalence.finite_familyModule_of_exactPairing`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  MonoidalCategory SatakeTheory.CoarseFunctor TensorProduct
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {S W Y : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  isTriangulatedLeftColours commShiftPullback isTriangulated_pullbackColourMap linearColours
  monoidalLinearColours linear_pullbackColourMap

/-- **The projection formula** for maps of perfect stacks. -/
theorem isIso_projectionMap_of_isPerfectArtinStack (hS : IsPerfectArtinStack S)
    (hY : IsPerfectArtinStack Y) {f : S ⟶ Y} {G : ColoursQCoh hm S ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm f ⊣ G) (M : ColoursQCoh hm Y) (N : ColoursQCoh hm S) :
    IsIso (adj.projectionMap M N) := by
  obtain ⟨G', ⟨a⟩⟩ := exists_adjunction_underlyingPullback hm exists_isPresentable_moduleCategory
    isStableCategory_moduleCategory exists_adjunction_baseChange f
    (underlyingQCat (qcohMonoidal hm S)).property (underlyingQCat (qcohMonoidal hm Y)).property
    hS hY
  exact isIso_projectionMap (C := qcohMonoidal hm Y) (D := qcohMonoidal hm S)
    (isSymMonFunctor_pullback hm f) a
    (satisfiesProjectionFormula_pullback hm (fun R => isSymmetricMonoidal_modProj R)
      exists_isPresentable_moduleCategory isStableCategory_moduleCategory
      (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK) exists_adjunction_baseChange
      f hS hY a) adj M N

variable {R : Type u} [CommRing R] [Algebra k R] {Λ : Type u} [Ring Λ] [Algebra k Λ]
  {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
  (hO : ∀ n : ℤ, n ≠ 0 → Subsingleton ((𝟙_ (ColoursQCoh hm S))⟦n⟧ ⟶ 𝟙_ (ColoursQCoh hm S)))
  {ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))} (hρ : Function.Surjective ρ)
  {G : ColoursQCoh hm (prod S W) ⥤ ColoursQCoh hm W}
  (adj : pullbackColourMap hm (prod.snd S W) ⊣ G) (H : ColoursQCoh hm W ⥤ ModuleCat.{u} Λ)
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H]

include hy hO hρ adj

/-- **Families that are perfect in a larger stack** have finite values. -/
theorem finite_familyModule_of_exactPairing (hY : IsPerfectArtinStack Y)
    (hW : IsPerfectArtinStack W) {i : W ⟶ Y} (hi : IsAffineMorphism (Hom.points i))
    {Q : ColoursQCoh hm Y} (hQ : IsUnitFibre (pullbackColourMap hm i) Q)
    (hQc : isConnective hm Y Q) (hQd : ∃ Q', Nonempty (ExactPairing Q Q')) [G.Additive]
    [G.Linear k] [H.IsHomological] [H.Linear k] [IsNoetherianRing (R ⊗[k] Λ)]
    (hH : ∀ E, factorsFiniteSums.{u} (ColoursQCoh hm Y) E →
      Module.Finite Λ (H.obj ((pullbackColourMap hm i).obj E))) {d : ℤ}
    (hd : ∀ E, isConnective hm W E → ∀ m, d < m → Subsingleton (H.obj (E⟦m⟧)))
    {I : ColoursQCoh hm (prod S W) ⥤ ColoursQCoh hm (prod S Y)}
    (adjI : pullbackColourMap hm (prod.map (𝟙 S) i) ⊣ I) {N : ColoursQCoh hm (prod S W)}
    (hN : isConnective hm _ (I.obj N)) (hN' : ∃ E, Nonempty (ExactPairing (I.obj N) E)) (m : ℤ) :
    Module.Finite (R ⊗[k] Λ) (((G ⋙ H).familyModule (fstAction ρ W)).obj (N⟦m⟧)) := by
  have hS : IsPerfectArtinStack S := isPerfectArtinStack_of_isStronglyInitial hy
  have hSW := isPerfectArtinStack_prod hS hW
  have hSY := isPerfectArtinStack_prod hS hY
  have hi' := isAffineMorphism_idProdMap hi S
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  obtain ⟨q, δ, hT⟩ := (isUnitFibre_prodMap hi S hQ).exists_triangle adjI
  let P : ObjectProperty (ColoursQCoh hm (prod S Y)) := fun M =>
    isConnective hm _ M ∧ ∃ M', Nonempty (ExactPairing M M')
  have hP : P.IsClosedUnderIsomorphisms := ⟨fun e ⟨h, M', ⟨_⟩⟩ =>
    ⟨(isConnective hm _).prop_of_iso e h, M', ⟨exactPairingCongrLeft e.symm⟩⟩⟩
  refine finite_of_adjunction adjI hT _ (P := P) ?_ ?_
    (fun A => isIso_projectionMap_of_isPerfectArtinStack hSW hSY adjI _ _) d ?_ ?_ ⟨hN, hN'⟩ m
  · rintro A B ⟨hA, A', ⟨_⟩⟩ ⟨hB, B', ⟨_⟩⟩
    exact ⟨isConnective_tensor hA hB, B' ⊗ A', ⟨ExactPairing.tensor⟩⟩
  · obtain ⟨Q', ⟨_⟩⟩ := hQd
    exact ⟨isConnective_pullback _ hQc, _,
      ⟨Functor.Monoidal.mapExactPairing (pullbackColourMap hm (prod.snd S Y)) Q Q'⟩⟩
  · rintro M ⟨hM, -⟩ n hn
    have : Subsingleton (H.obj ((G.obj M)⟦n⟧)) :=
      hd _ (isConnective_pushforward (isAffineMorphism_points_of_dgPointsMap _
        (LanglandsTheory.isAffineMorphism_dgPointsMap_prodSnd hy W)) adj
          (isConnective_of_pushforward hSW.1 hi' adjI hM)) n hn
    exact (H.mapIso ((G.commShiftIso n).app M)).toLinearEquiv.subsingleton_congr.2 this
  · rintro A ⟨-, hA⟩ n
    have := noetherianValues_familyModule hy hO hρ adj H hY i hH hA n
    infer_instance

end SatakeTheory.MainEquivalence
