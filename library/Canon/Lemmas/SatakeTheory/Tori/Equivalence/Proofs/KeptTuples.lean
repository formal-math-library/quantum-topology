import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SpreadGeneration
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.KeptArrows
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.RigidTests
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.ClassicalTruncation
import Canon.Lemmas.SatakeTheory.Tori.QuasiSmooth.Proofs.LocalSystems

/-!
# Kept universal arrows over the local systems of a torus

Functors that commute with exterior products keep universal arrows for forgetting a tuple of points
of the curve, if they fix the shifted pushforwards of the structure sheaves of smooth algebras:
these generate the sheaves on the local systems of a torus.

## Main results

* `SatakeTheory.isUniversalArrowTo_map_forgetTuple`,
  `SatakeTheory.exists_isUniversalArrowTo_map_forgetTuple`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

variable [IsAlgClosed k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {r : ℕ}
  (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) {J : Type u} [Finite J] [Nonempty J]
  (x₀ : point k ⟶ tuplesDeRham X J)
  {Φ₀ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (h₀ : SSet.PreservesSmallColimits.{u} Φ₀)
  (hK : ∀ {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {f : Prestack.Spec
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) ⟶
        localSystems X BG} {S : ColoursQCoh hm _ ⥤ ColoursQCoh hm (localSystems X BG)}
    (_ : pullbackColourMap hm f ⊣ S) {n : ℤ} {y : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (_ : (hoToColours hm _).obj (hoObj y) ≅ (S.obj (𝟙_ _))⟦n⟧),
      Nonempty (hoObj (Φ₀.app _ y) ≅ hoObj y))
  {Φ₁ : (QCoh (localSystemsWithTuples X BG J) : SSet.{u + 1}) ⟶
    QCoh (localSystemsWithTuples X BG J)}
  (h₁ : SSet.PreservesSmallColimits.{u} Φ₁) {D}
  (hD : (qcohMonoidal hm (localSystemsWithTuples X BG J)).IsTensorProduct D)
  (hθ : ∀ {K : SSet.{u + 1}} (V : K ⟶ (QCoh (tuplesDeRham X J) : SSet.{u + 1}))
    (M : K ⟶ (QCoh (localSystems X BG) : SSet.{u + 1})), AreNaturallyEquivalent
      ((lift (V ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X J)))
        (M ≫ underlyingPullback (forgetTuple X BG J)) ≫ D) ≫ Φ₁)
      (lift (V ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X J)))
        ((M ≫ Φ₀) ≫ underlyingPullback (forgetTuple X BG J)) ≫ D))

include hη e x₀ h₀ hK h₁ hD hθ

/-- **Functors that commute with exterior products over the local systems of a torus keep universal
arrows**, if they fix the pushforwards from smooth algebras. -/
theorem isUniversalArrowTo_map_forgetTuple
    (α : hoPullback (forgetTuple X BG J) ⋙ (hoFunctor.map Φ₁).toFunctor ≅
      (hoFunctor.map Φ₀).toFunctor ⋙ hoPullback (forgetTuple X BG J))
    {M N} {u : M ⟶ (hoPullback (forgetTuple X BG J)).obj N}
    (hu : (hoPullback (forgetTuple X BG J)).IsUniversalArrowTo u) :
    (hoPullback (forgetTuple X BG J)).IsUniversalArrowTo
      ((hoFunctor.map Φ₁).toFunctor.map u ≫ α.hom.app N) := by
  have hW := Tori.isPerfectArtinStack_localSystems X hη e
  obtain ⟨hT₀, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X J
  obtain ⟨n, R, f, S, adj, hR, hgen⟩ := exists_generation_smoothAlgebras hm X hη e
  let U := hoToColours hm (localSystems X BG)
  have hU : U.IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm (localSystems X BG))
  let G : Set ((QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌) :=
    {y | ∃ i, ∃ n : ℤ, Nonempty (U.obj (hoObj y) ≅ ((S i).obj (𝟙_ _))⟦n⟧)}
  refine isUniversalArrowTo_map_prodFst (W := localSystems X BG) (T := tuplesDeRham X J) hD hW
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      J) hT x₀ (G := G) (fun y ⟨i, n, ⟨a⟩⟩ m => ?_)
    (fun P hP hGP => hgen P hP fun i n y hy => hGP ⟨i, n, hy⟩) (fun y ⟨i, n, ⟨a⟩⟩ g => ?_) h₀
    (fun y ⟨i, n, ⟨a⟩⟩ => ?_) h₁ hθ α hu
  · let b := U.objObjPreimageIso ((U.obj (hoObj y))⟦m⟧)
    exact ⟨(U.objPreimage _).as.as, ⟨i, n + m, ⟨b ≪≫ (shiftFunctor _ m).mapIso a ≪≫
      ((shiftFunctorAdd _ n m).app _).symm⟩⟩, ⟨b.symm⟩⟩
  · have := hR i
    have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
    exact Tori.exists_map_forgetTuple_eq hW (adj i) a x₀ g
  · have := hR i
    exact hK (adj i) a

/-- Every sheaf has a universal arrow to a pullback, which is kept. -/
theorem exists_isUniversalArrowTo_map_forgetTuple
    (α : hoPullback (forgetTuple X BG J) ⋙ (hoFunctor.map Φ₁).toFunctor ≅
      (hoFunctor.map Φ₀).toFunctor ⋙ hoPullback (forgetTuple X BG J))
    (M : hoFunctor.obj (QCoh (localSystemsWithTuples X BG J) : SSet.{u + 1})) :
    ∃ (N : _) (u : M ⟶ (hoPullback (forgetTuple X BG J)).obj N),
      (hoPullback (forgetTuple X BG J)).IsUniversalArrowTo u ∧
        (hoPullback (forgetTuple X BG J)).IsUniversalArrowTo
          ((hoFunctor.map Φ₁).toFunctor.map u ≫ α.hom.app N) := by
  have h := Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := localSystems X BG) X J
  obtain ⟨L, ⟨adj⟩⟩ := h.exists_adjunction_underlyingPullback
    (isStableCategory_qcoh _).quasicategory (isStableCategory_qcoh _).quasicategory
  have hu := adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit M
  exact ⟨_, _, hu, isUniversalArrowTo_map_forgetTuple hη e x₀ h₀ hK h₁ hD hθ α hu⟩

end SatakeTheory
