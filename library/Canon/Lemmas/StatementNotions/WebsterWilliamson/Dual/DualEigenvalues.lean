import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SheafDuality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.StalkEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# The eigenvalues on the stalks of the dual of a sheaf

## Main results

* `WebsterWilliamson.isKilledBy_dualStalk_of_mapsSheaf`
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- The stalks of the dual of a sheaf in degree zero. -/
theorem nonempty_dualStalk_iso {P : GeometricPoint S F} {s : ℕ}
    (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint) (m : ℤ)
    (G : Charts.WeilSheaf S F (IntegerRing E)) :
    Nonempty ((dualStalk φ m).obj (op ((Plus.singleFunctor _ 0).obj ((toSystem S F _).obj G))) ≅
      (chartStalk (AlgebraicClosure ℚ_[ℓ]) φ).obj (((sheafMaps _ (IntegerRing E)).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1
          (∅ : Set (SemiInvariant S))))⟦m⟧)).obj (op ((Plus.singleFunctor _ 0).obj G)))) := by
  obtain ⟨a⟩ := Weil.nonempty_toSystem_dualHomology_iso (S := S) (F := F) (R := IntegerRing E)
    (ℓ := ℓ) (j := m)
  exact ⟨((systemStalk φ ⋙ productRep _) ⋙ extendRep _ _ _).mapIso
    ((Weil.dualHomology S F _ ℓ m).mapIso ((singlePlusIso (toSystem S F _)).app G).op ≪≫
      a.app (op ((Plus.singleFunctor _ 0).obj G)))⟩

variable [FiniteDimensional ℚ_[ℓ] E] {V : OpenPart S}
  {A : ObjectProperty (Charts.WeilSheaf S F (IntegerRing E))}
  {X G : Charts.WeilSheaf S F (IntegerRing E)} {m : ℤ}

/-- Let the dual of the sheaves in a class `A` be, on an open part, the sheaf of the maps to a sheaf
of rank one, in the degree `m`. Near a point where such a sheaf is constant over a closed subset,
the eigenvalues on the stalks of its dual are the quotients of the one on the sheaf of rank one by
its own. -/
theorem isKilledBy_dualStalk_of_mapsSheaf
    (i : Nonempty (A.ι.op ⋙ (Plus.singleFunctor _ 0).op ⋙ (sheafMaps _ (IntegerRing E)).obj
      (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) 1
        (∅ : Set (SemiInvariant S))))⟦m⟧) ⋙ Charts.restriction F _ V ≅ A.ι.op ⋙
      (mapsSheaf _ (IntegerRing E) (extendedRestriction _ (IntegerRing E))).obj X ⋙
        Charts.restriction F _ V)) (hG : A G) {P : GeometricPoint S F} (hV : P.point ∈ V.1 F)
    (hG' : IsNearlyAdic (ℓ : IntegerRing E) (levelSystem G ⋙ P.toPoint.sheafFiber))
    {D O : Set (PrimeSpectrum P.scheme.ring)} (hD : IsClosed D) (hO : IsOpen O)
    (hP : P.prime ∈ D ∩ O) (hGD : ∀ i, IsConstantOver (D ∩ O) (levelSheaf G i))
    (hX : VanishesOutside D X) {s : ℕ} (φ : frobeniusPoint^[s] P.toPoint ≅ P.toPoint)
    {u : (IntegerRing E)ˣ} (ε : (systemStalk φ).obj ((toSystem S F _).obj X) ≅
      ⟨adicQuotients ℓ (IntegerRing E), (scalarAut _ u).hom⟩) {B : Set (AlgebraicClosure ℚ_[ℓ])}
    (hB : HasEigenvaluesIn B ((chartStalk _ φ).obj G)) :
    IsKilledBy {α | ∃ β ∈ B, β * α = algebraMap (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) u}
      ((dualStalk φ m).obj (op ((Plus.singleFunctor _ 0).obj ((toSystem S F _).obj G)))) := by
  have := flat_algebraicClosure (E := E)
  have := isAdicComplete_integerRing (ℓ := ℓ) E (IntegerRing E)
  obtain ⟨a⟩ := nonempty_dualStalk_iso φ m G
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := nonempty_mapsSheaf_iso X
  let M := (Plus.singleFunctor (Charts.WeilSheaf S F (IntegerRing E)) 0).op ⋙
    (sheafMaps _ (IntegerRing E)).obj (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ (IntegerRing E)) 1 (∅ : Set (SemiInvariant S))))⟦m⟧)
  obtain ⟨b⟩ := nonempty_comp_systemStalk_iso φ hV (A := A.ι.op ⋙ M)
    (B := A.ι.op ⋙ localMapsSheaf X) ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft A.ι.op
      (Functor.associator _ _ _) ≪≫ i ≪≫ Functor.isoWhiskerLeft A.ι.op (Functor.isoWhiskerRight j
        (Charts.restriction F _ V)) ≪≫ (Functor.associator _ _ _).symm⟩
  exact ObjectProperty.prop_of_retract (P := IsKilledBy _) (.ofIso (a ≪≫
    (productRep _ ⋙ extendRep _ _ _).mapIso (b.app (op ⟨G, hG⟩)))) (isKilledBy_localMapsSheaf
      (K := AlgebraicClosure ℚ_[ℓ]) (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) hD hO hGD hX
        .id hP ε hG' hB)

end WebsterWilliamson
