import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Localisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LargeComplexes

/-!
# Sections with support, with coefficients in the algebraic closure

A complex whose restriction to an open part vanishes agrees with its sections with support outside
the open part.

## Main results

* `WebsterWilliamson.exists_support_natTrans`
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

/-- A right adjoint of a linear functor is linear. -/
theorem linear_of_adjunction {R A B : Type*} [CommRing R] [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B] {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    [F.Linear R] : G.Linear R where
  map_smul f r := (adj.homEquiv _ _).symm.injective (by
    simp [Adjunction.homEquiv_counit, F.map_smul])

open QuotientStack Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

omit [FiniteDimensional ℚ_[ℓ] E] in
/-- A complex whose restriction to an open part vanishes agrees with its sections with support
outside the open part. -/
theorem exists_support_natTrans (U : OpenPart S) : ∃ ε : largeSupport (F := F) E U ⟶ 𝟭 _,
    ∀ X, IsZero ((largeOpen E U).obj X) → IsIso (ε.app X) := by
  let L := restriction F U (IntegerRing E)
  let adj : L.leftAdjoint ⊣ L := .ofIsRightAdjoint L
  let adj' : L ⊣ L.rightAdjoint := .ofIsLeftAdjoint L
  have : (L ⋙ L.rightAdjoint).Linear (IntegerRing E) := linear_of_adjunction (adj'.comp adj)
  let J := (L ⋙ L.rightAdjoint).rightDerivedFunctorPlus
  let _ : J.CommShift ℤ := (L ⋙ L.rightAdjoint).rightDerivedPlusCommShift
  have : J.IsTriangulated := Functor.isTriangulated_rightDerivedFunctorPlus _
  let J' := ScalarExtension.mapKaroubi (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) J
  obtain ⟨τ, η, h⟩ := ScalarExtension.exists_isLocalisation (A' := largeSupport E U) (C' := J')
    (isLocalisation_directImage adj adj') (ScalarExtension.ofKaroubiIso _ _)
      (ScalarExtension.ofKaroubiIso _ _)
  refine ⟨τ, fun X hX ↦ ?_⟩
  obtain ⟨-, ⟨e⟩, -⟩ := nonempty_openExtension_comp_iso adj adj'
  let e' : largeOpen E U ⋙ J' ≅ J' := ScalarExtension.karoubiNatIso <|
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ScalarExtension.ofKaroubiIso _ _) J' ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (ScalarExtension.ofKaroubiIso _ J) ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e _ ≪≫
            (ScalarExtension.ofKaroubiIso _ J).symm
  obtain ⟨δ, hδ⟩ := h.1 X
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hδ).1
    ((J'.map_isZero hX).of_iso (e'.symm.app X))

instance (U : OpenPart S) {P : (lisseEtaleTopology S F).Point} {r : ℕ}
    (f : frobeniusPoint^[r] P ≅ P) (j : ℤ) :
    (largeSupport E U ⋙ largeCohomology f j).IsHomological := by
  let G := (supportPart F (IntegerRing E) U).rightDerivedFunctorPlus
  let _ : G.CommShift ℤ := (supportPart F (IntegerRing E) U).rightDerivedPlusCommShift
  have : G.IsTriangulated := Functor.isTriangulated_rightDerivedFunctorPlus _
  have := flat_algebraicClosure (E := E)
  exact inferInstanceAs (ScalarExtension.mapKaroubi _ _ G ⋙ largeCohomology f j).IsHomological

end WebsterWilliamson
