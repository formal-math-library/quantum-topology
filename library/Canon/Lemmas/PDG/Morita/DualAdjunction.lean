import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution
import Canon.Lemmas.PDG.Derived.CompactAdjunction
import Canon.Lemmas.PDG.Derived.Coproducts
import Canon.Lemmas.PDG.Derived.Fractions
import Canon.Lemmas.PDG.Morita.Derived
import Canon.Lemmas.PDG.Morita.DualPair

/-!
# Tensoring with a finite-dimensional p-complex

Over the ground ring, tensoring with a p-complex that has a dual is left and right adjoint, on
the derived categories, to tensoring with the dual (`PDG.Mod.DualPair.derivedAdjunction`), so it
preserves compact objects (`PDG.Mod.isCompact_derivedTensor`). A functor that becomes such a
tensor functor under equivalences has a left adjoint that does the same
(`PDG.Mod.exists_leftAdjoint_of_iso_derivedTensor`).
-/

noncomputable section

open CategoryTheory Limits

namespace PDG.Mod

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {B : Alg k p δ} [Fact p.Prime] [CharP k p]
  (hB : Function.Bijective (algebraMap k B.carrier)) {P Q : Mod B}

/-- Tensoring with dual complexes gives an adjunction of homotopy categories. -/
def DualPair.homotopyAdjunction (D : DualPair P Q) :
    P.homotopyTensor (B := B) ⊣ Q.homotopyTensor :=
  (D.adjunction hB).quotient (homotopic B) (homotopic B)
    (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (P.homotopic_tensorFunctor h))
    (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (Q.homotopic_tensorFunctor h))

/-- Tensoring with dual complexes gives an adjunction of derived categories. -/
def DualPair.derivedAdjunction (D : DualPair P Q) :
    P.derivedTensor (B := B) ⊣ Q.derivedTensor :=
  letI : CatCommSq (P.homotopyTensor (B := B)) (derivedQ B) (derivedQ B) P.derivedTensor :=
    ⟨(Localization.fac (P.homotopyTensor ⋙ derivedQ B) P.homotopyTensor_inverts (derivedQ B)).symm⟩
  letI : CatCommSq (Q.homotopyTensor (B := B)) (derivedQ B) (derivedQ B) Q.derivedTensor :=
    ⟨(Localization.fac (Q.homotopyTensor ⋙ derivedQ B) Q.homotopyTensor_inverts (derivedQ B)).symm⟩
  (D.homotopyAdjunction hB).localization (derivedQ B) (quasiIso B) (derivedQ B) (quasiIso B)
    P.derivedTensor Q.derivedTensor

include hB in
/-- Tensoring with a finite-dimensional p-complex is left and right adjoint to tensoring with a
p-complex. -/
theorem exists_derivedTensor_adjunctions (P : Mod B) [FiniteDimensional k P.carrier] :
    ∃ Q : Mod B, Nonempty (P.derivedTensor (B := B) ⊣ Q.derivedTensor) ∧
      Nonempty (Q.derivedTensor (B := B) ⊣ P.derivedTensor) := by
  obtain ⟨Q, ⟨D⟩⟩ := exists_dualPair hB P
  exact ⟨Q, ⟨D.derivedAdjunction hB⟩, ⟨D.symm.derivedAdjunction hB⟩⟩

include hB in
/-- Tensoring with a finite-dimensional p-complex preserves compactness. -/
theorem isCompact_derivedTensor (P : Mod B) [FiniteDimensional k P.carrier]
    {X : DerivedCategory B} (hX : IsCompact.{u} X) : IsCompact.{u} (P.derivedTensor.obj X) := by
  obtain ⟨Q, ⟨adj⟩, ⟨adj'⟩⟩ := exists_derivedTensor_adjunctions hB P
  have := hasCoproducts_derivedCategory (A := B)
  have : PreservesColimitsOfSize.{u, u} (Q.derivedTensor (B := B)) :=
    adj'.leftAdjoint_preservesColimits
  exact hX.map_leftAdjoint adj

include hB in
/-- A functor that is tensoring with a finite-dimensional p-complex under equivalences with the
derived category of the ground ring has a left adjoint, which preserves compactness and is
tensoring with a p-complex under the same equivalences. -/
theorem exists_leftAdjoint_of_iso_derivedTensor {A A' : Alg k p δ}
    (E : DerivedCategory B ⥤ DerivedCategory A) [E.IsEquivalence]
    (E' : DerivedCategory B ⥤ DerivedCategory A') [E'.IsEquivalence] (P : Mod B)
    [FiniteDimensional k P.carrier] {R : DerivedCategory A ⥤ DerivedCategory A'}
    (i : E ⋙ R ≅ P.derivedTensor ⋙ E') :
    ∃ (Q : Mod B) (_ : DualPair P Q) (L : DerivedCategory A' ⥤ DerivedCategory A),
      Nonempty (L ⊣ R) ∧ Nonempty (E' ⋙ L ≅ Q.derivedTensor ⋙ E) ∧
      ∀ X, IsCompact.{u} X → IsCompact.{u} (L.obj X) := by
  obtain ⟨Q, ⟨D⟩⟩ := exists_dualPair hB P
  let adj := D.derivedAdjunction hB
  let adj' := D.symm.derivedAdjunction hB
  have := hasCoproducts_derivedCategory (A := A)
  have := hasCoproducts_derivedCategory (A := A')
  let j : E.inv ⋙ P.derivedTensor ⋙ E' ≅ R :=
    Functor.isoWhiskerLeft E.inv i.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.asEquivalence.counitIso R ≪≫ Functor.leftUnitor R
  let adjL := adj'.transport E'.asEquivalence.symm E.asEquivalence.symm j
  refine ⟨Q, D, E'.inv ⋙ Q.derivedTensor ⋙ E, ⟨adjL⟩,
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E'.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _⟩,
    fun X hX => ?_⟩
  have : PreservesColimitsOfSize.{u, u} (P.derivedTensor (B := B)) :=
    adj.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{u, u} R := preservesColimits_of_natIso j
  exact hX.map_leftAdjoint adjL

end PDG.Mod
