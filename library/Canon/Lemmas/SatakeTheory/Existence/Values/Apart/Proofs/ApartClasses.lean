import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.UniversalElements

/-!
# Joins of half-twisted sheaves at disjoint labels

The chains with a frame and a step for each of several disjoint labels map to the Grassmannian of
each label and to that of all labels.  For half-twisted sheaves over the labels and their join the
product of the restrictions to the Grassmannians of the labels is the restriction to that of the
join, universally.

## Main definitions and results

* `SatakeTheory.LocalHecke.firstClass`: classes on the chains with a frame.
* `SatakeTheory.LocalHecke.pullbackClass_apartPoint`,
  `SatakeTheory.LocalHecke.pullbackClass_labelsGrassmannian`: classes of restrictions.
* `SatakeTheory.LocalHecke.exists_isUniversalArrowTo_apartJoin`: joins at disjoint labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  Simplicial
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

section

variable {ρ σ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ) (hσ : IsParallel σ)

/-- The class on the chains with a frame of a class on the chains. -/
@[reducible] def firstClass :=
  pullbackClass
    (deRhamMap (elementsProj (localFibre hL ρ) (firstFrames hL hρ)) ≫ (chainsIso hL ρ).hom)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Classes on parts of chains, on the chains with a frame. -/
theorem pullbackClass_elementsProj (f : ρ ⟶ σ)
    (s : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL) σ)) :
    pullbackClass (deRhamMap (elementsProj (localFibre hL ρ) (firstFrames hL hρ)))
        (pullbackClass (deRhamMap (localTransport hL f)) (pullbackClass (chainsIso hL σ).hom s)) =
      firstClass hL hρ (pullbackClass (pointTransport hL f) s) := by
  rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Category.assoc,
    ← chainsIso_pointTransport, ← Category.assoc, pullbackClass_pullbackClass]

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Classes on parts of chains with a frame. -/
theorem pullbackClass_firstTransport (f : ρ ⟶ σ)
    (s : SheafClasses (operationPrestack _ _ (leftFibrations_localPoints hL) σ)) :
    pullbackClass (deRhamMap (firstTransport hL hρ hσ f)) (firstClass hL hσ s) =
      firstClass hL hρ (pullbackClass (pointTransport hL f) s) := by
  rw [← pullbackClass_elementsProj, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
    pullbackClass_pullbackClass, ← deRhamMap_comp, ← Category.assoc, ← deRhamMap_comp]
  rfl

end

section

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) (n : ℕ)

/-- The class of a restriction to the Grassmannian on the chains with a frame. -/
theorem pullbackClass_firstGrassmannian (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hx : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour.{u} n)) :
    pullbackClass (deRhamMap (firstGrassmannian hL hH n))
        (sheafClass (grassmannianRestriction M.1 hM)) =
      firstClass hL (isParallel_identity n) (crystalClass hL hx (alone (heckeColour.{u} n))) := by
  refine (congrArg _ (sheafClass_grassmannianRestriction hL M hM hx)).trans
    ((pullbackClass_pullbackClass _ _ _).trans ?_)
  refine congrArg (fun g => pullbackClass g _) ?_
  rw [← Category.assoc, ← deRhamMap_comp, firstGrassmannian_comp_grassmannianChains]

include hH hA in
/-- The class at a member of a tuple is that of the member alone. -/
theorem pullbackClass_toMember {S : FactorisationOperad.{u + 1}}
    (r : Fin (FactorisationOperad.toFinPtd.obj S).card) {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap S r) θ)
    (hx : (twistedIndex k H X).obj x = S)
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (S.colour r)) :
    pullbackClass (pointTransport hL (toMember S r)) (crystalClass hL hx r) =
      pullbackClass (pointTransport hL (toAlone S r))
        (crystalClass hL hy (alone (S.colour r))) := by
  have hO : IsBijectivePart (toAlone S r) :=
    isBijectivePart_pushHom (σ := ComposableArrows.mk₁ (SatakeTheory.positionMap S r))
      fun p q hp hq => ((positionMap_eq_some_iff S r p).1 hp).trans
        ((positionMap_eq_some_iff S r q).1 hq).symm
  refine ((pullbackClass_crystalClass hL hH hA (c := alone (S.colour r))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (n := 1) (input := fun _ => r)
    (Subsingleton.strictMono _) (fun a => ?_) hO hθ hx hy).trans (Fin.prod_univ_one _)).symm
  exact (positionMap_eq_some_iff S r a).trans ⟨fun h => ⟨0, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

variable (a : Fin (n + 1)) {x : TwistedHo k H X}
  (hx : (twistedIndex k H X).obj x = steps (n + 1))

include hA in
/-- The class of a value at its label, on the chains with a frame over a step. -/
theorem pullbackClass_stepGrassmannian {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {θ : x ⟶ HomotopyCategory.mk M} (hθ : (twistedIndex k H X).IsStronglyCocartesian
      (SatakeTheory.positionMap (steps (n + 1)) a) θ)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))) :
    pullbackClass (deRhamMap (stepGrassmannian hL hH n a))
        (sheafClass (grassmannianRestriction M.1 hM)) =
      firstClass hL (isParallel_colourIdentity (steps (n + 1)) a rfl) (crystalClass hL hx a) := by
  have hy := IsHomLift.codomain_eq (twistedIndex k H X)
    (SatakeTheory.positionMap (steps (n + 1)) a) θ
  obtain ⟨α⟩ := (exists_stepGrassmannian hL hH n a).choose_spec.2
  refine (bijective_pullbackClass
    (isPointEquivalence_memberStep hL hH n a).isPointwiseEquivalence).1
      (Eq.trans ?_ (pullbackClass_firstTransport hL _ _ _ _).symm)
  refine ((pullbackClass_pullbackClass _ _ _).trans (congrArg (fun m => pullbackClass m _)
    (deRhamMap_comp _ _).symm)).trans ?_
  refine (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) _).trans ?_
  refine ((congrArg (fun m => pullbackClass m _) (deRhamMap_comp _ _)).trans
    (pullbackClass_pullbackClass _ _ _).symm).trans ?_
  refine (congrArg _ (pullbackClass_firstGrassmannian hL hH 0 M hM hy)).trans ?_
  refine (pullbackClass_firstTransport hL _ _ _ _).trans ?_
  exact congrArg _ (pullbackClass_toMember hL hH hA (S := steps (n + 1)) a hθ hx hy).symm

include hA in
/-- **The class of a value at its label**, on steps at disjoint labels. -/
theorem pullbackClass_apartPoint {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {θ : x ⟶ HomotopyCategory.mk M} (hθ : (twistedIndex k H X).IsStronglyCocartesian
      (SatakeTheory.positionMap (steps (n + 1)) a) θ)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0))) :
    pullbackClass (deRhamMap (apartPoint hL hH n a))
        (sheafClass (grassmannianRestriction M.1 hM)) =
      firstClass hL (isParallel_apartSteps n)
        (pullbackClass (pointTransport hL (toStep n a)) (crystalClass hL hx a)) := by
  refine ((congrArg (fun m => pullbackClass m _) (deRhamMap_comp _ _)).trans
    (pullbackClass_pullbackClass _ _ _).symm).trans ?_
  exact (congrArg _ (pullbackClass_stepGrassmannian hL hH hA n a hx hθ hM)).trans
    (pullbackClass_firstTransport hL _ _ _ _)

include hA in
/-- **The class of a restriction to disjoint labels**, on the chains with a frame. -/
theorem pullbackClass_labelsGrassmannian {N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {z : TwistedHo k H X} {ζ : HomotopyCategory.mk N ⟶ z}
    (hζ : (twistedIndex k H X).IsStronglyCocartesian (separateLabels n) ζ)
    (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hz : (twistedIndex k H X).obj z = FactorisationOperad.single ⟨n, ⊥, true⟩) :
    pullbackClass (deRhamMap (labelsGrassmannian hL hH n)) (pullbackClass (deRhamMap
        (disjointGrassmannianι k H X n)) (sheafClass (grassmannianRestriction N.1 hN))) =
      firstClass hL (isParallel_colourIdentity (FactorisationOperad.single ⟨n, ⊥, true⟩)
        (0 : Fin 1) rfl) (crystalClass hL hz (0 : Fin 1)) := by
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (separateLabels n) ζ
  obtain ⟨α⟩ := (exists_labelsGrassmannian hL hH n).choose_spec.2
  refine (bijective_pullbackClass
    (isPointEquivalence_separateStep hL hH n).isPointwiseEquivalence).1
      (Eq.trans ?_ (pullbackClass_firstTransport hL _ _ _ _).symm)
  refine ((pullbackClass_pullbackClass _ _ _).trans (congrArg (fun m => pullbackClass m _)
    (deRhamMap_comp _ _).symm)).trans ?_
  refine (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) _).trans ?_
  refine ((pullbackClass_pullbackClass _ _ _).trans (congrArg (fun m => pullbackClass m _)
    (deRhamMap_comp _ _).symm)).trans ?_
  change pullbackClass (deRhamMap (joinedGrassmannian hL hH n)) _ = _
  refine ((congrArg (fun m => pullbackClass m _) (deRhamMap_comp _ _)).trans
    (pullbackClass_pullbackClass _ _ _).symm).trans ?_
  refine (congrArg _ (pullbackClass_firstGrassmannian hL hH n N hN hx)).trans ?_
  refine (pullbackClass_firstTransport hL _ _ _ _).trans ?_
  exact congrArg _ (pullbackClass_crystalClass_alone hL hH hA rfl hζ hx hz).symm

end

section

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) (n : ℕ)

include hH in
/-- **Joins of half-twisted sheaves over disjoint labels**, on the chains with a frame. -/
theorem exists_isUniversalArrowTo_firstTransport {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    {c : Fin Z.index.card}
    (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
    (ho : JoinsApart (toOutputIdentity c f)) {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian f θ) (hx : (twistedIndex k H X).obj x = Y)
    (hy : (twistedIndex k H X).obj y = Z) (hρ : IsParallel ⟨Y, Z, f, c⟩)
    (hσ : IsParallel (colourIdentity Z c)) {V : ClassicalPrestack k}
    {E : (firstChains hL hσ).toBasedCategory ⥤ᵇ V.toBasedCategory} (hE : IsPointEquivalence E)
    {J : (QCoh V.deRham : SSet.{u + 1}) _⦋0⦌}
    (hJ : pullbackClass (deRhamMap E) (sheafClass J) = firstClass hL hσ (crystalClass hL hy c)) :
    ∃ (K : (QCoh (firstChains hL hρ).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj K ≅ (hoPullback ((firstTransport hL hρ hσ (toOutputIdentity c f)).comp E)).obj
        (hoObj J)),
      (hoPullback
        ((firstTransport hL hρ hσ (toOutputIdentity c f)).comp E)).IsUniversalArrowTo η.hom ∧
      sheafClass K = ∏ a, firstClass hL hρ
        (pullbackClass (pointTransport hL (toInputIdentity (h a))) (crystalClass hL hx a)) := by
  obtain ⟨K₀, J₀, η, hη, hK, hJ₀⟩ := exists_iso_of_isStronglyCocartesian hL hH h ho hθ hx hy
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_elements
    (isUniversallyLeftAdjointable_toOutputIdentity hL hH f c) hη
    (firstFramesMap hL hρ hσ (toOutputIdentity c f))
    (bijective_firstFramesMap_of_surjective hL hρ hσ ho.surjective) hE (J := J)
    (hJ.trans ((congrArg _ hJ₀).trans (pullbackClass_pullbackClass _ _ _)).symm)
  exact ⟨_, η', hη', (pullbackClass_sheafClass _ _).symm.trans ((congrArg _ hK).trans
    ((map_prod _ _ _).trans (Finset.prod_congr rfl fun a _ =>
      pullbackClass_elementsProj hL hρ _ _)))⟩

include hA in
/-- **Joins of values at disjoint labels**: the product of the values at their labels is the
restriction to the Grassmannian with disjoint labels, universally. -/
theorem exists_isUniversalArrowTo_apartJoin {x : TwistedHo k H X}
    {N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} {θ : x ⟶ HomotopyCategory.mk N}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (joinSteps n (Equiv.refl _)) θ)
    (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    {M : Fin (n + 1) → (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : ∀ a, (M a).1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} 0)))
    {χ : ∀ a, x ⟶ HomotopyCategory.mk (M a)}
    (hχ : ∀ a, (twistedIndex k H X).IsStronglyCocartesian
      (SatakeTheory.positionMap (steps (n + 1)) a) (χ a)) :
    ∃ (K : (QCoh (firstChains hL (isParallel_apartSteps n)).deRham : SSet.{u + 1}) _⦋0⦌)
      (η : hoObj K ≅ (hoPullback (apartJoin hL hH n)).obj (hoObj
        ((ClassicalPrestack.dmodPullback (disjointGrassmannianι k H X n)).app _
          (grassmannianRestriction N.1 hN)))),
      (hoPullback (apartJoin hL hH n)).IsUniversalArrowTo η.hom ∧
      sheafClass K = ∏ a, pullbackClass (deRhamMap (apartPoint hL hH n a))
        (sheafClass (grassmannianRestriction (M a).1 (hM a))) := by
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (joinSteps n (Equiv.refl _)) θ
  obtain ⟨z, ζ, hζ⟩ := (hasTuples_automorphicFamily hH hA).hasImages (separateLabels n)
    (HomotopyCategory.mk N) (IsHomLift.codomain_eq (twistedIndex k H X)
      (joinSteps n (Equiv.refl _)) θ)
  have hz := IsHomLift.codomain_eq (twistedIndex k H X) (separateLabels n) ζ
  obtain ⟨K₀, J₀, η, hη, hK, hJ⟩ := exists_iso_of_isStronglyCocartesian hL hH
    (f := separateSteps n) (c := (0 : Fin 1)) (positionMap_separateSteps n)
    (joinsApart_toOutputPart (ρ := apartSteps n) (eq_of_meets_apartSteps n))
    (isStronglyCocartesian_comp hθ hζ rfl) hx hz
  obtain ⟨K, η, hη, hK⟩ := exists_isUniversalArrowTo_firstTransport hL hH (f := separateSteps n)
    (c := (0 : Fin 1)) (positionMap_separateSteps n)
    (joinsApart_toOutputPart (ρ := apartSteps n) (eq_of_meets_apartSteps n))
    (isStronglyCocartesian_comp hθ hζ rfl) hx hz (isParallel_apartSteps n)
    (isParallel_colourIdentity (FactorisationOperad.single ⟨n, ⊥, true⟩) (0 : Fin 1) rfl)
    (exists_labelsGrassmannian hL hH n).choose_spec.1 ((congrArg _
      (pullbackClass_sheafClass _ _).symm).trans
        (pullbackClass_labelsGrassmannian hL hH hA n hζ hN hz))
  exact ⟨K, η, hη, hK.trans (Finset.prod_congr rfl fun a _ =>
    (pullbackClass_apartPoint hL hH hA n a hx (hχ a) (hM a)).symm)⟩

end

end SatakeTheory.LocalHecke

end
