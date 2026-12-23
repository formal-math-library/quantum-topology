import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairAction

/-!
# Universal arrows of Hecke colours over an affine scheme

Hecke colours act on families of half-twisted crystals by universal arrows from products with the
sheaves of the colours, naturally in the colour and in the crystal.  Over an affine scheme with
labelled points of the curve these are arrows on the pairs of bundles that agree off the points.

## Main results

* `SatakeTheory.MainEquivalence.exists_familyArrow`: universal arrows over a 2-fibre product.
* `SatakeTheory.MainEquivalence.exists_pairArrow`: those of Hecke colours.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral LanglandsTheory.Hecke
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

/-- Monoidal functors keep tensor products of functors. -/
def CategoryTheory.Functor.tensorCompIso {D C E : Type*} [Category* D] [Category* C]
    [MonoidalCategory C] [Category* E] [MonoidalCategory E] (F : C ⥤ E) [F.Monoidal]
    (P Q : D ⥤ C) : (P ⋙ F) ⊗ (Q ⋙ F) ≅ (P ⊗ Q) ⋙ F :=
  NatIso.ofComponents (fun d => Functor.Monoidal.μIso F (P.obj d) (Q.obj d)) fun f =>
    Functor.LaxMonoidal.μ_natural F (P.map f) (Q.map f)

namespace SatakeTheory.MainEquivalence

section Families

variable {k : Type u} [Field k] [CharZero k] {W V V' U U' P : ClassicalPrestack k}
  {a : W.toBasedCategory ⥤ᵇ V'.toBasedCategory} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {x : U'.toBasedCategory ⥤ᵇ V'.toBasedCategory} {y : U.toBasedCategory ⥤ᵇ V.toBasedCategory}
  {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory} {f : P.toBasedCategory ⥤ᵇ U'.toBasedCategory}
  {g : P.toBasedCategory ⥤ᵇ U.toBasedCategory}

/-- **Natural universal arrows from products**, over a 2-fibre product. -/
theorem exists_familyArrow {D : Type*} [Category* D] (α : c.comp a ⟶ f.comp x)
    {β : c.comp b ⟶ g.comp y} (hβ : IsPointEquivalence (pairLift c g β))
    (hb : IsUniversallyLeftAdjointable (deRhamMap b)) {K : D ⥤ sheafColours W.deRham}
    {M : D ⥤ sheafColours V'.deRham} {N : D ⥤ sheafColours V.deRham}
    {η : (M ⋙ colourPullback (deRhamMap a)) ⊗ K ⟶ N ⋙ colourPullback (deRhamMap b)}
    (hη : ∀ d, (colourPullback (deRhamMap b)).IsUniversalArrowTo (η.app d)) :
    ∃ η' : ((M ⋙ colourPullback (deRhamMap x)) ⋙ colourPullback (deRhamMap f)) ⊗
          (K ⋙ colourPullback (deRhamMap c)) ⟶
        (N ⋙ colourPullback (deRhamMap y)) ⋙ colourPullback (deRhamMap g),
      ∀ d, (colourPullback (deRhamMap g)).IsUniversalArrowTo (η'.app d) := by
  obtain ⟨j, hj⟩ := exists_iso_isUniversalArrowTo_of_isPointEquivalence hβ hb
  obtain ⟨i, -⟩ := exists_colourPullback_iso α
  rw [colourPullback_deRhamMap_comp, colourPullback_deRhamMap_comp] at i
  let C := colourPullback (deRhamMap c)
  let l : (M ⋙ colourPullback (deRhamMap x)) ⋙ colourPullback (deRhamMap f) ≅
      (M ⋙ colourPullback (deRhamMap a)) ⋙ C := Functor.isoWhiskerLeft M i.symm
  let m := (l ⊗ᵢ Iso.refl (K ⋙ C)) ≪≫ C.tensorCompIso (M ⋙ colourPullback (deRhamMap a)) K
  exact ⟨m.hom ≫ Functor.whiskerRight η C ≫ Functor.whiskerLeft N j.hom, fun d =>
    (Functor.IsUniversalArrowTo.precomp_iff (m.hom.app d) _).2 (hj _ (hη d))⟩

end Families

open DerivedGeometry InfinityCat SSet LanglandsTheory LanglandsStatement.HeckeActionOperad Simplicial
  SatakeTheory.Tori Limits

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} [IsAlgClosed k] [CharZero k]
  [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} {e : Fin (n + 1) → Fin s}
  {z : Fin s → ((algSpec (.of k)).obj (op S) ⟶ X)}

/-- **The universal arrows of Hecke colours over an affine scheme**, naturally in the colour. -/
theorem exists_pairArrow
    (hU : ∀ (σ : ComposableArrows HeckeActionOperad.{u + 1} 1)
      (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card),
      IsUniversallyLeftAdjointable (deRhamMap
        (operationTransport (HeckeChain.toBase χ hχ) (exists_isHomLift_of_leftFibrations hG)
          (existsUnique_factor_of_leftFibrations hG)
          ((SubOperation.toOperation σ).map (pushHom c)))))
    {D : Type*} [Category* D] {M N : D ⥤ sheafColours (rootedTuples L s).deRham}
    {K : D ⥤ sheafColours (labelsActionFibre L e).deRham}
    {η : (M ⋙ colourPullback (deRhamMap (labelsFirst L e))) ⊗ K ⟶
      N ⋙ colourPullback (deRhamMap (labelsLast L e))}
    (hη : ∀ d, (colourPullback (deRhamMap (labelsLast L e))).IsUniversalArrowTo (η.app d))
    {d : graphsComplement (fun i => z (actionLabels.{u} e i)) ≅ U}
    (hd : d.hom ≫ lift v p = graphsComplementι fun i => z (actionLabels.{u} e i))
    {c : (rootedPairsOff L p v).toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
    (α : labelledPairs L d.hom hd ⟶ c.comp (chainRoots L (isStep_colourAction.{u} e))) :
    ∃ η' : ((M ⋙ colourPullback (deRhamMap (overTuples L z))) ⋙ colourPullback (deRhamMap
          (fiberProductFst (restrictRoots L p v) (restrictRoots L p v)))) ⊗
            (K ⋙ colourPullback (deRhamMap c)) ⟶
        (N ⋙ colourPullback (deRhamMap (overTuples L z))) ⋙ colourPullback (deRhamMap
          (fiberProductSnd (restrictRoots L p v) (restrictRoots L p v))),
      ∀ d, (colourPullback (deRhamMap (fiberProductSnd (restrictRoots L p v)
        (restrictRoots L p v)))).IsUniversalArrowTo (η'.app d) :=
  exists_familyArrow (a := labelsFirst L e) (b := labelsLast L e) (chainStart d.hom hd _ α)
    (β := chainFinish d.hom hd _ α) (isPointEquivalence_chainFinish hd _ α)
    (isUniversallyLeftAdjointable_labelsLast hG
      (hU (labelsChain.{u} e) (ModuleOperation.modulePosition (moduleObject.{u + 1} s)))) hη

end SatakeTheory.MainEquivalence

end
