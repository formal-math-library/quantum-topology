import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ContinuedDerivations
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointClassExistence
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointGysinExistence
import Canon.Lemmas.MainEquivalence.Deformations.UniversalDerivation
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ActedValues
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.KilledActions
import Canon.Lemmas.SatakeTheory.Existence.Pairs.StableFiber

/-!
# Operators at a point of the curve continue a derivation of representations

There is a natural derivation of the representations of the dual group that reaches all commutators
of its Lie algebra and comes from a map of Hecke colours.  With the class of a point of the curve as
coefficients this map acts as zero on the object that corepresents the sections of the values of the
Langlands functor.  So its operators on these values continue the Gysin operators of the derivation
on the integrals of products of representations.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_continuesDerivation`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor SatakeTheory.Tori ClassicalLanglands
open CategoryTheory.Triangulated (factorsFiniteSums_obj)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

section Points

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Inverse images of maps that are seen over an open part. -/
theorem IsSeenOver.comp {W : X.left.Opens} {J J' : Type u} {j : J}
    {P : sheafColours (tuplesDeRham X J)} {u : 𝟙_ _ ⟶ P} (h : IsSeenOver W j u) (φ : J → J') :
    IsSeenOver W (φ j) (ε (colourPullback (tuplesDiagonal X φ)) ≫
      (colourPullback (tuplesDiagonal X φ)).map u) := by
  intro Z Z' p a i sq F G g hg
  have h₁ := h ((congrArg (fun q => IsPullback (Hom.points a) (Hom.points i) _ (Hom.points q))
    ((Category.assoc _ _ _).trans (congrArg (p ≫ ·) (tuplesDiagonal_comp_entryPoint φ j))).symm).mp
      sq) hg
  obtain ⟨v, _, -⟩ := areIdentified_colourPullback (φ := p) (ψ := tuplesDiagonal X φ) rfl
  rw [← NatTrans.IsMonoidal.unit (τ := v.hom), Category.assoc, ← v.hom.naturality,
    Functor.LaxMonoidal.comp_ε, Functor.comp_map] at h₁
  rw [← cancel_mono (G ◁ v.hom.app P)]
  simpa using h₁

variable {W : Prestack k} {A : Type*} [Category* A] [MonoidalCategory A] {V : A ⥤ sheafColours W}
  [V.Monoidal] {Q : A} {G : sheafColours (tuplesDeRham X PUnit.{u + 1})}

/-- Maps with coefficients in a crystal on the curve, at a point of the curve. -/
theorem exists_pointOperator_eq (τ : 𝟙_ _ ⟶ G) {T : sheafColours (localSystems X W)}
    (g : (ColourProduct.pointValues X V).obj Q ⊗
      (colourPullback (withTuplesTuple X W PUnit)).obj G ⟶
        (colourPullback (forgetTuple X W PUnit)).obj T) :
    ∃ t : (atOnePoint X W).obj ((labelValues X V).obj Q ⊗ (colourPullback (spreadProj X W _)).obj
        ((colourPullback (tuplesDiagonal X fun _ => (⟨0⟩ : Labels.{u} 0))).obj G)) ⟶
          (colourPullback (forgetTuple X W PUnit)).obj T, ∀ {U : A} (w : U ⟶ U ⊗ Q),
      pointOperator (withCoefficients (labelValues X V) w ((ρ_ _).inv ≫ _ ◁
          (ε (colourPullback (spreadProj X W _)) ≫ (colourPullback (spreadProj X W _)).map
            (ε (colourPullback (tuplesDiagonal X fun _ => (⟨0⟩ : Labels.{u} 0))) ≫
              (colourPullback (tuplesDiagonal X fun _ => (⟨0⟩ : Labels.{u} 0))).map τ)))) t =
        withCoefficients (ColourProduct.pointValues X V) w ((ρ_ _).inv ≫
          _ ◁ (ε _ ≫ (colourPullback (withTuplesTuple X W PUnit)).map τ) ≫ g) := by
  let R := colourPullback (tuplesDiagonal X fun _ : PUnit.{u + 1} => (⟨0⟩ : Labels.{u} 0))
  let R' := colourPullback (spreadProj X W (Labels.{u} 0))
  obtain ⟨v, _, -⟩ : AreIdentified ((R ⋙ R') ⋙ atOnePoint X W)
      (colourPullback (withTuplesTuple X W PUnit)) :=
    (AreIdentified.assoc _ _ _).trans (areIdentified_colourPullback₃ (by
      rw [← Category.assoc, Category.assoc (restrictToTuple X W PUnit),
        restrictToTuple_spreadDiagonal_spreadProj, Category.assoc, ← tuplesDiagonal_comp]
      exact (congrArg (_ ≫ ·) (tuplesDiagonal_id X)).trans (Category.comp_id _)))
  let m := eqToIso (atOnePoint_labelValues (X := X) (V := V) Q)
  refine ⟨δ (atOnePoint X W) _ ((R ⋙ R').obj G) ≫ (m.hom ⊗ₘ v.hom.app G) ≫ g, fun {U} w => ?_⟩
  rw [pointOperator_withCoefficients]
  refine congrArg (withCoefficients _ w) ?_
  have h := map_unit_whiskerLeft m (v.hom.app G) (ε (R ⋙ R') ≫ (R ⋙ R').map τ)
  rw [map_unit_comp_app v, Functor.LaxMonoidal.comp_ε, Functor.comp_map, Category.assoc,
    ← Functor.map_comp] at h
  exact inv_comp_eq_of_comp_eq m g h

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}

omit [Algebra.FiniteType k Hd] in
/-- **Operators of a map of Hecke colours that acts as zero**, at a point of the curve: if the
commutators of the map are the Gysin operators of a natural derivation with coefficients in a
crystal `G` on the curve, then operators on the values of the Langlands functor continue the
operators of the derivation. -/
theorem exists_continuesDerivation_of_isCommutator {χ : RatioFamily.{u, u + 1} L}
    {hχ : IsDetRatio χ} {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {hG : HopfAlgebra.IsReductive k H} {P : HopfAlgebra.Pinning k H Λ}
    (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
    (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    {hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (automorphicFamily.proj k H X)) (mapHo S)}
    [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
    {a₀ : heckeColours k H X 0 ⊗ (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive]
    {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {ℓ H' : sheafColours (point k)}
    {τ' : 𝟙_ _ ⟶ T} {σ : T ⟶ (constantColour _).obj ℓ}
    {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H'} {s : ℓ ⟶ H'}
    (hs : IsDiagonalClass τ' σ h₀ s)
    (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
    {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}
    {i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj (hoObj (structureSheaf _)) ≅
      𝟙_ _} {Q : FDComod.{u, u} k Hd} {w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q}
    {P₀ : sheafColours (tuplesDeRham X (Labels.{u} 0))} {v : 𝟙_ _ ⟶ P₀}
    (hv : ∃ (C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))))
      (j : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅
        ((labelValues X V).obj Q ⊗ (colourPullback (spreadProj X BG _)).obj P₀) ⊗
          (constantColour _).obj ℓ)
      (κ : (hoSatake hG hS.1 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS.1 0).obj C)
      (d : ∀ U, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
        (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
          (atLabel (⟨0⟩ : Labels.{u} 1)).obj (((labelValues X V).obj Q ⊗
            (colourPullback (spreadProj X BG _)).obj P₀) ⊗ (constantColour _).obj ℓ)),
      (∀ U, IsGysinOperator τ' σ (withCoefficients (labelValues X V) (w.app U) ((ρ_ _).inv ≫
        _ ◁ (ε (colourPullback (spreadProj X BG _)) ≫
          (colourPullback (spreadProj X BG _)).map v))) (d U)) ∧
      (∀ U, IsCommutator hΦ ((labelValues X V).obj U) h (hoSatakeHom hG hS.1 hΦ i j κ)
        (atUnit (fun _ => 0) (d U))) ∧
      ((hoHeckeValue hG a₀).map κ).app
        (e.obj (hoObj (structureSheaf (localSystems X BG)))) = 0)
    {T₁ : sheafColours (localSystems X BG)}
    {t : (atOnePoint X BG).obj ((labelValues X V).obj Q ⊗
      (colourPullback (spreadProj X BG _)).obj P₀) ⟶
        (colourPullback (forgetTuple X BG PUnit)).obj T₁}
    {γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X BG PUnit)).obj T₁}
    (ht : ∀ U, pointOperator (withCoefficients (labelValues X V) (w.app U) ((ρ_ _).inv ≫ _ ◁
      (ε (colourPullback (spreadProj X BG _)) ≫ (colourPullback (spreadProj X BG _)).map v))) t =
        withCoefficients (ColourProduct.pointValues X V) (w.app U) γ) (F : HoHalfTwisted L) :
    ∃ b, ContinuesDerivation V w γ (M := (toColours _).obj
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (localSystems X BG)) c).obj F)) b := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS : IsPerfectArtinStack (localSystems X BG) := isPerfectArtinStack_localSystems hGd hη
  obtain ⟨hR, -⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hC hR hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hC hR hA)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hLS.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_halfTwisted L) hc
  obtain ⟨C, j, κ, d, hd, hd', hκ⟩ := hv
  obtain ⟨β, hβ⟩ := exists_isActedOperator hG hS.1 hΦ i j κ hS hLS hc' F
  obtain ⟨b, hb⟩ := hβ.exists_continuesOperators hU hS.2.1 hLS adj
    (factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hLS)) ha₀ hκ hs hℓ t hd
      (isCommutator_zero_of_monoidal hd') hd'
  exact ⟨b, funext ht ▸ hb⟩

/-- **Operators at a point of the curve**: there is a natural derivation of the representations that
reaches all commutators of the Lie algebra, such that its Gysin operators at a point of the curve on
the integrals of products are continued by operators on the values of the Langlands functor. -/
theorem exists_continuesDerivation {θ : X.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
    (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
    (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] [V.Full]
    (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U))) :
    ∃ (z : point k ⟶ tuplesDeRham X PUnit.{u + 1}) (G : sheafColours (tuplesDeRham X PUnit.{u + 1}))
      (ℓ : sheafColours (point k)) (τ : 𝟙_ _ ⟶ G) (χ : G ⟶ (constantColour _).obj ℓ)
      (Q : FDComod.{u, u} k Hd) (w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q)
      (γ : (ColourProduct.pointValues X V).obj Q ⟶ (colourPullback (forgetTuple X BG PUnit)).obj
        (pointCoefficients z ℓ ((ColourProduct.pointValues X V).obj Q))),
      Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
        StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)) ∧
      IsPointClass z τ χ ∧ IsPointGysin z τ χ γ ∧
        (∀ ξ ξ' : HopfAlgebra.PointDerivation k Hd, w.Reaches ⁅ξ, ξ'⁆) ∧
        ∀ F : StableHomotopy (isStableCategory_halfTwisted L),
          ∃ b, ContinuesDerivation V w γ (M := (toColours _).obj
            ((StableHomotopy.map (isStableCategory_halfTwisted L)
              (isStableCategory_qcoh (localSystems X BG)) c).obj F)) b := by
  have hcorep := isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff
  obtain ⟨hR, hC⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hΦ := keepsOperations_mapHo hG hS.1
  have h (n : ℕ) : Nonempty (Preadditive
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))) :=
    have := (isCoCartesianFibration_automorphicFamily X hG).1
    have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
    nonempty_preadditive_fiber (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))
  let (n : ℕ) : Preadditive
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n)) := (h n).some
  have := CoarseFunctor.isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcorep hc' hc
  let adj := Adjunction.ofIsRightAdjoint (StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  obtain ⟨a₀, ha₀⟩ := exists_isHeckeValue (hC L χ hχ) hR hA 0
  obtain ⟨i⟩ := RankOne.nonempty_objColour_structureSheaf_iso
    (isCoCartesianFamily_moduleFamilyProj k) (spreadPrestack X BG (Labels.{u} 0))
  have hℓ : Nonempty ((toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧) ≅ _) := ⟨Iso.refl _⟩
  obtain ⟨T, τ', σ, H', h₀, s, hs⟩ := exists_isDiagonalClass (X := X) hℓ
  obtain ⟨W, Q, w, _, hw, hW⟩ := exists_killedOperator hθ hθω hG hGd hdual hη hL hS hcoeff hc hc'
    adj hV hΦ ha₀ hs hℓ (fun j => by fin_cases j <;> simp) i
  obtain ⟨z, G, τ, χ', hz, hτ⟩ := exists_isPointClass W hℓ
  obtain ⟨γ, g, hγ, hg⟩ := hz.exists_isPointGysin ((ColourProduct.pointValues X V).obj Q)
  obtain ⟨t, ht⟩ := exists_pointOperator_eq τ g
  have h₁ (U) := (ht (w.app U)).trans
    (congrArg (withCoefficients (ColourProduct.pointValues X V) (w.app U)) hγ)
  have h₅ := hW (hτ.comp fun _ => (⟨0⟩ : Labels.{u} 0))
  have h₆ := exists_continuesDerivation_of_isCommutator hGd hη hS hc hc' adj ha₀ hs hℓ h₅ h₁
  exact ⟨z, G, _, τ, χ', Q, w, γ, hℓ, hz, ⟨g, hγ, hg⟩, hw, h₆⟩

end SatakeTheory.MainEquivalence
