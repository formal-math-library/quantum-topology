import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.VacuumValues
import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FrameSchemes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WeightedValues
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordColours

/-!
# Values at words of pure labels

Let `M` be the Levi subgroup of two opposite parabolic subgroups of the dual group of `G`.  If the
values of the left adjoints of Langlands functors of `G` and of `M` agree on the words of pure
labels whose weights have the sum zero, they agree on all words.

## Main results

* `SatakeTheory.MainEquivalence.isZero_vacuumValues`: objects without sections.
* `SatakeTheory.MainEquivalence.agreeOnWords_of_isWeightColour`: functors without values at the
  colours of weights other than zero.
* `SatakeTheory.MainEquivalence.agreeOnWords_of_pureLabels`: values at all words.
-/

universe t u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack Limits
  Pretriangulated LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.CoarseFunctor _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

/-- A full functor has no values at objects without sections. -/
theorem isZero_vacuumValues {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {C : Type*}
    [Category* C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ C} [e.Full] [e.CommShift ℤ] [e.Additive]
    {i : ℤ} {N : StableHomotopy (isStableCategory_qcoh Y)}
    (hN : ∀ f : unitObject Y ⟶ N⟦i⟧, f = 0) : IsZero ((vacuumValues e i).obj N) := by
  have key (f : e.obj (unitObject Y) ⟶ (e.obj N)⟦i⟧) : f = 0 := by
    obtain ⟨g, hg⟩ := e.map_surjective (f ≫ (e.commShiftIso i).inv.app N)
    rw [← cancel_mono ((e.commShiftIso i).inv.app N), zero_comp, ← hg,
      show g = 0 from hN g, e.map_zero]
  have : Subsingleton ((vacuumValues e i).obj N) := ⟨fun f g => (key f).trans (key g).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

section Colours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (x : point k ⟶ schemeDeRham X)

include hGd hD

/-- **Functors that agree on the words of pure labels** of weight zero agree on all words, if they
are zero at the colours of the other weights. -/
theorem agreeOnWords_of_isWeightColour
    (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π)) {G : _}
    (hG : IsRealisation ηM G)
    {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤ AddCommGrpCat.{t}}
    [F.Additive] [F'.Additive]
    (hF : ∀ {d N}, d ≠ 0 → IsWeightColour X ηM ζ d N → IsZero (F.obj N))
    (hF' : ∀ {d N}, d ≠ 0 → IsWeightColour X ηM ζ d N → IsZero (F'.obj N))
    (h : AgreeOnWordsIn x hG.sheaves D₀.functor
      (pureLabels (HasWeight ζ) fun a W => HasWeight (degreeCocharacter k Hd) a W.obj)
      (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F')) :
    AgreeOnWords x hG.sheaves D₀.functor (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F') := by
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hGd
  have := hG.additive_sheaves
  have := additive_ofSheafColours (localSystems X BM)
  refine h.agreeOnWords (fun U => ?_) (fun W => ?_)
    (fun hU hW => hU.tensor (D₀.hasWeight_functor hD.comp_comp_eq hW)) (fun h h' => h.tensor h')
      fun {n b w U} P hU hW h₀ => ?_
  · obtain ⟨S, V, u, r, hV, -, h⟩ := exists_weightParts
      (fun V n => act_weightFunctional_mem_homSubmodule hD.isCentralCocharacter n V) U
    exact ⟨S, inferInstance, fun n => V n, fun n => u n, fun n => r n, fun n => ⟨n, hV n⟩,
      (Finset.sum_coe_sort S fun n => r n ≫ u n).trans h⟩
  · obtain ⟨S, V, u, r, hV, h⟩ := exists_degreeParts W
    exact ⟨S, inferInstance, fun n => V n, fun n => u n, fun n => r n, fun n => ⟨n, hV n⟩,
      (Finset.sum_coe_sort S fun n => r n ≫ u n).trans h⟩
  · have hz {F : sheafColours (localSystems X BM) ⥤ AddCommGrpCat} [F.Additive] (hF) :=
      isZero_obj_labelWords (ζ := ζ) hB hG F hF hU
        (fun j => D₀.hasWeight_functor hD.comp_comp_eq (hW j)) h₀ x P
    exact ⟨hz fun A ⟨d, hd, hA⟩ => hF hd hA, hz fun A ⟨d, hd, hA⟩ => hF' hd hA⟩

end Colours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hη : IsClassifyingStack k Hd η)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} (he : IsLanglandsAdjoint P Pd η e)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)

include hGd hη he hD hηM

/-- **Values that agree on the words of pure labels** of weight zero agree on all words. -/
theorem agreeOnWords_of_pureLabels
    (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard)
    (hE : D.HasEdges X x ζ (unitBijective e)) {A' : Type u} [CommRing A'] [HopfAlgebra k A']
    {π' : Hd →ₐc[k] A'} {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} {ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD' : IsLeviDatum Pd.torus (-l) π' ι' ρ' ζ') (hι : ι'.comp π' = ι.comp π)
    (D' : ParabolicStack π' ι' ρ' η ηM) (hE' : D'.HasEdges X x ζ' (unitBijective e))
    {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
    [ConnectedSpace (PrimeSpectrum H')] {P' : HopfAlgebra.Pinning k H' Λ}
    {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} {L' : StackLine (bunStack X (hopfGroup k H'))}
    {e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L')} (hH' : HopfAlgebra.IsReductive k H')
    (hdual' : P'.IsDual Pd') (hn : P'.simpleRoots.ncard < P.simpleRoots.ncard)
    (he' : IsLanglandsAdjoint P' Pd' ηM e')
    (D₀ : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp Pd.torus) (ι.comp π))
    {G : _} (hG : IsRealisation ηM G) {R : _}
    (a : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) {i : ℤ}
    (h : AgreeOnWordsIn x hG.sheaves D₀.functor
      (pureLabels (HasWeight ζ) fun a W => HasWeight (degreeCocharacter k Hd) a W.obj)
      (ofSheafColours _ ⋙ R ⋙ vacuumValues e i) (ofSheafColours _ ⋙ vacuumValues e' i)) :
    AgreeOnWords x hG.sheaves D₀.functor (ofSheafColours _ ⋙ R ⋙ vacuumValues e i)
      (ofSheafColours _ ⋙ vacuumValues e' i) := by
  have := hGd.1
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hGd
  obtain ⟨_, _, _, c, -, -, -, -, -, hc, -, ⟨adj⟩⟩ := he
  obtain ⟨_, _, _, c', hθ', hθω', hL', hS', hcoeff', hc₁, hc₂, ⟨adj'⟩⟩ := he'
  have := hM H' Λ B P' Pd' hH' hB hdual' hn _ BM ηM L' _ _ c' hθ' hθω' hηM hL' hS' hcoeff'
    hc₁ hc₂ e' adj'
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L') (hD := isStableCategory_qcoh (localSystems X BM)) hc₁
  let := adj'.leftAdjointCommShift ℤ
  have := adj'.left_adjoint_additive
  have := adj'.fullyFaithfulLOfIsIsoUnit.full
  obtain ⟨_, _, _⟩ := exists_isLocalizing_unitBijective hGd hη hc adj
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) (preservesSmallColimits_underlyingPullback_field
      (localSystemsMap X (D.ofLevi ≫ D.toWhole)))
  have := a.right_adjoint_additive
  have hN {N d} (hd : d ≠ 0) (hN : IsWeightColour X ηM ζ d N) :
      (ObjectProperty.localizingClosure.{u} fun E : StableHomotopy (isStableCategory_qcoh
        (localSystems X BM)) => ∃ d ≠ 0, IsWeightColour X ηM ζ d E) N :=
    fun _ _ h => h _ ⟨d, hd, hN⟩
  refine agreeOnWords_of_isWeightColour hGd hD x D₀ hG (F := R ⋙ vacuumValues e i)
    (fun hd hA => ?_) (fun hd hA => ?_) h
  · have key := eq_zero_of_weights hGd hη hηM hD D x hD' hι D' hc adj hE hE' (hN hd hA) a (i := i)
    exact @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun f g => (key f).trans (key g).symm⟩
  · exact isZero_vacuumValues ((prop_obj_of_weights hGd hη hηM hD D x hD' hι D' (unitBijective e)
      hE hE' (hN hd hA) a).2 i)

end SatakeTheory.MainEquivalence

end
