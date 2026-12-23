import Canon.Lemmas.MainEquivalence.Exchange.Proofs.RelabelledColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.WordActions
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DeepValues
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.VanishingEmbeddings
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepWord
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RepresentationWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordClasses

/-!
# Values of words and deep bounds for the degrees of bundles

A half-twisted crystal on the stack of bundles may vanish at the bundles whose degrees have given
bounds.  A word of representations of the dual group changes the bounds by weights of its labels if
they are deep.  So the values of deep words vanish below the stratum where the words begin.

## Main results

* `SatakeTheory.MainEquivalence.CrystalWords.exists_forall_vanishing`: where values vanish.
* `SatakeTheory.MainEquivalence.eventually_vanishingValues`: the values of deep words.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet TensorProduct CurveField DerivedGeometry HopfAlgebra
  LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor _root_.MainEquivalence Opposite
  Filter ClassicalLanglands DerivedGeometry.Prestack
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.flat_hopfGroup
  Tori.locallyOfFinitePresentation_hopfGroup

/-- The weights of a dual are at most `c` if the opposites of the weights are. -/
theorem hasWeightsLE_of_exactPairing {k A Y : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    [AddCommGroup Y] {φ : A →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ} {c : ℤ}
    {U U' : FDComod.{u, u} k A} (h : ExactPairing U U')
    (hU : HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k (-l)).comp φ) c U.toComod) :
    HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ) c U'.toComod := by
  have := BraidedCategory.exactPairing_swap U U'
  refine hasWeightsLE_comp_iff.2 fun χ hχ => by_contra fun h => ?_
  exact FDComod.weightSpace_neg_ne_bot φ (V' := U) h
    (hasWeightsLE_comp_iff.1 hU (-χ) (by simpa using hχ))

section Classes

variable {k : Type u} [Field k] [CharZero k] {BG : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {η : classifyingPoints k Hd ⟶ BG.obj} {K : 𝒱 ⥤ FDComod.{u, u} k Hd} [K.Monoidal] {G : _}
  {hR : IsRealisation η G} {V : 𝒱ᵒᵖ ⥤ sheafColours BG} [V.Monoidal]

/-- Sheaves that are dual to those of representations belong to the duals. -/
theorem DualPairing.exists_isRepresentationClass (e : DualPairing (K ⋙ hR.sheaves) V) (U : 𝒱) :
    ∃ U' : FDComod.{u, u} k Hd, Nonempty (ExactPairing (K.obj U) U') ∧
      IsRepresentationClass η (degreeZero U') (toSkeleton (V.obj (op U))) := by
  obtain ⟨r⟩ := FDComod.nonempty_hasRightDual (K.obj U)
  let _ := r.exact
  let _ := BraidedCategory.exactPairing_swap (K.obj U) r.rightDual
  let h := Functor.Monoidal.mapExactPairing hR.sheaves r.rightDual (K.obj U)
  exact ⟨r.rightDual, ⟨r.exact⟩, CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨leftDualIso h (e.exact U)⟩ ▸ hR.isRepresentationClass_sheaves r.rightDual⟩

end Classes

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {x : Prestack.point k ⟶ schemeDeRham X}
  {F : Type u} [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hG hGd hdual hη hψ hδ

section Words

variable {ι Y : Type u} [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} [D.P.IsReduced]
  {b : D.P.Base} {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i))
  (hD : D.torus = P.torus) (hb : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hl : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] {V' : 𝒱ᵒᵖ ⥤ sheafColours BG} [V'.Monoidal] {U : 𝒱}
  {W : HoHalfTwisted L ⥤ HoHalfTwisted L} (A : CrystalWords hS.1 hl x V' U W
    (satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hS.1))

include hD hb

/-- **Values of words on half-twisted crystals** vanish on the bundles whose bounds are smaller by
the weights of the labels. -/
theorem CrystalWords.exists_forall_vanishing :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, CellDatum.weightMatrix V i j * θ j) →
      ∀ {a : LabelWord x 𝒱} {U' : Labels.{u} a.length → FDComod.{u, u} k Hd}
        (_ : ∀ j, IsRepresentationClass η (degreeZero (U' j))
          (toSkeleton (V'.obj (op (wordLabel a j)))))
        {p : b.support → Labels.{u} a.length → ℤ}
        (_ : ∀ i j, HasWeightsLE ((AddMonoidAlgebra.mapDomainBialgHom k
          (Module.Dual.eval ℤ Λ ((V i).weight 0)).toAddMonoidHom).comp Pd.torus) (p i j)
            (U' j).toComod)
        {θ' : b.support → ℤ}, (∀ i, θ i + ∑ j, p i j ≤ θ' i) →
        let B (θ : b.support → ℤ) : ObjectProperty (bunStack X (hopfGroup k H)).obj :=
          fun y => ∀ i, (restriction C y).family.LineDegreeLE (V i).c δ (genus k F) (θ i)
        ∀ {T}, vanishingHalfTwisted L (B θ') T →
          vanishingHalfTwistedProd L (B θ) _ ((A.modules.obj a).obj T) := by
  obtain ⟨N, hN⟩ := exists_forall_vanishing_of_moduleAction hG hGd hdual hη hS hl V hD hb hψ hδ
  refine ⟨N, fun θ hθ a U' hU' p hp θ' hθ' => ?_⟩
  intro B T hT
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (toSkeleton (a.colour V'))
  obtain ⟨i⟩ : Nonempty ((toSheafColours _).obj (hoObj O) ≅ a.colour V') :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hO
  obtain ⟨E⟩ := A.nonempty_moduleAction a T i
  have hB : (bunStack X (hopfGroup k H)).IsOpenPart (B θ') :=
    ClassicalPrestack.isOpenPart_iInf fun i => isOpenPart_cohomologyLE (V i).isComatrix _ _ C
  exact hN θ hθ hU' (hO.trans (toSkeleton_wordColour V' a)) hp E hθ'
    (A.embedding.vanishing_functor hB.of_hom hT)

end Words

variable {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {n : b.support → ℕ} {V : ∀ i : b.support, D.FundamentalRep b i (n i)}
  (R : RootDecomposition P.torus D.P) (hD : D.torus = P.torus) {μ q : Λ →+ ℤ} {j₀ : b.support}
  (β : CellDatum.DeepTypes V q μ j₀)

include R hD

/-- **The values of deep words** on half-twisted crystals that vanish below a stratum vanish below
the stratum where the words begin. -/
theorem eventually_vanishingValues {φ : Hd →ₐc[k] AddMonoidAlgebra k ℤ}
    {U : (levelRepresentations φ).FullSubcategory} {W : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {E : WordValues (LabelWord x (levelRepresentations φ).FullSubcategory) (LabelWord.mul U).obj W
      (squareRootGerbe L).deRham} (hE : IsWordValue x (levelValues φ) hS E) (m : ℤ) :
    ∀ᶠ N in atTop, ∀ {d a}, IsDeepWord Pd β m N d a → ∀ {T},
      vanishingHalfTwisted L (β.below (X := X) C δ (genus k F) (N + d)) T →
        vanishingValues X L (β.below (X := X) C δ (genus k F) N) _ ((E.value a).obj T) := by
  obtain ⟨_, χ, hχ, hl, G, hR, V', e, A⟩ := hE
  obtain ⟨Qd, hQt, hQ⟩ := exists_isDual_toPinning hG hGd hdual R b
  have hN := A.exists_forall_vanishing hG hGd hQ hη
    (isSatakeMap_of_isDual hG hGd hdual hQ rfl hQt hS) hψ hδ V hD
    ((show RootDecomposition (R.toBorelTorus P.isMaximalTorus b).torus D.P from R).positiveRoots_eq
      (b := b) rfl)
  obtain ⟨N, hN⟩ := hN
  choose U' hU' hU'' using e.exists_isRepresentationClass
  refine (β.eventually_le_sum_bound N).mono fun n hn d a ha T hT => ?_
  obtain ⟨-, ⟨p, q, hp, hq, hpq⟩, -⟩ := ha
  refine A.modules.vanishingValues_value (fun n => (crystalsAtStartIso L n).symm) ?_
  let r (i : b.support) (j : Labels.{u} a.length) : ℤ :=
    Fin.cons (α := fun _ => ℤ) (p i) (fun j => q j i) j.down
  have hr (i : b.support) : ∑ j, r i j = p i + ∑ j, q j i :=
    (Equiv.ulift.sum_comp (Fin.cons (α := fun _ => ℤ) (p i) fun j => q j i)).trans
      (Fin.sum_univ_succ _)
  refine hN (β.bound n) hn (U' := fun j => U' (wordLabel a j)) (fun j => hU'' _) (p := r)
    (fun i j => ?_) (θ' := β.bound (n + d)) (fun i => ?_) hT
  · rw [hQt]
    refine hasWeightsLE_of_exactPairing (hU' _).some ?_
    obtain ⟨j⟩ := j
    induction j using Fin.cases with
    | zero => exact hp i
    | succ j => exact hq j i
  · have h := hpq i
    have h' := hr i
    simp only [CellDatum.DeepTypes.bound]
    linarith

end SatakeTheory.MainEquivalence

end
