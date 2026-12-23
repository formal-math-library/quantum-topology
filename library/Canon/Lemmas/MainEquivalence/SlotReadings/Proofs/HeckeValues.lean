import Canon.Lemmas.MainEquivalence.Families.Proofs.ActionValues
import Canon.Lemmas.MainEquivalence.Families.Proofs.SatakeActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.StartCrystals
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.SatakeReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ImagedActions
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricImages

/-!
# Values of symmetric colours are values of Hecke colours

A Satake map takes a sheaf near tuples of points, with the permutations of the labels, to a Hecke
colour. The value of the sheaf at a half-twisted crystal is the value of this colour, with the
permutations of the points.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.6.

## Main result

* `SatakeTheory.MainEquivalence.isActedValue_valueSheaf`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite SSet InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory Simplicial
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ} (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The colours of a value** in the automorphic family are the values of the colours. -/
theorem fstValues_keepColours : (mapHo (pullback.fst (satakeFamily.proj hχ S)
        (nerveMap PlainOperator.toHecke)) ⋙ mapHo (pullback.fst _ S)) ⋙
      mapHo (globalAutomorphicFamily.keepColours χ hχ) =
    mapHo (pullback.fst _ _ ≫ pullback.snd _ S) ⋙ mapHo S := by
  have h : pullback.fst _ S ≫ globalAutomorphicFamily.keepColours χ hχ = pullback.snd _ S ≫ S :=
    pullback.condition
  have h₁ := (mapHo_comp _ _).symm.trans ((congrArg mapHo h).trans (mapHo_comp _ _))
  exact (congrArg (mapHo (pullback.fst (satakeFamily.proj hχ S)
    (nerveMap PlainOperator.toHecke)) ⋙ ·) h₁).trans (congrArg (· ⋙ mapHo S) (mapHo_comp _ _).symm)

include hG hS in
/-- Values in the automorphic family lie over the operations. -/
theorem keepsLifts_fstValues : KeepsLifts (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (indexFunctor (globalAutomorphicFamily.proj χ hχ)) PlainOperator.toHecke
    (mapHo (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)) ⋙
      mapHo (pullback.fst _ S)) :=
  mapHo_comp (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
      (pullback.fst _ S) ▸
    keepsLifts_satakeValues hχ hS ((leftFibrations_chains (X := X) hG).2 L χ hχ)
      (leftFibrations_chains hG).1
        (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ)

/-- **The value of a symmetric colour** on a half-twisted crystal is the value of its Hecke colour,
with the permutations of the points. -/
theorem isActedValue_valueSheaf
    {Q : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X BG σ)
      fun σ τ => (spreadDiagonal_comp X BG τ σ).symm}
    (hQ : ∀ {r : ℕ} (q : Labels.{u} n → Labels.{u} r) (σ : Equiv.Perm (Labels.{u} n)),
      (∀ i, q (σ i) = q i) →
        ∃ h, (colourPullback (Tori.distinctSpreadInclusion X BG (Labels.{u} r) ≫
          spreadDiagonal X BG q)).map (Q.move σ).hom = eqToHom h)
    -- the Hecke colour
    {W : (Prestack.QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) _⦋0⦌}
    (iW : (toSheafColours _).obj (hoObj W) ≅ Q.obj)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (LanglandsTheory.colourChain.{u} n) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (LanglandsTheory.colourChain.{u} n) v₀}
    (hW : (S.app _ ((fromSpreadSheaves X BG n).app _ W).1).1 = ⟨_, v₀, hv₀⟩)
    -- the value
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) {T : HoHalfTwisted L}
    (E : SymmetricAction (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd _ S))
      (actedColour (representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)) Q)
      (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule ⇑σ⁻¹) ((mapHo (i ≫ (fibre _ _).ι)).obj T))
    {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n))}
    (j : (mapHo (pullback.fst _ _)).obj E.value.obj ≅
      ((satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hS).module (n + 1)).obj N)
    (hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom) :
    IsActedValue ((leftFibrations_chains (X := X) hG).2 L χ hχ) hv₀
      ((toSheafColours _).obj ((ofHalfTwisted L).obj T)) (valueSheaf hG hS E j hj) := by
  by_contra hN
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hL := (leftFibrations_chains (X := X) hG).2 L χ hχ
  obtain ⟨A, iA, hiA, hiA', t, ht, ht', B, f, hf, hf', b, hb, hb'⟩ :=
    E.exists_image (keepsLifts_fstValues hG hS) ((mapHo_comp_indexFunctor _ _).trans
      (congrArg indexFunctor hS.1)) fstValues_keepColours
  obtain ⟨iN, hiN, hiN'⟩ := exists_iso_satakeSheaf hG hm hS hA
    (E.value.map (keepsLifts_plainPart (isCoCartesianFibration_satake hG hS))) j hj hb hb'
  have e : (mapHo (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke)) ⋙
      mapHo (pullback.fst _ S)).obj ((mapHo (i ≫ (fibre _ _).ι)).obj T) =
        (mapHo (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)).obj T :=
    Functor.congr_obj (((congrArg (mapHo (i ≫ (fibre _ _).ι) ⋙ ·) (mapHo_comp _ _).symm).trans
      (mapHo_comp _ _).symm).trans (congrArg mapHo ((Category.assoc _ _ _).trans hi))) T
  have hT := indexFunctor_obj_fromBunSheaves (χ := χ) (hχ := hχ) T
  obtain ⟨iF, hiF⟩ := exists_read_iso_crystal hG hL hA T hT
  generalize (mapHo (globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)).obj T = x
    at e hT iF hiF
  subst e
  exact hN (@isActedValue_of_action k _ _ X _ H _ _ _ L χ hχ n _ _ _ hm hG hL hA BG S hS Q hQ W iW
    v₀ hv₀ hW A iA hiA hiA' _ t ht ht' _ hT iF hiF B f hf hf' (satakeSheaf hG hm hS
      (E.value.map (keepsLifts_plainPart (isCoCartesianFibration_satake hG hS))) j hj) iN hiN hiN')

end SatakeTheory.MainEquivalence

end
