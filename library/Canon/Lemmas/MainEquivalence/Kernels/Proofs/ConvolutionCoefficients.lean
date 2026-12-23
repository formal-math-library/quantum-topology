import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitDimensions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairingMultiples
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitPairings

/-!
# Coefficients of convolutions along orbits

Let the transposed convolution with a crystal take the Whittaker crystal of `1` to that of `t ^ κ`.
Then the coefficient of the convolution with this crystal along the orbit of `1` is the coefficient
along the orbit of `t ^ κ`, in the degrees in which coefficients are exact.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_convolution_coefficient_iso`: crystals on loops.
* `SatakeTheory.MainEquivalence.nonempty_orbitCoefficient_convolution_iso`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory LanglandsStatement SatakeTheory.OneLabel
  SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap toFinal)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartComplex coefficient)
open SatakeTheory.PointFibre (ratPoint)
open SSet (hoObj)
open scoped Simplicial

/-- Values of functors that agree up to shifts, in terms of values that agree up to shifts. -/
theorem CategoryTheory.Functor.nonempty_iso_of_shifts {C M Y D : Type*} [Category* C] [Category* M]
    [Category* Y] [HasShift Y ℤ] [Category* D] [HasShift D ℤ] {T : C ⥤ C} {Θ : C ⥤ M} {G G' : M ⥤ Y}
    {x : Y ⥤ D} {V V' : M ⥤ D} {d d' n : ℤ} (h : d' = d + n)
    (p : T ⋙ Θ ⋙ G ≅ Θ ⋙ G' ⋙ shiftFunctor Y (-n)) (e : G ⋙ x ≅ V ⋙ shiftFunctor D (2 * d))
    (e' : G' ⋙ x ≅ V' ⋙ shiftFunctor D (2 * d'))
    (s : shiftFunctor Y (-n) ⋙ x ≅ x ⋙ shiftFunctor D (-n)) :
    Nonempty (T ⋙ Θ ⋙ V ⋙ shiftFunctor D d ≅ Θ ⋙ V' ⋙ shiftFunctor D d') := by
  let q : (T ⋙ Θ ⋙ V) ⋙ shiftFunctor D (2 * d) ≅
      (Θ ⋙ V') ⋙ shiftFunctor D (2 * d') ⋙ shiftFunctor D (-n) :=
    Functor.isoWhiskerLeft (T ⋙ Θ) e.symm ≪≫ Functor.isoWhiskerRight p x ≪≫
      Functor.isoWhiskerLeft (Θ ⋙ G') s ≪≫
        Functor.isoWhiskerLeft Θ (Functor.isoWhiskerRight e' (shiftFunctor D (-n)))
  exact ⟨Functor.isoWhiskerLeft (T ⋙ Θ ⋙ V) (shiftFunctorAdd' D (2 * d) (-d) d (by lia)) ≪≫
    Functor.isoWhiskerRight q (shiftFunctor D (-d)) ≪≫
    Functor.isoWhiskerLeft (Θ ⋙ V') (Functor.isoWhiskerRight
      (shiftFunctorAdd' D _ _ _ rfl).symm (shiftFunctor D (-d)) ≪≫
        (shiftFunctorAdd' D (2 * d' + -n) (-d) d' (by lia)).symm)⟩

namespace SatakeTheory.MainEquivalence

section Kernels

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
  {κ : X →+ ℤ} (hκ : P.IsDominant κ) {W W' : sheafColours (framedChains k H 1).deRham}
  (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) 0 W)
  (hW' : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) κ W')
  {K : sheafColours (framedChains k H 2).deRham}
  {Φ₀ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  (hΦ₀ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
    (deRhamMap (framedRestrict k H ![(0 : Fin 2)])) K Φ₀)
  {N : sheafColours (ClassicalPrestack.base k).deRham} (hN : IsUnitIn (κ P.twoRho) N)
  (i : Φ₀.obj W ≅ W' ⊗ (colourPullback (deRhamMap (toFinal _))).obj N) {Z : ClassicalPrestack k}
  {z : Z.obj} {Φ : sheafColours ((framedChains k H 1).prod (sliceBase z)).deRham ⥤
    sheafColours ((framedChains k H 1).prod (sliceBase z)).deRham}
  (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) (sliceBase z)))
    (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) (sliceBase z)))
    ((colourPullback (deRhamMap (prodFst _ (sliceBase z)))).obj K) Φ)

include hH hroot hev htor hpos hlpos he₀ hκ hW hW' hΦ₀ hN i hΦ

/-- **Coefficients of a convolution** along the orbit of `1` are those of the given crystal along
the orbit of `t ^ κ`, if the transposed convolution takes the Whittaker crystal of `1` to that of
`t ^ κ`. -/
theorem nonempty_convolution_coefficient_iso {C : Type*} [Category* C] {T : C ⥤ C}
    {Θ : C ⥤ StableHomotopy (isStableCategory_qcoh
      ((framedChains k H 1).prod (sliceBase z)).deRham)}
    (hT : Nonempty (T ⋙ Θ ⋙ toSheafColours _ ≅ Θ ⋙ toSheafColours _ ⋙ Φ)) {S : CommAlgCat.{u} k}
    (e : Z.p.obj z ⟶ S) [IsIso e] [Algebra.Smooth k (Z.p.obj z)] [Algebra.Smooth k S] :
    Nonempty (T ⋙ Θ ⋙ coefficient (orbitLoopPoint D b b.height (0 : X →+ ℤ) z e)
        (e ≫ toOrbit D b b.height (0 : X →+ ℤ) S).hom
          (D.orbitCharacter b b.height (0 : X →+ ℤ) S) ⋙
        shiftFunctor _ (Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) : ℤ) ≅
      Θ ⋙ coefficient (orbitLoopPoint D b b.height κ z e) (e ≫ toOrbit D b b.height κ S).hom
          (D.orbitCharacter b b.height κ S) ⋙
        shiftFunctor _ (Nat.card (D.OrbitIndex b b.height κ) : ℤ)) := by
  have hm (i j l) (h : D.P.root l = D.P.root i + D.P.root j) :
      b.height i + b.height j ≤ b.height l := (b.height_add h).ge
  let c : StableHomotopy (isStableCategory_qcoh (sliceBase z).deRham) ⥤
      sheafColours (sliceBase z).deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  have lift (Ψ : sheafColours ((framedChains k H 1).prod (sliceBase z)).deRham ⥤
      sheafColours (sliceBase z).deRham) :
      ∃ G : StableHomotopy (isStableCategory_qcoh
          ((framedChains k H 1).prod (sliceBase z)).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh (sliceBase z).deRham),
      Nonempty (G ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ) :=
    ⟨toSheafColours _ ⋙ Ψ ⋙ c.inv,
      ⟨Functor.isoWhiskerLeft (toSheafColours _ ⋙ Ψ) c.asEquivalence.counitIso⟩⟩
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  have hf := isUniversallyLeftAdjointable_framedSnd hH (sliceBase z)
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (𝟙 _) hf
    ((colourPullback (deRhamMap (prodFst _ (sliceBase z)))).obj W)
  obtain ⟨Ψ', hΨ'⟩ := exists_hasKernel (𝟙 _) hf
    ((colourPullback (deRhamMap (prodFst _ (sliceBase z)))).obj W')
  obtain ⟨G, hG⟩ := lift Ψ
  obtain ⟨G', hG'⟩ := lift Ψ'
  obtain ⟨p⟩ := nonempty_pairing_shift_iso hH hΦ₀ i hΦ hΨ hΨ' hN hT hG hG'
  obtain ⟨q⟩ := nonempty_pairing_orbitLoopPoint_iso hH R hroot hev htor hlpos he₀ hΨ hm hW hG e
  obtain ⟨q'⟩ := nonempty_pairing_orbitLoopPoint_iso hH R hroot hev htor hlpos he₀ hΨ' hm hW' hG' e
  obtain ⟨_⟩ := Joint.nonempty_commShift_chartComplex (sliceOrigin z)
  let s := (chartComplex (sliceOrigin z)).commShiftIso (-κ P.twoRho)
  exact Functor.nonempty_iso_of_shifts (CellDatum.card_orbitIndex hev hpos hκ) p q q' s

end Kernels

/-- **Coefficients of a convolution at a bundle** along the orbit of `1` are those of the crystal
along the orbit of `t ^ κ`. -/
theorem nonempty_orbitCoefficient_convolution_iso {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : BorelTorus k H Λ} {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
    (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    [∀ (R : Type u) [CommRing R] [Algebra k R], HasDerivedCategory.{u} (ModuleCat.{u}
      (differentialOperators k R))] {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he₀ : IsExponentialCrystal e₀) {κ : Λ →+ ℤ} (hκ : P.IsDominant κ)
    {W W' : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) 0 W)
    (hW' : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) κ W')
    {K : sheafColours (framedChains k H 2).deRham}
    {Φ₀ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ₀ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)])) (deRhamMap (framedRestrict k H
      ![(0 : Fin 2)])) K Φ₀) {N : sheafColours (ClassicalPrestack.base k).deRham}
    (hN : IsUnitIn (κ P.twoRho) N)
    (i : Φ₀.obj W ≅ W' ⊗ (colourPullback (deRhamMap (toFinal _))).obj N)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))} {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} {ht : IsUniformizerAt (ratPoint x) t}
    {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
    {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)}
    {Φ : sheafColours ((framedChains k H 1).prod (sliceBase c₀.point)).deRham ⥤ sheafColours
      ((framedChains k H 1).prod (sliceBase c₀.point)).deRham}
    (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) (sliceBase c₀.point)))
      (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) (sliceBase c₀.point)))
      ((colourPullback (deRhamMap (prodFst _ (sliceBase c₀.point)))).obj K) Φ)
    {T : StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy
      (isStableCategory_halfTwisted L)}
    {Θ : StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy (isStableCategory_qcoh
      ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}
    (hT : Nonempty (T ⋙ Θ ⋙ toSheafColours _ ≅ Θ ⋙ toSheafColours _ ⋙ Φ))
    {c : OrbitRoot L ht D b E 0} [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (hc : c₀.HasValues Θ (ofHalfTwisted L) c) {c' : OrbitRoot L ht D b E κ}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c'.point)]
    (hc' : c₀.HasValues Θ (ofHalfTwisted L) c') :
    Nonempty (T ⋙ orbitCoefficient L ht D b c ≅ orbitCoefficient L ht D b c') := by
  have : IsIso c₀.inv := @IsIso.inv_isIso _ _ _ _ c₀.hom.map c₀.isIso
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj c₀.point) :=
    Algebra.Smooth.of_equiv (AlgEquiv.ofBijective c₀.inv.hom
      (ConcreteCategory.bijective_of_isIso c₀.inv)).symm
  obtain ⟨p⟩ := nonempty_orbitCoefficient_loops_iso hc
  obtain ⟨p'⟩ := nonempty_orbitCoefficient_loops_iso hc'
  obtain ⟨q⟩ := nonempty_convolution_coefficient_iso hH R hroot hev htor hpos hlpos he₀ hκ hW hW'
    hΦ₀ hN i hΦ hT c₀.inv
  exact ⟨Functor.isoWhiskerLeft T p ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight q _ ≪≫ p'.symm⟩

end SatakeTheory.MainEquivalence

end
