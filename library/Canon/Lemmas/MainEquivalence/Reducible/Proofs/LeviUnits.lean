import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameImages
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FrameTelescopes
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ReachedProducts
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.HighestParts.Existence
import Canon.Lemmas.MainEquivalence.HighestParts.LinearGroup
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IntegralExists
import Canon.Lemmas.MainEquivalence.LeviDatum.RadicalCoroots
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviProducts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ProductValues
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.PointSheafValues

/-!
# Direct images from the local systems of a Levi subgroup

Let `M` be the Levi subgroup of a maximal parabolic subgroup of the dual group of `G`, and `e` the
left adjoint of a Langlands functor of `G`.  The values of `e` at the direct images of the functions
on frames are those of a Langlands functor of `M`.  So `e` is bijective on the maps from the
structure sheaf to all direct images from the local systems of `M`, if the units of the Langlands
functors of smaller groups are invertible.

## Main results

* `SatakeTheory.MainEquivalence.exists_frameImage_iso`: values at the functions on frames.
* `SatakeTheory.MainEquivalence.unitBijective_of_levi`: direct images from the Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack CommDGAlgCat Limits Pretriangulated LanglandsStatement LanglandsTheory
  LanglandsSpectral LanglandsSpectral.RankOne ClassicalLanglands HopfAlgebra SatakeTheory.Parabolic
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.Tori _root_.MainEquivalence
open Triangulated.CompactThick (factorsFiniteSums)

attribute [local instance] DivisionRing.toRatAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}

variable [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
  {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  (hη : IsClassifyingStack k Hd η)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} (he : IsLanglandsAdjoint P Pd η e)
  {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {l : Module.Dual ℤ Λ →+ ℤ} {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A}
  {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum Pd.torus l π ι ρ ζ)
  {BM : Prestack k} {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  (D : ParabolicStack π ι ρ η ηM) (x : point k ⟶ schemeDeRham X)

section Fields

include hG hGd hη he

/-- **Values at points over fields.**  If `e` sends all maps from the structure sheaf to the sheaf
of a point to zero, then all maps between their values are zero, in all degrees. -/
theorem eq_zero_of_isFieldPoint {z : (localSystems X BG).points _⦋0⦌} (hz : IsFieldPoint _ z) {N}
    (hN : IsPointSheaf _ z N)
    (h : ∀ g : CoarseFunctor.unitObject (localSystems X BG) ⟶ N, e.map g = 0) (i : ℤ)
    (a : e.obj (CoarseFunctor.unitObject (localSystems X BG)) ⟶ (e.obj N)⟦i⟧) : a = 0 := by
  obtain ⟨K, hK, hz⟩ := hz
  obtain ⟨θ, S, coeff, c, hθ, hθω, hL, hS, hcoeff, hc, hc', ⟨adj⟩⟩ := id he
  have : Algebra.Smooth k Hd := hGd.1
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := geometricallyConnected_of_isAlgClosed X.hom
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨V, _, _, hV⟩ := exists_representationFunctor hη
  obtain ⟨Q, adjQ, ⟨j⟩⟩ := id hN
  refine SatakeTheory.MainEquivalence.eq_zero_of_isPointSheaf hG hS hL hη hY hc hc' adj hN h
    (V := V) (fun i => ?_) ⟨Q, adjQ, _, ⟨j⟩⟩ a
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_halfTwisted L) hc
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e :=
    adj.leftAdjoint_preservesColimits.1
  -- the point as a family over a field
  obtain ⟨_, R, _, _, _, l, ε, hl, hε, -, -, -, hR, -⟩ := exists_family_of_isField
    ((isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1.2.1.2 0) hK hz
  obtain ⟨x, hx, rfl⟩ := exists_isStronglyInitial_pointSlice ε hε
  have hxR : (dgPoints.algebra _).app _ x = algebraVertex R := by
    refine Eq.trans ?_ (((l.map (dgPoints.algebra _)).tgt_eq.symm.trans
      (congrArg _ hl)).trans (algebraEdge _).tgt_eq)
    rw [← dgPointsMap_algebra]
    rfl
  have := hR.isPrincipalIdealRing
  exact (reachedObjects _ _ _).prop_of_iso j.symm (reachedObjects_isProductColour hGd hη hV (F := e)
    ((factorsFiniteSums _).le_shift i _
      (Triangulated.factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hY)))
    (pointSlice.leftFibrations_points _ _) hx hxR inferInstance adjQ)

end Fields

section Joint

include hG hGd hdual hη he hD hηM

/-- **Values at the functions on frames.**  The values of `e` at the direct image of the functions
on a scheme of frames are those of a Langlands functor of `M`, as modules over these functions. -/
theorem exists_frameImage_iso (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard)
    (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
    (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hE : D.HasEdges X x ζ (unitBijective e)) {A' : Type u} [CommRing A'] [HopfAlgebra k A']
    {π' : Hd →ₐc[k] A'} {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} {ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD' : IsLeviDatum Pd.torus (-l) π' ι' ρ' ζ') (hι : ι'.comp π' = ι.comp π)
    (D' : ParabolicStack π' ι' ρ' η ηM) (hE' : D'.HasEdges X x ζ' (unitBijective e)) :
    -- the Levi subgroup of `G` and its Langlands functor
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H')
      (_ : ConnectedSpace (PrimeSpectrum H')) (P' : HopfAlgebra.Pinning k H' Λ)
      (Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ))
      (L' : StackLine (bunStack X (hopfGroup k H')))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L')),
      HopfAlgebra.IsReductive k H' ∧ P'.IsDual Pd' ∧
        P'.simpleRoots.ncard < P.simpleRoots.ncard ∧ IsLanglandsAdjoint P' Pd' ηM e' ∧
    -- a faithful representation
    ∃ (n : ℕ) (C : Type u) (_ : CommRing C) (_ : HopfAlgebra k C) (u : Fin n → Fin n → C)
      (φ : C →ₐc[k] B), _root_.MainEquivalence.IsGeneralLinear (k := k) u ∧
        Algebra.FiniteType k C ∧ ConnectedSpace (PrimeSpectrum C) ∧ HopfAlgebra.IsReductive k C ∧
          Function.Surjective φ ∧
        ∀ {BL : Prestack k} {ηL : classifyingPoints k C ⟶ BL.obj}, IsClassifyingStack k C ηL →
          ∀ {v : BM ⟶ BL}, IsInducedClassifyingMap φ ηM ηL v →
    -- frames
    ∀ {Q r} (_ : IsFrameScheme v Q r) {hr : (dgPoints.algebra (localSystems X BM)).app _ r =
      algebraVertex Q} {r' : _} (_ : pointValueFunctor hr ⊣ r') {R : _}
      (_ : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) (i : ℤ),
      ∃ Φ : (vacuumValues e i).obj (R.obj (r'.obj (freeModule Q))) ≅
        (vacuumValues e' i).obj (r'.obj (freeModule Q)),
        ∀ f, (vacuumValues e i).map (R.map (r'.map f)) ≫ Φ.hom =
          Φ.hom ≫ (vacuumValues e' i).map (r'.map f) := by
  have := hGd.1
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hGd
  obtain ⟨H', _, _, _, _, P', Pd', L', e', hH', hdual', hn, he', hP⟩ := exists_agreeOnProducts hG
    hGd hdual hη he hD hηM D x hM hlr hα h₀ h hE hD' hι D' hE'
  refine ⟨H', _, _, ‹_›, ‹_›, P', Pd', L', e', hH', hdual', hn, he', ?_⟩
  -- the faithful representation
  have hl : Pd.toBorelTorus.IsDominant l :=
    BorelTorus.isDominant_of_forall_simpleRoots hGd _ fun β hβ => by
      by_cases hβα : β = α
      · exact hβα ▸ h₀.le
      · exact (h β hβ hβα).ge
  obtain ⟨D₀⟩ := hD.nonempty_highestPart
  obtain ⟨W, n, b, C, _, _, u, φ, hu, hC, hC', hC'', hφ, hb⟩ :=
    D₀.exists_surjective_bialgHom hGd hl hD
  refine ⟨n, C, _, _, u, φ, hu, hC, hC', hC'', hφ,
    fun {BL ηL} hηL {v} hv {Q r} hQ {hr r'} a {R} a₂ i => ?_⟩
  obtain ⟨S, σ, -, s, y, hs, -, -, -, hy, hyQ, rfl⟩ := hQ
  let F := fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v)
  let ρ₀ : F ⟶ Prestack.prod (localSystems X BM) S :=
    Prestack.prod.lift (fibreProduct.fst _ _) (fibreProduct.snd _ _)
  -- perfect stacks
  have : Algebra.Smooth k B := HopfAlgebra.smooth_of_charZero
  have hYM := isPerfectArtinStack_localSystems hB hηM (X := X)
  have hYG := isPerfectArtinStack_localSystems hGd hη (X := X)
  have hT := isPerfectArtinStack_prod hYM (isPerfectArtinStack_of_isStronglyInitial hs)
  have hF := isPerfectArtinStack_of_isStronglyInitial hy
  have hadj {Y Z : Prestack k} (hY : IsPerfectArtinStack Y) (hZ : IsPerfectArtinStack Z)
      (q : Z ⟶ Y) : ∃ q', Nonempty (inverseImage q ⊣ q') := by
    obtain ⟨R, ⟨adj⟩⟩ := IsCompactlyGenerated.exists_adjunction
      (K := ⟨QCoh Y, (isStableCategory_qcoh Y).quasicategory⟩)
      (L := ⟨QCoh Z, (isStableCategory_qcoh Z).quasicategory⟩) hY.2.1 hZ.2.1
      ⟨underlyingPullback q⟩ (preservesSmallColimits_underlyingPullback_field q)
    exact ⟨_, ⟨adj.homotopyCategoryAdjunction⟩⟩
  obtain ⟨R₁, ⟨a₁⟩⟩ := hadj hYM hT (Prestack.prod.fst _ _)
  obtain ⟨R₀, ⟨a₀⟩⟩ := hadj hT hF ρ₀
  -- the integral
  obtain ⟨G, hG'⟩ := exists_isRealisation hηM
  obtain ⟨W', ⟨p⟩⟩ : ∃ W', Nonempty (ExactPairing (D₀.functor.obj W) W') :=
    have ⟨d⟩ := FDComod.nonempty_hasRightDual (D₀.functor.obj W)
    ⟨_, ⟨d.exact⟩⟩
  obtain ⟨C', η', hη'⟩ := exists_isUniversalArrowTo_prodFst X
    ((colourPullback (familyValue (Prestack.prod.fst _ _))).obj
      (hG'.sheaves.obj (D₀.functor.obj W)) ⊗
        (colourPullback (familyValue (Prestack.prod.snd _ _ ≫ σ))).obj (hG'.sheaves.obj W'))
  have hcop := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (Prestack.prod (localSystems X BM) S)) hT.2.1.2.1
  obtain ⟨T, hT'⟩ := exists_labelTelescope x hB hu hφ hηL hηM hv σ hs b hb p hG' hη' rfl a₀
  -- the values
  obtain ⟨_, _, _, c, -, -, -, -, -, hc, -, ⟨adj⟩⟩ := he
  obtain ⟨_, _, _, c', -, -, -, -, -, hc', -, ⟨adj'⟩⟩ := he'
  have hfst : ρ₀ ≫ Prestack.prod.fst _ _ = fibreProduct.fst _ _ := Prestack.prod.lift_fst _ _
  revert hr a
  rw [← hfst]
  intro hr a
  exact T.exists_directImage_iso hT hYM hYG a₀ a₁ a₂
    (isHomological_vacuumValues hYG (isCocomplete_halfTwisted L) hc adj i)
    (isHomological_vacuumValues hYM (isCocomplete_halfTwisted L') hc' adj' i)
    (hP (isPerfectArtinStack_of_isStronglyInitial hs) D₀ hG' hη' a₁ a₂ i) hT' hy hr a

/-- **Direct images from a Levi subgroup.**  Let the units of the Langlands functors of smaller
groups be invertible, and `e` bijective on the maps from the structure sheaf to the edges of two
opposite parabolic subgroups.  Then `e` is bijective on the maps to all direct images from the local
systems of their common Levi subgroup. -/
theorem unitBijective_of_levi
    (hM : HasSmallerInvertibleUnits X P.toBorelTorus.simpleRoots.ncard)
    (hlr : Pd.toBorelTorus.radicalCoroots l = l) {α : Module.Dual ℤ Λ}
    (hα : α ∈ Pd.toBorelTorus.simpleRoots) (h₀ : 0 < l α)
    (h : ∀ β ∈ Pd.toBorelTorus.simpleRoots, β ≠ α → l β = 0)
    (hE : D.HasEdges X x ζ (unitBijective e)) {A' : Type u} [CommRing A'] [HopfAlgebra k A']
    {π' : Hd →ₐc[k] A'} {ι' : A' →ₐc[k] B} {ρ' : B →ₐc[k] A'} {ζ' : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD' : IsLeviDatum Pd.torus (-l) π' ι' ρ' ζ') (hι : ι'.comp π' = ι.comp π)
    (D' : ParabolicStack π' ι' ρ' η ηM) (hE' : D'.HasEdges X x ζ' (unitBijective e))
    {R : _} (a : inverseImage (localSystemsMap X (D.ofLevi ≫ D.toWhole)) ⊣ R) (E : _) :
    unitBijective e (R.obj E) := by
  have := hGd.1
  have := hD.finiteType
  have := hD.connectedSpace
  have hB := hD.isReductive hGd
  have hY := isPerfectArtinStack_localSystems hGd hη (X := X)
  -- the Langlands functor of the Levi subgroup
  obtain ⟨H', _, _, _, _, P', Pd', L', e', hH', hdual', hn, ⟨θ', S', coeff', c', hθ', hθω', hL',
    hS', hcoeff', hc₁, hc₂, ⟨adj'⟩⟩, n, C, _, _, u, φ, hu, -, _, hC, hφ, hR⟩ :=
    exists_frameImage_iso hG hGd hdual hη he hD hηM D x hM hlr hα h₀ h hE hD' hι D' hE'
  have := hM H' Λ B P' Pd' hH' hB hdual' hn θ' BM ηM L' S' coeff' c' hθ' hθω' hηM hL' hS' hcoeff'
    hc₁ hc₂ e' adj'
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L') (hD := isStableCategory_qcoh (localSystems X BM)) hc₁
  let := adj'.leftAdjointCommShift ℤ
  have := adj'.left_adjoint_additive
  -- the vector bundles
  obtain ⟨BL, ηL, hηL⟩ : ∃ (Z : Prestack k) (θ : classifyingPoints k C ⟶ Z.obj),
      IsClassifyingStack k C θ :=
    have ⟨W, θ, h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k _)
    ⟨⟨W, h.1⟩, θ, h⟩
  obtain ⟨v, hv⟩ := exists_inducedMap hηM hηL φ
  obtain ⟨θ, S, coeff, c, hθ, hθω, hL, hS, hcoeff, hc, hc', ⟨adj⟩⟩ := id he
  have := isLocalizing_unitBijective hY (hD := isStableCategory_halfTwisted L)
    (isCocomplete_halfTwisted L) hc adj
  refine obj_of_isLeviDatum hD hGd hη hηM _ a _ (fun K z hK hz => pointImages_le_of_frames hB hηM hC
    hu hφ hηL hv hY a (isCocomplete_halfTwisted L) hc adj (fun {Q r} hQ {hr r'} adjr i => ?_)
      ⟨K, hK, hz⟩ fun N hN h => eq_zero_of_isFieldPoint hG hGd hη he ⟨K, hK, ?_⟩ hN h) E
  · obtain ⟨Φ, hΦ⟩ := hR hηL hv hQ adjr a i
    let ψ := adj'.fullyFaithfulLOfIsIsoUnit.shiftHomNatIso (unitObject (localSystems X BM)) i
    exact ⟨(Φ ≪≫ ψ.app _).addCommGroupIsoToAddEquiv, fun g f =>
      (congrArg (ψ.hom.app _) (ConcreteCategory.congr_hom (hΦ f) g)).trans
        (ConcreteCategory.congr_hom (ψ.hom.naturality (r'.map f)) (Φ.hom g))⟩
  · rwa [← Hom.points_proj (localSystemsMap X (D.ofLevi ≫ D.toWhole))] at hz

end Joint

end SatakeTheory.MainEquivalence
