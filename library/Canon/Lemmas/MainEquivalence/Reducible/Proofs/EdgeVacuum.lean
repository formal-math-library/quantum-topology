import Canon.Lemmas.MainEquivalence.Atlas.ShiftedValues
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ShiftedCoefficients
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.VacuumCohomology
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.BorelRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AbsentDegrees
import Canon.Lemmas.MainEquivalence.Push.TorusContraction
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.EdgeCoefficients
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SatakeTypes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.VacuumData

/-!
# Vacuum coefficients at the edge of a deep part

Consider half-twisted crystals that vanish on an open part of the stack of bundles, and a dominant
coweight `l`. The vacuum coefficient of the values of the representation of weight opposite to `n l`
at a point is a coefficient at a torus bundle of deep type. If the bundles of this type outside of
the open part come from the Levi subgroup of `l`, it is a vacuum coefficient of the restriction to
the stack of bundles for the Levi subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_isCharacterCoefficient_vacuum`: vacuum coefficients.
* `SatakeTheory.MainEquivalence.exists_vacuum_satakeAtPoints_addEquiv`: those at the edge.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CartesianMonoidalCategory ClassicalLanglands DerivedGeometry HopfAlgebra
  HopfAlgebra.BorelTorus LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement
  MainEquivalence MainEquivalence.LeviTwist MonoidalCategory SSet
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Parabolic
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- The coefficient of a torus bundle commutes with shifts. -/
theorem IsCharacterCoefficient.nonempty_shift_iso {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {hinj : Function.Injective P.toBorelTorus.productHom}
    {hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1}
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion}
    {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k))}
    (h : IsCharacterCoefficient hinj hr i F K) (hH : IsReductive k H) (s : ℤ) :
    Nonempty (shiftFunctor _ s ⋙ K ≅ K ⋙ shiftFunctor _ s) := by
  obtain ⟨⟨χ, hχ⟩, h⟩ := h
  have key := exists_isFreeAtlas_smooth hH i hr F
  obtain ⟨b, hb, hb'⟩ := key
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((characterDatum hinj hr i χ).point.obj b)) := hb
  have : Algebra.Smooth k (constantType F).algebra := inferInstanceAs (Algebra.Smooth k k)
  have key := h χ hχ b hb'
  obtain ⟨e⟩ := key
  have key := (characterDatum hinj hr i χ).nonempty_shift_coefficient_iso b s
  obtain ⟨e'⟩ := key
  exact ⟨Functor.isoWhiskerLeft _ e.symm ≪≫ e' ≪≫ Functor.isoWhiskerRight e _⟩

/-- **A vacuum coefficient** is the cohomology of the coefficient of the torus bundle `ρ(ω)`. -/
theorem exists_isCharacterCoefficient_vacuum {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {θ : X.left.Modules}
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff) :
    ∃ (F : SchemeTorsor P.toBorelTorus.torusGroup X) (K : StableHomotopy
        (isStableCategory_halfTwisted L) ⥤ DerivedCategory (ModuleCat (differentialOperators k k)))
      (q : ℤ), IsRhoTorsor P.toBorelTorus θ F ∧ IsCharacterCoefficient hinj hr i F K ∧
      ∃ φ : ∀ N, (unitObject (Prestack.point k) ⟶ (StableHomotopy.map
        (isStableCategory_halfTwisted L) (Prestack.isStableCategory_qcoh _) coeff).obj N) ≃+
          (K ⋙ DerivedCategory.homologyFunctor _ q ⋙ forget₂ _ AddCommGrpCat.{u}).obj N,
        ∀ {N N'} (f : N ⟶ N') (x), φ N' (x ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
          (Prestack.isStableCategory_qcoh _) coeff).map f) =
            (K ⋙ DerivedCategory.homologyFunctor _ q ⋙ forget₂ _ AddCommGrpCat.{u}).map f
              (φ N x) := by
  obtain ⟨F, χ, e, d, V, _, j, hF, hχ, he, -, hc⟩ := hcoeff
  obtain ⟨b, hb, hb'⟩ := exists_isFreeAtlas_smooth hH i hr F
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj ((characterDatum hinj hr i χ).point.obj b)) :=
    hb
  have : Algebra.Smooth k (constantType F).algebra := inferInstanceAs (Algebra.Smooth k k)
  have key := exists_vacuum_cohomology_addEquiv hinj hr j i (b := b)
    (fun m => map_lineValue χ ((constantTypeFunctor hinj hr F).map m)) hH he hc (fun _ => rfl) hb'
  exact ⟨F, (characterDatum hinj hr i χ).coefficient b, 2 * d, hF,
    isCharacterCoefficient_coefficient hH hχ.isRootCharacter hb',
    exists_natural_addEquiv_of_iso key ⟨Iso.refl _⟩⟩

/-- **Vacuum coefficients at the edge of a deep part.** Let half-twisted crystals vanish below the
edge. The vacuum coefficients of their values for a representation of large weight at a point are
those of their restrictions to a Levi subgroup, after Hecke functors of central weight, up to a
shift. After these Hecke functors, crystals that vanish in the degree of the edge have no vacuum
coefficients. -/
theorem exists_vacuum_satakeAtPoints_addEquiv {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
    {l : Λ →+ ℤ} (hl : P.IsDominant l) (hl' : P.radicalCoroots l = l)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)} (hL : IsDetLine L)
    {ξ : RatioFamily.{u, u + 1} L} {hξ : IsDetRatio ξ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase ξ hξ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {ι : Type u} [Fintype ι] (D : CellDatum k H ι Λ (Λ →+ ℤ))
    (b : D.P.Base) (RD : RootDecomposition P.torus D.P) (hDt : D.torus = P.torus)
    (hDr : D.root = RD.rootCurve)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) (hDp : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hDb : P.HasBasedRootDatum D.P b) {θ : X.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom)) {t : ℤ}
    (ht : θ.HasLineDegree X.hom t)
    {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
    -- the Levi subgroup
    {HM : Type u} [CommRing HM] [HopfAlgebra k HM] (hHM : IsReductive k HM)
    [ConnectedSpace (PrimeSpectrum HM)] {PM : Pinning k HM (Module.Dual ℤ Λ)}
    (hdual' : (leviPinning hH P hl).IsDual PM) {BM : Prestack k}
    {ηM : classifyingPoints k HM ⟶ BM.obj} (hηM : IsClassifyingStack k HM ηM)
    {S' : representationFamily X BM ⟶
      (automorphicFamily k (H ⧸ fixedIdeal (innerAction P.torus) l) X : SSet.{u + 1})}
    (hS' : IsSatakeMap (leviPinning hH P hl).toBorelTorus PM.toBorelTorus ηM S')
    {L' : StackLine (bunStack X (leviPinning hH P hl).toBorelTorus.ambientGroup)}
    (hL' : IsDetLine L') {ξ' : RatioFamily.{u, u + 1} L'} {hξ' : IsDetRatio ξ'}
    {hM : leftFibrations (nerveMap (HeckeChain.toBase ξ' hξ'))}
    {a' : (QCoh (spreadPrestack X BM (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶
        halfTwistedProd L' (pointsStack X (Labels.{u} 0))}
    (ha' : IsColourValue hS'.1 hM a') (O' : RepresentationSheaf X ηM)
    (hw : ∀ y hM, IsSimpleOfWeightAt (leviPinning hH P hl).toBorelTorus
      ((S' ≫ (automorphicFamily k _ X).ι).app _
        ((fromSpreadSheaves X BM 0).app _ O'.1).1) hM y (-l))
    {coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hcoeff' : CoarseFunctor.IsVacuumCoefficient (leviPinning hH P hl) θ coeff')
    {R : StackLine (bunStack X (leviPinning hH P hl).toBorelTorus.ambientGroup)}
    (ε : StackLine.Iso (L'.tensor (R.tensor R))
      (L.pullback (bunStackMap X (leviInclusion (innerAction P.torus) l)))) :
    ∃ N : ℕ, ∀ {n : ℕ} {x : testScheme (CommAlgCat.of k k) ⟶ X}, N ≤ n →
      ∀ (O : RepresentationSheaf X η), IsOppositeWeight S P D x O.1 (n • l) →
      ∀ {U : ObjectProperty (bunStack X P.toBorelTorus.ambientGroup).obj},
        (bunStack X _).IsOpenPart U →
        (∀ {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel},
          (∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) →
          ∀ {V : BunPoint X P.toBorelTorus.torusGroup}, (∀ χ, HasFibreDegree
            (V.torsor.associatedBundle (FDComod.character k χ)) ((t • ∑ᶠ β ∈
              P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) - n • l) χ)) →
          ∀ E : BundlesOfType X (groupMap r) V, Function.Bijective (algebraMap k E.right.algebra) →
            ¬ U ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
              ∃ W : BunPoint X (leviPinning hH P hl).toBorelTorus.borelGroup, Nonempty
                (E.right ≅ (inducedFunctor X (groupMap
                  (leviBorelInclusion P.toBorelTorus hH l))).obj W)) →
        ∃ ys : List (testScheme (CommAlgCat.of k k) ⟶ X),
          (∀ T, ZeroOver {y | ofBorelDegree (leviPinning hH P hl).toBorelTorus
              {((t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ)) - n • l).toIntLinearMap}
                (SquareRootPoint.point y)} ((ofHalfTwisted L').obj T) →
            ∀ u : unitObject (Prestack.point k) ⟶ (StableHomotopy.map
              (isStableCategory_halfTwisted L') (Prestack.isStableCategory_qcoh _) coeff').obj
                ((satakeAtPoints ηM a' O' ys).obj T), u = 0) ∧
          ∃ (s : ℤ) (φ : ∀ T : (vanishingHalfTwisted L U).FullSubcategory,
            (unitObject (Prestack.point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L)
              (Prestack.isStableCategory_qcoh _) coeff).obj
                ((satakeAt η a (fun _ => x) O).obj T.obj)) ≃+
            (unitObject (Prestack.point k) ⟶ (StableHomotopy.map (isStableCategory_halfTwisted L')
              (Prestack.isStableCategory_qcoh _) coeff').obj ((satakeAtPoints ηM a' O' ys).obj
                (((StableHomotopy.map (isStableCategory_halfTwisted L)
                  (isStableCategory_halfTwisted L') (halfTwistedAlong _ ε)).obj T.obj)⟦s⟧)))),
          ∀ {T T' : (vanishingHalfTwisted L U).FullSubcategory} (f : T ⟶ T') (u),
            φ T' (u ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
              (Prestack.isStableCategory_qcoh _) coeff).map
                ((satakeAt η a (fun _ => x) O).map f.hom)) =
            φ T u ≫ (StableHomotopy.map (isStableCategory_halfTwisted L')
              (Prestack.isStableCategory_qcoh _) coeff').map ((satakeAtPoints ηM a' O' ys).map
                (((StableHomotopy.map (isStableCategory_halfTwisted L)
                  (isStableCategory_halfTwisted L') (halfTwistedAlong _ ε)).map f.hom)⟦s⟧' )) := by
  classical
  have hM₀ := isReductive_levi hH P.toBorelTorus l
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨-, -, hθ', -⟩ := id ht
  obtain ⟨F, χ, e, d, V, _, i₀, hF, hχ, he, -, hc₀⟩ := hcoeff
  replace hχ := hχ.isRootCharacter
  -- the Borel subgroups
  have key := P.toBorelTorus.exists_isPositiveGrading_radical hH
  obtain ⟨deg, hdeg, -⟩ := key
  have hinj := P.toBorelTorus.productHom_injective (P.toBorelTorus.injective_torus_radical hH)
  have key := P.toBorelTorus.exists_torusRetraction hinj hdeg
  obtain ⟨r, hr⟩ := key
  have key := (leviPinning hH P hl).toBorelTorus.exists_isPositiveGrading_radical hM₀
  obtain ⟨deg', hdeg', -⟩ := key
  have hinj' := (leviPinning hH P hl).toBorelTorus.productHom_injective
    ((leviPinning hH P hl).toBorelTorus.injective_torus_radical hM₀)
  have key := (leviPinning hH P hl).toBorelTorus.exists_torusRetraction hinj' hdeg'
  obtain ⟨r', hr'⟩ := key
  have key := exists_borelRoot hH P.toBorelTorus hθ hθω hL
  obtain ⟨B, ⟨i₁⟩⟩ := key
  have key := exists_borelRoot hM₀ (leviPinning hH P hl).toBorelTorus hθ hθω hL'
  obtain ⟨B', ⟨i₁'⟩⟩ := key
  let i : (rootSection (bunStackMap X P.toBorelTorus.borelInclusion) i₁).toFunctor ⋙
    (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion := Iso.refl _
  let i' : (rootSection (bunStackMap X (leviPinning hH P hl).toBorelTorus.borelInclusion)
    i₁').toFunctor ⋙ (squareRootGerbeProj L').toFunctor ≅
      inducedFunctor X (leviPinning hH P hl).toBorelTorus.borelInclusion := Iso.refl _
  have key := exists_contraction_borel hH hl r
  obtain ⟨c, c', hcl, hc', hc⟩ := key
  have hcl' := hc.cocharacter_eq hr hcl
  -- the vacuum of the Levi subgroup
  have key := exists_isCharacterCoefficient_vacuum hM₀ hinj' hr' i' hcoeff'
  obtain ⟨F', K, q', hF', hK, hφ'⟩ := key
  have key := exists_coefficient_iso_satakeAtPoints hH hl hl' hinj hr i hc' hc hcl hHM hdual'
    hηM hS' ha' O' hw hinj' hr' i' ε hθ' hF hF' hχ hK
  obtain ⟨N, hN⟩ := key
  refine ⟨N, fun {n x} hn O hO U hU hU₂ => ?_⟩
  -- the torus bundle of the edge
  have key := exists_typePush_hasZeros (P := P.toBorelTorus) hc' F fun _ : Fin n => x
  obtain ⟨F₀, p, hp⟩ := key
  have key := TypePush.exists_function hc p (ψ₀ := fun E => lineValue χ
    ((constantTypeFunctor hinj hr F).obj E)) fun m =>
      map_lineValue χ ((constantTypeFunctor hinj hr F).map m)
  obtain ⟨ψ, hψ, hψ₀⟩ := key
  have key := exists_isFreeAtlas_smooth hH i hr F₀
  obtain ⟨b₁, hb₁, hb₁'⟩ := key
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj
    ((CoefficientDatum.ofRoots i (constantType F₀) ψ hψ).point.obj b₁)) := hb₁
  have hd (ν : Λ) : HasFibreDegree ((constantType F₀).torsor.associatedBundle
      (FDComod.character k ν)) ((t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) -
        n • l) ν) := by
    have h := hasFibreDegree_of_pushMap hc' hcl' p.map (hF.hasFibreDegree ht (.of k k) ν)
      (hp.isDegreeClass.hasFibreDegree rfl)
    rwa [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm]
  have key := hN p hn hp hψ hψ₀ hb₁' hU (hU₂ hr hd)
  obtain ⟨ys, m, hys, hy⟩ := key
  have key := exists_vacuum_satakeAt_addEquiv hH hGd hdual hη hS ha (x := fun _ => x) D b RD hDt hDr
    hDl hDp hDb hθω hF i₀ hχ he hc₀ hinj hr hc' hc hcl' hcl p hp O (fun α hα => by
      have := hl α hα
      rw [AddMonoidHom.nsmul_apply]
      exact nsmul_nonneg this n) hO hψ hψ₀ i hb₁'
  obtain ⟨q, key⟩ := key
  have h := exists_natural_addEquiv_of_iso
    (S' := (CoefficientDatum.ofRoots i (constantType F₀) ψ hψ).coefficient b₁ ⋙
      DerivedCategory.homologyFunctor _ q ⋙ forget₂ _ AddCommGrpCat.{u})
    (c := satakeAt η a (fun _ => x) O ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
      (Prestack.isStableCategory_qcoh _) coeff) key ⟨Iso.refl _⟩
  have hd' (ν : Λ) : HasFibreDegree ((constantType F₀).torsor.associatedBundle
      (FDComod.character k ν)) (((t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ)) -
        n • l).toIntLinearMap ν) := hd ν
  obtain ⟨φ', hφ⟩ := hφ'
  refine ⟨ys, fun T hT u => ?_, exists_natural_addEquiv_shift ⟨q, h⟩ ⟨φ', hφ⟩ hy
    (hys.nonempty_shift_iso hM₀)⟩
  have h₀ := (DerivedCategory.homologyFunctor _ q' ⋙ forget₂ _ AddCommGrpCat.{u}).map_isZero
    (hys.isZero_obj (P := leviPinning hH P hl) hM₀ hd' hT)
  exact (φ' _).injective ((AddCommGrpCat.subsingleton_of_isZero h₀).elim _ _)

end SatakeTheory.MainEquivalence
