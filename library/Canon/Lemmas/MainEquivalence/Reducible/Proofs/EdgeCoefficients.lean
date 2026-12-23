import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LeviVacuum
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.MainEquivalence.Parabolic.TorusDegrees
import Canon.Lemmas.MainEquivalence.Push.LeviContraction
import Canon.Lemmas.MainEquivalence.Push.ReducedFunctions
import Canon.Lemmas.MainEquivalence.Push.SectionData
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviCoefficients
import Canon.Lemmas.MainEquivalence.VacuumCharacter.Proofs.LeviCharacters

/-!
# Coefficients at the edge of a deep part

Let a half-twisted crystal vanish on an open part of the stack of bundles, and consider a torus
bundle of deep type: each bundle for the Borel subgroup of this type comes from the Levi subgroup if
it lies outside of the open part. Then the coefficient of the crystal at this type is one of its
restriction to the stack of bundles for the Levi subgroup. So it is the vacuum coefficient there, of
the values of Hecke functors.

## Main results

* `SatakeTheory.MainEquivalence.IsCharacterCoefficient.nonempty_iso_halfTwistedAlong`: lines that
  differ by a square.
* `SatakeTheory.MainEquivalence.exists_coefficient_iso_satakeAtPoints`: the coefficient at the edge.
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

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The coefficient of a torus bundle for a line that differs by a square. -/
theorem IsCharacterCoefficient.nonempty_iso_halfTwistedAlong (hH : IsReductive k H)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    {hinj : Function.Injective P.toBorelTorus.productHom}
    {hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1}
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion}
    {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {K : StableHomotopy (isStableCategory_halfTwisted L) ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k))}
    (h : IsCharacterCoefficient hinj hr i F K) {G : Over (Spec (.of k))} [GrpObj G]
    (J : (bunStack X P.toBorelTorus.ambientGroup).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory)
    {N : StackLine (bunStack X G)} {R : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    (ε : StackLine.Iso (L.tensor (R.tensor R)) (N.pullback J))
    {rt₁ : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe (N.pullback J)).obj}
    (i₁ : rt₁ ⋙ (squareRootGerbeProj (N.pullback J)).toFunctor ≅
      inducedFunctor X P.toBorelTorus.borelInclusion)
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsRootCharacter P F χ)
    {b : BundlesOfType X (groupMap r) (constantType F)}
    [Algebra.Smooth k ((squareRootGerbe (N.pullback J)).p.obj
      ((characterDatum hinj hr i₁ χ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b) :
    Nonempty (pullHalfTwisted J (.refl _) ⋙ (characterDatum hinj hr i₁ χ).coefficient b ≅
      StableHomotopy.map (isStableCategory_halfTwisted N) (isStableCategory_halfTwisted L)
        (halfTwistedAlong J ε) ⋙ K) := by
  have hs : Algebra.Smooth k ((squareRootGerbe (N.pullback J)).p.obj
    ((characterDatum hinj hr i₁ χ).point.obj b)) := inferInstance
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj ((characterDatum hinj hr i χ).point.obj b)) :=
    hs.of_equiv (CommAlgCat.algEquivOfIso ((bunStack X _).p.mapIso
      (i₁.app b.right ≪≫ (i.app b.right).symm)))
  have : Algebra.Smooth k (constantType F).algebra := inferInstanceAs (Algebra.Smooth k k)
  have key := h.2 χ hχ b hb
  obtain ⟨e⟩ := key
  have key := nonempty_coefficient_iso_halfTwistedAlong hH hr J ε i₁ i (V := constantType F)
    Function.bijective_id (ψ := fun E => lineValue χ ((constantTypeFunctor hinj hr F).obj E))
    (fun m => map_lineValue χ ((constantTypeFunctor hinj hr F).map m)) (b := b) hb
  obtain ⟨e'⟩ := key
  exact ⟨e' ≪≫ Functor.isoWhiskerLeft _ e⟩

/-- **Coefficients at the edge of a deep part.** For half-twisted crystals that vanish below the
edge, the coefficient at a torus bundle of deep type is the vacuum coefficient of the restriction to
the Levi subgroup after Hecke functors of central weight, up to a shift. -/
theorem exists_coefficient_iso_satakeAtPoints (hH : IsReductive k H) {l : Λ →+ ℤ}
    (hl : P.IsDominant l) (hl' : P.radicalCoroots l = l)
    {L : StackLine (bunStack X P.toBorelTorus.ambientGroup)}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {c : Contraction P.toBorelTorus.borelGroup} {c' : Contraction P.toBorelTorus.torusGroup}
    (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' (groupMap r))
    (hcl : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k l).comp P.toBorelTorus.torusRestriction))
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hHd : IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
    (hdual : (leviPinning hH P hl).IsDual Pd) {BM : Prestack k}
    {η : classifyingPoints k Hd ⟶ BM.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BM ⟶
      (automorphicFamily k (H ⧸ fixedIdeal (innerAction P.torus) l) X : SSet.{u + 1})}
    (hS : IsSatakeMap (leviPinning hH P hl).toBorelTorus Pd.toBorelTorus η S)
    {L' : StackLine (bunStack X (leviPinning hH P hl).toBorelTorus.ambientGroup)}
    {ξ : RatioFamily.{u, u + 1} L'} {hξ : IsDetRatio ξ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase ξ hξ))}
    {a : (QCoh (spreadPrestack X BM (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶
        halfTwistedProd L' (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) (O : RepresentationSheaf X η)
    (hw : ∀ y hM, IsSimpleOfWeightAt (leviPinning hH P hl).toBorelTorus
      ((S ≫ (automorphicFamily k _ X).ι).app _
        ((fromSpreadSheaves X BM 0).app _ O.1).1) hM y (-l))
    {r' : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviPinning hH P hl).borel}
    (hinj' : Function.Injective (leviPinning hH P hl).toBorelTorus.productHom)
    (hr' : ∀ f, (leviPinning hH P hl).toBorelTorus.productHom (r' f) = f ⊗ₜ[k] 1)
    {rt' : BunPoint X (leviPinning hH P hl).toBorelTorus.borelGroup ⥤ (squareRootGerbe L').obj}
    (i' : rt' ⋙ (squareRootGerbeProj L').toFunctor ≅
      inducedFunctor X (leviPinning hH P hl).toBorelTorus.borelInclusion)
    {R : StackLine (bunStack X (leviPinning hH P hl).toBorelTorus.ambientGroup)}
    (ε : StackLine.Iso (L'.tensor (R.tensor R))
      (L.pullback (bunStackMap X (leviInclusion (innerAction P.torus) l))))
    {θ : X.left.Modules} (hθ : θ.IsInvertible) {F F' : SchemeTorsor P.toBorelTorus.torusGroup X}
    (hF : IsRhoTorsor P.toBorelTorus θ F)
    (hF' : IsRhoTorsor (leviPinning hH P hl).toBorelTorus θ F')
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory} (hχ : IsRootCharacter P F χ)
    {K : StableHomotopy (isStableCategory_halfTwisted L') ⥤
      DerivedCategory (ModuleCat.{u} (differentialOperators k k))}
    (hK : IsCharacterCoefficient (P := leviPinning hH P hl) hinj' hr' i' F' K) :
    ∃ N : ℕ, ∀ {F₀ : SchemeTorsor P.toBorelTorus.torusGroup X}
      (t : TypePush c' (constantType F₀) (constantType F)) {n : ℕ}
      {x : testScheme (CommAlgCat.of k k) ⟶ X}, N ≤ n → t.sec.HasZeros (fun _ : Fin n => x) →
      ∀ {ψ : ∀ E : BundlesOfType X (groupMap r) (constantType F₀), E.right.algebra}
        (hψ : ∀ {E E' : BundlesOfType X (groupMap r) (constantType F₀)} (m : E ⟶ E'),
          m.right.map (ψ E) = ψ E'),
        t.IsPullbackFunction c ψ (fun E => lineValue χ ((constantTypeFunctor hinj hr F).obj E)) →
      ∀ {b : BundlesOfType X (groupMap r) (constantType F₀)} [Algebra.Smooth k
          ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i _ ψ hψ).point.obj b))],
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F₀)) b →
      ∀ {U : ObjectProperty (bunStack X P.toBorelTorus.ambientGroup).obj},
        (bunStack X _).IsOpenPart U →
        (∀ E : BundlesOfType X (groupMap r) (constantType F₀),
          Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E.right) →
            ∃ W : BunPoint X (leviPinning hH P hl).toBorelTorus.borelGroup,
              Nonempty (E.right ≅
                (inducedFunctor X (groupMap (leviBorelInclusion P.toBorelTorus hH l))).obj W)) →
        ∃ (ys : List (testScheme (CommAlgCat.of k k) ⟶ X)) (m : ℤ),
          IsCharacterCoefficient (P := leviPinning hH P hl) hinj' hr' i' F₀
            (satakeAtPoints η a O ys ⋙ K) ∧
          Nonempty ((vanishingHalfTwisted L U).ι ⋙
              (CoefficientDatum.ofRoots i _ ψ hψ).coefficient b ≅
            (vanishingHalfTwisted L U).ι ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
              (isStableCategory_halfTwisted L') (halfTwistedAlong _ ε) ⋙
                satakeAtPoints η a O ys ⋙ K ⋙ shiftFunctor _ m) := by
  have hcl' := hc.cocharacter_eq hr hcl
  have hM := isReductive_levi hH P.toBorelTorus l
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have key := exists_isCharacterCoefficient_levi hH hl hl' hHd hdual hη hS ha O hw hinj' hr' i' hc'
    hcl' hθ
  obtain ⟨N, hN⟩ := key
  -- the degrees
  have key := exists_hasFibreDegree_character (constantType F).torsor
  obtain ⟨e, he⟩ := key
  have key := (P.finite_positiveRoots.image e).bddAbove
  obtain ⟨M, hMe⟩ := key
  -- the characters
  let r₁ : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ (leviBorelTorus hH P.toBorelTorus l).borel := r'
  have hs : ∀ x : H, leviBorelInclusion P.toBorelTorus hH l (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x) := fun _ => rfl
  have h' : groupMap (leviBorelInclusion P.toBorelTorus hH l) ≫ groupMap r = groupMap r₁ :=
    (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext fun f =>
      (congrArg (leviBorelInclusion P.toBorelTorus hH l)
        (leviBorelProjection_apply P.toBorelTorus hH hl hr hr' f).symm).trans
          (leviBorelInclusion_leviBorelProjection P.toBorelTorus hH hl _)))
  have key := hχ.exists_restriction hH hl hinj hr hinj' hr' hs h'
  obtain ⟨χ₁, hχ₁, H₁⟩ := key
  have hc₀ : (leviContraction hH P.toBorelTorus l).act = snd _ _ :=
    contractionAct_eq_snd (fixedIdeal_leviBorelTorus P.toBorelTorus hH)
  have hcs := isCompatible_leviContraction hH hl hcl
  have hc₀' : (leviContraction hH P.toBorelTorus l).IsCompatible c' (groupMap r₁) :=
    ⟨by rw [← h', reassoc_of% hcs.cocharacter_comp, hc.cocharacter_comp],
      by rw [← h', reassoc_of% hcs.act_comp, hc.act_comp, MonoidalCategory.whiskerLeft_comp_assoc]⟩
  have key := exists_coefficient_iso_levi hH hl hr (r' := r₁) hr' hs h' i
  obtain ⟨rt₁, i₁, H⟩ := key
  refine ⟨max N (M + 1).toNat, fun {F₀} t {n x} hn hx ψ hψ hψ₀ b _ hb U hU hE => ?_⟩
  have key := hχ₁.exists_isPullbackFunction hM (P := leviPinning hH P hl) hinj' hr' hc₀' hc₀ t
  obtain ⟨χ₂, hχ₂, H₂⟩ := key
  let ψ₂ (E : BundlesOfType X (groupMap r₁) (constantType F₀)) : E.right.algebra :=
    lineValue χ₂
      ((constantTypeFunctor (P := (leviPinning hH P hl).toBorelTorus) hinj' hr' F₀).obj E)
  have hψ₂ {E E' : BundlesOfType X (groupMap r₁) (constantType F₀)} (m : E ⟶ E') :
      m.right.map (ψ₂ E) = ψ₂ E' :=
    map_lineValue χ₂ ((constantTypeFunctor hinj' hr' F₀).map m)
  have compat := hψ₀.apply_tower (τ := groupMap r₁) h' hc hc₀' hcs H₁ hψ (ψ' := ψ₂) H₂
  have key := hN hF hF' t ((le_max_left _ _).trans hn) hx ⟨χ₂, hχ₂⟩ hK
  obtain ⟨ys, hys⟩ := key
  have key := exists_isFreeAtlas_smooth (P := leviPinning hH P hl) hM i' hr' F₀
  obtain ⟨b', hb₀, hb'⟩ := key
  let b₁ : BundlesOfType X (groupMap r₁) (constantType F₀) := b'
  have h₁ : Algebra.Smooth k ((squareRootGerbe (L.pullback (bunStackMap X
      (leviInclusion (innerAction P.torus) l)))).p.obj
        ((CoefficientDatum.ofRoots i₁ (constantType F₀) _ hψ₂).point.obj b₁)) :=
    hb₀.of_equiv (CommAlgCat.algEquivOfIso ((bunStack X _).p.mapIso
      (i'.app b'.right ≪≫ (i₁.app b'.right).symm)))
  have : Algebra.Smooth k (constantType F₀).algebra := inferInstanceAs (Algebra.Smooth k k)
  have hd (χ : Λ) : HasFibreDegree ((constantType F₀).torsor.associatedBundle
    (FDComod.character k χ)) ((e - n • l) χ) := by
    have h := hasFibreDegree_of_pushMap hc' hcl' t.map (he χ) (hx.isDegreeClass.hasFibreDegree rfl)
    rwa [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm]
  have hd' : ∀ α ∈ P.positiveRoots, 0 < l α → (e - n • l) α < 0 := fun α hα hα' => by
    have h₁ := hMe (Set.mem_image_of_mem e hα)
    have h₂ : M + 1 ≤ n :=
      (Int.self_le_toNat _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rw [AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul]
    nlinarith
  have key := H Function.bijective_id hd hd' hψ hψ₂ compat hb (e := b₁) hb' hU hE
  obtain ⟨m, ⟨e₁⟩⟩ := key
  have h₂ : Algebra.Smooth k ((squareRootGerbe (L.pullback (bunStackMap X
      (leviInclusion (innerAction P.torus) l)))).p.obj
        ((characterDatum (P := leviPinning hH P hl) hinj' hr' i₁ χ₂).point.obj b')) := h₁
  have key := hys.nonempty_iso_halfTwistedAlong hM
    (bunStackMap X (leviInclusion (innerAction P.torus) l)) ε i₁ hχ₂ hb'
  obtain ⟨e₂⟩ := key
  exact ⟨ys, m, hys, ⟨e₁ ≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e₂ (shiftFunctor _ m) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _))⟩⟩

end SatakeTheory.MainEquivalence

end
