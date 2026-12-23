import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InvariantSigns
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InvariantValues
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ZerosTransforms
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.PushedInvariants

/-!
# Coefficients of the value of a Hecke colour at the zeros of a section

Let a bundle for the torus be the push of another one along a section of a line. The value of a
Hecke colour at a crystal gives a crystal on the bundles over the family, the invariants under the
permutations of the zeros. Its coefficient for the push is that of the product of the crystal with a
kernel, at the pairs of a bundle for the Borel subgroup and its push. There a power of the class of
the kernel is known.

## Main results

* `MainEquivalence.SectionOfLine.IsOrderedZeros.hasDegree`: the number of the zeros.
* `SatakeTheory.MainEquivalence.exists_coefficientOver_of_isActedValue`: the coefficient.
-/

noncomputable section

universe v₁ u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral InfinityCat
open LanglandsTheory DerivedGeometry HopfAlgebra SSet Simplicial SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd deRhamMap
  affineLine)
open DerivedGeometry.Prestack (isStableCategory_qcoh QCoh SheafClasses pullbackClass)
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsStatement.HeckeActionOperad
open BunUnipotent (IsFreeExtension)

/-- The number of ordered zeros. -/
theorem MainEquivalence.SectionOfLine.IsOrderedZeros.hasDegree {k : Type u} [Field k]
    {X T : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {S : CommAlgCat.{u} k}
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    {p : T ⟶ (algSpec (.of k)).obj (op S)} {n : ℕ} {y : ULift.{u} (Fin n) → (T ⟶ X)}
    {a : Equiv.Perm (ULift.{u} (Fin n)) → (T ⟶ T)} (h : s.IsOrderedZeros p y a) :
    s.HasDegree n := fun K _ _ _ z => by
  obtain ⟨x, hx, -⟩ := h.exists_perm K z
  exact ⟨_, SatakeTheory.MainEquivalence.hasZeros_comp_equiv (h.hasZeros.comp hx) Equiv.ulift.symm⟩

namespace SatakeTheory.MainEquivalence

/-- **The coefficient of the value of a Hecke colour** over the family of a push: that of the
product of the crystal with a kernel `K`, at a pair `a` of a bundle and its push. -/
theorem exists_coefficientOver_of_isActedValue
    {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] (hG : IsReductive k H)
    [Algebra.Smooth k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Finite ι]
    {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base} {P : Pinning k H Λ}
    (R : RootDecomposition P.toBorelTorus.torus D.P) (hD : D.torus = P.torus)
    (hb : P.HasBasedRootDatum D.P b) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i})
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) {θ : X.left.Modules}
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
    {v : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory} (hv : IsRootCharacter P F v)
    {ρ : MatrixRealisation k H}
    {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M → ρ.IsSatakeModule P.toBorelTorus (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{v₁} (DModule Y.obj)]
    {𝒦 : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (h𝒦 : ∀ Y, IsCrystalComparison Y (𝒦 Y)) (hC : C.crystal = levelCrystal ρ P.toBorelTorus 𝒦)
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {L : StackLine (bunStack X (hopfGroup k H))}
    {Rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : Rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    {c c₀ c₁ : Contraction P.toBorelTorus.borelGroup}
    {c' c₀' c₁' : Contraction P.toBorelTorus.torusGroup} (hc' : c'.act = snd _ _)
    (hc₀' : c₀'.act = snd _ _) (hc₁' : c₁'.act = snd _ _) (hc : c.IsCompatible c' (groupMap r))
    (hc₀ : c₀.IsCompatible c₀' (groupMap r)) (hc₁ : c₁.IsCompatible c₁' (groupMap r))
    {κ ν : Λ →+ ℤ} (hcκ : c.cocharacter = groupMap
      ((AddMonoidAlgebra.mapDomainBialgHom k κ).comp P.toBorelTorus.torusRestriction))
    (hcν : c₀.cocharacter = groupMap
      ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.toBorelTorus.torusRestriction))
    (hcκν : c₁.cocharacter = groupMap
      ((AddMonoidAlgebra.mapDomainBialgHom k (κ + ν)).comp P.toBorelTorus.torusRestriction))
    {a : ℕ} (ha : 0 < a) (hν : ∀ i, D.P.root' i ν = a * b.height i)
    (hκ : P.toBorelTorus.IsDominant κ)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {w : sheafColours (framedChains k H 1).deRham}
    (hw : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (SSet.hoObj e)) 0 w)
    {I : ℕ → ρ.SatakeCategory P.toBorelTorus}
    (hI : ∀ n, ∃ m, ρ.IsIntersectionCohomologySystem P.toBorelTorus m (I n) ∧
      P.toBorelTorus.grassmannianPoint (-(n • κ)) ∈ P.toBorelTorus.arcOrbit m)
    {Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : ∀ n, IsConvolution C (I n) 1 (Φ n))
    (hΦκ : ∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height (n • κ)).obj z ⟶ Q)}) ((Φ n).obj w))
    -- the colour
    {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n : ℕ}
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    {T₀ : (fibre (automorphicFamily.proj k H X) (nerveEquiv.symm (heckeObject n).points) :
      SSet.{u + 1}) _⦋0⦌} (hT₀ : T₀.1.1 = ⟨_, v₀, hv₀⟩)
    (hPV : ∀ {S : CommAlgCat.{u} k}
      {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
      (_ : s.HasDegree (n + 1))
      {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham},
        IsLabelledRetract hL id hv₀ s K → HasProductValues C D s I K)
    {l : SheafClasses (CrystalPoint.schemePrestack X).deRham}
    (hl : HasPushValues i r hL hv₀ c c' κ l)
    -- its value
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    {s : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
      (((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham ⟶
        ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham)}
    {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {N : ActedSheaf hs}
    (hN : IsActedValue hL hv₀ ((toSheafColours _).obj ((ofHalfTwisted L).obj T)) N)
    -- the family
    {V W : BunPoint X P.toBorelTorus.torusGroup} [Algebra.Smooth k V.algebra] [IsDomain V.algebra]
    (g : constantType F ⟶ W) {t : TypePush c' V W} [IsIso t.base] {f : V.algebra ⟶ W.algebra}
    (hf : f ≫ t.base = 𝟙 _) (hu : t.HasUniversalPush (groupMap r) c₁')
    {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
    (hψ : t.IsPullbackFunction c ψ fun E => lineValue v
      ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map g).obj E)))
    {z : BundlesOfType X (groupMap r) V} (hz : IsFreeAtlas (BundlesOfType.toAlgebra X _ V) z)
    {d : ℕ} {x : Fin d → z.right.algebra} (hx : IsFreeExtension z.hom.map x)
    {z₀ : BundlesOfType X (groupMap r) W} (hz₀ : IsFreeAtlas (BundlesOfType.toAlgebra X _ W) z₀)
    {d₀ : ℕ} {x₀ : Fin d₀ → z₀.right.algebra} (hx₀ : IsFreeExtension z₀.hom.map x₀)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (Rt.obj z₀.right))]
    -- the ordered zeros
    {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ (algSpec (.of k)).obj (op V.algebra)}
    {y : ULift.{u} (Fin (n + 1)) → (Z ⟶ X)} {b' : Equiv.Perm (ULift.{u} (Fin (n + 1))) → (Z ⟶ Z)}
    (h : t.sec.IsOrderedZeros p y b') {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    {q : (algSpec (.of k)).obj (op A) ≅ Z}
    {φ : (affineBase A).toBasedCategory ⥤ᵇ (affineBase V.algebra).toBasedCategory}
    {β : Equiv.Perm (ULift.{u} (Fin (n + 1))) →
      ((affineBase A).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory)}
    (hφ : (affineMap φ).hom.toRingHom.Finite)
    (hq : q.hom ≫ p = (algSpec (.of k)).map (affineMap φ).op)
    (hβ : ∀ σ, q.hom ≫ b' σ = (algSpec (.of k)).map (affineMap (β σ)).op ≫ q.hom)
    (hβ₁ : β 1 = BasedFunctor.id _) (hβm : ∀ σ τ, (β σ).comp (β τ) = β (σ * τ))
    (hβφ : ∀ σ, (β σ).comp φ = φ)
    (hβt : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      (x x' : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase A).toBasedCategory),
        x.comp φ = x'.comp φ → ∃ σ, x.comp (β σ) = x')
    {l₀ : SheafClasses (affineBase V.algebra).deRham} (hl₀u : IsUnit l₀)
    (hl₀ : pullbackClass (deRhamMap φ) l₀ = ∏ j, weightValue P.toBorelTorus κ l (q.hom ≫ y j)) :
    ∃ (E : BundlesOfType X (groupMap r) V) (d : ℕ) (x : Fin d → E.right.algebra)
      (a : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).obj)
      (o : t.sectionMap.root i E ≅ a.fst)
      (_ : Algebra.Smooth k ((rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.obj a))
      (K : sheafColours (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).deRham)
      (G : (fiberProduct φ (rootBase L V.algebra)).deRham ⟶
        ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (n + 1))))).deRham)
      (_ : G ≫ Tori.bundlePart X (squareRootGerbe L) _ =
        deRhamMap (fiberProductSnd φ (rootBase L V.algebra)) ≫ deRhamMap (rootOver L))
      (_ : G ≫ Tori.tuplePart (squareRootGerbe L) _ =
        deRhamMap (fiberProductFst φ (rootBase L V.algebra)) ≫ pointsToScheme (𝟙 _) ≫
          _root_.MainEquivalence.tupleMap fun j => q.hom ≫ y j)
      (hG : ∀ σ, deRhamMap (moveFirst (rootBase L V.algebra) (hβφ σ)) ≫ G = G ≫ s σ)
      (Y : sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham)
      (μ : (N.pullback (deRhamMap_moveFirst_comp hβm hβφ (rootBase L V.algebra)) G hG).obj ⟶
        (colourPullback (deRhamMap (fiberProductSnd φ (rootBase L V.algebra)))).obj Y),
      IsFreeAtlas (BundlesOfType.toAlgebra X _ V) E ∧ IsFreeExtension E.hom.map x ∧
      IsUniversalInvariant (fun _ : Unit =>
        (N.pullback (deRhamMap_moveFirst_comp hβm hβφ (rootBase L V.algebra)) G hG).toBase
          fun σ => deRhamMap_moveFirst_snd (rootBase L V.algebra) (hβφ σ)) (fun _ => μ) ∧
      (∃ m ≠ 0, toSkeleton ((colourPullback (deRhamMap (pointsTo a))).obj K) ^ m =
        pullbackClass (deRhamMap ((pointsTo a).comp (pairsToBase L))) l₀ ^ m) ∧
      Nonempty ((coefficientOver i f (fun E => lineValue v
          ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map g).obj E))) z₀).obj Y ≅
        ((colourCoefficient a (rootMapOfType i (𝟙 _) E ≫ (squareRootGerbe _).p.map o.hom)
          ((squareRootGerbe (lineOver L V.algebra)).p.map o.hom
            ((i.inv.app E.right).map (ψ E)))).obj
              ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
                ((colourPullback (deRhamMap (rootOver L))).obj
                  ((toSheafColours _).obj ((ofHalfTwisted L).obj T))) ⊗ K))⟦2 *
                    (((n + 1 : ℕ) : ℤ) * κ P.toBorelTorus.twoRho)⟧) := by
  have := t.sec.mono_lift_part
  have hdeg : t.sec.HasDegree (n + 1) := h.hasDegree
  obtain ⟨E, d₁, x₁, a₁, o, ha₁, hE, hx₁, hp, H₁⟩ :=
    exists_isPushPair_nonempty_coefficientOver_iso.{v₁, 0, 0, u} hG R hD hb hroot hev hpos hlpos hθω
      hF hinj hr hv h𝒦 hC i hc' hc₀' hc₁' hc hc₀ hc₁ hcκ hcν hcκν g hf hdeg hu ha hν hκ he hw
      (fun n _ => hI n) hΦ hΦκ hψ hz hx hz₀ hx₀
  have hZ := h.hasZeros.comp hq
  have hd := hZ.isComplement.choose_spec
  have := hd.1
  let d' := asIso hZ.isComplement.choose
  have hq' : IsPullback
    (Limits.pullback.fst t.sec.partToBase ((algSpec (.of k)).map (affineMap φ).op))
    (Limits.pullback.snd _ _) t.sec.partToBase ((algSpec (.of k)).map (affineMap φ).op) :=
      .of_hasPullback _ _
  have hsm : (fromBase (pairsToBase L) a₁).hom.toRingHom.Smooth :=
    smooth_fromBase_pairsToBase r (f := 𝟙 _) (by rw [Category.id_comp]; exact hx₁.smooth) o
  refine (exists_invariants_of_isActedValue hL hv₀ hN hG h q hφ hq hβ hβ₁ hβm hβφ hβt hq' d'
    hd.2).elim fun G h₁ => h₁.elim fun hG₁ h₂ => h₂.elim fun hG₂ h₃ => h₃.elim fun hvG h₄ =>
    h₄.elim fun K h₅ => h₅.elim fun hK h₆ => h₆.elim fun e₁ h₇ => h₇.elim fun K' h₈ =>
      h₈.elim fun κ' h₉ => h₉.elim fun Y h₁₀ => h₁₀.elim fun μ h₁₁ => h₁₁.elim fun η h₁₂ => ?_
  have hl' := hl hp hsm h q hφ hq hβ₁ (hβ := hβm) hβt hq' d'.hom hd.2 hK e₁ h₁₂.1 hl₀u hl₀
  have hT := PairLabels.exists_fixed_invariants hL hv₀ hG hT₀ T _ _
    (isUniversallyLeftAdjointable_snd_of_finite inferInstance inferInstance hφ _) e₁ h₁₂.1
  have hPV' : HasProductValues C D t.sec I K' := hPV hdeg h₁₂.2.1
  obtain ⟨j⟩ := H₁ hPV' (J := Discrete PUnit)
    (A := fun _ => (colourPullback (deRhamMap (rootOver L))).obj
      ((toSheafColours _).obj ((ofHalfTwisted L).obj T)))
    (G := (Functor.const _).obj ((colourPullback (deRhamMap (fiberProductFst _ _))).obj
      ((colourPullback (deRhamMap (rootOver L))).obj
        ((toSheafColours _).obj ((ofHalfTwisted L).obj T))) ⊗ K'))
    (Ψ := (Functor.const _).obj Y) (Discrete.natTrans fun _ => η)
    (fun _ => ⟨Iso.refl _⟩) (fun _ => hT) fun _ => h₁₂.2.2.2
  exact ⟨E, d₁, x₁, a₁, o, ha₁, K', G, hG₁, hG₂, hvG, Y, μ, hE, hx₁, h₁₂.2.2.1, hl', ⟨j.app ⟨⟨⟩⟩⟩⟩

end SatakeTheory.MainEquivalence

end
