import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ProductCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PushPairPoints
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.SmallerBases
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.VanishingPairs
import Canon.Lemmas.MainEquivalence.Push.CommonPush
import Canon.Lemmas.MainEquivalence.Push.CompositeContractions
import Canon.Lemmas.MainEquivalence.Push.CoproductNumbers
import Canon.Lemmas.MainEquivalence.Push.PairAtlasCoordinates

/-!
# Coefficients of Hecke transforms at the zeros of a section

Let a bundle for the torus be the push of another one along a section of a line.  A kernel on pairs
of bundles that agree where the section has no zeros may have the values of products of convolutions
at these zeros.  It transforms sheaves on the first bundle to sheaves on the second one.  The
coefficients of the transform for the push are those of the products, at the pairs of a bundle for
the Borel subgroup and its push, for the type that is pushed.

## Main result

* `SatakeTheory.MainEquivalence.exists_isPushPair_nonempty_coefficientOver_iso`
-/

noncomputable section

universe v v₁ v₂ u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open Limits DerivedGeometry LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open LanglandsStatement LanglandsSatake MainEquivalence CartesianMonoidalCategory
open LanglandsTheory.BunPicard DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh SheafClasses qcohHo)
open ClassicalLanglands (pushforwardDModule)
open BunUnipotent (IsFreeExtension)
open SatakeTheory.CoarseFunctor.Joint (directImage)
open scoped Simplicial
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory smooth_of_fullSubcategory)

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

section Smooth

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {S : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {c : Contraction P} {c' : Contraction M} {V V₁ : BunPoint X M} {t : TypePush c' V V₁}
  (r : t.SectionMap s) {E₁ : BundlesOfType X π V₁} {g : E₁.right.algebra ⟶ S}
  {j : P ⟶ hopfGroup k H} [IsMonHom j]
  (hg : ∀ {E : BundlesOfType X π V} (p : t.Push c E E₁), g ≫ r.base ≫ E.hom.map = p.base)
  {L : StackLine (bunStack X (hopfGroup k H))} {R : BunPoint X P ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)

/-- The product of a smooth family of pairs with that of an affine space is smooth. -/
theorem _root_.MainEquivalence.TypePush.SectionMap.smooth_pair
    {z : (t.pushPrestack c E₁).obj} {n : ℕ}
    {x : Fin n → z.1.right.algebra} (hx : IsFreeExtension (r.base ≫ z.1.hom.map) x)
    {a : (fiberProduct (restrictRoots L s.partToBase s.partToCurve)
      (pointsTo (Z := partialBundles s.partToBase (hopfGroup k H))
        (s.partBundle ((inducedFunctor X j).obj E₁.right) g))).obj}
    [ha : Algebra.Smooth k ((squareRootGerbe (lineOver L S)).p.obj a.fst)]
    (p : FamilyProduct a (r.rootedPair hg i z)) :
    Algebra.Smooth k ((rootedPairsOff L s.partToBase s.partToCurve).p.obj p.pair) := by
  let α : z.1.right.algebra ≅ (fiberProduct _ _).p.obj (r.rootedPair hg i z) :=
    (bunStack X (hopfGroup k H)).p.mapIso (i.symm.app z.1.right)
  have h := hx.of_iso (.refl S) α ((Category.id_comp _).trans
    ((r.fromBase_rootedPair hg i z).trans (Category.assoc _ _ _).symm))
  have ha' : Algebra.Smooth k ((fiberProduct _ _).p.obj a) := ha
  exact (h.of_isPushout p.isPushout).smooth_of_smooth

end Smooth

attribute [local instance] HopfAlgebra.finiteType_addMonoidAlgebra smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

set_option maxHeartbeats 400000 in -- many hypotheses
/-- **Coefficients of Hecke transforms at the zeros of a section.** There are a free atlas `E` of
the bundles of type `V` and a pair `σ` of `E` and its push, of type `W`.  Let sheaves `Ψ` on the
second bundles be direct images of products of a kernel with sheaves on the first ones.  Their
coefficients for `W` are those of the products at `σ`, twisted by the function for `V`, up to a
shift. -/
theorem exists_isPushPair_nonempty_coefficientOver_iso
    {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) [Algebra.Smooth k H]
    {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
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
    {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter P F χ)
    {ρ : MatrixRealisation k H}
    {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M → ρ.IsSatakeModule P.toBorelTorus (N + 1)
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    {C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{v} (DModule Y.obj)]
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
    {V W : BunPoint X P.toBorelTorus.torusGroup} [Algebra.Smooth k V.algebra] [IsDomain V.algebra]
    (γ : constantType F ⟶ W) {t : TypePush c' V W} [IsIso t.base] {f : V.algebra ⟶ W.algebra}
    (hf : f ≫ t.base = 𝟙 _) {m : ℕ} (hs : t.sec.HasDegree m)
    (hu : t.HasUniversalPush (groupMap r) c₁')
    {l : ℕ} (hl : 0 < l) (hν : ∀ i, D.P.root' i ν = l * b.height i)
    (hκ : P.toBorelTorus.IsDominant κ)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {w : sheafColours (framedChains k H 1).deRham}
    (hw : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (SSet.hoObj e)) 0 w)
    {I : ℕ → ρ.SatakeCategory P.toBorelTorus}
    (hI : ∀ n, 0 < n → ∃ m, ρ.IsIntersectionCohomologySystem P.toBorelTorus m (I n) ∧
      P.toBorelTorus.grassmannianPoint (-(n • κ)) ∈ P.toBorelTorus.arcOrbit m)
    {Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : ∀ n, IsConvolution C (I n) 1 (Φ n))
    (hΦκ : ∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height (n • κ)).obj z ⟶ Q)}) ((Φ n).obj w))
    -- the function
    {ψ : ∀ E : BundlesOfType X (groupMap r) V, E.right.algebra}
    (hψ : t.IsPullbackFunction c ψ fun E => lineValue χ
      ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map γ).obj E)))
    -- atlases
    {z : BundlesOfType X (groupMap r) V} (hz : IsFreeAtlas (BundlesOfType.toAlgebra X _ V) z)
    {n : ℕ} {x : Fin n → z.right.algebra} (hx : IsFreeExtension z.hom.map x)
    {z₀ : BundlesOfType X (groupMap r) W} (hz₀ : IsFreeAtlas (BundlesOfType.toAlgebra X _ W) z₀)
    {n₀ : ℕ} {x₀ : Fin n₀ → z₀.right.algebra} (hx₀ : IsFreeExtension z₀.hom.map x₀)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (Rt.obj z₀.right))] :
    ∃ (E : BundlesOfType X (groupMap r) V) (d : ℕ) (y : Fin d → E.right.algebra)
      (σ : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).obj)
      (q : t.sectionMap.root i E ≅ σ.fst) (_ : Algebra.Smooth k ((rootedPairsOff L _ _).p.obj σ)),
      IsFreeAtlas (BundlesOfType.toAlgebra X _ V) E ∧ IsFreeExtension E.hom.map y ∧
      t.sectionMap.IsPushPair (groupMap r) i c hf σ ∧
      ∀ {K : sheafColours (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).deRham},
        HasProductValues C D t.sec I K →
        ∀ {J : Type v₁} [Category.{v₂} J]
          {A : J → sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham}
          {G : J ⥤ sheafColours (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).deRham}
          {Ψ : J ⥤ sheafColours (squareRootGerbe (lineOver L V.algebra)).deRham}
          (η : G ⟶ Ψ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _))),
        (∀ j, Nonempty (G.obj j ≅
          (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙ tensorRight K).obj (A j))) →
        (∀ j, ∃ M : qcohHo.obj (op (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).deRham),
          (have := Prestack.quasicategory_qcoh
              (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).deRham;
            ((rootedPairsOff L t.sec.partToBase t.sec.partToCurve).hoCentre
              (pairSign L t.sec.partToBase t.sec.partToCurve)).app M = 𝟙 M) ∧
            Nonempty ((toSheafColours _).obj M ≅ G.obj j)) →
        (∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j)) →
        Nonempty (Ψ ⋙ coefficientOver i f (fun E => lineValue χ
            ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map γ).obj E))) z₀ ≅
          G ⋙ colourCoefficient σ (rootMapOfType i (𝟙 _) E ≫ (squareRootGerbe _).p.map q.hom)
            ((squareRootGerbe (lineOver L V.algebra)).p.map q.hom ((i.inv.app E.right).map (ψ E))) ⋙
              shiftFunctor _ (2 * (m * κ P.toBorelTorus.twoRho))) := by
  by_contra hQ
  have hκ' : ∀ j ∈ b.support, 0 ≤ D.P.root' j κ := fun j hj => by
    change 0 ≤ D.P.toLinearMap (D.P.root j) κ
    rw [hev]
    exact hκ _ (hpos ▸ Set.mem_image_of_mem _ (b.isPos_of_mem_support hj))
  have hψ₀ {E E' : BundlesOfType X (groupMap r) W} (m : E ⟶ E') : m.right.map (lineValue χ
      ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map γ).obj E))) = lineValue χ
        ((constantTypeFunctor hinj hr F).obj ((StructuredArrow.map γ).obj E')) :=
    map_lineValue χ ((constantTypeFunctor hinj hr F).map ((StructuredArrow.map γ).map m))
  have h : c₁.IsComposite c c₀ := Contraction.isComposite_of_add hcκ hcν hcκν
  have h' : c₁'.IsComposite c' c₀' := h.of_isCompatible hc₁ hc hc₀ hc₁' hc' hc₀'
  obtain ⟨V₁, t₀, r₀, l', hl', E₁, g, ht₀, hr₀, hE₁, hg₀', hg', hg₀, hg⟩ :=
    TypePush.exists_commonPush_over h' hf hu
  subst hr₀
  have ht₁ : IsIso (t.trans h' t₀ l' hl').base := by
    change IsIso (t₀.base ≫ t.base)
    infer_instance
  have hr₀i : IsIso r₀.base := by
    have : IsIso (r₀.base ≫ t.base) := by rw [hf]; infer_instance
    exact IsIso.of_isIso_comp_right r₀.base t.base
  -- atlases
  obtain ⟨z', N, x', hz', hz'', hx'⟩ := (t.trans h' t₀ l' hl').exists_pairAtlas hc₁ hE₁ hz hx
  obtain ⟨z₀', N₀, x₀', hz₀', hz₀'', hx₀'⟩ := t₀.exists_pairAtlas hc₀ hE₁ hz₀ hx₀
  obtain ⟨y, q, σ, u, a, hq, hua, hσ, ⟨p₁, hp₁, hp₁'⟩, hψq⟩ :=
    TypePush.SectionMap.exists_isPushPair h hc hc₀ hc₁ t.sectionMap r₀ hf hg₀ hg i z'
  have hW : Algebra.Smooth k W.algebra := .of_equiv (CommAlgCat.algEquivOfIso (asIso r₀.base))
  have hs₁ : Algebra.Smooth k z'.1.right.algebra := hx'.smooth_of_smooth
  have hs₀ : Algebra.Smooth k z₀'.1.right.algebra := hx₀'.smooth_of_smooth
  have hR (E : BunPoint X P.toBorelTorus.borelGroup) (hE : Algebra.Smooth k E.algebra) :
      Algebra.Smooth k ((squareRootGerbe L).p.obj (Rt.obj E)) :=
    have : Algebra.Smooth k ((bunStack X (hopfGroup k H)).p.obj
      ((inducedFunctor X P.toBorelTorus.borelInclusion).obj E)) := hE
    .of_equiv (CommAlgCat.algEquivOfIso ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E)))
  have hs₀' := hR _ hs₀
  have hs₁' : Algebra.Smooth k ((squareRootGerbe (lineOver L V.algebra)).p.obj
      ((t.sectionMap.trans (h := h') (hl := hl')).root i z'.1)) := hR _ hs₁
  obtain ⟨p⟩ := FamilyProduct.nonempty (TypePush.SectionMap.rootedPair
    (t.sectionMap.trans (h := h') (hl := hl')) hg i z') (r₀.rootedPair hg₀ i z₀')
  have hx₀'' : IsFreeExtension (r₀.base ≫ z₀'.1.hom.map) x₀' :=
    hx₀'.of_iso (asIso r₀.base).symm (.refl _) (by simp)
  have hx'' : IsFreeExtension ((t.sectionMap.trans (h := h') (hl := hl')).base ≫ z'.1.hom.map) x' :=
    hx'.of_iso (.refl _) (.refl _) (by
      change 𝟙 _ ≫ 𝟙 _ ≫ _ = _ ≫ 𝟙 _
      simp)
  have hsp : Algebra.Smooth k ((rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.obj
      p.pair) :=
    have : Algebra.Smooth k ((squareRootGerbe (lineOver L V.algebra)).p.obj
      (TypePush.SectionMap.rootedPair (t.sectionMap.trans (h := h') (hl := hl')) hg i z').fst) :=
        hs₁'
    r₀.smooth_pair hg₀ i hx₀'' p
  have hsσ : Algebra.Smooth k ((rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.obj
      ((pairsOver _ _ _).obj σ)) := by
    have : Algebra.Smooth k ((fiberProduct _ _).p.obj (TypePush.SectionMap.rootedPair
      (t.sectionMap.trans (h := h') (hl := hl')) hg i z')) := hs₁'
    let ε := CommAlgCat.algEquivOfIso ((fiberProduct _ _).p.mapIso u)
    exact .of_equiv ε
  refine hQ ⟨z'.1, N, x', (pairsOver _ _ _).obj σ, (fiberProductFst _ _).mapIso u, hsσ, hz'', hx',
    hσ, fun {K} hK {J} _ {A} {G} {Ψ} η hGK hGs hη => ?_⟩
  have hr₁i : IsIso (t.sectionMap.trans (h := h') (hl := hl')).base :=
    inferInstanceAs (IsIso (𝟙 V.algebra))
  obtain ⟨e₁⟩ := nonempty_coefficientOver_iso_of_productValues hG R hD hb hroot hev hpos hlpos hθω
    hF hinj hr hχ hc₀' hc₁' hc₀ hc₁ hcν hcκν γ hs r₀ (t.sectionMap.trans (h := h') (hl := hl')) hg₀
    hg hg₀' hg' i hz₀' hz' hl hν (by rwa [add_sub_cancel_right]) he hw hΦ
      (by rwa [add_sub_cancel_right]) hK hGK hGs η hη hx₀'' hx'' p
  obtain ⟨c₂, i₁, i₂, a₀, y', hy', hc₂⟩ := isFreeAtlas_iff.1 hz₀' y
  have hB : IsClosedImmersion P.toBorelTorus.borelInclusion.left :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let O : Set (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).obj := {b | ∃ u₀ : p.pair ⟶ b,
    ∀ {w : (t₀.pushPrestack c₀ E₁).obj} (f : y ⟶ w) (n : z₀' ⟶ w)
      (ε : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.obj b ⟶ w.1.right.algebra),
        f.1.right.map = (q.inv ≫ (i.inv.app z'.1.right).map ≫ p.fromLeft) ≫
          (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.map u₀ ≫ ε →
        n.1.right.map = ((i.inv.app z₀'.1.right).map ≫ p.fromRight) ≫
          (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.map u₀ ≫ ε →
            ¬ Nontrivial w.1.right.algebra}
  obtain ⟨e₂⟩ := TypePush.SectionMap.nonempty_colourCoefficient_iso hs hc₀' hc₀ r₀
    (t.sectionMap.trans (h := h') (hl := hl')) hg₀ hg i hc₂ q hq (l := u.hom) (e := a) hua p hx₀''
    hy' (O := O) (fun b u₀ hu₀ => ⟨u₀, hu₀⟩) hψ₀
  have hK₀ : zeroColours O K := by
    have hK₀ := zeroColours_of_hasProductValues h𝒦 hC hG (by rwa [add_sub_cancel_right])
      (by rwa [add_sub_cancel_right]) R hD hev hlpos hpos hr hs hc₁' hc₀' hc₀ hcκν hcν
        (t.sectionMap.trans (h := h') (hl := hl')) r₀ hg hg₀ hg' hg₀' i h p₁ hp₁' p hK
    rwa [hp₁] at hK₀
  have hOm {b b' : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).obj} (m' : b ⟶ b')
      (hb : b ∈ O) : b' ∈ O := by
    obtain ⟨u₀, hu₀⟩ := hb
    have e {A : CommAlgCat.{u} k}
        (ε : (rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.obj b' ⟶ A) :=
      (congrArg (· ≫ ε) (Functor.map_comp (rootedPairsOff L t.sec.partToBase
        t.sec.partToCurve).p u₀ m')).trans (Category.assoc _ _ _)
    exact ⟨u₀ ≫ m', fun {w} f n ε hf hn => hu₀ f n
      ((rootedPairsOff L t.sec.partToBase t.sec.partToCurve).p.map m' ≫ ε)
        (hf.trans (congrArg (_ ≫ ·) (e ε))) (hn.trans (congrArg (_ ≫ ·) (e ε)))⟩
  have hGO (j) : zeroColours O (G.obj j) :=
    ObjectProperty.prop_of_iso _ (hGK j).some.symm (zeroColours_tensor_right hOm hK₀ _)
  -- the numbers of coordinates
  have hpν : ∀ α ∈ P.toBorelTorus.positiveRoots, 0 < ν α := by
    rw [hpos]
    rintro _ ⟨i, hi, rfl⟩
    rw [← hev]
    change 0 < D.P.root' i ν
    rw [hν]
    exact mul_pos (Int.natCast_pos.2 hl) hi
  obtain ⟨d, hd, a₁, x₁, hx₁⟩ := hz₀' z₀'
  have hn := sub_eq_of_isFreeAtlas hG hr hc₀' hc₀ hcν hpν hs r₀ hg₀ hg₀' hz₀' hx₀'' hd hx₁
  have ha : a₀ = a₁ := by
    obtain ⟨τ, -⟩ := hx'.exists_iso_mvPolynomial
    have h₁ : Nontrivial z'.1.right.algebra := (CommAlgCat.algEquivOfIso τ).symm.toEquiv.nontrivial
    have h₂ : Nontrivial y.1.right.algebra := (CommAlgCat.algEquivOfIso q).symm.toEquiv.nontrivial
    obtain ⟨τ', -⟩ := hy'.exists_iso_mvPolynomial
    have h₃ : Nontrivial ((t₀.pushPrestack c₀ E₁).p.obj y) := h₂
    have h₄ : Nontrivial ((t₀.pushPrestack c₀ E₁).p.obj c₂) :=
      (CommAlgCat.algEquivOfIso τ').symm.toEquiv.nontrivial
    exact eq_of_coproducts hy' hc₂ hx₁ (fun f g => by
      obtain ⟨h, h₁, h₂⟩ := BinaryCofan.IsColimit.desc' hd f g
      exact ⟨h, ⟨h₁, h₂⟩, fun h' hh => BinaryCofan.IsColimit.hom_ext hd (hh.1.trans h₁.symm)
        (hh.2.trans h₂.symm)⟩) i₁ i₂
  have hφ := (congrArg (fun f => f.hom ((i.inv.app z'.1.right).map (ψ z'.1))) hua).trans
    (congrArg (fun x => eqToHom σ.base_eq ((fiberProduct _ _).p.map a.hom
      ((i.inv.app y.1.right).map x))) ((congrArg q.hom (congrArg (fun f => f.map.hom (ψ z'.1))
        (i.inv_hom_id_app z'.1.right))).trans (hψq hψ)))
  obtain ⟨e₃⟩ := nonempty_comp_directImage_iso e₂ hGO
    ((t.sectionMap.trans (h := h') (hl := hl')).rootMap i z'.1)
    (m := 2 * (m * (κ + ν) P.toBorelTorus.twoRho)) (d := 2 * (m * κ P.toBorelTorus.twoRho)) (by
      rw [AddMonoidHom.add_apply, mul_add]
      omega) rfl (φ' := (squareRootGerbe _).p.map u.hom.fst
        ((i.inv.app z'.1.right).map (ψ z'.1))) hφ.symm
  obtain ⟨e₄⟩ := nonempty_coefficientOver_iso i r₀.base hψ₀ hz₀ hz₀''
  exact ⟨Functor.isoWhiskerLeft Ψ e₄ ≪≫ e₁ ≪≫ e₃⟩

end SatakeTheory.MainEquivalence

end
