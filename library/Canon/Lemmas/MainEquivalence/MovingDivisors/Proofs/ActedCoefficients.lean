import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ConstantTypeInvariants
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LineCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ValueCoefficients
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ZerosCoefficient
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.PushedLines
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WeightLines

/-!
# Values of Hecke colours are coefficients at the zeros of sections

The functions of a degree on the cone of highest weight vectors of the dual group give a Hecke
colour. Its value at a half-twisted crystal `T` may be the exterior product of an object that is
seen on an atlas of the bundles of a constant type, such as the vacuum object, and of a symmetric
sheaf on tuples of points. At the ordered zeros of sections of lines this sheaf is a coefficient of
`T`.

## Main result

* `SatakeTheory.MainEquivalence.exists_isZerosCoefficient_of_isActedValue`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet AlgebraicGeometry HopfAlgebra
open DerivedGeometry InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
open ClassicalLanglands hiding fibre
open DerivedGeometry.ClassicalPrestack (deRhamMap affineLine)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsStatement.HeckeActionOperad
open SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open _root_.MainEquivalence
open BunUnipotent (IsFreeExtension)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Values of Hecke colours are coefficients at the zeros of sections**, for the colours of the
functions of a degree on the cone, up to one line bundle with connection on the curve. -/
theorem exists_isZerosCoefficient_of_isActedValue {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {θ : X.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {BG BL Z : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hηL : IsClassifyingStack k _ ηL)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    -- the cone
    {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
    {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
    (hd : IsCellFunction Pd.torus l d g) (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
        g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ Prestack.prod BG BL}
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    -- the roots
    {ι : Type u} [Finite ι] {Δ : CellDatum k H ι Λ (Λ →+ ℤ)} [Δ.P.IsReduced] {b : Δ.P.Base}
    (R : RootDecomposition P.torus Δ.P) (hΔ : Δ.torus = P.torus) (hb : P.HasBasedRootDatum Δ.P b)
    (hroot : Δ.root = R.rootCurve) (hev : ∀ x l, Δ.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = Δ.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ Δ.lpos ↔ b.IsPos i)
    (hμ : P.IsDominant μ.toAddMonoidHom)
    -- the functions of a degree
    {c₀ : (SheafClasses BL)ˣ} (hc₀ : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c₀ : SheafClasses BL)) {β₀ : qcohHo.obj (op (ranSpread X (Prestack.prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj β₀ ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c₀ β) (π : point k ⟶ BL)
    -- the Borel subgroup
    (hinj : Function.Injective P.productHom) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {c₁ : Contraction P.toBorelTorus.borelGroup}
    {c₁' : Contraction P.toBorelTorus.torusGroup}
    (hc₁' : c₁'.act = CartesianMonoidalCategory.snd _ _) (hc₁ : c₁.IsCompatible c₁' (groupMap r))
    (hcμ : c₁.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k
      μ.toAddMonoidHom).comp P.toBorelTorus.torusRestriction))
    {L : StackLine (bunStack X (hopfGroup k H))}
    {rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
    -- the exponential
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
    {v : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
    (hv : IsRootCharacter P F v) {E : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hE : IsExponentialCrystal E) {δ : ℤ}
    -- the object on an atlas
    {b₀ : BundlesOfType X (groupMap r) (constantType F)}
    (hb₀ : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b₀)
    {n : ℕ} {x₀ : Fin n → b₀.right.algebra} (hx₀ : IsFreeExtension b₀.hom.map x₀)
    {A : HoHalfTwisted L}
    {E₀ : sheafColours (affineBase ((squareRootGerbe L).p.obj (rt.obj b₀.right))).deRham}
    [ExactPairing (shiftedExponential E ((i.inv.app b₀.right).map (lineValue v
      ((constantTypeFunctor hinj hr F).obj b₀))) δ) E₀]
    (w : E₀ ⟶ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L)
      (rt.obj b₀.right)))).obj ((toSheafColours _).obj ((ofHalfTwisted L).obj A)))
    (hw : ∀ N : HoHalfTwisted L, Function.Bijective
      fun φ : (toSheafColours _).obj ((ofHalfTwisted L).obj A) ⟶
          (toSheafColours _).obj ((ofHalfTwisted L).obj N) =>
        w ≫ (colourPullback (deRhamMap (pointsTo (Z := squareRootGerbe L)
          (rt.obj b₀.right)))).map φ) :
    ∃ M : (QCoh (LanglandsStatement.schemeDeRham X) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (LanglandsStatement.schemeDeRham X) M ∧
      ∀ {a : ℕ} {ν : Λ →+ ℤ} {c₂ c₃ : Contraction P.toBorelTorus.borelGroup}
        {c₂' c₃' : Contraction P.toBorelTorus.torusGroup} (_ : 0 < a)
        (_ : ∀ j, Δ.P.root' j ν = a * b.height j)
        (_ : c₂'.act = CartesianMonoidalCategory.snd _ _) (_ : c₂.IsCompatible c₂' (groupMap r))
        (_ : c₂.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
          P.toBorelTorus.torusRestriction))
        (_ : c₃'.act = CartesianMonoidalCategory.snd _ _) (_ : c₃.IsCompatible c₃' (groupMap r))
        (_ : c₃.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k
          (μ.toAddMonoidHom + ν)).comp P.toBorelTorus.torusRestriction))
        -- the colour
        {m : ℕ} {W : (QCoh (spreadPrestack X BG (RanTuples.Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : (toSheafColours _).obj (hoObj W) ≅ (D.nearPoint π m).obj)
        {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
        (hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
        {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} m) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (moduleFamilyProj k) (colourChain.{u} m) v₀)
        {T₀ : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
        (_ : S.app _ ((fromSpreadSheaves X BG m).app _ W).1 = T₀) (_ : T₀.1 = ⟨_, v₀, hv₀⟩)
        -- its value
        {T : StableHomotopy (isStableCategory_halfTwisted L)}
        {s : Equiv.Perm (ULift.{u} (Fin (m + 1))) →
          (((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (m + 1))))).deRham ⟶
            ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin (m + 1))))).deRham)}
        {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {N : ActedSheaf hs}
        (_ : IsActedValue hL hv₀ ((toSheafColours _).obj ((ofHalfTwisted L).obj T)) N)
        {N' : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin (m + 1))))}
        (_ : (toSheafColours _).obj ((ofHalfTwistedProd L _).obj N') ≅ N.obj)
        (hsp : ∀ σ, s σ ≫ Tori.bundlePart X (squareRootGerbe L) _ =
          Tori.bundlePart X (squareRootGerbe L) _)
        (hst : ∀ σ, s σ ≫ Tori.tuplePart (squareRootGerbe L) _ =
          Tori.tuplePart (squareRootGerbe L) _ ≫ tuplesDiagonal X σ)
        (Q : TupleSheaf X (ULift.{u} (Fin (m + 1))))
        {ε : ((ActedSheaf.ofBase hsp ((toSheafColours _).obj ((ofHalfTwisted L).obj A))).tensor
          (ActedSheaf.pullback Q hs (Tori.tuplePart (squareRootGerbe L) _) hst)).obj ⟶ N.obj}
        (_ : ∀ B : sheafColours (tuplesDeRham X _), Function.Bijective fun φ : B ⟶ Q.obj =>
          (colourPullback (Tori.bundlePart X (squareRootGerbe L) _)).obj
              ((toSheafColours _).obj ((ofHalfTwisted L).obj A)) ◁
            (colourPullback (Tori.tuplePart (squareRootGerbe L) _)).map φ ≫ ε)
        (_ : ∀ σ, (((ActedSheaf.ofBase hsp ((toSheafColours _).obj
            ((ofHalfTwisted L).obj A))).tensor
          (ActedSheaf.pullback Q hs (Tori.tuplePart (squareRootGerbe L) _) hst)).move σ).hom ≫
            (colourPullback (s σ)).map ε = ε ≫ (N.move σ).hom),
        IsZerosCoefficient i c₁ c₁' c₃'
          (fun E => lineValue v ((constantTypeFunctor hinj hr F).obj E)) Q T
            ((m + 1 : ℕ) * μ P.toBorelTorus.twoRho + δ) (Prestack.sheafClass M) := by
  by_contra hQ₀
  have := hG.1
  have := hGd.1
  let _ (Y : (smoothSeparatedFiniteType k).FullSubcategory) : HasDerivedCategory (DModule Y.obj) :=
    HasDerivedCategory.standard _
  let Θ : CanonicalSquareRoot X.hom := ⟨⟨θ, hθ.isInvertible⟩, hθω.some⟩
  obtain ⟨M, hM, hV⟩ := exists_hasPushValues hG hGd hdual Θ hη hηL hS hl hd hdμ hf hμ hc₀ D π
  obtain ⟨ρ, -, C, 𝒦, I, w', Φ, h𝒦, hC, hI, hw', hΦ, hΦ', hK⟩ := exists_productKernels hG hGd hdual
    Θ hη hηL hS hl hd hdμ hf R hΔ hb hroot hev hpos hlpos hE hμ hc₀ D π
  obtain ⟨hS₁, -⟩ := hS.1
  refine hQ₀ ⟨M, hM, ?_⟩
  intro a ν c₂ c₃ c₂' c₃' ha hν hc₂' hc₂ hcν hc₃' hc₃ hcμν m W eW χ hχ hL v₀ hv₀ T₀ hT₀ hT₀' T s hs
    N hN N' eN hsp hst Q ε hε hε' V _ _ t hu ψ hψ hψ' b' _ hb' d' x' hx' Z' _ p y a' h
  by_contra hQ
  obtain ⟨B, q, φ, β', hφ, hq, hβ, hβ₁, hβm, hβφ, hβt⟩ := exists_affine_of_isFinite h.isFinite
    h.act_one h.comp_mul h.comp_proj h.exists_perm
  obtain ⟨z₀, β₀, x₁, _, hP₀, hz₀, hx₁⟩ := exists_atlas_over i hb₀ hx₀ t.toTarget
  have : Algebra.Smooth k B := by
    have h : Smooth ((algSpec (.of k)).obj (op B)).hom := by
      rw [← Over.w q.hom]
      infer_instance
    exact RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h)
  obtain ⟨l₁, l₀, hl₁, h₀, hl₀⟩ := t.sec.exists_units_prod_weightValue P.toBorelTorus
    μ.toAddMonoidHom hηL hM h.hasZeros hq
  rw [Fintype.card_ulift, Fintype.card_fin] at h₀
  have : IsIso t.overFamily.base := inferInstanceAs (IsIso (𝟙 V.algebra))
  have hf₁ : 𝟙 V.algebra ≫ t.overFamily.base = 𝟙 _ := Category.id_comp _
  let T₁ : (InfinityCat.fibre (automorphicFamily.proj k H X) (nerveEquiv.symm
      (heckeObject m).points) : SSet.{u + 1}) _⦋0⦌ := (InfinityCat.fibreMap S hS₁ (nerveEquiv.symm
        (heckeObject m).points)).app _ ((fromSpreadSheaves X BG m).app _ W)
  have hT₁ : T₁.1.1 = ⟨_, v₀, hv₀⟩ := (congrArg Subtype.val hT₀).trans hT₀'
  obtain ⟨E₁, d₁, x₂, a₁, o, _, K, G, hG₁, hG₂, hG₃, Y, μ₁, hE₁, hx₂, hμ₁, hK₁, hY⟩ :=
    exists_coefficientOver_of_isActedValue hG R hΔ hb hroot hev hpos hlpos hθω hF hinj hr hv h𝒦 hC i
      hc₁' hc₂' hc₃' hc₁ hc₂ hc₃ hcμ hcν hcμν ha hν hμ hE hw' hI hΦ hΦ' hL hv₀ hT₁
      (fun hs _ hK' => hK eW hL hv₀ hT₀ hT₀' hs hK') (hV eW hL hv₀ hT₀ hT₀' hcμ i) hN t.toTarget hf₁
      hu hψ'.overFamily hb' hx' hz₀ hx₁ h hφ hq hβ hβ₁ hβm hβφ hβt l₀.isUnit hl₀
  obtain ⟨l', ⟨n₀, hn₀, hl'⟩, hl''⟩ :=
    exists_line_iso_coefficient i hψ hb' hE₁ hx₂ o l₀.isUnit hK₁ h₀ hY
  obtain ⟨e', he'⟩ := exists_isUniversalInvariant_constantType (δ := δ) i hinj hr hE hx₀ w hw Q hsp
    hst N eN hε hε' hP₀ h hφ hq hβ hβm hβφ hG₁ hG₂ hG₃ hμ₁ hl''
  exact hQ ⟨l', e', ⟨n₀, hn₀, by rw [← map_pow, hl', map_pow, hl₁]⟩, he'⟩

end SatakeTheory.MainEquivalence

end
