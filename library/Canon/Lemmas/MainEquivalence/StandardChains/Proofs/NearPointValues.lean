import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.GluedValues
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.PushedChains
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.RepresentationValues
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.ValuesOverZeros

/-!
# Functions of a degree on the cone at a bundle and its push

The functions of a degree on the cone of highest weight vectors have a Hecke colour.  At a
modification that is glued by the highest weight, smooth locally, its value is a product of values
of one invertible sheaf on the curve at the labels.  So the kernel of the colour has this class at a
bundle and its push along a section, over the ordered zeros of the section.

## Main results

* `MainEquivalence.agreeLocally_satake_nearPoint`
* `MainEquivalence.agreeLocally_nearPoint_of_isPushPair`
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory Opposite Simplicial SSet AlgebraicGeometry HopfAlgebra
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory LanglandsSpectral
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open LanglandsTheory.BunPicard (inducedFunctor)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations SatakeTheory.HeckeKernel
open SatakeTheory.LocalHecke SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.OneLabel
open SatakeTheory.OpenWindow SatakeTheory.Parabolic SatakeTheory.Tori
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  -- the dual group and the cone
  {A Λd : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)] [AddCommGroup Λd] [Module.Free ℤ Λd] [Module.Finite ℤ Λd]
  {BG BL Z : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} {Td : BorelTorus k A Λd} {l : Λd →+ ℤ}
  {g : GroupLike k (ParabolicFunctions Td.torus l)} {c : (SheafClasses BL)ˣ}
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
    (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction Td.torus) l)) g)))).animatedPoints ⟶ Z.obj}
  {f : Z ⟶ prod BG BL} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

include hE hloc hpull hE₀ in
/-- **The values of the functions of a degree at glued modifications**: products of values of an
invertible sheaf on the curve at the labels, smooth locally. -/
theorem agreeLocally_satake_nearPoint (hA : IsReductive k A) (hη : IsClassifyingStack k A η)
    (hηL : IsClassifyingStack k _ ηL) (hl : Td.IsDominant l)
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    (hc : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c : SheafClasses BL))
    {V : ℕ → FDComod.{u, u} k A} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv₀ : ∀ n, v n ≠ 0)
    (hv : ∀ n, (Ideal.Quotient.mkₐ k
      (attractorIdeal (innerAction Td.torus) l)).toLinearMap.lTensor (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions Td.torus l))
    {𝒱 𝒱' : ℕ → sheafColours BG} [∀ n, ExactPairing (𝒱 n) (𝒱' n)]
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c β) (π : point k ⟶ BL) {m : ℕ}
    -- the Satake map and its kernels
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {U : ℕ → FDComod.{u, u} k A}
    (hU : ∀ n, IsRepresentationClass η (degreeZero (U n)) (toSkeleton (𝒱' n)))
    {J : ℕ → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ n, IsKernelUpToLine hL η S (U n) (J n)) {κ : Λ →+ ℤ} (hκ : T.IsDominant κ)
    (hJκ : ∀ n {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E (J n) (n • κ))
    {t : SheafClasses (LanglandsStatement.schemeDeRham X)} (ht : IsUnit t)
    (hJt : IsKernelUpTo hL η S (U 1) t (J 1))
    {N' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hN' : Prestack.sheafClass N' = toSkeleton (D.nearPoint π m).obj)
    {s : ℕ} {e : Fin (m + 1) → Fin s} {a : (labelsActionFibre L e).obj}
    (ha : IsGluedLocally T κ a) [Algebra.Smooth k ((labelsActionFibre L e).p.obj a)] :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo ((labelsChainDisc hL hG e).obj a)))
        (pullbackClass (chainsIso hL _).hom (valueClass hL hS N')))
      (∏ i, weightValue T κ t (labelPoint hL i ((labelsChainDisc hL hG e).obj a))) := by
  obtain ⟨N, hN⟩ : ∃ N : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌,
    Prestack.sheafClass N = spreadClass X fun _ => toSkeleton (𝒱' 1) := exists_sheafClass_eq _
  have hJ₁ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E (J 1) κ :=
    fun hV hs => one_smul ℕ κ ▸ hJκ 1 hV hs
  refine agreeLocally_of_eq_of_isUnit hG ht (fun hb => agreeLocally_satake hH 𝒜 F hσ hE hloc hpull
    hE₀ hG hκ hJ₁ hS hJt (hU 1) hN hb) (fun {b} _ hb hu => ?_) ha
  have : Algebra.FiniteType k ((localFibre hL (identity (heckeColour.{u} m))).p.obj
      ((labelsChainDisc hL hG e).obj b)) := by
    have h : Algebra.FiniteType k ((labelsActionFibre L e).p.obj b) := inferInstance
    exact (labelsChainDisc hL hG e).w_obj b ▸ h
  exact pullbackClass_satake_nearPoint_eq hH 𝒜 F hσ hL hE hloc hpull hE₀ hG hA hη hηL hl hf hc hv₀
    hv h𝒱 D π hS hU hJ hκ hJκ hN hN' rfl rfl (twistedIndex_value hS _) (twistedIndex_value hS _) hb
      hu

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

open CartesianMonoidalCategory in
include hE hloc hpull hE₀ in
/-- **The kernel of the functions of a degree at a bundle and its push** over ordered zeros of the
section: a product of values of an invertible sheaf on the curve at the zeros, smooth locally. -/
theorem agreeLocally_nearPoint_of_isPushPair (hA : IsReductive k A) (hη : IsClassifyingStack k A η)
    (hηL : IsClassifyingStack k _ ηL) (hl : Td.IsDominant l)
    (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    (hc : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c : SheafClasses BL))
    {V : ℕ → FDComod.{u, u} k A} [∀ n, Simple (V n)] {v : ∀ n, V n} (hv₀ : ∀ n, v n ≠ 0)
    (hv : ∀ n, (Ideal.Quotient.mkₐ k
      (attractorIdeal (innerAction Td.torus) l)).toLinearMap.lTensor (V n) ((V n).coact (v n)) =
        v n ⊗ₜ[k] ((g ^ n : GroupLike k _) : ParabolicFunctions Td.torus l))
    {𝒱 𝒱' : ℕ → sheafColours BG} [∀ n, ExactPairing (𝒱 n) (𝒱' n)]
    (h𝒱 : ∀ n, IsRepresentationClass η (degreeZero (V n)) (toSkeleton (𝒱 n)))
    {b : qcohHo.obj (op (ranSpread X (prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c β) (π : point k ⟶ BL) {m : ℕ}
    -- the Satake map and its kernels
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    {U : ℕ → FDComod.{u, u} k A}
    (hU : ∀ n, IsRepresentationClass η (degreeZero (U n)) (toSkeleton (𝒱' n)))
    {J : ℕ → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ n, IsKernelUpToLine hL η S (U n) (J n)) {ν : Λ →+ ℤ} {w : Λ ≃+ Λ}
    (hκ : T.IsDominant ((-ν).comp (w : Λ →+ Λ)))
    (hJκ : ∀ n {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E (J n)
        (n • (-ν).comp (w : Λ →+ Λ)))
    {t : SheafClasses (LanglandsStatement.schemeDeRham X)} (ht : IsUnit t)
    (hJt : IsKernelUpTo hL η S (U 1) t (J 1))
    -- the colour
    {N : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hN : Prestack.sheafClass N = toSkeleton (D.nearPoint π m).obj)
    {u₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} m) ⟶ moduleFamily k}
    (hu₀ : IsCorrespondenceSection
      (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} m) u₀)
    (hNu : (S.app _ ((fromSpreadSheaves X BG m).app _ N).1).1 = ⟨_, u₀, hu₀⟩)
    -- the push pair
    {B : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op B))}
    {s : SectionOfLine ℓ} [Mono (lift s.partToCurve s.partToBase)]
    {ϖ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ T.borel} {γ : Contraction T.borelGroup}
    {γ' : Contraction T.torusGroup} (hγν : γ.cocharacter = groupMap
      ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp T.torusRestriction))
    {W W₀ : BunPoint X T.torusGroup} {τ : TypePush γ' W W₀} {r : τ.SectionMap s}
    {R : BunPoint X T.borelGroup ⥤ (squareRootGerbe L).obj}
    {i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X T.borelInclusion}
    {φ₀ : B ⟶ W₀.algebra} {hφ₀ : φ₀ ≫ τ.base = r.base}
    {y : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    (hy : r.IsPushPair (groupMap ϖ) i γ hφ₀ y) {g₀ : H →ₐ[k] k}
    (hg₀ : T.torus.comp (pointConjugationHom g₀) =
      (AddMonoidAlgebra.mapDomainBialgHom k (w : Λ →+ Λ)).comp T.torus)
    -- the ordered zeros
    {q : ℕ} {e : Fin (m + 1) → Fin q} {Q : CommAlgCat.{u} k} {P : ClassicalPrestack k}
    {α : P.toBasedCategory ⥤ᵇ (rootedPairsOff L s.partToBase s.partToCurve).toBasedCategory}
    {Φ : P.toBasedCategory ⥤ᵇ (affineBase Q).toBasedCategory}
    {φ : (affineBase Q).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory}
    (hΦ : Φ.comp φ = α.comp (pairsToBase L)) {O : Over (Spec (CommRingCat.of k))}
    {p' : O ⟶ (algSpec (.of k)).obj (op Q)} {q' : O ⟶ s.part}
    (hq : IsPullback q' p' s.partToBase ((algSpec (.of k)).map (affineMap φ).op))
    {z : Fin (mapOperation (colourAction.{u + 1} m e)).tgt.size →
      ((algSpec (.of k)).obj (op Q) ⟶ X)}
    (d : graphsComplement (fun j => z (actionLabels e j)) ⟶ O)
    (hd : d ≫ lift (q' ≫ s.partToCurve) p' = graphsComplementι fun j => z (actionLabels e j))
    (hz : (s.pullback (X ◁ (algSpec (.of k)).map (affineMap φ).op)).HasZeros
      fun j => z (actionLabels e j)) {a : P.obj} [Algebra.Smooth k (P.p.obj a)] (μ : y ⟶ α.obj a) :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo a))
        (pullbackClass (deRhamMap ((extensionLabels hΦ hq d hd).chains (isStep_colourAction e)))
          (Prestack.sheafClass (labelsChainSheaf hG e hu₀))))
      (∏ i : Fin (m + 1), weightValue T ((-ν).comp (w : Λ →+ Λ)) t
        (testHom (fromBase Φ a) ≫ z (actionLabels e ⟨i⟩))) := by
  have hs : Algebra.Smooth k ((labelsActionFibre L e).p.obj
      (((extensionLabels hΦ hq d hd).chains (isStep_colourAction e)).obj a)) :=
    ((extensionLabels hΦ hq d hd).chains (isStep_colourAction e)).w_obj a ▸ inferInstance
  exact agreeLocally_extensionLabels hS hG hu₀ hNu hΦ hq d hd a (agreeLocally_satake_nearPoint hH 𝒜
    F hσ hL hE hloc hpull hE₀ hG hA hη hηL hl hf hc hv₀ hv h𝒱 D π hS hU hJ hκ hJκ ht hJt hN
      (isGluedLocally_extensionLabels hγν hy hg₀ hΦ hq d hd hz μ))

end MainEquivalence

end
