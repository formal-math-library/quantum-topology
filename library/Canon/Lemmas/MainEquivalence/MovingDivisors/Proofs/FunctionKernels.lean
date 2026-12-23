import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CollidedColours
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ConeCollisions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SystemWindows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.WhittakerKernels
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledProducts
import Canon.Lemmas.MainEquivalence.ParabolicComodules.HighestWeights

/-!
# The kernels of functions of a degree

The functions of a degree on a cone over the classifying stack of the dual group are a sheaf near
tuples of points. Where points coincide its values are products of representations, one for each
number of points that coincide. So its Hecke colour acts, over the zeros of a section of a line, by
a kernel whose values are products of intersection cohomology crystals of the affine Grassmannian.

## Main results

* `SatakeTheory.MainEquivalence.hasProductValues_of_representations`: sheaves near tuples of points
  with values in products of representations.
* `SatakeTheory.MainEquivalence.exists_productKernels`: functions of a degree.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral ClassicalLanglands HopfAlgebra
  SatakeTheory.DerivedFoundations SatakeTheory.Parabolic _root_.MainEquivalence MonoidalCategory
open LanglandsTheory LanglandsTheory.Hecke LanglandsSatake SatakeTheory.OneLabel SatakeTheory.ModuleFibre
open SatakeTheory.HeckeKernel SatakeTheory.LocalHecke
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open SatakeTheory.Tori (distinctSpreadInclusion entryValue)
open LanglandsStatement.FactorisationOperation (identity)

namespace SatakeTheory.MainEquivalence

/-- **Kernels of products of representations**: if the values of a sheaf near tuples of points are
products of representations where points coincide, then labelled kernels of its Hecke colour have
values in products of the crystals of these representations. -/
theorem hasProductValues_of_representations {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
        ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    {ι : Type u} [Finite ι] (D : CellDatum k H ι Λ (Λ →+ ℤ)) {I : ℕ → ρ.SatakeCategory P}
    {A : Type u} [CommRing A] [HopfAlgebra k A] {BG : Prestack k}
    {η : classifyingPoints k A ⟶ BG.obj} [InnerFibration (automorphicFamily.proj k H X)]
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) {U : ℕ → FDComod.{u, u} k A}
    {J : ℕ → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hJ : ∀ n, IsKernelUpToLine hL η S (U n) (J n))
    (hI : ∀ n, HasWindowsOf hL hH 𝒜 F hρ C (J n) (I n)) {c : ℕ → SheafClasses BG}
    (hc : ∀ n, IsRepresentationClass η (degreeZero (U n)) (c n)) {n : ℕ}
    {N : (QCoh (spreadPrestack X BG (RanTuples.Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (hN : ∀ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}, Function.Surjective q →
      pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
        fun i : RanTuples.Labels.{u} n => (⟨q i.down⟩ : RanTuples.Labels.{u} r))
          (Prestack.sheafClass N) =
            ∏ j, pullbackClass (distinctSpreadInclusion X BG (RanTuples.Labels.{u} r) ≫
              entryValue X BG ⟨j⟩) (c (Nat.card {i // q i = j})))
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {t : ℕ} {e : Fin (n + 1) → Fin t}
    (he : Function.Injective e)
    {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀)
    (hv : (S.app _ ((fromSpreadSheaves X BG n).app _ N).1).1 = ⟨_, v₀, hv₀⟩)
    {B : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op B))}
    {s : SectionOfLine ℓ} (hs : s.HasDegree (n + 1))
    {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
    (hK : IsLabelledRetract hG e hv₀ s K) : HasProductValues C D s I K := by
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  have := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := this.1
  choose l _ hl using hJ
  obtain ⟨l', hl'⟩ : ∃ l' : ℕ → SheafClasses (CrystalPoint.schemePrestack X).deRham,
      ∀ n, IsKernelUpTo hL η S (U n) (l' n) (J n) := ⟨fun n => Prestack.sheafClass (l n), hl⟩
  have h₁ {r : ℕ} {q : Fin (n + 1) → Fin (r + 1)} (hq : Function.Surjective q) :
      HasValuesAlong hL (S.app _ ((fromSpreadSheaves X BG n).app _ N).1) hq fun j =>
        pullbackClass (deRhamMap (stepPoint hL)) (l' (Nat.card {i // q i = j})) *
          Prestack.sheafClass (J (Nat.card {i // q i = j})).as.as :=
    hasValuesAlong_of_representations hL hA hS hq (fun j => hc _) (hN hq) fun j => hl' _
  have h : HasProductValues C D s I K :=
    hasProductValues_of_isLabelledRetract hL hH 𝒜 F hρ C D hG hv₀ he hv h₁ hI hs hK
  exact @h

/-- **The kernels of functions of a degree** have values in products of intersection cohomology
crystals, for which the Whittaker crystal is known. -/
theorem exists_productKernels {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (θ : CanonicalSquareRoot X.hom) {BG BL Z : Prestack k}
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
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    (hμ : P.IsDominant μ.toAddMonoidHom)
    -- the functions of a degree
    {c₀ : (SheafClasses BL)ˣ} (hc₀ : IsRepresentationClass ηL (degreeZero (characterComodule
      (AddMonoidAlgebra.single (-1 : ℤ) (1 : k)) (AddMonoidAlgebra.isGroupLikeElem_single_one _)))
        (c₀ : SheafClasses BL)) {β₀ : qcohHo.obj (op (ranSpread X (Prestack.prod BG BL)))}
    {β : (sheafPullback (ranSpreadMap X f)).obj β₀ ⟶ Tori.unitSheaf (ranSpread X Z)}
    (D : FunctionDegrees c₀ β) (π : point k ⟶ BL) :
    ∃ (ρ : MatrixRealisation k H) (_ : IsSelfDual ρ)
      (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
        (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
          fun _ _ => isSatakeModule_pushforward ρ hG)
      (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
        SSet.hoFunctor.obj (QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1}))
      (I : ℕ → ρ.SatakeCategory P.toBorelTorus)
      (w : sheafColours (framedChains k H 1).deRham)
      (Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham),
      (∀ Y, IsCrystalComparison Y (E Y)) ∧ C.crystal = levelCrystal ρ P.toBorelTorus E ∧
      (∀ n, ∃ m, ρ.IsIntersectionCohomologySystem P.toBorelTorus m (I n) ∧
        P.toBorelTorus.grassmannianPoint (-(n • μ.toAddMonoidHom)) ∈ P.toBorelTorus.arcOrbit m) ∧
      IsWhittakerCrystal Δ b b.height ((toSheafColours _).obj (hoObj e)) 0 w ∧
      (∀ n, IsConvolution C (I n) 1 (Φ n)) ∧
      (∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
        {Q | ∃ z, Nonempty ((orbitPoint Δ b b.height (n • μ.toAddMonoidHom)).obj z ⟶ Q)})
          ((Φ n).obj w)) ∧
      -- the kernels of functions of a degree
      ∀ {m : ℕ}
        {N : (QCoh (spreadPrestack X BG (RanTuples.Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
        (_ : (toSheafColours _).obj (hoObj N) ≅ (D.nearPoint π m).obj)
        {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
        {hχ : IsDetRatio χ} (hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
        {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} m) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (moduleFamilyProj k) (colourChain.{u} m) v₀)
        {T₀ : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
        (_ : S.app _ ((fromSpreadSheaves X BG m).app _ N).1 = T₀) (_ : T₀.1 = ⟨_, v₀, hv₀⟩)
        {B : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op B))}
        {s : SectionOfLine ℓ} (_ : s.HasDegree (m + 1))
        {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
        (_ : IsLabelledRetract hL id hv₀ s K), HasProductValues C Δ s I K := by
  choose V hV₀ v hv₀ hv hV using
    hd.exists_simple_isHighestWeight hGd Pd.toBorelTorus hl hdμ
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  have := quasicategory_dgAlgebra k
  have h (n) : ∃ O : sheafColours BG,
      IsRepresentationClass η (degreeZero (V n)) (toSkeleton O) := by
    obtain ⟨O, hO⟩ : ∃ O : sheafColours BG, toSkeleton O = x (degreeZero (V n)) :=
      Quotient.exists_rep _
    exact ⟨O, hO ▸ hx _⟩
  choose 𝒱 h𝒱 using h
  choose 𝒱' p𝒱 using fun n => exists_exactPairing_sheaf hη (h𝒱 n)
  let _ (n) : ExactPairing (𝒱 n) (𝒱' n) := (p𝒱 n).some
  choose U pU hU using fun n => exists_dual_representationClass
    (hm := isCoCartesianFamily_moduleFamilyProj k) (O' := 𝒱' n) hη (h𝒱 n)
  let _ (n) : ExactPairing (V n) (U n) := (pU n).some
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hG
  have hH := (leftFibrations_chains (X := X) hG).1
  obtain ⟨ρ, hρ, C, E, I, w, Φ, hE, hC, hI, hJ, hw, hΦ, hΦ'⟩ := exists_whittakerKernels hG hGd hdual
    hη hS 𝒜 F hH R hΔ hb hroot hev hpos hlpos he hμ (V := V) (U := U) hV
  refine ⟨ρ, hρ, C, E, I, w, Φ, hE, hC, hI, hw, hΦ, hΦ', ?_⟩
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hG)
      (isPushforwardClosed_isHalfTwisted hG)
  have := hA.1
  intro m N i L χ hχ hL v₀ hv₀' T₀ hT₀ hT₀' B ℓ s hs K hK
  subst hT₀
  have hN {r : ℕ} {q : Fin (m + 1) → Fin (r + 1)} (hq : Function.Surjective q) :
      pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
        fun i : RanTuples.Labels.{u} m => (⟨q i.down⟩ : RanTuples.Labels.{u} r))
          (Prestack.sheafClass N) =
            ∏ j, pullbackClass (distinctSpreadInclusion X BG (RanTuples.Labels.{u} r) ≫
              entryValue X BG ⟨j⟩) (toSkeleton (𝒱' (Nat.card {i // q i = j}))) := by
    let q' : ULift.{u} (Fin (m + 1)) → RanTuples.Labels.{u} r := fun i => ⟨q i.down⟩
    have hq' : Function.Surjective q' := fun j => by
      obtain ⟨i, hi⟩ := hq j.down
      exact ⟨⟨i⟩, ULift.ext _ _ hi⟩
    have h₀ : Prestack.sheafClass N = toSkeleton (D.nearPoint π m).obj :=
      congr_toSkeleton_of_iso i
    have hn (j : Fin (r + 1)) : Nat.card {i // q i = j} = Nat.card {i // q' i = ⟨j⟩} :=
      Nat.card_congr (Equiv.ulift.symm.subtypeEquiv fun i =>
        ⟨fun h => ULift.ext _ _ h, fun h => congrArg ULift.down h⟩)
    rw [h₀]
    refine (D.pullbackClass_nearPoint_cone hq' hGd hη hηL hl hf hc₀ π (fun j => hv₀ _)
      (fun j => hv (Nat.card {i // q' i = j})) (𝒱' := fun j => 𝒱' (Nat.card {i // q' i = j}))
        fun j => h𝒱 _).trans ?_
    refine (Equiv.ulift.symm.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ => ?_)
    rw [hn]
    rfl
  have h : HasProductValues C Δ s I K := hasProductValues_of_representations hH hG 𝒜 F hρ C Δ hS.1
    hJ (fun n => hasWindowsOf_rootedCrystals hH hG 𝒜 F hρ C (I n)) hU hN hL Function.injective_id
      hv₀' hT₀' hs hK
  exact @h

end SatakeTheory.MainEquivalence

end
