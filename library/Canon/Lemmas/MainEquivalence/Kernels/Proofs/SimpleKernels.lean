import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FunctionKernels

/-!
# Kernels of an irreducible representation

An irreducible representation `M` of the dual group is the dual of the representation with a highest
weight `μ`. It is the first of the duals of the representations whose highest weights are the
multiples of `μ`. So the Hecke colour of `M` at a moving point acts, over the zero of a section of a
line of degree one, by a kernel whose values are products of intersection cohomology crystals of
the affine Grassmannian. Convolutions with these crystals move a Whittaker crystal to crystals that
vanish off one orbit.

## Main result

* `SatakeTheory.MainEquivalence.exists_simpleKernels`: the crystals of an irreducible representation.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Simplicial LanglandsTheory HopfAlgebra ClassicalLanglands Opposite
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel _root_.MainEquivalence LanglandsSatake
  SatakeTheory.OneLabel
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- **Representations with the multiples of a highest weight**: an irreducible representation `M`
is the first of the duals of the representations whose highest weights are the multiples of one. -/
theorem exists_dualRepresentations {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
    (M : FDComod.{u, u} k H) [Simple M] :
    ∃ (μ : Λ) (V U : ℕ → FDComod.{u, u} k H) (_ : ∀ n, Simple (V n))
      (_ : ∀ n, ExactPairing (V n) (U n)),
      (∀ n, P.IsHighestWeight (V n) (n • μ)) ∧ U 1 = M := by
  obtain ⟨-, h₁, -, h₂, -⟩ := representationsOfReductiveGroups_proved k H Λ hH P
  let _ : HasRightDual M := (FDComod.nonempty_hasRightDual M).some
  have hM : Simple (Mᘁ : FDComod.{u, u} k H) :=
    SatakeTheory.simple_rightDual hH.isSemisimple_comod (V := M)
  obtain ⟨-, ⟨μ, hμ, -⟩, hμ'⟩ := h₁ _ hM
  have h (n : ℕ) : ∃ (V U : FDComod.{u, u} k H) (_ : Simple V) (_ : Nonempty (ExactPairing V U)),
      P.IsHighestWeight V (n • μ) ∧ (n = 1 → U = M) := by
    by_cases hn : n = 1
    · subst hn
      exact ⟨(Mᘁ : FDComod.{u, u} k H), M, hM, ⟨BraidedCategory.exactPairing_swap M _⟩,
        (one_nsmul μ).symm ▸ hμ, fun _ => rfl⟩
    · obtain ⟨V, hV, hV'⟩ := h₂ (n • μ) fun l hl =>
        (map_nsmul l n μ).symm ▸ nsmul_nonneg (hμ' μ hμ l hl) n
      let _ : HasRightDual V := (FDComod.nonempty_hasRightDual V).some
      exact ⟨V, (Vᘁ : FDComod.{u, u} k H), hV, ⟨inferInstance⟩, hV', fun h => (hn h).elim⟩
  choose V U hV p hV' hU using h
  exact ⟨μ, V, U, hV, fun n => (p n).some, hV', hU 1 rfl⟩

/-- A sheaf near single points that is the value of a sheaf at the point is the product of its
values at tuples of distinct points. -/
theorem pullbackClass_entryValue {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k} {c : ℕ → SheafClasses BG} {r : ℕ}
    {q : Fin (0 + 1) → Fin (r + 1)} (hq : Function.Surjective q)
    {N : SheafClasses (spreadPrestack X BG (Labels.{u} 0))}
    (hN : N = pullbackClass (entryValue X BG ⟨0⟩) (c 1)) :
    pullbackClass (distinctSpreadInclusion X BG _ ≫ spreadDiagonal X BG
        fun i : Labels.{u} 0 => (⟨q i.down⟩ : Labels.{u} r)) N =
      ∏ j, pullbackClass (distinctSpreadInclusion X BG (Labels.{u} r) ≫ entryValue X BG ⟨j⟩)
        (c (Nat.card {i // q i = j})) := by
  obtain rfl : r = 0 := by simpa using Fintype.card_le_of_surjective q hq
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hn : Nat.card {i // q i = 0} = 1 := Nat.card_eq_one_iff_exists.2
    ⟨⟨0, Subsingleton.elim _ _⟩, fun i => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [hN, Fintype.prod_subsingleton _ (0 : Fin (0 + 1)), hn, pullbackClass_pullbackClass,
    Category.assoc, spreadDiagonal_entryValue]
  congr!

/-- **Kernels of an irreducible representation**: there are intersection cohomology crystals such
that the labelled kernels of the Hecke colour of `M` have values in products of them, and the
convolutions of a Whittaker crystal with them vanish off one orbit. -/
theorem exists_simpleKernels {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (θ : CanonicalSquareRoot X.hom) {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {ι : Type u} [Finite ι] {Δ : CellDatum k H ι Λ (Λ →+ ℤ)} [Δ.P.IsReduced] {b : Δ.P.Base}
    (R : RootDecomposition P.torus Δ.P) (hΔ : Δ.torus = P.torus) (hb : P.HasBasedRootDatum Δ.P b)
    (hroot : Δ.root = R.rootCurve) (hev : ∀ x l, Δ.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = Δ.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ Δ.lpos ↔ b.IsPos i)
    {e : (QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialCrystal e)
    (M : FDComod.{u, u} k Hd) [Simple M] {c : SheafClasses BG}
    (hc : IsRepresentationClass η (degreeZero M) c) :
    ∃ (κ : Λ →+ ℤ) (ρ : MatrixRealisation k H)
      (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
        (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
          fun _ _ => isSatakeModule_pushforward ρ hG)
      (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
        SSet.hoFunctor.obj (QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1}))
      (I : ℕ → ρ.SatakeCategory P.toBorelTorus)
      (w : sheafColours (framedChains k H 1).deRham)
      (Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham),
      P.toBorelTorus.IsDominant κ ∧ (∀ Y, IsCrystalComparison Y (E Y)) ∧
      C.crystal = levelCrystal ρ P.toBorelTorus E ∧
      (∀ n, ∃ m, ρ.IsIntersectionCohomologySystem P.toBorelTorus m (I n) ∧
        P.toBorelTorus.grassmannianPoint (-(n • κ)) ∈ P.toBorelTorus.arcOrbit m) ∧
      IsWhittakerCrystal Δ b b.height ((toSheafColours _).obj (hoObj e)) 0 w ∧
      (∀ n, IsConvolution C (I n) 1 (Φ n)) ∧
      (∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
        {Q | ∃ z, Nonempty ((orbitPoint Δ b b.height (n • κ)).obj z ⟶ Q)}) ((Φ n).obj w)) ∧
      ∀ {N : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
        (_ : sheafClass N = pullbackClass (entryValue X BG ⟨0⟩) c)
        {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
        {hχ : IsDetRatio χ} (hL : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
        {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
        (hv₀ : IsCorrespondenceSection
          (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (moduleFamilyProj k) (colourChain.{u} 0) v₀)
        (_ : (S.app _ ((fromSpreadSheaves X BG 0).app _ N).1).1 = ⟨_, v₀, hv₀⟩)
        {B : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op B))}
        {s : SectionOfLine ℓ} (_ : s.HasDegree 1)
        {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
        (_ : IsLabelledRetract hL id hv₀ s K), HasProductValues C Δ s I K := by
  obtain ⟨μ, V, U, _, _, hV, hU⟩ := exists_dualRepresentations hGd Pd.toBorelTorus M
  have hμ : P.IsDominant μ.toAddMonoidHom :=
    isDominant_of_isHighestWeight hG hGd hdual (one_nsmul μ ▸ hV 1)
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hG
  have hH := (leftFibrations_chains (X := X) hG).1
  obtain ⟨ρ, hρ, C, E, I, w, Φ, hE, hC, hI, hJ, hw, hΦ, hΦ'⟩ := exists_whittakerKernels hG hGd hdual
    hη hS 𝒜 F hH R hΔ hb hroot hev hpos hlpos he hμ (V := V) (U := U) hV
  obtain ⟨x, hx, -⟩ := exists_isRepresentationClass hη
  refine ⟨μ.toAddMonoidHom, ρ, C, E, I, w, Φ, hμ, hE, hC, hI, hw, hΦ, hΦ', ?_⟩
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hG)
      (isPushforwardClosed_isHalfTwisted hG)
  have := hA.1
  have hc' : c = x (degreeZero (U 1)) := hU ▸ IsRepresentationClass.unique hη hc (hx _)
  intro N hN L χ hχ hL v₀ hv₀ hv B ℓ s hs K hK
  exact hasProductValues_of_representations hH hG 𝒜 F hρ C Δ hS.1 hJ
    (fun n => hasWindowsOf_rootedCrystals hH hG 𝒜 F hρ C (I n)) (c := fun n => x (degreeZero (U n)))
      (fun n => hx _) (n := 0) (fun hq => pullbackClass_entryValue
        (c := fun n => x (degreeZero (U n))) hq (hN.trans (congrArg _ hc')))
          hL Function.injective_id hv₀ hv hs hK

end SatakeTheory.MainEquivalence
