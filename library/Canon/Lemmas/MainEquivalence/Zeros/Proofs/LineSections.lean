import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PerfectImages
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.LowTransforms

/-!
# Sections on the cone with values in a line of large degree

Let `T` be a half-twisted crystal without constant terms.  Multiply the value of the Langlands
functor at `T` with the direct image of the functions on the cone of highest weight vectors, twisted
by characters at points of the curve.  If there are many characters, this product has no sections.

See more: Frenkel, Gaitsgory and Vilonen, *On the geometric Langlands conjecture*, Section 5.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_eq_zero_of_hasNoConstantTerm`: this vanishing.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry SSet InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne
open ClassicalLanglands HopfAlgebra SatakeTheory.DerivedFoundations SatakeTheory.Parabolic
open SatakeTheory.CoarseFunctor _root_.MainEquivalence
open LanglandsTheory.RanTuples (Labels)
open Triangulated.CompactThick (factorsFiniteSums)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {H Λ Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG BL Z : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
  (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  (x : point k ⟶ schemeDeRham X) {l : Module.Dual ℤ Λ →+ ℤ} {μ : Module.Dual ℤ Λ} {d : Hd}
  {g : GroupLike k (ParabolicFunctions Pd.torus l)} (hl : Pd.toBorelTorus.IsDominant l)
  (hl₀ : ∃ α ∈ Pd.toBorelTorus.roots, l α ≠ 0) (hd : IsCellFunction Pd.torus l d g)
  (hdμ : Pd.torus d = AddMonoidAlgebra.single μ 1)
  (hlμ : ∀ α ∈ Pd.toBorelTorus.positiveRoots, ∀ c, Pd.toBorelTorus.IsCoroot α c →
    (l α = 0 ↔ c μ = 0))
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (hηL : IsClassifyingStack k _ ηL)
  {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction (graphHom
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction Pd.torus) l))
      g)))).animatedPoints ⟶ Z.obj} {f : Z ⟶ prod BG BL}
  (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {𝓜 : ColoursQCoh hm (localSystems X (prod BG BL))}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)
  {D : ColoursQCoh hm (localSystems X (prod BG BL)) ⥤ ColoursQCoh hm (localSystems X BG)}
  (aD : pullbackColourMap hm (localSystemsMap X (prod.fst BG BL)) ⊣ D) {t : ℤ}
  (ht : Scheme.Modules.HasLineDegree X.hom θ t)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' hl hl₀ hd hdμ hlμ hηL hf hα aD ht

/-- **Half-twisted crystals without constant terms** at bundles of large degree have no sections on
the cone with values in a line of this degree. -/
theorem exists_forall_eq_zero_of_hasNoConstantTerm {χ : ℕ → ColoursQCoh hm BL}
    (hχ : ∀ n : ℕ, IsRepresentationClass ηL
      (degreeZero (characterComodule (AddMonoidAlgebra.single (n : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _))) (toSkeleton (χ n)))
    {m : ℕ} (b : Labels.{u} m → ℕ)
    {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} m)))}
    (hN : factorsFiniteSums.{u} _ N)
    {K : StableHomotopy (isStableCategory_qcoh (localSystems X BL))}
    (hK : IsColour (Tori.universalMap X BL) (fun i => toSkeleton (χ (b i))) N K) (a i : ℤ) :
    let v := pullbackColourMap hm (evaluationAt x BL)
    let F := pullbackColourMap hm (localSystemsMap X (prod.snd BG BL))
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : StableHomotopy (isStableCategory_halfTwisted L),
      (halfTwistedTStructure hG L).le a T →
      (∀ (M : BunPoint X (leviGroup (innerAction P.torus) μ.toAddMonoidHom))
        [Algebra.Smooth k M.algebra], HasBorelDegree (leviBorelTorus hG P.toBorelTorus _) M
          (t • ∑ᶠ β ∈ P.toBorelTorus.positiveCoroots, (β : Λ →+ ℤ) -
            (n + ∑ i, b i) • μ.toAddMonoidHom) → HasNoConstantTerm P.torus _ T M) →
      Subsingleton ((unitObject (localSystems X BG))⟦i⟧ ⟶
        (hoTensor (toSkeleton (D.obj (𝓜 ⊗
          F.obj (v.obj (χ n) ⊗ (CoarseFunctor.toColours hm _).obj K))))).obj
          ((StableHomotopy.map (isStableCategory_halfTwisted L)
            (isStableCategory_qcoh (localSystems X BG)) c).obj T)) := by
  intro v F
  let G := bunStack X (lineUnits k)
  let Y := localSystems X (prod BG BL)
  let p := localSystemsMap X (prod.fst BG BL)
  let C := StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c
  obtain ⟨E, hE⟩ := exists_weightClass hηL
  have hχ' (n : ℕ) : toSkeleton (χ n) = toSkeleton (χ 1) ^ n := by
    have h (n : ℕ) : toSkeleton (χ n) = E (.ofAdd (n : ℤ)) :=
      (hχ n).unique hηL (hE _ _ (isWeightLine_characterComodule _))
    rw [h, h, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_one, mul_one]
  have hBG : IsPerfectArtinStack (localSystems X BG) := by
    have : Algebra.Smooth k Hd := hGd.1
    exact LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  have hBL : IsPerfectArtinStack (localSystems X BL) :=
    LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) (isReductive_multiplicative k) hηL
  have hY : IsPerfectArtinStack Y := isPerfectArtinStack_of_iso (localSystemsProdIso X BG BL).symm
    (isPerfectArtinStack_prod hBG hBL)
  obtain ⟨ℓ, K₀, hℓ, hK₀, h⟩ := exists_kernel_isLENearDegree hθ hθω hG hGd hdual hη hL hS hcoeff hc
    hc' hl hl₀ hd hdμ hlμ hηL hf hα ht (hχ 1)
  obtain ⟨d', hd'⟩ := exists_forall_subsingleton_hom_of_unit b hN i (hℓ x)
  obtain ⟨n₀, hn₀⟩ := h a d'
  refine ⟨n₀, fun n hn T hT hM => ?_⟩
  let r := toSkeleton 𝓜 * pullbackClass p (sheafClass (c.app _ T.as.as))
  let g := localSystemsMap X (prod.snd BG BL)
  obtain ⟨A, hA⟩ : ∃ A, IsImageClass (prod.snd Y G.deRham) (pullbackClass (prod.fst _ _) r *
      pullbackClass (Prestack.prod.map g (𝟙 _)) K₀) (sheafClass A) := by
    obtain ⟨R, hR⟩ := Quotient.exists_rep (pullbackClass (prod.fst Y G.deRham) r *
      pullbackClass (Prestack.prod.map g (𝟙 _)) K₀)
    obtain ⟨A, ε, hε⟩ := exists_isDirectImage hY G.deRham R
    obtain ⟨A', hA'⟩ := exists_sheafClass_eq (toSkeleton A)
    exact ⟨A', R, A, ε, hε, hR, hA'.symm⟩
  have hd := hn₀ (n + ∑ i, b i) (hn.trans (Nat.le_add_right _ _)) T hT (by exact_mod_cast hM) A hA
  let B := 𝓜 ⊗ F.obj (v.obj (χ n) ⊗ (CoarseFunctor.toColours hm _).obj K)
  let N' := (CoarseFunctor.toColours hm _).obj (C.obj T)
  obtain ⟨M, hM'⟩ := exists_sheafClass_eq (toSkeleton (B ⊗ (pullbackColourMap hm p).obj N'))
  have hB : toSkeleton B =
      toSkeleton 𝓜 * pullbackClass g (toSkeleton (v.obj (χ n)) * Prestack.sheafClass K.as.as) :=
    (Skeleton.toSkeleton_tensorObj _ _).trans (congrArg (toSkeleton 𝓜 * ·)
      ((Tori.toSkeleton_colourPullback g _).trans (congrArg _ (Skeleton.toSkeleton_tensorObj _ _))))
  have key := hd' hK₀ hY g hA n hd (E := K) (M := hoObj M)
    (by rwa [← funext fun i => hχ' (b i)]) (by
      refine hM'.trans ((Skeleton.toSkeleton_tensorObj _ _).trans ?_)
      have e : toSkeleton ((pullbackColourMap hm p).obj N') =
        pullbackClass p (sheafClass (c.app _ T.as.as)) := Tori.toSkeleton_colourPullback p N'
      have e' : toSkeleton (v.obj (χ n)) =
          pullbackClass (evaluationAt x BL) (toSkeleton (χ 1)) ^ n :=
        (Tori.toSkeleton_colourPullback _ _).trans ((congrArg _ (hχ' n)).trans (map_pow _ _ _))
      rw [hB, e, lift_comp_universalMap, e', mul_right_comm])
  have hi := isIso_projectionMapRight_of_hasPerfectFibres
    (hasPerfectFibres_localSystemsMap_fst hBL) aD B N'
  let Q (Z : Prestack k) := CoarseFunctor.toColours hm Z
  obtain ⟨j⟩ : Nonempty ((Q _).obj ((hoTensor (toSkeleton (D.obj B))).obj (C.obj T)) ≅
      D.obj (B ⊗ (pullbackColourMap hm p).obj N')) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((sheafClass_hoTensor _ _).trans
      ((mul_comm _ _).trans ((Skeleton.toSkeleton_tensorObj _ _).symm.trans
        (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨@asIso _ _ _ _ _ hi⟩))))
  obtain ⟨u, hu⟩ := exists_sheafClass_shift k i
  have hu' (Z : Prestack k) : toSkeleton ((Q Z).obj ((unitObject Z)⟦i⟧)) =
      pullbackClass (toPoint Z) u :=
    (hu (unitObject Z)).trans ((congrArg (· * _) (sheafClass_structureSheaf Z)).trans (one_mul _))
  obtain ⟨o⟩ : Nonempty ((pullbackColourMap hm p).obj ((Q _).obj ((unitObject _)⟦i⟧)) ≅
      (Q Y).obj ((unitObject Y)⟦i⟧)) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      ((Tori.toSkeleton_colourPullback p _).trans ?_)
    rw [hu', hu', pullbackClass_pullbackClass, toPoint_ext (p ≫ toPoint _)]
  obtain ⟨q⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hM'
  have hQ (Z : Prestack k) := Functor.FullyFaithful.ofFullyFaithful (Q Z)
  exact ((hQ _).homEquiv.trans (j.homToEquiv.trans ((aD.homEquiv _ _).symm.trans
    (o.homFromEquiv.trans (q.symm.homToEquiv.trans
      (hQ Y).homEquiv.symm))))).subsingleton_congr.2 key

end SatakeTheory.MainEquivalence

end
