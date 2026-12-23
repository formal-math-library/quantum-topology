import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.CoefficientOfTransform
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Untwist
import Canon.Lemmas.LanglandsSpectral.TORI.DetLineTorus
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.FamilyPullback
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusTransform

/-!
# The equivalence of a torus

For a torus the sheaves on the local systems of the dual torus are the half-twisted crystals on the
stack of bundles, through the kernel that is the product of Poincaré bundles over dual coordinates,
and the coefficient corresponds to global sections.

## Main definitions

* `SatakeTheory.Tori.torusCoordinates`: the coordinates given by a basis of the characters.

## Main results

* `SatakeTheory.Tori.exists_rankOneKernel`: the kernel of rank one.
* `SatakeTheory.Tori.exists_torusEquivalence`: the equivalence with the coefficient.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4 and 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands
  HopfAlgebra LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement LanglandsStatement.RankOne
  LanglandsSpectral InfinityCat.SymmetricMonoidalInfinityCategory

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The coordinates of a torus given by a basis of its characters. -/
def torusCoordinates {H Λ : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (hT : Function.Injective P.torus)
    {r : ℕ} (b : Module.Basis (Fin r) ℤ Λ) : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ) :=
  (BialgEquiv.ofBijective P.torus ⟨hT, P.torus_surjective⟩).trans
    (AddMonoidAlgebra.domCongrBialgEquiv k k b.equivFun.toAddEquiv)

variable [CharZero k] [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

variable {X} in
/-- The classifying stack of the multiplicative group with a line bundle, an Abel–Jacobi map and a
tensor map have a Poincaré bundle with an invertible transform. -/
theorem exists_isTransformKernel {Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hL : IsGeneratingLineBundle Z L)
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) :
    IsPerfectArtinStack (localSystems X Z) ∧
      ∃ P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌,
        HasPoincareLaws L a m P ∧ IsTransformKernel hq P := by
  have := CurveBridge.isIntegral X.hom
  have hW := (isPerfectArtinStack_hasQuasiSmoothAtlas_rankOne X hζ).1
  obtain ⟨⟨F, hF⟩, h⟩ := (LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts X
    fun Z ζ hζ p e hv _ hV _ hx hxB o =>
      LanglandsSpectral.RK1.exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o).2.2.2
      Z ζ hζ L hL a ha m hm
  obtain ⟨h, he, -⟩ := h F hF
  obtain ⟨P, hP, h'⟩ := exists_kernel_of_fourierTransform hq hW hF h he
  exact ⟨hW, P, hP, fun _ adj _ hT => h' adj hT⟩

/-- **The kernel of rank one**: some Poincaré bundle of the multiplicative group has an invertible
transform. -/
theorem exists_rankOneKernel :
    ∃ (Z : Prestack k) (ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj)
      (L : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
      (a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
      (m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
      (P : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
      IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ ∧ IsGeneratingLineBundle Z L ∧
        HasPointValues a ∧ HasTensorValues m ∧ HasPoincareLaws L a m P ∧
        IsPerfectArtinStack (localSystems X Z) ∧ IsTransformKernel hq P := by
  have := CurveBridge.isIntegral X.hom
  obtain ⟨⟨Z, ζ, hζ, L, hL⟩, ⟨a, ha⟩, ⟨m, hm⟩, -⟩ :=
    LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts X
      fun Z ζ hζ p e hv _ hV _ hx hxB o =>
        LanglandsSpectral.RK1.exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o
  obtain ⟨hW, P, hP, h⟩ := exists_isTransformKernel hq hζ hL ha hm
  exact ⟨Z, ζ, L, a, m, P, hζ, hL, ha, hm, hP, hW, h⟩

variable {X} {H Hd Λ : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing Hd] [HopfAlgebra k Hd] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {Z BG : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **The equivalence of a torus with its coefficient**: the transform of the product of a Poincaré
bundle over the coordinates lifts to an equivalence with the half-twisted crystals, and the
coefficient there is global sections. -/
theorem exists_torusEquivalence (hT : Function.Injective P.torus)
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m)
    {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hQ : HasPoincareLaws M a m Q) (hW₁ : IsPerfectArtinStack (localSystems X Z))
    (h : IsTransformKernel hq Q) (hη : IsClassifyingStack k Hd η) {r : ℕ}
    (ed : Hd ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {f : Fin r → (BG ⟶ Z)} (hf : ∀ i, IsInducedClassifyingMap (coordinate ed i) η ζ (f i))
    {K : (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K = torusClass X f (coordinate e) (sheafClass Q))
    {L : StackLine (bunStack X (hopfGroup k H))}
    (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L) {θ : X.left.Modules}
    {F : SchemeTorsor P.torusGroup X} (hF : IsRhoTorsor P θ F)
    {V : StackLine (bunUnipotentStack P X F)}
    (i : StackLine.Iso (V.tensor V) (L.pullback (bunUnipotentToBunGroup P X F)))
    {G : underlyingQCat (qcohMonoidal hq (prod (localSystems X BG)
      (bunStack X (hopfGroup k H)).deRham)) ⟶
        underlyingQCat (qcohMonoidal hq (bunStack X (hopfGroup k H)).deRham)}
    (adj : InfinityCat.Adjunction (underlyingFunctor
      (C := qcohMonoidal hq (bunStack X (hopfGroup k H)).deRham)
      (D := qcohMonoidal hq (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham))
      (isSymMonFunctor_pullback hq (prod.snd _ _))) G)
    {T : (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) : SSet.{u + 1}) ⊗
        (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) : SSet.{u + 1}) ⟶
      (QCoh (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham) : SSet.{u + 1})}
    (hTp : (qcohMonoidal hq (prod (localSystems X BG)
      (bunStack X (hopfGroup k H)).deRham)).IsTensorProduct T)
    {S : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) S) :
    ∃ (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k))
      (d : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1})),
      IsPullbackToPoint ((halfTwisted L).ι ≫ underlyingPullback
        (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i))) coeff ∧
      InfinityCat.IsEquivalence d ∧
      AreNaturallyEquivalent (d ≫ (halfTwisted L).ι ≫
          underlyingPullback (ClassicalPrestack.deRhamMap (sqrtSection t)))
        (underlyingPullback (prod.fst _ _) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ G.hom) ∧
      AreNaturallyEquivalent (d ≫ coeff) S.hom := by
  obtain ⟨s⟩ := nonempty_pointToBase k
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hu := isEquivalence_halfTwisted_sqrtSection t
  rw [dmodPullback_eq] at hu
  exact exists_coefficient_of_kernelTransform hq
    (isPerfectArtinStack_localSystems X hη ed)
    (s ≫ ClassicalPrestack.deRhamMap (trivialBundle X (hopfGroup k H)))
    (u := (halfTwisted L).ι ≫ underlyingPullback (ClassicalPrestack.deRhamMap (sqrtSection t))) hu
    (areNaturallyEquivalent_rootSection_trivialBundle hT hF t i s) adj hTp
    ((congrArg _ hK).trans (pullbackClass_torusClass_trivialBundle X hm hQ f _ s))
    (isTransformKernel_torus hq hζ hW₁ hQ.1 h r hη ed e hf hK adj hTp) adjS

/-- **The equivalence of a torus**: half-twisted crystals on its stack of bundles are sheaves on the
local systems of the dual torus, and the coefficient is global sections. -/
theorem exists_equivalence_dualTorus [Module.Free ℤ (Module.Dual ℤ Λ)]
    [Module.Finite ℤ (Module.Dual ℤ Λ)] {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)}
    (hT : Function.Injective P.torus) (hTd : Function.Injective Pd.torus)
    (hη : IsClassifyingStack k Hd η) {L : StackLine (bunStack X (hopfGroup k H))}
    (hL : IsDetLine L) {θ : X.left.Modules} {F : SchemeTorsor P.torusGroup X}
    (hF : IsRhoTorsor P θ F) {V : StackLine (bunUnipotentStack P X F)}
    (i : StackLine.Iso (V.tensor V) (L.pullback (bunUnipotentToBunGroup P X F)))
    {S : underlyingQCat (qcohMonoidal hq (localSystems X BG)) ⟶
      underlyingQCat (qcohMonoidal hq (point k))}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq (localSystems X BG))
      (isSymMonFunctor_pullback hq (toPoint (localSystems X BG)))) S) :
    ∃ (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k))
      (d : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ (halfTwisted L : SSet.{u + 1})),
      IsPullbackToPoint ((halfTwisted L).ι ≫ underlyingPullback
        (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i))) coeff ∧
      InfinityCat.IsEquivalence d ∧ AreNaturallyEquivalent (d ≫ coeff) S.hom := by
  have := isCocomm_of_injective hT
  obtain ⟨t⟩ := nonempty_iso_trivial_of_isDetLine hL
  let b := Module.finBasis ℤ Λ
  obtain ⟨Z, ζ, M, a, m, Q, hζ, -, -, hm, hQ, hW₁, h⟩ := exists_rankOneKernel hq X
  let ed := torusCoordinates hTd b.dualBasis
  let e := torusCoordinates hT b
  choose f hf using fun j => exists_inducedMap hη hζ (coordinate ed j)
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (torusClass X f (coordinate e) (sheafClass Q))
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq
    (isPerfectArtinStack_localSystems X hη ed) (bunStack X (hopfGroup k H)).deRham
  obtain ⟨T, hTp⟩ := Operators.exists_tensorProduct (qcohMonoidal hq
    (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham))
  obtain ⟨coeff, d, h₁, h₂, -, h₃⟩ :=
    exists_torusEquivalence hq hT hζ hm hQ hW₁ h hη ed e hf hK t hF i adj hTp adjS
  exact ⟨coeff, d, h₁, h₂, h₃⟩

end SatakeTheory.Tori

end
