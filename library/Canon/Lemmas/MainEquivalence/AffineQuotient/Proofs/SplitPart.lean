import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FixedVectorSections
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitStack
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SplitSections
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeVertex
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback
import Canon.MainEquivalence.ParabolicStack

/-!
# The classifying stack of a parabolic subgroup as a part of a cone

Let `P` be the attractor of a dominant one-parameter group of a connected reductive group `G`.  The
group `G × 𝔾ₘ` acts on the cone over `G / P` that belongs to a cell function, and the orbit of the
highest weight vector is open there with a stabiliser isomorphic to `P`.

A vector bundle `V ⊠ χ` on the classifying stack of `G × 𝔾ₘ` has no sections, so a section `κ ≠ 0`
of its inverse image on the quotient of the cone vanishes at the vertex.  So the part of the
quotient where `κ` splits is the classifying stack of `P`.

## Main results

* `MainEquivalence.exists_splitPart_of_isOpenOrbit`: the classifying stack of the stabiliser.
* `MainEquivalence.exists_splitPart`: the classifying stack of the parabolic subgroup.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : H}
  {g : GroupLike k (ParabolicFunctions T.torus l)} [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} (hH : IsReductive k H) (hl : T.IsDominant l)
  (hl₀ : ∃ α ∈ T.roots, l α ≠ 0) (hd : IsCellFunction T.torus l d g) {ω : Λ}
  (hω : T.torus d = AddMonoidAlgebra.single ω 1)
  (hlω : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → (l α = 0 ↔ c ω = 0))

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours

include hH hl hl₀ hd hω hlω

/-- **The classifying stack of the stabiliser of a highest weight vector** is the part of the cone
where a vector splits. -/
theorem exists_splitPart_of_isOpenOrbit {P : Type u} [CommRing P] [HopfAlgebra k P]
    {φ : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] P}
    (hφ : IsOpenOrbit (invariantCoaction (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g)) ((Bialgebra.counitAlgHom k _).comp
        (rightInvariants _).val) φ (degreeOneIdeal _ g)) {BΓ BP Z : Prestack k}
    {θ : classifyingPoints k (H ⊗[k] AddMonoidAlgebra k ℤ) ⟶ BΓ.obj}
    (hθ : IsClassifyingStack k (H ⊗[k] AddMonoidAlgebra k ℤ) θ)
    {ηP : classifyingPoints k P ⟶ BP.obj} (hP : IsClassifyingStack k P ηP) {j : BP ⟶ BΓ}
    (hj : IsInducedClassifyingMap φ ηP θ j)
    {ζ : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ BΓ} (hf : IsAffineQuotient θ _ ζ f) {V : FDComod.{u, u} k H} {O : ColoursQCoh hm BΓ}
    (hO : IsRepresentationClass θ (degreeZero (FDComod.externalTensor V
      (characterComodule (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
        (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton O))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O} (hκ : κ ≠ 0) :
    ∃ (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z))
      (S : Set (Z.points _⦋0⦌)) (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
      (t : BP ⟶ subprestack Z hS),
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, z ∈ S ↔ J z = ⊤) ∧
      (∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ)) ∧
      InfinityCat.IsEquivalence (Hom.points t) ∧ t ≫ subprestackMap Z hS ≫ f = j := by
  obtain ⟨hΓ, _⟩ := isReductive_tensorProduct hH (isReductive_addMonoidAlgebra k ℤ)
  have : Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k ℤ) :=
    .trans (S := H) inferInstance inferInstance
  obtain ⟨o, ho₁, ho₂⟩ := hd.exists_vertex hH T hl hω hlω hl₀
  obtain ⟨t, ht, htj⟩ := hφ.exists_isEquivalence hθ hf hP hj
  have hO' := mem_bundleClasses_of_isRepresentationClass hθ hO
  obtain ⟨J, hJ, hJκ, -⟩ := exists_pointIdeals_of_section
    (E := (pullbackColourMap hm f).obj O) (by
      rw [RK1.toSkeleton_pullbackColourMap]
      exact pullbackClass_mem_bundleClasses f hO') κ
  have hS (z) := (hφ.isSplitMono_iff hθ hf hΓ (by
    rw [orbitMap_invariantCoaction]
    exact Subtype.val_injective) ho₂ (ho₁.le.trans Ideal.le_radical) hO'
      (eq_zero_of_forall_invariant hθ (eq_zero_of_externalTensor _) hO) hκ z).symm
  exact ⟨J, _, coveredPoints_forward _ _, t, hJ, fun z => (hS z).trans (hJκ z).symm, hS, ht, htj⟩

/-- **S.3.C4** The classifying stack of the parabolic subgroup is the part of the cone where a
vector splits. -/
theorem exists_splitPart {B : Type u} [CommRing B] [HopfAlgebra k B] {BG BL BM Z : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj}
    {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj}
    {ηM : classifyingPoints k B ⟶ BM.obj} {ι : ParabolicFunctions T.torus l →ₐc[k] B}
    {ρ : B →ₐc[k] ParabolicFunctions T.torus l} (hη : IsClassifyingStack k H η)
    (hηL : IsClassifyingStack k _ ηL) (D : ParabolicStack
      (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction T.torus) l)) ι ρ η ηM)
    {j : D.stack ⟶ prod BG BL}
    (hj' : IsInducedClassifyingMap (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction T.torus) l)) g) D.toStack (productClassifyingMap η ηL) j)
    {ζ' : (ClassicalPrestack.quotient (affineAction (invariantCoaction
      (graphHom (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction T.torus) l)) g)))).animatedPoints ⟶ Z.obj}
    {f : Z ⟶ prod BG BL} (hf : IsAffineQuotient (productClassifyingMap η ηL) _ ζ' f)
    {V : FDComod.{u, u} k H} {O : ColoursQCoh hm (prod BG BL)}
    (hO : IsRepresentationClass (productClassifyingMap η ηL) (degreeZero (FDComod.externalTensor V
        (characterComodule (AddMonoidAlgebra.single (1 : ℤ) (1 : k))
          (AddMonoidAlgebra.isGroupLikeElem_single_one _)))) (toSkeleton O))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O} (hκ : κ ≠ 0) :
    ∃ (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z))
      (S : Set (Z.points _⦋0⦌)) (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
      (t : D.stack ⟶ subprestack Z hS),
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, z ∈ S ↔ J z = ⊤) ∧
      (∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ)) ∧
      InfinityCat.IsEquivalence (Hom.points t) ∧ t ≫ subprestackMap Z hS ≫ f = j :=
  exists_splitPart_of_isOpenOrbit hH hl hl₀ hd hω hlω (hd.isOpenOrbit hH T hl)
    (isClassifyingStack_productClassifyingMap hη hηL) D.isClassifyingStack hj' hf hO hκ

end MainEquivalence

end
