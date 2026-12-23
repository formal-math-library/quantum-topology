import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.InvariantChart
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairEquivariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairSupport

/-!
# The direct image of a twisted product is in degree zero and in the Satake category

Let `E₀` on `Amb b × Amb N` be invariant under the jets of both factors and vanish off a product of
finitely many Schubert varieties, and let `E` on the pairs of a graph and a lattice have twisted
charts of `E₀` along the map to pairs and be invariant under the translation of graphs by jets.
Then each cohomology module of the direct image of `E` to pairs of lattices pushes along the
second projection to one module of the Satake category, in degree zero.

## Main results

* `LanglandsSatake.nonempty_derivedInverseImage_pushHomology_iso`
* `LanglandsSatake.exists_isSatakeModule_push_pushHomology`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Invariance

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {S T S' T' : SmoothVariety k}

include I in
/-- A module with one inverse image along two maps over two maps smooth of one relative dimension
gives cohomology modules of the direct image with one derived inverse image along those. -/
theorem nonempty_derivedInverseImage_pushHomology_iso (f : S ⟶ T) (f' : S' ⟶ T') (a p : T' ⟶ T)
    (a' p' : S' ⟶ S) (m : ℕ) [SmoothOfRelativeDimension m (toSchemeHom a)]
    [SmoothOfRelativeDimension m (toSchemeHom p)]
    (ha : IsPullback (toSchemeHom a') (toSchemeHom f') (toSchemeHom f) (toSchemeHom a))
    (hp : IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f) (toSchemeHom p))
    {E : SheafOfModules.{u} (differentialOperatorSheaf S.obj)} (hE : IsHolonomicDModule E)
    (hinv : IsInvariantAlong a'.hom p'.hom E) (n : ℤ) :
    Nonempty ((derivedInverseImage a.hom).obj
        (pushHomology (P := P) f ⟨_, haveI := S.property.1
          holonomicComplexes_single S.obj hE⟩ n).obj ≅
      (derivedInverseImage p.hom).obj
        (pushHomology (P := P) f ⟨_, haveI := S.property.1
          holonomicComplexes_single S.obj hE⟩ n).obj) := zeta% clean% by
  have := S.property.1
  have := T.property.1
  have := S'.property.1
  have := T'.property.1
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := m)
  have : SmoothOfRelativeDimension m (toSchemeHom a') :=
    MorphismProperty.of_isPullback ha.flip ‹SmoothOfRelativeDimension m (toSchemeHom a)›
  have : SmoothOfRelativeDimension m (toSchemeHom p') :=
    MorphismProperty.of_isPullback hp.flip ‹SmoothOfRelativeDimension m (toSchemeHom p)›
  have : Smooth a'.hom.left := SmoothOfRelativeDimension.smooth m (toSchemeHom a')
  have : Smooth p'.hom.left := SmoothOfRelativeDimension.smooth m (toSchemeHom p')
  have : Smooth a.hom.left := SmoothOfRelativeDimension.smooth m (toSchemeHom a)
  have : Smooth p.hom.left := SmoothOfRelativeDimension.smooth m (toSchemeHom p)
  obtain ⟨e⟩ := nonempty_transferPullback_iso_of_isInvariantAlong a'.hom p'.hom hE.isQuasicoherent
      hinv
  obtain ⟨ea⟩ := nonempty_derivedInverseImage_single_iso a'.hom E
  obtain ⟨ep⟩ := nonempty_derivedInverseImage_single_iso p'.hom E
  let M : Hol.{w} S := ⟨_, holonomicComplexes_single S.obj hE⟩
  let F := (homologyFunctor _ n).obj ((P.holPush f).obj M).obj
  obtain ⟨e'⟩ := nonempty_transferPullback_iso_of_isInvariantAlong a.hom p.hom
    (((P.holPush f).obj M).property.2 n).isQuasicoherent
    (isInvariantAlong_homology_push I f f' a p a' p' m ha hp M
      ⟨ea ≪≫ (singleFunctor _ 0).mapIso e ≪≫ ep.symm⟩ n)
  obtain ⟨fa⟩ := nonempty_derivedInverseImage_single_iso a.hom F
  obtain ⟨fp⟩ := nonempty_derivedInverseImage_single_iso p.hom F
  exact ⟨fa ≪≫ (singleFunctor _ 0).mapIso e' ≪≫ fp.symm⟩

end Invariance

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hG : HopfAlgebra.IsReductive k H) (B : HopfAlgebra.BorelTorus k H X)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {a b N : ℕ}
  {E₀ : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient N k))}
  (hE₀ : haveI := (ambientPair ρ b N).property.1; IsHolonomicDModule E₀)
  (hinv₀ : IsInvariantAlong (prod.map (ρ.ambientAction b) (ρ.ambientAction N))
    (prod.map (ρ.ambientProjection b (JetAlgebra k H (2 * b)))
      (ρ.ambientProjection N (JetAlgebra k H (2 * N)))) E₀)
  (A A' : Finset (X →+ ℤ))
  (hsupp : ∀ V : (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient N k).left.Opens,
    Disjoint (V : Set (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient N k).left)
      ((prod.fst : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
          (⋃ l ∈ A, ρ.schubertVariety B b l) ∩
        (prod.snd : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient N k ⟶ _).left ⁻¹'
          (⋃ m ∈ A', ρ.schubertVariety B N m)) → IsZeroOn E₀ V)
  {J : SmoothVariety k} {d : ℕ}
  {E : SheafOfModules.{u} (differentialOperatorSheaf (graphPairs ρ a b).obj)}
  (hE : IsHolonomicDModule E)
  (hc : HasTwistedCharts (X := ambientPair ρ b N) (T := ambientPair ρ b b)
    (pairVarietyHom ρ a b) J d E E₀ (IsTwistedPoint ρ))
  (hinv : IsInvariantAlong (graphPairTranslation ρ a b (fun j => ρ.jetMatrix j b)
    (fun j => ρ.jetMatrix_rightInverse j b)) prod.fst E)

/-- The spectrum of a smooth algebra is a variety. -/
theorem smoothSeparated_baseOver {k : Type u} [Field k] (R : Type u) [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] : smoothSeparated k (baseOver k R) := by
  refine ⟨?_, inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R)))),
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
  exact RingHom.smooth_algebraMap.2 inferInstance

include I hG hE₀ hinv₀ hsupp hE hc hinv in
/-- **The twisted product pushes to a Satake module.** -/
theorem exists_isSatakeModule_push_pushHomology (n : ℤ) :
    ∃ C, ρ.IsSatakeModule B b C ∧
      Nonempty (((P.holPush (pairSnd ρ b b)).obj (pushHomology (P := P) (T := ambientPair ρ b b)
          (pairVarietyHom ρ a b)
          ⟨_, haveI := (graphPairs ρ a b).property.1
            holonomicComplexes_single (graphPairs ρ a b).obj hE⟩ n)).obj ≅
        (singleFunctor _ 0).obj C) := zeta% reduceProj% clean% by
  have := (graphPairs ρ a b).property.1
  have := (ambientPair ρ b b).property.1
  obtain ⟨S, hS, hK⟩ := exists_hasPairCostalks_pushHomology (P := P) (M' := b) ρ hG B hE₀ hinv₀
    A A' hsupp hc hE
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨m, hm⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * b)
  let K := JetAlgebra k H (2 * b)
  have := JetAlgebra.smooth k H (2 * b)
  let C := fun j => ρ.jetMatrix j b
  let hC := fun j => ρ.jetMatrix_rightInverse j b
  obtain ⟨α, hα₁, hα⟩ := exists_isPullback_pairAction ρ (K := K) (a := b) (b := b) C hC C hC
  obtain ⟨f, ha, hp⟩ := exists_isPullback_graphPair_action ρ a b hC α hα₁ hα.w
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := m)
  let Y' : SmoothVariety k := ⟨_, smoothSeparated_prod (smoothSeparated_latticeAmbient ρ b)
    (smoothSeparated_familySource ρ K b)⟩
  let X' : SmoothVariety k := ⟨(graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) ⨯ baseOver k K,
    smoothSeparated_prod (graphPairs ρ a b).property (smoothSeparated_baseOver K)⟩
  have := X'.property.1
  have := Y'.property.1
  let π : graphPairs ρ a b ⟶ ambientPair ρ b b := pairVarietyHom ρ a b
  let f' : X' ⟶ Y' := ObjectProperty.homMk f
  let aY : Y' ⟶ ambientPair ρ b b := ObjectProperty.homMk α
  let pY : Y' ⟶ ambientPair ρ b b :=
    ObjectProperty.homMk (prod.map (𝟙 _) (ρ.ambientProjection b K))
  let aX : X' ⟶ graphPairs ρ a b := ObjectProperty.homMk (graphPairTranslation ρ a b C hC)
  let pX : X' ⟶ graphPairs ρ a b := ObjectProperty.homMk prod.fst
  have haY : SmoothOfRelativeDimension m (toSchemeHom aY) :=
    MorphismProperty.of_isPullback (hα.map (Over.forget _)).flip
      (smoothOfRelativeDimension_familyAction ρ b hm C hC)
  have hpY : SmoothOfRelativeDimension m (toSchemeHom pY) :=
    MorphismProperty.of_isPullback
      ((isPullback_prod_map_id (ρ.latticeAmbient b k) (ρ.ambientProjection b K)).map
        (Over.forget _)).flip (smoothOfRelativeDimension_projection ρ b K hm)
  exact exists_isSatakeModule_push_pairSnd I B hG ρ
    (K := pushHomology (P := P) π ⟨_, holonomicComplexes_single (graphPairs ρ a b).obj hE⟩ n)
    hS (hK n).1 (hK n).2 α hα
    (nonempty_derivedInverseImage_pushHomology_iso I π f' aY pY aX pX m (ha.map (Over.forget _))
      (hp.map (Over.forget _)) hE hinv n)

end SatakePackage.LanglandsSatake

end
