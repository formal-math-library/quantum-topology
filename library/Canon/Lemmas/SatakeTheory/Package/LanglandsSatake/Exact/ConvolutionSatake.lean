import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ExternalInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ProductModule
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.TwistedSatake

/-!
# The convolution of Satake modules is in degree zero and in the Satake category

For modules `A`, `B` of the Satake category of levels `b` and `a` the twisted exterior product is
made from the exterior product of the lift of `A` to graphs with `B`, and `A ⊠ B` is the module of
its charts. So with charts the cohomology modules of its direct image to pairs push
along the second projection to modules of the Satake category in degree zero.

## Main results

* `LanglandsSatake.isHolonomicDModule_graphLift`
* `LanglandsSatake.exists_isSatakeModule_push_twistedProduct`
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

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H)

omit [IsAlgClosed k] [CharZero k] in
/-- The projections of a product with smooth factors are smooth. -/
theorem smooth_prod_fst_snd {Y Z : Over (Spec (CommRingCat.of k))} (hY : Smooth Y.hom)
    (hZ : Smooth Z.hom) :
    Smooth (prod.fst : Y ⨯ Z ⟶ Y).left ∧ Smooth (prod.snd : Y ⨯ Z ⟶ Z).left := by
  constructor
  · rw [← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  · rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance

omit [IsAlgClosed k] in
/-- The external product of two holonomic modules is holonomic. -/
theorem isHolonomicDModule_externalProduct {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] (hYZ : Smooth (Y ⨯ Z).hom)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) : IsHolonomicDModule (((externalProduct Y Z).obj M).obj N) := by
  obtain ⟨_, _⟩ := smooth_prod_fst_snd ‹Smooth Y.hom› ‹Smooth Z.hom›
  rw [externalProduct_obj_obj]
  exact isHolonomicDModule_pairModule _ _ hM hN

omit [IsAlgClosed k] in
/-- The external product vanishes off the product of closed supports. -/
theorem isZeroOn_externalProduct {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {S : Set Y.left} {T : Set Z.left}
    (hS : IsClosed S) (hT : IsClosed T)
    (hM : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) S → IsZeroOn M V)
    (hN : ∀ V : Z.left.Opens, Disjoint (V : Set Z.left) T → IsZeroOn N V)
    (V : (Y ⨯ Z).left.Opens) (hV : Disjoint (V : Set (Y ⨯ Z).left)
      ((prod.fst : Y ⨯ Z ⟶ Y).left ⁻¹' S ∩ (prod.snd : Y ⨯ Z ⟶ Z).left ⁻¹' T)) :
    IsZeroOn (((externalProduct Y Z).obj M).obj N) V := by
  have := smooth_prod_hom ‹Smooth Y.hom› ‹Smooth Z.hom›
  rw [externalProduct_obj_obj]
  exact isZeroOn_pairModule _ _ hS hT hM hN V hV

/-- The cohomology of the sections with support of the pullback of a holonomic module is
holonomic. -/
theorem isHolonomicDModule_homology_supportedPullback {Z W : SmoothVariety k} [Smooth Z.obj.hom]
    [Smooth W.obj.hom] [QuasiCompact Z.obj.hom] (f : Z.obj ⟶ W.obj)
    [∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T))]
    (E : TopologicalSpace.Closeds Z.obj.left.toTopCat) (n : ℤ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf W.obj)} (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((singleFunctor _ 0 ⋙ shriekPullback f ⋙
      derivedSupportedSections E (differentialOperatorSheaf Z.obj) ⋙
        homologyFunctor _ n).obj M) := by
  let q : Z ⟶ W := ObjectProperty.homMk f
  exact (holonomicComplexes_derivedSupportedSections E
    (holonomicPreservation.pull q _ (holonomicComplexes_single W.obj hM))).2 n

/-- The lift of a holonomic module to graphs is holonomic. -/
theorem isHolonomicDModule_graphLift {a b : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : haveI := ρ.smooth_latticeAmbient b k; IsHolonomicDModule M) :
    haveI := smooth_graphAmbient ρ a b
    IsHolonomicDModule ((graphLift ρ a b).obj M) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have key : ∀ {Z W : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth W.hom]
      [QuasiCompact Z.hom] (f : Z ⟶ W), smoothSeparated k Z → smoothSeparated k W →
      ∀ (E : TopologicalSpace.Closeds Z.left.toTopCat) (n : ℤ)
        {N : SheafOfModules.{u} (differentialOperatorSheaf W)}, IsHolonomicDModule N →
        IsHolonomicDModule ((singleFunctor _ 0 ⋙ shriekPullback f ⋙
          derivedSupportedSections E (differentialOperatorSheaf Z) ⋙
            homologyFunctor _ n).obj N) := by
    intro Z W _ _ _ f hZ hW
    obtain ⟨V, rfl⟩ : ∃ V : SmoothVariety k, V.obj = Z := ⟨⟨Z, hZ⟩, rfl⟩
    obtain ⟨V', rfl⟩ : ∃ V : SmoothVariety k, V.obj = W := ⟨⟨W, hW⟩, rfl⟩
    exact fun E n N => isHolonomicDModule_homology_supportedPullback f E n
  have := smooth_graphAmbient ρ a b
  have := ρ.smooth_latticeAmbient b k
  exact key (graphLattice ρ a b) (smoothSeparated_graphAmbient ρ a b)
    (smoothSeparated_latticeAmbient ρ b) (graphLocus ρ a b)
    (-(jetsDimension k H (2 * a) : ℤ)) hM

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) {a b : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hA : ρ.IsSatakeModule P b A) (hB : ρ.IsSatakeModule P a B)
  {J : SmoothVariety k} {d : ℕ}
  (hc : HasTwistedCharts (X := ambientPair ρ b a) (T := ambientPair ρ b b)
    (pairVarietyHom ρ a b) J d (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B)
        (((externalProduct _ _).obj A).obj B)
    (IsTwistedPoint ρ))

omit [ConnectedSpace (PrimeSpectrum H)] [∀ Y : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
include hA hB in
/-- The twisted exterior product of two Satake modules is holonomic. -/
theorem isHolonomicDModule_pairModule_graphLift :
    haveI := (graphPairs ρ a b).property.1
    IsHolonomicDModule (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B) := by
  have := smooth_graphAmbient ρ a b
  have := ρ.smooth_latticeAmbient a k
  have := ρ.smooth_latticeAmbient b k
  have := (graphPairs ρ a b).property.1
  exact isHolonomicDModule_externalProduct (graphPairs ρ a b).property.1
    (isHolonomicDModule_graphLift ρ hA.1) hB.1

omit [ConnectedSpace (PrimeSpectrum H)] [∀ Y : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
include hA hB in
/-- The exterior product of two Satake modules is invariant under the jets of both factors. -/
theorem isInvariantAlong_jets_externalProduct [Algebra.Smooth k H] :
    IsInvariantAlong (prod.map (ρ.ambientAction b) (ρ.ambientAction a))
      (prod.map (ρ.ambientProjection b (JetAlgebra k H (2 * b)))
        (ρ.ambientProjection a (JetAlgebra k H (2 * a)))) (((externalProduct _ _).obj A).obj B) :=
            by
  have := ρ.smooth_latticeAmbient a k
  have := ρ.smooth_latticeAmbient b k
  have := ρ.smooth_latticeAmbient_jets a
  have := ρ.smooth_latticeAmbient_jets b
  have := smooth_prod_hom (ρ.smooth_latticeAmbient b k) (ρ.smooth_latticeAmbient a k)
  exact isInvariantAlong_externalProduct _ _ _ _ hA.1.isQuasicoherent hB.1.isQuasicoherent
    (isHolonomicDModule_externalProduct (ambientPair ρ b a).property.1 hA.1
      hB.1).isQuasicoherent hA.2.2 hB.2.2

omit [ConnectedSpace (PrimeSpectrum H)] [∀ Y : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
include hA hB in
/-- The twisted exterior product is invariant under jets translating the graph on the left. -/
theorem isInvariantAlong_graphPairTranslation_externalProduct [Algebra.Smooth k H] {m : ℕ}
    (hm : SmoothOfRelativeDimension m (affineJetScheme k H (2 * b)).hom) (hab : a ≤ b) :
    IsInvariantAlong (graphPairTranslation ρ a b (fun j => ρ.jetMatrix j b)
        (fun j => ρ.jetMatrix_rightInverse j b)) prod.fst
      (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B) := by
  have := smooth_graphAmbient ρ a b
  have := ρ.smooth_latticeAmbient a k
  have := ρ.smooth_latticeAmbient b k
  have := JetAlgebra.smooth k H (2 * b)
  have hJ := smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * b))
  have := (graphPairs ρ a b).property.1
  have : Smooth ((graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) ⨯
      baseOver k (JetAlgebra k H (2 * b))).hom :=
    smooth_prod_hom (graphPairs ρ a b).property.1 hJ.1
  have : Smooth (graphAmbient ρ a b ⨯ affineJetScheme k H (2 * b)).hom :=
    smooth_prod_hom (smooth_graphAmbient ρ a b) hJ.1
  have e := nonempty_transferPullback_graphLift_iso ρ hm hab
    (smoothSeparated_graphAmbient ρ a b) (smoothSeparated_latticeAmbient ρ b) hJ
    (smoothSeparated_familySource ρ (JetAlgebra k H (2 * b)) b) hA.1 hA.2.2
  have : Smooth (affineJetScheme k H (2 * b)).hom := hJ.1
  have hl : graphPairTranslation ρ a b (fun j => ρ.jetMatrix j b)
      (fun j => ρ.jetMatrix_rightInverse j b) =
      prod.lift (prod.map prod.fst (𝟙 (affineJetScheme k H (2 * b))) ≫
        prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b)
        (prod.fst ≫ prod.snd) := by
    refine congrArg (fun f => prod.lift f (prod.fst ≫ prod.snd)) ?_
    rw [prod.comp_lift_assoc, prod.map_snd_assoc, prod.map_fst, Category.id_comp]
    rfl
  rw [hl]
  exact isInvariantAlong_externalProduct_translate _
    (isHolonomicDModule_pairModule_graphLift ρ P hA hB).isQuasicoherent e

include hG I hA hB hc in
/-- **The twisted product of two Satake modules pushes to Satake modules in degree zero.** -/
theorem exists_isSatakeModule_push_twistedProduct (hab : a ≤ b) (n : ℤ) :
    ∃ C, ρ.IsSatakeModule P b C ∧
      Nonempty (((Q.holPush (pairSnd ρ b b)).obj (pushHomology (P := Q) (T := ambientPair ρ b b)
          (pairVarietyHom ρ a b)
          ⟨_, haveI := (graphPairs ρ a b).property.1
            holonomicComplexes_single (graphPairs ρ a b).obj
              (isHolonomicDModule_pairModule_graphLift ρ P hA hB)⟩ n)).obj ≅
        (singleFunctor _ 0).obj C) := by
  have := ρ.smooth_latticeAmbient a k
  have := ρ.smooth_latticeAmbient b k
  have := (ambientPair ρ b a).property.1
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨m, hm⟩ := exists_smoothOfRelativeDimension_jets (k := k) (H := H) (2 * b)
  obtain ⟨S, hS⟩ := hA.2.1
  obtain ⟨S', hS'⟩ := hB.2.1
  have hcl : ∀ (N : ℕ) (T : Finset (X →+ ℤ)), IsClosed (⋃ l ∈ T, ρ.schubertVariety P N l) :=
    fun N T => T.finite_toSet.isClosed_biUnion fun l _ => isClosed_closure
  exact exists_isSatakeModule_push_pushHomology ρ hG P I
    (isHolonomicDModule_externalProduct (ambientPair ρ b a).property.1 hA.1 hB.1)
    (isInvariantAlong_jets_externalProduct ρ P hA hB) S S'
    (fun V hV => isZeroOn_externalProduct (hcl b S) (hcl a S') hS hS' V hV)
    (isHolonomicDModule_pairModule_graphLift ρ P hA hB) hc
    (isInvariantAlong_graphPairTranslation_externalProduct ρ P hA hB hm hab) n

end SatakePackage.LanglandsSatake

end
