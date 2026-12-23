import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.TwistedChartModules
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.TwistedSlicePullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.ShriekPullbackProduct

/-!
# The twisted exterior product on a chart of the locus

On a point `x` of the graph ambient with values in an algebra, closed in an open and holding the
locus there, the lift of `A` has the inverse image of `A` along `x` and the lattice as its
extraordinary inverse image, and the lift times `B` that of `A ⊠ B` on the pairs over `x`.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_point_graphLift_iso`
* `LanglandsSatake.nonempty_shriekPullback_point_pairs_iso`
* `LanglandsSatake.nonempty_pull_externalProduct_iso_chart`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsStatement ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b : ℕ}
  {S : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S]
  (hS : smoothSeparated k (parameterSpace (k := k) S))
  (x : parameterSpace (k := k) S ⟶ graphAmbient ρ a b) (V : (graphAmbient ρ a b).left.Opens)
  (hx : Set.range x.left ⊆ Set.range V.ι)
  [IsClosedImmersion (IsOpenImmersion.lift V.ι x.left hx)]
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (x ≫ graphLattice ρ a b).left]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : haveI := (smoothSeparated_latticeAmbient ρ b).1; IsHolonomicDModule A)
  (hLA : haveI := smooth_graphAmbient ρ a b; IsHolonomicDModule ((graphLift ρ a b).obj A))
  (W : (ρ.latticeAmbient b k).left.Opens) (hW : IsZeroOn A W)
  (hrange : ∀ y ∈ V, y ∈ graphLocus ρ a b → y ∈ Set.range x.left)
  (hover : ∀ s, x.left s ∉ graphLocus ρ a b → (graphLattice ρ a b).left (x.left s) ∈ W)

omit [IsAlgClosed k] [CharZero k] in
/-- An extraordinary inverse image of a module between smooth varieties, read on the spaces
beneath them. -/
theorem nonempty_shriekPullback_single_congr {T Z : SmoothVariety k}
    {T₀ G L : Over (Spec (CommRingCat.of k))} [Smooth T₀.hom] [QuasiCompact T₀.hom] [Smooth G.hom]
    [Smooth L.hom] (hT : T.obj = T₀) (hZ : Z.obj = G) {f : T.obj ⟶ Z.obj} {g : T₀ ⟶ G}
    (h : HEq f g) {q' : Z.obj ⟶ L} {q : G ⟶ L} (hq : HEq q' q)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf G)} (hM : HEq M' M)
    (A : SheafOfModules.{u} (differentialOperatorSheaf L))
    (e : Nonempty ((shriekPullback f).obj ((singleFunctor _ 0).obj M') ≅
      (singleFunctor _ 0).obj ((transferBimodule (f ≫ q')).sheafTensorOnSheaves.obj A))) :
    Nonempty ((shriekPullback g).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj (transferPullback (g ≫ q) A)) := by
  subst hT hZ; cases h; cases hq; cases hM
  exact e

omit [IsAlgClosed k] [CharZero k] in
/-- An extraordinary inverse image of a module that is a module, read on smooth varieties. -/
theorem nonempty_shriekPullback_single_of_heq {T Z : SmoothVariety k}
    {T₀ G : Over (Spec (CommRingCat.of k))} [Smooth T₀.hom] [QuasiCompact T₀.hom] [Smooth G.hom]
    (hT : T.obj = T₀) (hZ : Z.obj = G) {f : T.obj ⟶ Z.obj} {g : T₀ ⟶ G} (h : HEq f g)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf G)} (hM : HEq M' M)
    {N' : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)} (hN : HEq N' N)
    (e : Nonempty ((shriekPullback g).obj ((singleFunctor _ 0).obj M) ≅
      (singleFunctor _ 0).obj N)) :
    Nonempty ((shriekPullback f).obj ((singleFunctor _ 0).obj M') ≅
      (singleFunctor _ 0).obj N') := by
  subst hT hZ; cases h; cases hM; cases hN
  exact e

omit [Algebra.Smooth k S] in
include I hx hA hLA hW hrange hover in
/-- **The lift on a point of a chart of the locus.** -/
theorem nonempty_shriekPullback_point_graphLift_iso :
    haveI := smooth_graphAmbient ρ a b
    haveI := hS.1
    haveI := hS.2.2
    Nonempty ((shriekPullback x).obj ((singleFunctor _ 0).obj ((graphLift ρ a b).obj A)) ≅
      (singleFunctor _ 0).obj (transferPullback (x ≫ graphLattice ρ a b) A)) := by
  have := smooth_graphAmbient ρ a b
  have := (smoothSeparated_latticeAmbient ρ b).1
  let T : SmoothVariety k := ⟨parameterSpace (k := k) S, hS⟩
  let κ₀ := IsOpenImmersion.lift V.ι x.left hx
  have hκ₀ : κ₀ ≫ V.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  let κ : T ⟶ restrictOpen ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V :=
    ObjectProperty.homMk (Over.homMk κ₀ (by
    show κ₀ ≫ V.ι ≫ _ = _
    rw [reassoc_of% hκ₀]
    exact Over.w _))
  have hκ : (κ ≫ openInclusion
      ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom = x :=
    Over.OverMorphism.ext hκ₀
  have : IsClosedImmersion (toSchemeHom κ) := ‹IsClosedImmersion _›
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      ((κ ≫ openInclusion ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩ V).hom ≫
        graphLattice ρ a b).left := by
    rw [hκ]
    infer_instance
  obtain ⟨e⟩ := nonempty_shriekPullback_graphLift_iso I ρ W hA hW V κ
    (fun p hp => by
      obtain ⟨s, hs⟩ := hrange _ p.2 hp
      exact ⟨s, V.ι.isOpenEmbedding.injective ((congrArg
        (fun f : (parameterSpace (k := k) S).left ⟶ (graphAmbient ρ a b).left => f s) hκ₀).trans
          hs)⟩)
    (fun s hs => by
      rw [hκ] at hs ⊢
      exact hover s hs) hLA
  have := hS.1
  have := hS.2.2
  exact nonempty_shriekPullback_single_congr (L := ρ.latticeAmbient b k) (T := T)
    (Z := ⟨graphAmbient ρ a b, smoothSeparated_graphAmbient ρ a b⟩)
        (T₀ := parameterSpace (k := k) S) (G := graphAmbient ρ a b) rfl rfl (heq_of_eq hκ)
    (q' := graphLattice ρ a b) (q := graphLattice ρ a b) HEq.rfl
    (M' := (graphLift ρ a b).obj A) (M := (graphLift ρ a b).obj A) HEq.rfl A ⟨e⟩

variable {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hB : haveI := (smoothSeparated_latticeAmbient ρ a).1; IsHolonomicDModule B)

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hLA hB in
/-- The lift times a holonomic module is holonomic if the lift is. -/
theorem isHolonomicDModule_graphLift_externalProduct :
    haveI := (graphPairs ρ a b).property.1
    IsHolonomicDModule (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B) := by
  have := smooth_graphAmbient ρ a b
  have := (smoothSeparated_latticeAmbient ρ a).1
  have := (graphPairs ρ a b).property.1
  have : Smooth (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_fst]; infer_instance
  have : Smooth (prod.snd : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]; infer_instance
  rw [externalProduct_obj_obj]
  exact isHolonomicDModule_pairModule _ _ hLA hB

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The lift times a module vanishes off the pairs over the locus of graphs. -/
theorem isZeroOn_graphLift_externalProduct :
    IsZeroOn (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B)
      ((prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ
        (graphLocus ρ a b).compl) := by
  have := smooth_graphAmbient ρ a b
  have : Smooth (graphAmbient ρ a b ⨯ ρ.latticeAmbient a k).hom := (graphPairs ρ a b).property.1
  rw [externalProduct_obj_obj]
  refine isZeroOn_tensor _ _ fun z hz => .inl ?_
  exact subsingleton_stalk_transferPullback _ _ (subsingleton_stalk_of_isZeroOn _
    (isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b A)) hz)

include I hS hx hA hLA hW hrange hover hB in
/-- **The lift times a module on the pairs over a point of a chart of the locus.** -/
theorem nonempty_shriekPullback_point_pairs_iso :
    haveI := (smoothSeparated_prod (smoothSeparated_graphAmbient ρ a b)
      (smoothSeparated_latticeAmbient ρ a)).1
    haveI := (smoothSeparated_familySource ρ S a).1
    haveI := (smoothSeparated_familySource ρ S a).2.2
    Nonempty ((shriekPullback (prod.lift (familyParameter ρ S a ≫ x)
        (ρ.ambientProjection a S))).obj ((singleFunctor _ 0).obj
          (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B)) ≅
      (singleFunctor _ 0).obj (transferPullback
        (prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S) ≫
          prod.map (graphLattice ρ a b) (𝟙 _))
        (((externalProduct _ _).obj A).obj B))) := by
  have := smooth_graphAmbient ρ a b
  have := (smoothSeparated_latticeAmbient ρ a).1
  have := (graphPairs ρ a b).property.1
  have hMB := isHolonomicDModule_graphLift_externalProduct ρ hLA hB
  have := hS.1
  have := hS.2.2
  have := (smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)).1
  have := (smoothSeparated_prod hS (smoothSeparated_latticeAmbient ρ a)).2.2
  obtain ⟨e⟩ := nonempty_shriekPullback_point_graphLift_iso I ρ hS x V hx hA hLA W hW hrange hover
  obtain ⟨c⟩ := nonempty_shriekPullback_prod_map_externalProduct_iso x B e
  exact nonempty_shriekPullback_pairPoint_iso P ρ (smoothSeparated_graphAmbient ρ a b)
    (smoothSeparated_latticeAmbient ρ b) x (graphLattice ρ a b) hS hMB c

variable (O : (graphPairs ρ a b).obj.left.Opens)
  (hO : O = (prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ V)
  (γ : familyVariety ρ S a ⟶ restrictOpen (graphPairs ρ a b) O)
  [IsClosedImmersion (toSchemeHom γ)]
  (hγ : γ ≫ openInclusion (graphPairs ρ a b) O =
    ObjectProperty.homMk (prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S)))

include I hS hx hA hLA hW hrange hover hB hO hγ in
/-- **The twisted exterior product on a chart.** Over the pairs of an open it is the direct image
from the pairs over the point of the inverse image of `A ⊠ B` by lattice and projection. -/
theorem nonempty_pull_externalProduct_iso_chart :
    haveI := (graphPairs ρ a b).property.1
    haveI := (familyVariety ρ S a).property.1
    haveI := (familyVariety ρ S a).property.2.2
    Nonempty ((shriekPullback (openInclusion (graphPairs ρ a b) O).hom).obj
        ((singleFunctor _ 0).obj (((externalProduct _ _).obj ((graphLift ρ a b).obj A)).obj B)) ≅
      (directImage γ.hom).obj ((singleFunctor _ 0).obj (transferPullback
        (prod.lift (familyParameter ρ S a ≫ x) (ρ.ambientProjection a S) ≫
          prod.map (graphLattice ρ a b) (𝟙 _))
        (((externalProduct _ _).obj A).obj B)))) := by
  have := smooth_graphAmbient ρ a b
  have := (smoothSeparated_latticeAmbient ρ a).1
  have := (graphPairs ρ a b).property.1
  have := (familyVariety ρ S a).property.1
  have := (familyVariety ρ S a).property.2.2
  have hxV : Set.range x.left ⊆ (V : Set (graphAmbient ρ a b).left) := by simpa using hx
  obtain ⟨c⟩ := nonempty_shriekPullback_single_of_heq (T := familyVariety ρ S a)
    (T₀ := familySource ρ S a) (Z := graphPairs ρ a b)
    (G := graphAmbient ρ a b ⨯ ρ.latticeAmbient a k) rfl rfl
    (heq_of_eq (congrArg (fun f : familyVariety ρ S a ⟶ graphPairs ρ a b => f.hom) hγ)) HEq.rfl
    HEq.rfl (nonempty_shriekPullback_point_pairs_iso I ρ hS x V hx hA hLA W hW hrange hover hB)
  refine nonempty_pull_iso_directImage_of_support (Z := graphPairs ρ a b) I O γ
    (isHolonomicDModule_graphLift_externalProduct ρ hLA hB)
    ((prod.fst : graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ
      (graphLocus ρ a b).compl) (fun p => ?_) (isZeroOn_graphLift_externalProduct ρ) c
  refine (em _).symm.imp id fun hp => mem_range_pairPoint ρ x V hxV O hO γ hγ ?_
  exact hrange _ (show O.ι p ∈ _ from hO.le p.2) hp

end SatakePackage.LanglandsSatake
