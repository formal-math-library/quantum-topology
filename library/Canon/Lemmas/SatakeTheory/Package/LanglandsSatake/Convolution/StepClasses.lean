import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Convolution.PointClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepKappa
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepPointProducts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethExternal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PartRetractionClass
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapUnits

/-!
# The classes of the step

The graph of the unit of the jets has a nonzero class in the functions of the graphs of one step,
in the middle dimension.  A class whose composite with some class out of the functions does not
vanish kills, multiplied by the identities, no endomorphism of a Satake module on the bottom
window.

## Main results

* `LanglandsSatake.exists_stepPointClass`
* `LanglandsSatake.injective_comp_of_fullSubcategory`
* `LanglandsSatake.injective_comp_stepPointClass`, `LanglandsSatake.exists_stepKappa_injective`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Faithful

attribute [local instance] SheafOfModules.hasExt LanglandsSatake.smooth_rationalPoint

variable {k : Type u} [Field k] [CharZero k]

/-- A map that composes every class out of the functions to zero is zero on the total pushforward
to the point. -/
theorem totalPointPushforward_map_eq_zero {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    [QuasiCompact Z.hom] {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)} (f : M ⟶ N)
    (hz : ∀ (l : ℕ) (z : Ext (structureModule Z) M l),
      z.comp (Ext.mk₀ f) (add_zero l) = 0) :
    (totalPointPushforward Z).map f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => (classesEquiv Z N).injective ?_)
  rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, classesEquiv_map]
  exact DFinsupp.ext fun l => (DirectSum.lmap_apply _ _ _).trans (hz l _)

/-- A rational point in the part of dimension `d` has a nonzero class in the functions, in degree
`d`. -/
theorem exists_class_pushforward_point_ne_zero [IsAlgClosed k]
    {V : Over (Spec (CommRingCat.of k))} [Smooth V.hom]
    (g : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ V) [IsClosedImmersion g.left]
    (d : ℕ) (hg : Set.range g.left ⊆ (dimensionLocus V d : Set V.left)) :
    ∃ w : Ext (structureModule V) ((pushforwardDModule g).obj
        (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))))) d,
      w ≠ 0 := zeta% clean% by
  let T₀ : Over (Spec (CommRingCat.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have : Smooth (pointMap V).left := inferInstanceAs (Smooth V.hom)
  have : IsClosedImmersion (𝟙 T₀ : T₀ ⟶ T₀).left :=
    inferInstanceAs (IsClosedImmersion (𝟙 T₀.left))
  have := preservesFiniteLimits_transferPullback (pointMap V)
  have := preservesFiniteColimits_transferPullback (pointMap V)
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion g
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (𝟙 T₀)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (𝟙 T₀)
  obtain ⟨τ, -, -, hτ⟩ := exists_retractionClass_of_part g (pointMap V) (𝟙 T₀) d
    (point_hom_ext _ _) (Semipurity.isClosed_dimensionLocus d) hg
    (smoothOfRelativeDimension_dimensionLocus V d)
  obtain ⟨i⟩ := nonempty_pushforwardDModule_id_iso T₀
  let O := structureModule T₀
  let v : structureModule V ≅
      (modulePullback (pointMap V)).obj ((pushforwardDModule (𝟙 T₀)).obj O) :=
    (transferPullbackEvalIso (pointMap V)).symm ≪≫
      (modulePullback (pointMap V)).mapIso (i.app O).symm
  refine ⟨(Ext.mk₀ v.hom).comp (τ O) (zero_add _), fun h => ?_⟩
  have hτ0 : τ O = 0 := by
    have h' := congrArg (fun z => (Ext.mk₀ v.inv).comp z (zero_add _)) h
    simpa [Ext.mk₀_comp_mk₀_assoc] using h'
  have h1 := (hτ ((pushforwardDModule (𝟙 T₀)).obj O) O 0 _ (zero_add _)).1
    (a₁ := Ext.mk₀ (𝟙 _))
    (a₂ := 0) (by simp only [hτ0, Ext.comp_zero])
  have h2 : 𝟙 O = 0 := by
    have h3 := (Ext.mk₀_bijective _ _).1 (h1.trans (Ext.mk₀_zero _ _).symm)
    have h4 := congrArg (fun f => i.inv.app O ≫ f ≫ i.hom.app O) h3
    simpa using h4
  obtain ⟨n, hn⟩ : ∃ n, dimensionLocus T₀ n ≠ ⊥ := by
    have p : T₀.left := (⊥ : PrimeSpectrum k)
    obtain ⟨n, hn⟩ := exists_mem_dimensionLocus (X := T₀) p
    exact ⟨n, fun h => (h ▸ hn : p ∈ (⊥ : T₀.left.Opens))⟩
  refine not_isZero_structureModuleOfDim hn ((IsZero.iff_id_eq_zero _).2 ?_)
  rw [← sectionsSupportedInι_retraction_self n,
    ← Category.id_comp (structureModuleRetraction T₀ n), h2]
  simp

end Faithful

section Detection

universe t w w₁ w₂ w₃ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

variable {C : Type u₀} [Category.{v₀} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂]

/-- Classes that detect the endomorphisms of an object detect those of its image under an
equivalence. -/
theorem eq_zero_of_classes_equivalence (F : C ⥤ C₂) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.IsEquivalence] {O A : C} {O' Y : C₂} (o : F.obj O ≅ O')
    (e : F.obj A ≅ Y)
    (h : ∀ f : A ⟶ A,
      (∀ (l : ℕ) (z : Ext.{w} O A l), z.comp (Ext.mk₀ f) (add_zero l) = 0) → f = 0)
    (φ : Y ⟶ Y) (hφ : ∀ (l : ℕ) (y : Ext.{w₂} O' Y l), y.comp (Ext.mk₀ φ) (add_zero l) = 0) :
    φ = 0 := by
  obtain ⟨f, hf⟩ := F.map_surjective (e.hom ≫ φ ≫ e.inv)
  have hf0 : f = 0 := h f fun l z => by
    refine (bijective_comp_mapExactFunctor F o.inv e.hom l).1
      (a₁ := z.comp (Ext.mk₀ f) (add_zero l)) (a₂ := 0) ?_
    have h := hφ l ((Ext.mk₀ o.inv).comp
      ((z.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero l)) (zero_add l))
    simp only [Ext.mapExactFunctor_zero, Ext.zero_comp, Ext.comp_zero]
    refine Eq.trans ?_ h
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hf,
      Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h0 : e.hom ≫ φ ≫ e.inv = 0 := by rw [← hf, hf0, F.map_zero]
  exact (cancel_mono e.inv).1 ((cancel_epi e.hom).1 (by simpa using h0))

variable [EnoughInjectives C₂] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁]
  [EnoughInjectives C₁] {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w₃} D]
  {k : Type t} [Field k] [Linear k C₁] [Linear k C₂] [Linear k D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k]

/-- **A class with a nonzero composite kills no endomorphism**, multiplied by the identities of the
value of a functor that is an equivalence on a full subcategory. -/
theorem injective_comp_of_fullSubcategory (Q : C ⥤ C₂) [Q.Additive] [PreservesFiniteLimits Q]
    [PreservesFiniteColimits Q] [Q.IsEquivalence] {Z : ObjectProperty C} {L : C ⥤ C₂}
    (l : Nonempty (Z.ι ⋙ L ≅ Z.ι ⋙ Q)) {O : C} (A : Z.FullSubcategory) {U X X' : C₁} {V : C₂}
    (o : Q.obj O ≅ V) {p : ℕ} (a : Ext.{w₁} X X' p)
    (hb : ∃ (i r : ℕ) (b : Ext.{w₁} U X i) (h : i + p = r), b.comp a h ≠ 0)
    (hK : ∀ Y, Nonempty (Q.obj A.obj ≅ Y) → ∀ n,
      Function.Injective (ExtExternal.product (k := k) B X' V Y U n))
    (h : ∀ f : A.obj ⟶ A.obj,
      (∀ (l : ℕ) (z : Ext.{w} O A.obj l), z.comp (Ext.mk₀ f) (add_zero l) = 0) → f = 0)
    {_ : (B.flip.obj (L.obj A.obj)).Additive} {_ : PreservesFiniteLimits (B.flip.obj (L.obj A.obj))}
    {_ : PreservesFiniteColimits (B.flip.obj (L.obj A.obj))} :
    Function.Injective fun f : A.obj ⟶ A.obj =>
      (Ext.mk₀ ((B.obj X).map (L.map f))).comp (a.mapExactFunctor (B.flip.obj (L.obj A.obj)))
        (zero_add p) := by
  obtain ⟨l⟩ := l
  obtain ⟨i, r, b, hir, hb⟩ := hb
  let e : Q.obj A.obj ≅ L.obj A.obj := (l.app A).symm
  have hL : ∀ f : A.obj ⟶ A.obj, L.map f = e.inv ≫ Q.map f ≫ e.hom := fun f => by
    have h := l.hom.naturality (X := A) (Y := A) (ObjectProperty.homMk f)
    exact ((l.app A).eq_comp_inv.2 h).trans (Category.assoc _ _ _)
  refine (injective_comp_mapExactFunctor_flip (k := k) B a b hir hb (hK _ ⟨e⟩)
    (eq_zero_of_classes_equivalence Q o e h)).comp fun f g h => ?_
  rw [hL, hL] at h
  exact Q.map_injective ((cancel_mono e.hom).1 ((cancel_epi e.inv).1 h))

end Detection

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient LanglandsSatake.smooth_rationalPoint
  smooth_graphAmbient_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (c : ℕ)

/-- **The class of the graph of the unit in the graphs of one step**, in the middle dimension. -/
theorem exists_stepPointClass :
    ∃ w : Ext (structureModule (graphAmbient ρ c (c + 1)))
        ((pushforwardDModule (stepBasePoint ρ c)).obj
          (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))))
        (stepDimension ρ c + stepCodimension ρ c), w ≠ 0 := by
  have : IsClosedImmersion (jetEmbedding ρ c 1).left := isClosedImmersion_jetEmbedding ρ c 1
  have : IsClosedImmersion (jetUnitPoint (k := k) (H := H) c).left :=
    isClosedImmersion_jetUnitPoint c
  have : IsClosedImmersion (stepBasePoint ρ c).left :=
    inferInstanceAs (IsClosedImmersion ((jetUnitPoint c).left ≫ (jetEmbedding ρ c 1).left))
  refine exists_class_pushforward_point_ne_zero (stepBasePoint ρ c) _ ?_
  rintro _ ⟨y, rfl⟩
  rw [stepDimension_add_stepCodimension]
  exact mem_dimensionLocus_graphAmbient ρ c (c + 1) _ fun j =>
    mem_dimensionLocus_jetEmbedding ρ c 1 j _

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The functions at the graph of the unit are quasi-coherent. -/
theorem isQuasicoherentDModule_stepPointModule :
    isQuasicoherentDModule (graphAmbient ρ c (c + 1)) (stepPointModule ρ c) := by
  let T : SmoothVariety k := ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))),
    LanglandsSatake.smooth_rationalPoint, inferInstanceAs (IsSeparated (Spec.map _)),
    inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : T ⟶ graphVariety ρ c (c + 1) := ObjectProperty.homMk (stepBasePoint ρ c)
  have : IsClosedImmersion (jetEmbedding ρ c 1).left := isClosedImmersion_jetEmbedding ρ c 1
  have : IsClosedImmersion (jetUnitPoint (k := k) (H := H) c).left :=
    isClosedImmersion_jetUnitPoint c
  have : IsClosedImmersion (toSchemeHom i) :=
    inferInstanceAs (IsClosedImmersion ((jetUnitPoint c).left ≫ (jetEmbedding ρ c 1).left))
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  exact (isHolonomicDModule_pushforward i
    (isHolonomicDModule_structureModule (X := T.obj))).isQuasicoherent

include hG in
/-- A class into the point with a nonzero composite kills no endomorphism, multiplied by a functor
that agrees with the inverse image on the modules of the window. -/
theorem injective_comp_stepClass
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1)))} {p : ℕ}
    (a : Ext M (stepPointModule ρ c) p)
    (hb : ∃ (i r : ℕ) (b : Ext (structureModule (graphAmbient ρ c (c + 1))) M i) (h : i + p = r),
      b.comp a h ≠ 0)
    {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 c))}
    (l : Nonempty ((windowModules ρ P 0 c).ι ⋙ L ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c)))
    (A : (windowModules ρ P 0 c).FullSubcategory) :
    Function.Injective fun f : A.obj ⟶ A.obj =>
      (Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj M).map
        (L.map f))).comp (a.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
          (graphAmbient ρ 0 c)).flip.obj (L.obj A.obj))) (zero_add p) := by
  have := isIso_graphLattice_zero ρ c
  have := smooth_graphLattice ρ 0 c
  have : IsIso (graphLattice ρ 0 c).left := isIso_over_left (graphLattice ρ 0 c)
  have := quasiCompact_graphAmbient ρ c (c + 1)
  have := isSeparated_graphAmbient ρ c (c + 1)
  have := quasiCompact_graphAmbient ρ 0 c
  have := isSeparated_graphAmbient ρ 0 c
  have := isEquivalence_modulePullback_of_isIso (graphLattice ρ 0 c)
  have := (exact_modulePullback_graphLattice_zero ρ c).2.1
  have := (exact_modulePullback_graphLattice_zero ρ c).2.2
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (graphAmbient ρ c (c + 1)))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (graphAmbient ρ 0 c))
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient c k))
  have hA := A.property.1
  exact injective_comp_of_fullSubcategory (k := k)
    (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
    (modulePullback (graphLattice ρ 0 c)) l A (transferPullbackEvalIso (graphLattice ρ 0 c)) a hb
    (fun Y ⟨e⟩ n => (bijective_product_externalProduct (isQuasicoherentDModule_stepPointModule ρ c)
      ((isQuasicoherentDModule _).prop_of_iso e (isHolonomicDModule_transferPullback
        (graphLattice ρ 0 c) hA.1).isQuasicoherent) n).1)
    fun f hf => eq_zero_of_totalPointPushforward_map hG P ρ c hA hA f
      (totalPointPushforward_map_eq_zero f hf)

include hG in
/-- **A nonzero class of the point kills no endomorphism**, multiplied by the inverse image. -/
theorem injective_comp_stepPointClass {d : ℕ}
    {w : Ext (structureModule (graphAmbient ρ c (c + 1))) (stepPointModule ρ c) d} (hw : w ≠ 0)
    (A : (windowModules ρ P 0 c).FullSubcategory) :
    Function.Injective fun f : A.obj ⟶ A.obj =>
      (Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (structureModule (graphAmbient ρ c (c + 1)))).map
          ((modulePullback (graphLattice ρ 0 c)).map f))).comp
        (w.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
          (graphAmbient ρ 0 c)).flip.obj ((modulePullback (graphLattice ρ 0 c)).obj A.obj)))
        (zero_add d) :=
  injective_comp_stepClass ρ c hG P w ⟨0, d, Ext.mk₀ (𝟙 _), zero_add d, by rwa [Ext.mk₀_id_comp]⟩
    ⟨Iso.refl _⟩ A

include hG P in
/-- The lift of delta at the window `(c, c + 1)` is the functions of the jets. -/
theorem nonempty_stepDeltaModule_iso [Smooth (affineJetScheme k H (2 * c)).hom] :
    Nonempty (stepDeltaModule ρ c ≅ (pushforwardDModule (jetEmbedding ρ c 1)).obj
      (structureModule (affineJetScheme k H (2 * c)))) :=
  nonempty_graphLift_delta_iso hG P ρ c 1

include hG P in
/-- **The restriction of the jets to their unit kills no endomorphism**, multiplied by the lifts
of the modules of the window. -/
theorem exists_stepKappa_injective :
    ∃ κ : Ext (stepDeltaModule ρ c) (stepPointModule ρ c) (jetsDimension k H (2 * c)),
      ∀ A : (windowModules ρ P 0 c).FullSubcategory,
        Function.Injective fun f : A.obj ⟶ A.obj =>
        (Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          (stepDeltaModule ρ c)).map ((graphLift ρ 0 c).map f))).comp
          (κ.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
            (graphAmbient ρ 0 c)).flip.obj ((graphLift ρ 0 c).obj A.obj)))
          (zero_add (jetsDimension k H (2 * c))) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k (JetAlgebra k H (2 * c)) := JetAlgebra.smooth k H (2 * c)
  have : Smooth (affineJetScheme k H (2 * c)).hom :=
    haveI := smoothOfRelativeDimension_jets hG (2 * c)
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * c)) _
  exact (nonempty_stepDeltaModule_iso ρ c hG P).elim fun e =>
    (exists_stepKappa hG ρ c e).imp fun κ hκ A => injective_comp_stepClass ρ c hG P κ hκ
      (nonempty_graphLift_zero_iso ρ c (windowModules ρ P 0 c) fun _ h => h.2.1.isZeroOn_compl) A

end SatakePackage.LanglandsSatake

end
