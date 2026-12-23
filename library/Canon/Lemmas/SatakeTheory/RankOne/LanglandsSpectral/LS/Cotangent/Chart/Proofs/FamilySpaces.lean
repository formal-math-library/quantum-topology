import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.TorsorClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilyEdges
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Atlas.ChartMap.Proofs.ChartTransports

/-!
# Classified families with a prescribed point

Maps from the nerve of a category over algebras to the local systems on a curve go by sections at
the classical points to maps into the classifying prestack, by a weak equivalence that is strictly
natural in the category and, for compatible transports, in the curve.  So a family of torsors has
a classifying map with prescribed point and class at one object, and two such maps, one restricted
to a smaller curve and one to the category along a functor, are joined by a homotopy over the base
that is constant at that object as soon as the classes there agree.

## Main definitions

* `LanglandsSpectral.FamilySpace`, `LanglandsSpectral.ValueSpace`: the two spaces of maps.
* `LanglandsSpectral.sectionsAt`: the sections.

## Main results

* `LanglandsSpectral.exists_family_over_point`
* `LanglandsSpectral.exists_edge_over_point`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mappingFibration LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open InfinityCat.LeftLocalization SSet.ArrowRetraction
open HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat (hoMap hoVertex edgeHom)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- A category with one object and one morphism. -/
abbrev OnePoint : Type (u + 1) :=
  ULiftHom.{u} (ULift.{u + 1} (Discrete PUnit.{1}))

/-- The functor at an object. -/
abbrev atObject {C : Type (u + 1)} [Category.{u} C] (b : C) : OnePoint.{u} ⥤ C :=
  (Functor.const OnePoint.{u}).obj b

instance mono_nerveMap_atObject {C : Type (u + 1)} [Category.{u} C] (b : C) :
    Mono (nerveMap (atObject b)) := by
  have hobj : ∀ a a' : OnePoint.{u}, a = a' := fun a a' => by
    obtain ⟨⟨⟩⟩ := a
    obtain ⟨⟨⟩⟩ := a'
    rfl
  have hhom : ∀ {a a' : OnePoint.{u}} (f f' : a ⟶ a'), f = f' := fun f f' =>
    ULift.ext _ _ (Subsingleton.elim _ _)
  have : ∀ n, Mono ((nerveMap (atObject b)).app n) := fun n =>
    (mono_iff_injective _).2 fun x y _ =>
      CategoryTheory.Functor.ext (fun _ => hobj _ _) fun _ _ _ => hhom _ _
  exact NatTrans.mono_of_mono_app _

/-- Functors in the two variables commute on nerves. -/
theorem nerveMap_prod_comm {C C' D D' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
    [Category.{u} D] [Category.{u} D'] (G : C' ⥤ C) (J : D' ⥤ D) :
    nerveMap (G.prod (𝟭 D')) ≫ nerveMap ((𝟭 C).prod J) =
      nerveMap ((𝟭 C').prod J) ≫ nerveMap (G.prod (𝟭 D)) :=
  rfl

/-- Functors in the first variable compose on nerves. -/
theorem nerveMap_prod_comp {C C' C'' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
    [Category.{u} C''] (G : C' ⥤ C) (G' : C'' ⥤ C') (G'' : C'' ⥤ C) (D : Type (u + 1))
    [Category.{u} D] (h : G' ⋙ G = G'') :
    nerveMap (G'.prod (𝟭 D)) ≫ nerveMap (G.prod (𝟭 D)) = nerveMap (G''.prod (𝟭 D)) := by
  subst h
  rfl

variable {k : Type u} [Field k] {C C' : Type (u + 1)} [Category.{u} C] [Category.{u} C']
  (U : Over (Spec (CommRingCat.of k))) (BG : Prestack k) (r : C ⥤ CommAlgCat.{u} k)

/-- The maps over the base from a category over algebras to local systems. -/
abbrev FamilySpace : SSet.{u + 1} :=
  mapOver (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) (localSystems U BG).obj.hom

/-- The maps over the base from the pairs with classical points to the classifying prestack. -/
abbrev ValueSpace : SSet.{u + 1} :=
  mapOver (nerveMap (familyValues r (ReductionPoint.forget U)) ≫
    animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom

variable (ρ : arrowTriples (schemeDeRham U).obj.hom (𝟙 _) ⟶ (schemeDeRham U).obj.left)
  (hρ : ρ ≫ (schemeDeRham U).obj.hom = arrowTriples.hom (schemeDeRham U).obj.hom (𝟙 _))

/-- The sections at the classical points. -/
abbrev sectionsAt : FamilySpace U BG r ⟶ ValueSpace U BG r :=
  familySections r (ReductionPoint.forget U) BG.obj ρ hρ (LanglandsStatement.classicalPointsMap U)

instance kanComplex_familySpace : SSet.KanComplex (FamilySpace U BG r) :=
  have := animatedAlgebras.quasicategory k
  (localSystems U BG).property.kanComplex_mapOver _

instance kanComplex_valueSpace : SSet.KanComplex (ValueSpace U BG r) :=
  BG.property.kanComplex_mapOver _

variable {r} {r' : C' ⥤ CommAlgCat.{u} k} (F : C' ⥤ C) (hF : F ⋙ r = r')

/-- Restriction along the index of families. -/
abbrev indexFamilies : FamilySpace U BG r ⟶ FamilySpace U BG r' :=
  mapOver.precomp (nerveMap F) (TorsorValues.nerveMap_index_comp F hF) _

/-- Restriction along the index of values. -/
abbrev indexValues : ValueSpace U BG r ⟶ ValueSpace U BG r' :=
  mapOver.precomp (nerveMap (F.prod (𝟭 _))) (nerveMap_prod_familyValues F hF) _

/-- The sections commute with restriction along the index. -/
theorem indexFamilies_sectionsAt :
    indexFamilies U BG F hF ≫ sectionsAt U BG r' ρ hρ =
      sectionsAt U BG r ρ hρ ≫ indexValues U BG F hF :=
  familySections_index BG.obj ρ hρ (LanglandsStatement.classicalPointsMap U) F hF

variable (r) {U} {U' : Over (Spec (CommRingCat.of k))} (j : U' ⟶ U)

/-- Restriction of families to a smaller curve. -/
abbrev restrictFamilies : FamilySpace U BG r ⟶ FamilySpace U' BG r :=
  mapOver.postcomp _ (mappingFibration.precomp (chartDeRhamMap j) BG.obj).left
    (Over.w (mappingFibration.precomp (chartDeRhamMap j) BG.obj))

/-- Restriction of values to a smaller curve. -/
abbrev restrictValues : ValueSpace U BG r ⟶ ValueSpace U' BG r :=
  mapOver.precomp (nerveMap ((𝟭 C).prod (ReductionPoint.map j)))
    (nerveMap_ends_familyValues (ReductionPoint.map j) rfl) _

variable {ρ' : arrowTriples (schemeDeRham U').obj.hom (𝟙 _) ⟶ (schemeDeRham U').obj.left}
  {hρ' : ρ' ≫ (schemeDeRham U').obj.hom = arrowTriples.hom (schemeDeRham U').obj.hom (𝟙 _)}
  (hρρ : ρ' ≫ (chartDeRhamMap j).left =
    arrowTriplesMap (chartDeRhamMap j).left (Over.w (chartDeRhamMap j)) (𝟙 _) ≫ ρ)

include hρρ in
/-- The sections commute with restriction to a smaller curve. -/
theorem restrictFamilies_sectionsAt :
    restrictFamilies BG r j ≫ sectionsAt U' BG r ρ' hρ' =
      sectionsAt U BG r ρ hρ ≫ restrictValues BG r j :=
  familySections_ends BG.obj ρ hρ (LanglandsStatement.classicalPointsMap U) (ReductionPoint.map j)
    rfl ρ' hρ'
    (LanglandsStatement.classicalPointsMap U') (chartDeRhamMap j) (classicalPointsMap_natural j) hρρ

variable {r'' : C' ⥤ CommAlgCat.{u} k}

/-- Restrictions along the index and to a smaller curve commute. -/
theorem restrictValues_indexValues (G : C' ⥤ C) (hG : G ⋙ r = r'') :
    restrictValues BG r j ≫ indexValues U' BG G hG =
      indexValues U BG G hG ≫ restrictValues BG r'' j :=
  (precomp_comp _ _ _ _ _).trans ((precomp_congr (nerveMap_prod_comm G (ReductionPoint.map j))
    _ _).trans (precomp_comp _ _ _ _ _).symm)

/-- Restrictions along composable functors of the index compose, on values. -/
theorem indexValues_indexValues {C'' : Type (u + 1)} [Category.{u} C''] (G : C' ⥤ C)
    (hG : G ⋙ r = r'') {r₂ : C'' ⥤ CommAlgCat.{u} k} (G' : C'' ⥤ C') (hG' : G' ⋙ r'' = r₂)
    (G'' : C'' ⥤ C) (hG'' : G'' ⋙ r = r₂) (h : G' ⋙ G = G'') :
    indexValues U BG G hG ≫ indexValues U BG G' hG' = indexValues U BG G'' hG'' :=
  (precomp_comp _ _ _ _ _).trans (precomp_congr
    (nerveMap_prod_comp G G' G'' (ReductionPoint U) h) _ _)

/-- Restrictions along composable functors of the index compose, on families. -/
theorem indexFamilies_indexFamilies {C'' : Type (u + 1)} [Category.{u} C''] (G : C' ⥤ C)
    (hG : G ⋙ r = r'') {r₂ : C'' ⥤ CommAlgCat.{u} k} (G' : C'' ⥤ C') (hG' : G' ⋙ r'' = r₂)
    (G'' : C'' ⥤ C) (hG'' : G'' ⋙ r = r₂) (h : G' ⋙ G = G'') :
    indexFamilies U BG G hG ≫ indexFamilies U BG G' hG' = indexFamilies U BG G'' hG'' :=
  (precomp_comp _ _ _ _ _).trans (precomp_congr (congrArg (fun E => nerveMap E) h) _ _)

/-- Restrictions along the index and to a smaller curve commute, on families. -/
theorem restrictFamilies_indexFamilies (G : C' ⥤ C) (hG : G ⋙ r = r'') :
    restrictFamilies BG r j ≫ indexFamilies U' BG G hG =
      indexFamilies U BG G hG ≫ restrictFamilies BG r'' j :=
  mapOver.postcomp_precomp (nerveMap G) _ _ _

/-- Equal morphisms with other names of their ends. -/
theorem exists_heq_hom {D : Type*} [Category D] {a b a' b' : D} (ha : a' = a) (hb : b' = b)
    (f : a ⟶ b) : ∃ f' : a' ⟶ b', HEq f' f := by
  subst ha hb
  exact ⟨f, HEq.rfl⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [CharZero k]
  [IsSeparated U.hom] [LocallyOfFiniteType U.hom]
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
  (hρc : constTriple (schemeDeRham U).obj.hom (𝟙 _) ≫ ρ =
    pullback.fst (schemeDeRham U).obj.hom (𝟙 _))

include hρc in
/-- The sections are a weak equivalence. -/
theorem isWeakEquivalence_sectionsAt : HigherCat.IsWeakEquivalence (sectionsAt U BG r ρ hρ) :=
  have := animatedAlgebras.quasicategory k
  isWeakEquivalence_familySections r _ BG.obj ρ hρ _ (isEquivalence_toAnimated k)
    (fun _ => inferInstance) (schemeDeRham U).property BG.property hρc
    fun _ => isLocalAlong_classicalPointsMap U (leftFibrations_hom BG.property)

variable {Φ : C × ReductionPoint U ⥤ LocallyTrivialTorsor k H}
  (hΦ : Φ ⋙ LocallyTrivialTorsor.forget k H = familyValues r (ReductionPoint.forget U))
  {b : C} {R : CommAlgCat.{u} k} (hb : atObject b ⋙ r = (Functor.const OnePoint.{u}).obj R)
  (hΦb : ((atObject b).prod (𝟭 _) ⋙ Φ) ⋙ LocallyTrivialTorsor.forget k H =
    familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U))

include hρc in
/-- **A family of torsors is classified with prescribed point and class at an object.** -/
theorem exists_family_over_point
    (y : (FamilySpace U BG ((Functor.const OnePoint.{u}).obj R)) _⦋0⦌)
    (c : hoVertex ((sectionsAt U BG _ ρ hρ).app _ y) ⟶
      hoVertex (TorsorValues.point ψ ((atObject b).prod (𝟭 _) ⋙ Φ) hΦb)) :
    ∃ g, (indexFamilies U BG (atObject b) hb).app _ g = y ∧
      ∃ d : hoVertex ((sectionsAt U BG r ρ hρ).app _ g) ⟶
          hoVertex (TorsorValues.point ψ Φ hΦ),
        HEq ((hoMap (indexValues U BG (atObject b) hb)).map d) c := by
  have := animatedAlgebras.quasicategory k
  have : Fibration (indexFamilies U BG (atObject b) hb) :=
    (localSystems U BG).property.fibration_precomp (nerveMap (atObject b))
      (TorsorValues.nerveMap_index_comp (atObject b) hb)
  have ht : (indexValues U BG (atObject b) hb).app _ (TorsorValues.point ψ Φ hΦ) =
      TorsorValues.point ψ ((atObject b).prod (𝟭 _) ⋙ Φ) hΦb :=
    TorsorValues.precomp_point ψ ((atObject b).prod (𝟭 (ReductionPoint U)))
      (D := familyValues r (ReductionPoint.forget U))
      (D' := familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U))
      (congrArg (fun E : OnePoint.{u} ⥤ _ => familyValues E (ReductionPoint.forget U)) hb :)
      Φ hΦ hΦb
  obtain ⟨c', hc'⟩ := exists_heq_hom rfl (congrArg hoVertex ht) c
  obtain ⟨g, hg, d, hd⟩ := exists_point_over_vertex (indexFamilies_sectionsAt U BG ρ hρ _ hb)
    (isWeakEquivalence_sectionsAt BG r ρ hρ hρc) (isWeakEquivalence_sectionsAt BG _ ρ hρ hρc)
    (TorsorValues.point ψ Φ hΦ) y c'
  refine ⟨g, hg, d, HEq.trans ?_ hc'⟩
  rw [← hd]
  exact (eqToHom_comp_heq _ _).symm

variable {Φ' : C' × ReductionPoint U' ⥤ LocallyTrivialTorsor k H}
  (hΦ' : Φ' ⋙ LocallyTrivialTorsor.forget k H = familyValues r' (ReductionPoint.forget U'))
  [IsSeparated U'.hom] [LocallyOfFiniteType U'.hom]
  (hρc' : constTriple (schemeDeRham U').obj.hom (𝟙 _) ≫ ρ' =
    pullback.fst (schemeDeRham U').obj.hom (𝟙 _))
  {L : C ⥤ C'} (hL : L ⋙ r' = r) {b' : C'}
  (hb' : atObject b' ⋙ r' = (Functor.const OnePoint.{u}).obj R)

omit [CharZero k] [IsSeparated U.hom] [LocallyOfFiniteType U.hom] [IsSeparated U'.hom]
    [LocallyOfFiniteType U'.hom] in
/-- The classes of two maps at an object, moved to the smaller curve and along the functor. -/
theorem heq_classes_over_point
    (hG : ((𝟭 C).prod (ReductionPoint.map j) ⋙ Φ) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues r (ReductionPoint.forget U'))
    (hT : (L.prod (𝟭 _) ⋙ Φ') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues r (ReductionPoint.forget U'))
    {t : (𝟭 C).prod (ReductionPoint.map j) ⋙ Φ ⟶ L.prod (𝟭 _) ⋙ Φ'}
    (ht : TorsorValues.IsOverId hG hT t) (hbL : atObject b ⋙ L = atObject b')
    (g : (FamilySpace U BG r) _⦋0⦌) (g' : (FamilySpace U' BG r') _⦋0⦌)
    {y' : (FamilySpace U' BG ((Functor.const OnePoint.{u}).obj R)) _⦋0⦌}
    (hP₁ : (indexFamilies U' BG (atObject b) hb).app _ ((restrictFamilies BG r j).app _ g) = y')
    (d : hoVertex ((sectionsAt U BG r ρ hρ).app _ g) ⟶ hoVertex (TorsorValues.point ψ Φ hΦ))
    (d' : hoVertex ((sectionsAt U' BG r' ρ' hρ').app _ g') ⟶
      hoVertex (TorsorValues.point ψ Φ' hΦ'))
    (hG₀ : ((atObject b).prod (𝟭 _) ⋙ (𝟭 C).prod (ReductionPoint.map j) ⋙ Φ) ⋙
        LocallyTrivialTorsor.forget k H =
      familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U'))
    (hT₀ : ((atObject b).prod (𝟭 _) ⋙ L.prod (𝟭 _) ⋙ Φ') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U'))
    (a₁ : hoVertex ((sectionsAt U' BG r ρ' hρ').app _ ((restrictFamilies BG r j).app _ g)) ⟶
      hoVertex (TorsorValues.point ψ _ hG))
    (a₂ : hoVertex ((sectionsAt U' BG r ρ' hρ').app _ ((indexFamilies U' BG L hL).app _ g')) ⟶
      hoVertex (TorsorValues.point ψ _ hT))
    (ha₁ : HEq a₁ ((hoMap (restrictValues BG r j)).map d))
    (ha₂ : HEq a₂ ((hoMap (indexValues U' BG L hL)).map d'))
    (s₁ : (sectionsAt U' BG r ρ' hρ').app _ ((restrictFamilies BG r j).app _ g) =
      (restrictValues BG r j).app _ ((sectionsAt U BG r ρ hρ).app _ g))
    (s₂ : (sectionsAt U' BG r ρ' hρ').app _ ((indexFamilies U' BG L hL).app _ g') =
      (indexValues U' BG L hL).app _ ((sectionsAt U' BG r' ρ' hρ').app _ g'))
    (t₁ : TorsorValues.point ψ _ hG =
      (restrictValues BG r j).app _ (TorsorValues.point ψ Φ hΦ))
    (t₂ : TorsorValues.point ψ _ hT =
      (indexValues U' BG L hL).app _ (TorsorValues.point ψ Φ' hΦ'))
    (hcomm : ∀ a : hoVertex ((sectionsAt U' BG _ ρ' hρ').app _ y') ⟶
        hoVertex (TorsorValues.point ψ _ hG₀),
      HEq a ((hoMap (restrictValues BG _ j)).map
        ((hoMap (indexValues U BG (atObject b) hb)).map d)) →
      HEq (a ≫ arrowClassOf ψ (ht.whiskerLeft ((atObject b).prod (𝟭 _)) hG₀ hT₀))
        ((hoMap (indexValues U' BG (atObject b') hb')).map d')) :
    HEq ((hoMap (indexValues U' BG (atObject b) hb)).map a₁ ≫
        (hoMap (indexValues U' BG (atObject b) hb)).map (arrowClassOf ψ ht))
      ((hoMap (indexValues U' BG (atObject b) hb)).map a₂) := by
  let Q := hoMap (indexValues U' BG (atObject b) hb)
  have e₁ : HEq (Q.map a₁) ((hoMap (restrictValues BG _ j)).map
      ((hoMap (indexValues U BG (atObject b) hb)).map d)) :=
    (map_heq_map_of_heq Q (congrArg hoVertex s₁) (congrArg hoVertex t₁) ha₁).trans
      (Functor.hcongr_hom (((hoMap_comp _ _).symm.trans (congrArg hoMap
        (restrictValues_indexValues BG r j (atObject b) hb))).trans (hoMap_comp _ _)) d)
  have e₂ : HEq (Q.map a₂) ((hoMap (indexValues U' BG (atObject b') hb')).map d') :=
    (map_heq_map_of_heq Q (congrArg hoVertex s₂) (congrArg hoVertex t₂) ha₂).trans
      (Functor.hcongr_hom ((hoMap_comp _ _).symm.trans (congrArg hoMap
        (indexValues_indexValues (U := U') BG r' L hL (atObject b) hb (atObject b') hb' hbL))) d')
  have r₁ : (indexValues U' BG (atObject b) hb).app _
      ((sectionsAt U' BG r ρ' hρ').app _ ((restrictFamilies BG r j).app _ g)) =
        (sectionsAt U' BG _ ρ' hρ').app _ y' :=
    (square_app_vertex (indexFamilies_sectionsAt U' BG ρ' hρ' _ hb) _).symm.trans
      (congrArg _ hP₁)
  have hidx : (atObject b).prod (𝟭 (ReductionPoint U')) ⋙
      familyValues r (ReductionPoint.forget U') = familyValues ((Functor.const OnePoint.{u}).obj R)
        (ReductionPoint.forget U') :=
    (congrArg (fun E : OnePoint.{u} ⥤ _ => familyValues E (ReductionPoint.forget U')) hb :)
  have r₂ : (indexValues U' BG (atObject b) hb).app _ (TorsorValues.point ψ _ hG) =
      TorsorValues.point ψ _ hG₀ :=
    TorsorValues.precomp_point ψ ((atObject b).prod (𝟭 _)) hidx _ hG hG₀
  have r₃ : (indexValues U' BG (atObject b) hb).app _ (TorsorValues.point ψ _ hT) =
      TorsorValues.point ψ _ hT₀ :=
    TorsorValues.precomp_point ψ ((atObject b).prod (𝟭 _)) hidx _ hT hT₀
  obtain ⟨a, ha⟩ := exists_heq_hom (congrArg hoVertex r₁.symm) (congrArg hoVertex r₂.symm)
    (Q.map a₁)
  refine HEq.trans ?_ ((hcomm a (ha.trans e₁)).trans e₂.symm)
  exact heq_comp (congrArg hoVertex r₁) (congrArg hoVertex r₂) (congrArg hoVertex r₃) ha.symm
    (map_arrowClassOf ψ ((atObject b).prod (𝟭 _))
      (D' := familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U'))
      (D := familyValues r (ReductionPoint.forget U'))
      hidx ht hG₀ hT₀)

omit [IsSeparated U.hom] [LocallyOfFiniteType U.hom] in
include hρρ hρc' in
/-- **Two classifying maps are joined over the base, constantly at an object**, when their classes
there agree. -/
theorem exists_edge_over_point
    (hG : ((𝟭 C).prod (ReductionPoint.map j) ⋙ Φ) ⋙ LocallyTrivialTorsor.forget k H =
      familyValues r (ReductionPoint.forget U'))
    (hT : (L.prod (𝟭 _) ⋙ Φ') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues r (ReductionPoint.forget U'))
    {t : (𝟭 C).prod (ReductionPoint.map j) ⋙ Φ ⟶ L.prod (𝟭 _) ⋙ Φ'}
    (ht : TorsorValues.IsOverId hG hT t)
    (hbL : atObject b ⋙ L = atObject b')
    (g : (FamilySpace U BG r) _⦋0⦌) (g' : (FamilySpace U' BG r') _⦋0⦌)
    {y : (FamilySpace U BG ((Functor.const OnePoint.{u}).obj R)) _⦋0⦌}
    {y' : (FamilySpace U' BG ((Functor.const OnePoint.{u}).obj R)) _⦋0⦌}
    (hg : (indexFamilies U BG (atObject b) hb).app _ g = y)
    (hg' : (indexFamilies U' BG (atObject b') hb').app _ g' = y')
    (hy : (restrictFamilies BG _ j).app _ y = y')
    (d : hoVertex ((sectionsAt U BG r ρ hρ).app _ g) ⟶ hoVertex (TorsorValues.point ψ Φ hΦ))
    (d' : hoVertex ((sectionsAt U' BG r' ρ' hρ').app _ g') ⟶
      hoVertex (TorsorValues.point ψ Φ' hΦ'))
    (hG₀ : ((atObject b).prod (𝟭 _) ⋙ (𝟭 C).prod (ReductionPoint.map j) ⋙ Φ) ⋙
        LocallyTrivialTorsor.forget k H =
      familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U'))
    (hT₀ : ((atObject b).prod (𝟭 _) ⋙ L.prod (𝟭 _) ⋙ Φ') ⋙ LocallyTrivialTorsor.forget k H =
      familyValues ((Functor.const OnePoint.{u}).obj R) (ReductionPoint.forget U'))
    (hcomm : ∀ a : hoVertex ((sectionsAt U' BG _ ρ' hρ').app _ y') ⟶
        hoVertex (TorsorValues.point ψ _ hG₀),
      HEq a ((hoMap (restrictValues BG _ j)).map
        ((hoMap (indexValues U BG (atObject b) hb)).map d)) →
      HEq (a ≫ arrowClassOf ψ (ht.whiskerLeft ((atObject b).prod (𝟭 _)) hG₀ hT₀))
        ((hoMap (indexValues U' BG (atObject b') hb')).map d')) :
    ∃ e : SSet.Edge ((restrictFamilies BG r j).app _ g) ((indexFamilies U' BG L hL).app _ g'),
      (indexFamilies U' BG (atObject b) hb).app _ e.edge =
        (FamilySpace U' BG ((Functor.const OnePoint.{u}).obj R)).σ 0 y' := by
  have := animatedAlgebras.quasicategory k
  have : Fibration (indexFamilies U' BG (atObject b) hb) :=
    (localSystems U' BG).property.fibration_precomp (nerveMap (atObject b))
      (TorsorValues.nerveMap_index_comp (atObject b) hb)
  -- the images at the object
  have hP₁ : (indexFamilies U' BG (atObject b) hb).app _ ((restrictFamilies BG r j).app _ g) =
      y' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (restrictFamilies_indexFamilies BG r j (atObject b) hb) _) g).trans
        ((congrArg ((restrictFamilies BG _ j).app _) hg).trans hy)
  have hP₂ : (indexFamilies U' BG (atObject b) hb).app _ ((indexFamilies U' BG L hL).app _ g') =
      y' :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (indexFamilies_indexFamilies (U := U') BG r' L hL (atObject b) hb (atObject b') hb' hbL) _)
        g').trans hg'
  -- the ends of the classes
  have s₁ := square_app_vertex (restrictFamilies_sectionsAt BG r ρ hρ j hρρ (hρ' := hρ')) g
  have s₂ := square_app_vertex (indexFamilies_sectionsAt U' BG ρ' hρ' L hL) g'
  have t₁ : TorsorValues.point ψ _ hG =
      (restrictValues BG r j).app _ (TorsorValues.point ψ Φ hΦ) :=
    (TorsorValues.precomp_point ψ ((𝟭 C).prod (ReductionPoint.map j)) rfl Φ hΦ hG).symm
  have t₂ : TorsorValues.point ψ _ hT =
      (indexValues U' BG L hL).app _ (TorsorValues.point ψ Φ' hΦ') :=
    (TorsorValues.precomp_point ψ (L.prod (𝟭 (ReductionPoint U')))
      (D := familyValues r' (ReductionPoint.forget U'))
      (D' := familyValues r (ReductionPoint.forget U'))
      (congrArg (fun E : C ⥤ _ => familyValues E (ReductionPoint.forget U')) hL :) Φ' hΦ'
      hT).symm
  obtain ⟨a₁, ha₁⟩ := exists_heq_hom (congrArg hoVertex s₁) (congrArg hoVertex t₁)
    ((hoMap (restrictValues BG r j)).map d)
  obtain ⟨a₂, ha₂⟩ := exists_heq_hom (congrArg hoVertex s₂) (congrArg hoVertex t₂)
    ((hoMap (indexValues U' BG L hL)).map d')
  obtain ⟨e, he⟩ := exists_edge_of_classes
    (indexFamilies_sectionsAt U' BG ρ' hρ' (atObject b) hb)
    (isWeakEquivalence_sectionsAt BG r ρ' hρ' hρc')
    (isWeakEquivalence_sectionsAt BG _ ρ' hρ' hρc') (hP₁.trans hP₂.symm) a₁ a₂
    (arrowClassOf ψ ht) (heq_classes_over_point BG r ρ hρ j ψ hΦ hb hΦ' hL hb' hG hT ht hbL g g'
      hP₁ d d' hG₀ hT₀ a₁ a₂ ha₁ ha₂ s₁ s₂ t₁ t₂ hcomm)
  exact ⟨e, he.trans (congrArg _ hP₁)⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
