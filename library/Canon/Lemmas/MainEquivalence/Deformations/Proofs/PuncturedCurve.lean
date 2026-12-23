import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FactorCofibres
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Graph
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CrystalOfPoint
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenSquare

/-!
# Crystals without fibre at points of a curve

Let `W` be a nonempty affine open part of a smooth projective curve.  Its complement consists of
finitely many points.  There is a crystal `P` on the curve, with a map from the unit, without fibre
at these points.  So it is a direct image from `W`: maps to a product with an inverse image of `P`
are seen over `W`.  A map from a sheaf `K` to a sheaf `N` factors through the product of `K` with
such an inverse image if the fibres of `K` over the points have no maps to those of `N`.

## Main results

* `SatakeTheory.MainEquivalence.map_injective_of_isZero`: direct images from the complement.
* `SatakeTheory.MainEquivalence.map_injective_of_forall_isZero`: the complement of an affine open part
  of a scheme.
* `SatakeTheory.MainEquivalence.exists_points_cofibre`: finitely many points of a scheme.
* `SatakeTheory.MainEquivalence.exists_curve_cofibre`: curves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsSpectral Limits
  Functor.LaxMonoidal DerivedGeometry.Prestack MonoidalCategory SatakeTheory.CoarseFunctor
  LanglandsSpectral.RankOne Pretriangulated LanglandsTheory Opposite Simplicial
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham)

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k]

section Crystals

variable {X Z : Over (Spec (CommRingCat.of k))}

/-- A crystal is zero if its inverse images on immersed parts that cover are zero. -/
theorem isZero_of_forall_exists_isImmersion [LocallyOfFiniteType X.hom]
    {K : qcohHo.obj (op ((schemeDeRham k).obj X))}
    (h : ∀ y : X.left, ∃ (Z : Over (Spec (CommRingCat.of k))) (i : Z ⟶ X), IsImmersion i.left ∧
      y ∈ Set.range i.left ∧ IsZero ((sheafPullback ((schemeDeRham k).map i)).obj K)) :
    IsZero K := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) = K :=
    SSet.Truncated.HomotopyCategory.mk_surjective K
  refine isZero_of_forall_fieldBound _ fun m R p hp hR n _ => ?_
  obtain ⟨y, hy⟩ := nonempty_pointRange hR hp
  obtain ⟨Z, i, _, hi, hK⟩ := h y
  obtain ⟨z, rfl⟩ := exists_dgPoint_over_of_mem_range i hR hp hy hi
  exact forall_homologyVanishes_of_isZero_sheafPullback ((schemeDeRham k).map i) F hK z n

/-- A crystal pushed forward from a closed part is zero on the parts that do not meet it. -/
theorem isZero_of_disjoint_range (hX : IsSeparatedFiniteType X) {i : Z ⟶ X}
    [IsClosedImmersion i.left] {M : qcohHo.obj (op ((schemeDeRham k).obj Z))}
    {N : qcohHo.obj (op ((schemeDeRham k).obj X))}
    {η : M ⟶ (sheafPullback ((schemeDeRham k).map i)).obj N}
    (hη : (sheafPullback ((schemeDeRham k).map i)).IsUniversalArrowTo η)
    {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom] {f : Y ⟶ X}
    (hf : Disjoint (Set.range f.left) (Set.range i.left)) :
    IsZero ((sheafPullback ((schemeDeRham k).map f)).obj N) := by
  have := hX.2.1
  have h := vanishesOff_sheafPullback f (vanishesOff_image_of_isProper i hX
    isOpen_univ.isLocallyClosed (fun R p hp hR hT => ((nonempty_pointRange hR hp).ne_empty
      (Set.subset_empty_iff.1 (hT.trans_eq Set.compl_univ))).elim) hη)
  refine isZero_of_forall_fieldBound _ fun m R p hp hR n _ => h R p hp hR ?_ n
  rintro w - ⟨v, -, hv⟩
  exact Set.disjoint_left.1 hf ⟨w, rfl⟩ ⟨v, hv⟩

end Crystals

variable [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y U : Prestack k} {j : U ⟶ Y}

section Complement

variable {ι : Type*} {p : ι → (W ⟶ Y)} {L : ι → ColoursQCoh hm W ⥤ ColoursQCoh hm Y}
  (adjL : ∀ i, L i ⊣ pullbackColourMap hm (p i))
  (h₁ : ∀ {K : ColoursQCoh hm Y}, (∀ i, IsZero ((pullbackColourMap hm (p i)).obj K)) →
    IsZero ((pullbackColourMap hm j).obj K) → IsZero K)
  (h₂ : ∀ i A, IsZero ((pullbackColourMap hm j).obj ((L i).obj A))) {P : ColoursQCoh hm Y}
  (hP : ∀ i, IsZero ((pullbackColourMap hm (p i)).obj P))

include adjL h₁ h₂ hP

/-- A sheaf without fibre along some parts is a direct image from the complement. -/
theorem isIso_unit_app_of_isZero {R : ColoursQCoh hm U ⥤ ColoursQCoh hm Y}
    (adj : pullbackColourMap hm j ⊣ R) [R.Full] [R.Faithful] : IsIso (adj.unit.app P) := by
  obtain ⟨C, f, g, hT⟩ := distinguished_cocone_triangle (adj.unit.app P)
  have hR (N : ColoursQCoh hm U) (i : ι) : IsZero ((pullbackColourMap hm (p i)).obj (R.obj N)) :=
    (IsZero.iff_id_eq_zero _).2 (((adjL i).homEquiv _ _).symm.injective
      ((adj.homEquiv _ _).symm.injective ((h₂ i _).eq_of_src _ _)))
  have hi : IsIso ((pullbackColourMap hm j).map (adj.unit.app P)) :=
    IsIso.of_isIso_fac_right (hh := IsIso.id _) (adj.left_triangle_components P)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (h₁ (fun i => ?_) ?_)
  · exact (Triangle.isZero₃_iff_isIso₁ _ ((pullbackColourMap hm (p i)).map_distinguished _ hT)).2
      ⟨0, (hP i).eq_of_src _ _, (hR _ i).eq_of_src _ _⟩
  · exact (Triangle.isZero₃_iff_isIso₁ _ ((pullbackColourMap hm j).map_distinguished _ hT)).2 hi

/-- **Maps to a product with a sheaf without fibre** are seen on the complement. -/
theorem map_injective_of_isZero (hj : IsAffineInclusion j) {Z B : Prestack k} {a : Z ⟶ U}
    {i : Z ⟶ B} {r : B ⟶ Y}
    (sq : IsPullback (Hom.points a) (Hom.points i) (Hom.points j) (Hom.points r))
    (F G : ColoursQCoh hm B) : Function.Injective
      ((pullbackColourMap hm i).map : (F ⟶ G ⊗ (pullbackColourMap hm r).obj P) → _) := by
  obtain ⟨R, adj, _, _, -⟩ := hj.exists_pushforward hm
  obtain ⟨R', adj', _, _, hR'⟩ := (hj.of_isPullback sq).exists_pushforward hm
  obtain ⟨e, -, -, he⟩ := exists_baseChangeSquare hm j hj.leftFibrations hj.isAffineMorphism r
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)) sq
  have := isIso_unit_app_of_isZero adjL h₁ h₂ hP adj
  let M := (pullbackColourMap hm j).obj P
  have := he adj adj' M
  have := hR' G ((pullbackColourMap hm a).obj M)
  let θ := whiskerLeftIso G ((pullbackColourMap hm r).mapIso (asIso (adj.unit.app P)) ≪≫
    asIso (adj.exchangeMap adj' e.hom M)) ≪≫ asIso (adj'.projectionMap G _)
  exact fun φ ψ h => (cancel_mono θ.hom).1 ((adj'.homEquiv _ _).symm.injective (by
    rw [adj'.homEquiv_counit, adj'.homEquiv_counit, Functor.map_comp, h, Functor.map_comp]))

end Complement

section Points

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}

/-- A crystal is zero if its inverse images on immersed parts that cover are zero. -/
theorem isZero_of_forall_exists_pullback {K : ColoursQCoh hm (schemePrestack X.obj).deRham}
    (h : ∀ y : X.obj.left, ∃ (Z : Over (Spec (CommRingCat.of k))) (i : Z ⟶ X.obj),
      IsImmersion i.left ∧ y ∈ Set.range i.left ∧
        IsZero ((pullbackColourMap hm ((schemeDeRham k).map i)).obj K)) : IsZero K := by
  have : Smooth X.obj.hom := X.property.1
  refine IsZero.of_full_of_faithful_of_isZero (toColours hm _).inv K
    (isZero_of_forall_exists_isImmersion fun y => ?_)
  obtain ⟨Z, i, hi, hy, hK⟩ := h y
  obtain ⟨e⟩ := nonempty_pullbackColourMap_inv_iso hm ((schemeDeRham k).map i)
  exact ⟨Z, i, hi, hy,
    (Scheme.isZero_obj_of_isEquivalence (toColours hm _).inv hK).of_iso (e.symm.app K)⟩

/-- A crystal pushed forward from a point is zero on the parts that do not contain the point. -/
theorem isZero_obj_of_notMem {x : smoothPoint k ⟶ X} {z : point k ⟶ (schemePrestack X.obj).deRham}
    (hz : toPoint _ ≫ z = (schemeDeRham k).map x.hom)
    {L : ColoursQCoh hm (point k) ⥤ ColoursQCoh hm _} (adj : L ⊣ pullbackColourMap hm z)
    {V : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType V.hom] (f : V ⟶ X.obj)
    (hf : ratPointImage x.hom ∉ Set.range f.left) (A : ColoursQCoh hm (point k)) :
    IsZero ((pullbackColourMap hm ((schemeDeRham k).map f)).obj (L.obj A)) := by
  obtain ⟨T, _, ⟨e⟩⟩ := exists_fibre_iso hm hz
  obtain ⟨e'⟩ := nonempty_pullbackColourMap_inv_iso hm ((schemeDeRham k).map f)
  have := isClosedImmersion_smoothPoint x
  have : Subsingleton (smoothPoint k).obj.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  refine IsZero.of_full_of_faithful_of_isZero (toColours hm _).inv _
    ((isZero_of_disjoint_range (isSeparatedFiniteType_obj X) (i := x.hom)
      ((Functor.IsUniversalArrowTo.map_equivalence_iff e _).2
        (adj.isUniversalArrowTo_unit A)) ?_).of_iso (e'.app _))
  refine Set.disjoint_right.2 ?_
  rintro _ ⟨v, rfl⟩
  exact Subsingleton.elim (α := (smoothPoint k).obj.left) v _ ▸ hf

omit [Quasicategory (DGAlgebra k)] in
/-- A point of the de Rham space of a scheme is a part with a left adjoint of the inverse image. -/
theorem isUniversallyLeftAdjointable_of_point (z : point k ⟶ (schemePrestack X.obj).deRham) :
    IsUniversallyLeftAdjointable z ∧ leftFibrations z.hom.left ∧ Mono z.hom.left := by
  refine ⟨?_, (IsDiscreteLeftFibration.of_comp (isDiscreteLeftFibration_functorDeRham _)
    ((Hom.points_proj z).symm ▸ isDiscreteLeftFibration_point)).leftFibrations, ?_⟩
  · have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    refine isUniversallyLeftAdjointable_toSchemeDeRham (isSeparatedFiniteType_obj X) z ?_
    rw [toPoint_ext (toPoint (point k)) (𝟙 _)]
    exact LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence
      (isPointwiseEquivalence_id _)
  · have : Mono (z.hom.left ≫ (schemePrestack X.obj).deRham.obj.hom) := by
      rw [Over.w]
      exact inferInstanceAs (Mono (𝟙 _))
    exact mono_of_mono _ (schemePrestack X.obj).deRham.obj.hom

variable (k) in
omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The de Rham space of a point is a point. -/
theorem exists_toPoint_comp_eq_id :
    ∃ s : point k ⟶ (schemeDeRham k).obj (smoothPoint k).obj, toPoint _ ≫ s = 𝟙 _ := by
  obtain ⟨c, hc, hc'⟩ : IsIso ((schemeDeRham k).obj (smoothPoint k).obj).proj :=
    isIso_proj_schemeDeRham_final (k := k)
  exact ⟨ObjectProperty.homMk (Over.homMk c hc'),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hc)⟩

/-- **Maps to a product with a crystal without fibre outside an affine open part** are seen over
this part. -/
theorem map_injective_of_forall_isZero {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    {P : ColoursQCoh hm (schemePrestack X.obj).deRham}
    (hP : ∀ y ∉ W, ∃ x : smoothPoint k ⟶ X, ratPointImage x.hom = y ∧
      IsZero ((pullbackColourMap hm ((schemeDeRham k).map x.hom)).obj P))
    {Z B : Prestack k} {a : Z ⟶ _} {i : Z ⟶ B} {r : B ⟶ (schemePrestack X.obj).deRham}
    (sq : IsPullback (Hom.points a) (Hom.points i) (Hom.points (openDeRham W)) (Hom.points r))
    (F G : ColoursQCoh hm B) : Function.Injective
      ((pullbackColourMap hm i).map : (F ⟶ G ⊗ (pullbackColourMap hm r).obj P) → _) := by
  choose x hx hxP using fun y : {y // y ∉ W} => hP y.1 y.2
  obtain ⟨s, hs⟩ := exists_toPoint_comp_eq_id k
  let z (y : {y // y ∉ W}) : point k ⟶ (schemePrestack X.obj).deRham :=
    s ≫ (schemeDeRham k).map (x y).hom
  have hz (y : {y // y ∉ W}) : toPoint _ ≫ z y = (schemeDeRham k).map (x y).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (Category.id_comp _))
  have (y : {y // y ∉ W}) : (pullbackColourMap hm (z y)).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm (isUniversallyLeftAdjointable_of_point (z y)).1
  have : IsSeparated X.obj.hom := X.property.2.1
  have : LocallyOfFiniteType X.obj.hom := (isSeparatedFiniteType_obj X).2.1
  have : LocallyOfFiniteType (openOver W).hom := inferInstanceAs (LocallyOfFiniteType (W.ι ≫ _))
  refine map_injective_of_isZero (fun y => Adjunction.ofIsRightAdjoint (pullbackColourMap hm (z y)))
    (fun {K} hK hK' => isZero_of_forall_exists_pullback fun y => ?_) (fun y A => ?_)
      (fun y => ((pullbackColourMap hm s).map_isZero (hxP y)).of_iso
        ((pullbackColourMapOfEq hm rfl).app _)) ⟨(isAffineMorphism_openDeRham hW).1,
          (isAffineMorphism_openDeRham hW).2.1, (isAffineMorphism_openDeRham hW).2.2⟩ sq F G
  · by_cases hy : y ∈ W
    · exact ⟨_, openι W, inferInstanceAs (IsImmersion W.ι), by simpa using hy, hK'⟩
    · have := isClosedImmersion_smoothPoint (x ⟨y, hy⟩)
      exact ⟨_, (x ⟨y, hy⟩).hom, inferInstance, ⟨_, hx ⟨y, hy⟩⟩,
        ((pullbackColourMap hm (toPoint _)).map_isZero (hK ⟨y, hy⟩)).of_iso
          ((pullbackColourMapOfEq hm (hz ⟨y, hy⟩)).app _)⟩
  · refine isZero_obj_of_notMem (hz y) (Adjunction.ofIsRightAdjoint _) (openι W) ?_ A
    simpa [hx y] using y.2

variable (hm) in
/-- **Finitely many points and their complement**: a crystal `P` on a scheme without fibre at the
points outside an affine open part. -/
theorem exists_points_cofibre {W : X.obj.left.Opens} (hW : IsAffineOpen W) {ι : Type*} [Finite ι]
    {x : ι → (smoothPoint k ⟶ X)} (hx : Function.Injective fun i => ratPointImage (x i).hom)
    (hx' : ∀ y ∉ W, ∃ i, ratPointImage (x i).hom = y) :
    ∃ (P : ColoursQCoh hm (schemePrestack X.obj).deRham) (u : 𝟙_ _ ⟶ P),
      (∀ {Z B : Prestack k} {a : Z ⟶ _} {i : Z ⟶ B} {r : B ⟶ (schemePrestack X.obj).deRham},
        IsPullback (Hom.points a) (Hom.points i) (Hom.points (openDeRham W)) (Hom.points r) →
          ∀ F G : ColoursQCoh hm B, Function.Injective
            ((pullbackColourMap hm i).map : (F ⟶ G ⊗ (pullbackColourMap hm r).obj P) → _)) ∧
      ∀ {B : Prestack k} {r : B ⟶ (schemePrestack X.obj).deRham} {K N : ColoursQCoh hm B},
        (∀ z : point k ⟶ (schemePrestack X.obj).deRham,
          ∃ (Z : Prestack k) (q : Z ⟶ point k) (b : Z ⟶ B),
            IsPullback q.hom.left b.hom.left z.hom.left r.hom.left ∧
              Subsingleton ((pullbackColourMap hm b).obj K ⟶ (pullbackColourMap hm b).obj N)) →
        ∀ g : K ⟶ N, ∃ g', g = (ρ_ K).inv ≫
          K ◁ (ε (pullbackColourMap hm r) ≫ (pullbackColourMap hm r).map u) ≫ g' := by
  obtain ⟨s, hs⟩ := exists_toPoint_comp_eq_id k
  let z (i : ι) : point k ⟶ (schemePrestack X.obj).deRham := s ≫ (schemeDeRham k).map (x i).hom
  have hz (i : ι) : toPoint _ ≫ z i = (schemeDeRham k).map (x i).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (Category.id_comp _))
  have (i : ι) : Mono (z i).hom.left := (isUniversallyLeftAdjointable_of_point (z i)).2.2
  have : Subsingleton (smoothPoint k).obj.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hr (i : ι) : Set.range (x i).hom.left = {ratPointImage (x i).hom} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, by
      rintro _ ⟨v, rfl⟩
      exact congrArg _ (Subsingleton.elim (α := (smoothPoint k).obj.left) v _)⟩
  have : LocallyOfFiniteType (smoothPoint k).obj.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))))
  obtain ⟨_⟩ := nonempty_fintype ι
  obtain ⟨P, u, hP, hu⟩ := exists_finset_cofibre hm
    (fun i => (isUniversallyLeftAdjointable_of_point (z i)).1)
    (fun i => (isUniversallyLeftAdjointable_of_point (z i)).2.1) (fun {i j} hij {L} adj A =>
      ((pullbackColourMap hm s).map_isZero (isZero_obj_of_notMem (hz i) adj (x j).hom (by
        rw [hr]
        exact fun h => hij (hx h)) A)).of_iso ((pullbackColourMapOfEq hm rfl).app _)) Finset.univ
  refine ⟨P, u, map_injective_of_forall_isZero hW fun y hy => ?_,
    fun {B r K N} h => hu fun i _ => h (z i)⟩
  obtain ⟨i, rfl⟩ := hx' y hy
  exact ⟨x i, rfl, ((pullbackColourMap hm (toPoint _)).map_isZero
    (hP i (Finset.mem_univ i))).of_iso ((pullbackColourMapOfEq hm (hz i)).app _)⟩

end Points

variable (hm) in
/-- **An affine open part of a curve and the points outside**: a crystal `P` on the curve without
fibre at these points. -/
theorem exists_curve_cofibre [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {W : X.left.Opens} (hW : IsAffineOpen W)
    (hW' : (W : Set X.left).Nonempty) :
    ∃ (P : ColoursQCoh hm (schemePrestack X).deRham) (u : 𝟙_ _ ⟶ P),
      (∀ {Z B : Prestack k} {a : Z ⟶ _} {i : Z ⟶ B} {r : B ⟶ (schemePrestack X).deRham},
        IsPullback (Hom.points a) (Hom.points i) (Hom.points (openDeRham W)) (Hom.points r) →
          ∀ F G : ColoursQCoh hm B, Function.Injective
            ((pullbackColourMap hm i).map : (F ⟶ G ⊗ (pullbackColourMap hm r).obj P) → _)) ∧
      ∀ {B : Prestack k} {r : B ⟶ (schemePrestack X).deRham} {K N : ColoursQCoh hm B},
        (∀ z : point k ⟶ (schemePrestack X).deRham,
          ∃ (Z : Prestack k) (q : Z ⟶ point k) (b : Z ⟶ B),
            IsPullback q.hom.left b.hom.left z.hom.left r.hom.left ∧
              Subsingleton ((pullbackColourMap hm b).obj K ⟶ (pullbackColourMap hm b).obj N)) →
        ∀ g : K ⟶ N, ∃ g', g = (ρ_ K).inv ≫
          K ◁ (ε (pullbackColourMap hm r) ≫ (pullbackColourMap hm r).map u) ≫ g' := by
  have := ClassicalLanglands.CurveBridge.isIntegral X.hom
  have : SmoothOfRelativeDimension 1 X.hom := inferInstance
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsProper X.hom := inferInstance
  have : Finite {y : X.left // y ∉ W} :=
    ((ClassicalLanglands.CurveBridge.finite_compl_of_nonempty X.hom W hW').subset
      fun y hy => ⟨trivial, hy⟩).to_subtype
  have h (y : {y : X.left // y ∉ W}) : IsClosed {y.1} :=
    (ClassicalLanglands.CurveBridge.eq_genericPoint_or_isClosed X.hom y.1).resolve_left fun h =>
      y.2 (h ▸ ((genericPoint_spec X.left).mem_open_set_iff W.2).2 (by simpa using hW'))
  let X' : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨X, ‹_›, inferInstanceAs (IsSeparated X.hom), inferInstanceAs (QuasiCompact X.hom)⟩
  let x (y : {y : X.left // y ∉ W}) : smoothPoint k ⟶ X' := ObjectProperty.homMk
    (Over.homMk (pointOfClosedPoint X.hom y.1 (h y)) (pointOfClosedPoint_comp X.hom y.1 (h y)))
  have hx (y : {y : X.left // y ∉ W}) : ratPointImage (x y).hom = y.1 :=
    pointOfClosedPoint_apply X.hom y.1 (h y) _
  exact exists_points_cofibre hm (X := X') hW (x := x)
    (fun y y' h => Subtype.ext ((hx y).symm.trans (h.trans (hx y')))) fun y hy => ⟨⟨y, hy⟩, hx _⟩

end SatakeTheory.MainEquivalence
