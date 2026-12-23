import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Forgetful.FamilyIso
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.GlobalTransport.TuplePoints
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.QCohComparison.PointPullback

/-!
# Crystals of tuples of D-modules at strict points

On points of tuples of D-modules whose maps commute with the maps of schemes, the inverse images
glued by transport are the inverse images of the underlying tuples: transport along equal maps is
the identity, and coCartesian lifts are unique.

## Main definitions and results

* `DerivedGeometry.DTuplePoint hP`, with `forget` and `toCrystalPoint`;
* `DerivedGeometry.DTuplePoint.crystalIso`: the natural isomorphism;
* `DerivedGeometry.DTuplePoint.areNaturallyEquivalentOver_family`: the families of modules agree.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry InfinityCat InfinityCat.RelativeLocalization

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

section

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- Tuples of complexes of D-modules with affine points of their schemes. -/
abbrev DTuplePoint (hP : P ≤ qcsSchemes k) : Type (u + 1) :=
  Comma (DModuleTuple.forget ⋙ tupleSchemes hP) (affineSchemes k)

/-- A tuple on a scheme with a property, among the tuples on such schemes. -/
@[reducible] def restrictObj {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    (A : Scheme.KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))
    (h : Q A.base.obj) : Scheme.KFlatTuple Q :=
  ⟨⟨A.base.obj, h⟩, A.arity, A.complex⟩

/-- A map of such tuples, among the maps of tuples on schemes with the property. -/
def restrictHom {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {A B : Scheme.KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}
    (hA : Q A.base.obj) (hB : Q B.base.obj) (f : A ⟶ B) : restrictObj A hA ⟶ restrictObj B hB :=
  ⟨f.base, f.index, f.map⟩

/-- Restriction respects composites. -/
theorem restrictHom_comp {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {A B C : Scheme.KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}
    (hA : Q A.base.obj) (hB : Q B.base.obj) (hC : Q C.base.obj) (f : A ⟶ B) (g : B ⟶ C) :
    restrictHom hA hC (f ≫ g) = restrictHom hA hB f ≫ restrictHom hB hC g :=
  rfl

/-- Restriction keeps universal maps coCartesian. -/
theorem isStronglyCocartesian_restrictHom {Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {A B : Scheme.KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}
    (hA : Q A.base.obj) (hB : Q B.base.obj) (f : A ⟶ B) (hf : ∀ j, (f.map j).IsUniversal) :
    (Scheme.KFlatTuple.proj (P := Q)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj (P := Q)).map (restrictHom hA hB f)) (restrictHom hA hB f) :=
  Scheme.KFlatTuple.isStronglyCocartesian_of_isUniversal _ hf

namespace DTuplePoint

variable (hP : P ≤ qcsSchemes k)

/-- The underlying tuples with the same points. -/
def forget : DTuplePoint hP ⥤ TuplePoint hP :=
  Comma.preLeft DModuleTuple.forget (tupleSchemes hP) (affineSchemes k)

/-- The point of a strict point. -/
def point (z : DTuplePoint hP) : ((affineSchemes k).obj z.right).unop.obj ⟶ z.left.base.obj :=
  z.hom.unop.hom

/-- A map of strict points keeps the points. -/
theorem point_comm {z w : DTuplePoint hP} (θ : z ⟶ w) :
    ((affineSchemes k).map θ.right).unop.hom ≫ point hP z = point hP w ≫ θ.left.1.base :=
  (congrArg (fun t => t.unop.hom) θ.w).symm

/-- A strict point, as a point. -/
def crystalPointOf (z : DTuplePoint hP) : SmoothCrystals.CrystalPoint P (qcsSchemes k) :=
  ⟨z.left, ((affineSchemes k).obj z.right).unop, point hP z⟩

/-- A map of strict points, as a map of points. -/
def crystalPointHom {z w : DTuplePoint hP} (θ : z ⟶ w) :
    crystalPointOf hP z ⟶ crystalPointOf hP w :=
  ⟨θ.left, ((affineSchemes k).map θ.right).unop.hom,
    (congrArg (fun t => InfinitesimallyClose t.left (point hP w ≫ θ.left.1.base).left)
      (point_comm hP θ)).mpr (InfinitesimallyClose.refl _)⟩

/-- The map of points keeps the map of tuples. -/
theorem crystalPointHom_tuple {z w : DTuplePoint hP} (θ : z ⟶ w) :
    (crystalPointHom hP θ).tuple = θ.left :=
  rfl

/-- The identity of a tuple, named so that its spellings are compared by their arguments. -/
def idTuple (T : DModuleTuple P) : T ⟶ T :=
  𝟙 T

/-- Composition of maps of tuples, named so that its spellings are compared by their arguments. -/
def compTuple {T T' T'' : DModuleTuple P} (f : T ⟶ T') (g : T' ⟶ T'') : T ⟶ T'' :=
  f ≫ g

/-- The named identity is the identity. -/
theorem idTuple_eq (T : DModuleTuple P) : idTuple T = 𝟙 T :=
  rfl

/-- The named composition is the composition. -/
theorem compTuple_eq {T T' T'' : DModuleTuple P} (f : T ⟶ T') (g : T' ⟶ T'') :
    compTuple f g = f ≫ g :=
  rfl

/-- The identity goes to the identity of tuples. -/
theorem crystalPointHom_tuple_id (z : DTuplePoint hP) :
    (crystalPointHom hP (𝟙 z)).tuple = idTuple (crystalPointOf hP z).tuple :=
  (crystalPointHom_tuple hP (𝟙 z)).trans (Comma.id_left.trans (idTuple_eq z.left).symm)

/-- Composites go to composites of tuples. -/
theorem crystalPointHom_tuple_comp {z w v : DTuplePoint hP} (f : z ⟶ w) (g : w ⟶ v) :
    (crystalPointHom hP (f ≫ g)).tuple =
      compTuple (crystalPointHom hP f).tuple (crystalPointHom hP g).tuple :=
  (crystalPointHom_tuple hP (f ≫ g)).trans
    ((Comma.comp_left (f := f) (g := g)).trans (compTuple_eq f.left g.left).symm)

/-- Strict points among all points. -/
def toCrystalPoint : DTuplePoint hP ⥤ SmoothCrystals.CrystalPoint P (qcsSchemes k) where
  obj := crystalPointOf hP
  map := crystalPointHom hP
  map_id z := SmoothCrystals.CrystalPoint.Hom.ext
    ((crystalPointHom_tuple_id hP z).trans (idTuple_eq _))
    ((congrArg (fun t => t.unop.hom) ((affineSchemes k).map_id z.right)) :)
  map_comp f g := SmoothCrystals.CrystalPoint.Hom.ext
    ((crystalPointHom_tuple_comp hP f g).trans (compTuple_eq _ _))
    ((congrArg (fun t => t.unop.hom) ((affineSchemes k).map_comp f.right g.right)) :)

/-- The point with its tuple, as a map out of the image of the tuple. -/
abbrev arrow : DTuplePoint hP ⥤
    Comma (Scheme.KFlatTuple.proj (P := qcsSchemes k))
      (𝟭 ((qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1})) :=
  forget hP ⋙ TuplePoint.arrow hP

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [Algebra ℚ k]

/-- The crystal at strict points. -/
abbrev crystal : DTuplePoint hP ⥤ Scheme.KFlatTuple (qcsSchemes k) :=
  toCrystalPoint hP ⋙ SmoothCrystals.CrystalPoint.crystalTuples P (qcsSchemes k)

/-- The unit of inverse image, among the tuples on quasi-compact separated schemes. -/
def restrictedUnit (z : DTuplePoint hP) :
    restrictObj (SmoothCrystals.underlyingTuple z.left) (hP _ z.left.base.property) ⟶
      restrictObj (SmoothCrystals.CrystalPoint.crystalTop ((toCrystalPoint hP).obj z))
        ((toCrystalPoint hP).obj z).source.property :=
  restrictHom (hP _ z.left.base.property) ((toCrystalPoint hP).obj z).source.property
    (SmoothCrystals.CrystalPoint.toPoint ((toCrystalPoint hP).obj z))

/-- A map of strict points, among the maps of tuples on quasi-compact separated schemes. -/
def restrictedTupleHom {z w : DTuplePoint hP} (θ : z ⟶ w) :
    restrictObj (SmoothCrystals.underlyingTuple z.left) (hP _ z.left.base.property) ⟶
      restrictObj (SmoothCrystals.underlyingTuple w.left) (hP _ w.left.base.property) :=
  restrictHom (hP _ z.left.base.property) (hP _ w.left.base.property)
    (SmoothCrystals.underlyingHom θ.left)

/-- The map of crystals, among the maps of tuples on quasi-compact separated schemes. -/
def restrictedCrystalHom {z w : DTuplePoint hP} (θ : z ⟶ w) :
    restrictObj (SmoothCrystals.CrystalPoint.crystalTop ((toCrystalPoint hP).obj z))
        ((toCrystalPoint hP).obj z).source.property ⟶
      restrictObj (SmoothCrystals.CrystalPoint.crystalTop ((toCrystalPoint hP).obj w))
        ((toCrystalPoint hP).obj w).source.property :=
  restrictHom ((toCrystalPoint hP).obj z).source.property
    ((toCrystalPoint hP).obj w).source.property
    (SmoothCrystals.CrystalPoint.crystalMap ((toCrystalPoint hP).map θ))

/-- The units commute with the restricted maps of crystals. -/
theorem restrictedUnit_comp {z w : DTuplePoint hP} (θ : z ⟶ w) :
    restrictedUnit hP z ≫ restrictedCrystalHom hP θ =
      restrictedTupleHom hP θ ≫ restrictedUnit hP w := by
  have h : SmoothCrystals.CrystalPoint.toPoint ((toCrystalPoint hP).obj z) ≫
      SmoothCrystals.CrystalPoint.crystalMap ((toCrystalPoint hP).map θ) =
        SmoothCrystals.underlyingHom θ.left ≫
          SmoothCrystals.CrystalPoint.toPoint ((toCrystalPoint hP).obj w) :=
    (SmoothCrystals.CrystalPoint.toPoint_crystalMap ((toCrystalPoint hP).map θ)).trans
      (SmoothCrystals.transportHom_self _ (point_comm hP θ) _)
  exact ((restrictHom_comp _ _ _ _ _).symm.trans (congrArg (restrictHom _ _) h)).trans
    (restrictHom_comp _ _ _ _ _)

/-- The unit of inverse image, as a map of tuples on quasi-compact separated schemes. -/
def unitHom (z : DTuplePoint hP) : ((arrow hP).obj z).left ⟶ (crystal hP).obj z :=
  restrictedUnit hP z

/-- The units are strongly coCartesian over the points. -/
theorem isStronglyCocartesian_unitHom (z : DTuplePoint hP) :
    (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsStronglyCocartesian ((arrow hP).obj z).hom
      (unitHom hP z) :=
  have h : (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj (P := qcsSchemes k)).map (restrictedUnit hP z))
      (restrictedUnit hP z) :=
    isStronglyCocartesian_restrictHom (hP _ z.left.base.property)
      ((toCrystalPoint hP).obj z).source.property
      (SmoothCrystals.CrystalPoint.toPoint ((toCrystalPoint hP).obj z))
      (SmoothCrystals.CrystalPoint.isUniversal_toPoint ((toCrystalPoint hP).obj z))
  h

/-- The crystal lies over the sources and positions of the points. -/
theorem crystal_map_proj {z w : DTuplePoint hP} (θ : z ⟶ w) :
    Scheme.KFlatTuple.proj.map ((crystal hP).map θ) = ((arrow hP).map θ).right :=
  (Functor.congr_hom (SmoothCrystals.CrystalPoint.crystalTuples_proj (P := P) (Q := qcsSchemes k))
    ((toCrystalPoint hP).map θ)).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- **Transport is trivial on strict maps**: the units commute with the maps of crystals. -/
theorem unitHom_crystal_map {z w : DTuplePoint hP} (θ : z ⟶ w) :
    unitHom hP z ≫ (crystal hP).map θ = ((arrow hP).map θ).left ≫ unitHom hP w :=
  restrictedUnit_comp hP θ

end DTuplePoint

end

namespace DTuplePoint

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k)
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- The isomorphism at a point: the one of two coCartesian lifts. -/
def crystalIsoAt (z : DTuplePoint hP) :
    (crystal hP).obj z ≅ (forget hP ⋙ TuplePoint.pullback hP c).obj z :=
  have := isStronglyCocartesian_unitHom hP z
  Functor.IsCocartesian.codomainUniqueUpToIso (Scheme.KFlatTuple.proj (P := qcsSchemes k))
    ((arrow hP).obj z).hom (unitHom hP z) (c.lift ((arrow hP).obj z))

/-- The isomorphism at a point is vertical. -/
theorem isHomLift_crystalIsoAt (z : DTuplePoint hP) :
    (Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsHomLift (𝟙 ((arrow hP).obj z).right)
      (crystalIsoAt hP c z).hom :=
  have := isStronglyCocartesian_unitHom hP z
  inferInstanceAs ((Scheme.KFlatTuple.proj (P := qcsSchemes k)).IsHomLift (𝟙 _)
    (Functor.IsCocartesian.map _ ((arrow hP).obj z).hom (unitHom hP z) _))

/-- The isomorphism at a point carries the unit to the lift. -/
theorem unitHom_crystalIsoAt (z : DTuplePoint hP) :
    unitHom hP z ≫ (crystalIsoAt hP c z).hom = c.lift ((arrow hP).obj z) :=
  have := isStronglyCocartesian_unitHom hP z
  Functor.IsCocartesian.fac _ ((arrow hP).obj z).hom (unitHom hP z) _

/-- **The crystal at strict points is the inverse image of the underlying tuple.** -/
def crystalIso : crystal hP ≅ forget hP ⋙ TuplePoint.pullback hP c :=
  NatIso.ofComponents (crystalIsoAt hP c) fun {z w} θ => by
    let p := Scheme.KFlatTuple.proj (P := qcsSchemes k)
    have hu := isStronglyCocartesian_unitHom hP z
    have := isHomLift_crystalIsoAt hP c z
    have := isHomLift_crystalIsoAt hP c w
    have : p.IsHomLift ((arrow hP).map θ).right ((crystal hP).map θ) := by
      rw [← crystal_map_proj hP θ]; exact inferInstanceAs (p.IsHomLift (p.map _) _)
    have h₁ : p.IsHomLift ((arrow hP).map θ).right
        ((crystal hP).map θ ≫ (crystalIsoAt hP c w).hom) := by
      simpa using (inferInstance : p.IsHomLift (((arrow hP).map θ).right ≫ 𝟙 _)
        ((crystal hP).map θ ≫ (crystalIsoAt hP c w).hom))
    have h₂ : p.IsHomLift ((arrow hP).map θ).right
        ((crystalIsoAt hP c z).hom ≫ c.mapLift ((arrow hP).map θ)) := by
      simpa using (inferInstance : p.IsHomLift (𝟙 _ ≫ ((arrow hP).map θ).right)
        ((crystalIsoAt hP c z).hom ≫ c.mapLift ((arrow hP).map θ)))
    refine @Functor.IsStronglyCocartesian.ext _ _ _ _ p _ _ _ _ ((arrow hP).obj z).hom
      (unitHom hP z) hu _ _ ((arrow hP).map θ).right _ _ h₁ h₂ ?_
    refine ((reassoc_of% (unitHom_crystal_map hP θ)) _).trans ?_
    rw [unitHom_crystalIsoAt, reassoc_of% (unitHom_crystalIsoAt hP c z)]
    exact (c.lift_mapLift ((arrow hP).map θ)).symm

/-- The isomorphism lies over the identities of the points. -/
theorem crystalIso_proj (z : DTuplePoint hP) :
    ∃ e, Scheme.KFlatTuple.proj.map ((crystalIso hP c).hom.app z) = eqToHom e := by
  have := isHomLift_crystalIsoAt hP c z
  refine ⟨(IsHomLift.domain_eq (Scheme.KFlatTuple.proj (P := qcsSchemes k))
    (𝟙 ((arrow hP).obj z).right) (crystalIsoAt hP c z).hom).trans
    (IsHomLift.codomain_eq (Scheme.KFlatTuple.proj (P := qcsSchemes k))
      (𝟙 ((arrow hP).obj z).right) (crystalIsoAt hP c z).hom).symm, ?_⟩
  exact (IsHomLift.fac' _ (𝟙 ((arrow hP).obj z).right) (crystalIsoAt hP c z).hom).trans (by simp)

/-- The crystals at strict points lie over the spectra and the positions. -/
theorem crystal_proj :
    crystal hP ⋙ Scheme.KFlatTuple.proj =
      (forget hP ⋙ TuplePoint.base hP) ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ θ => heq_of_eq (crystal_map_proj hP θ)

end DTuplePoint

namespace DTuplePoint

open InfinityCat

variable {k : Type u} [Field k] [CharZero k]
  {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k)
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- **The crystals at strict points have the modules of the underlying tuples.** -/
theorem areNaturallyEquivalentOver_family :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (affineFamily (crystal hP) (forget hP ⋙ TuplePoint.base hP) (crystal_proj hP))
      (nerveMap (forget hP) ≫ TuplePoint.family hP c) := by
  have h : (forget hP ⋙ TuplePoint.pullback hP c) ⋙ Scheme.KFlatTuple.proj =
      (forget hP ⋙ TuplePoint.base hP) ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
    (Functor.assoc _ _ _).trans ((congrArg (forget hP ⋙ ·) (TuplePoint.pullback_proj hP c)).trans
      (Functor.assoc _ _ _).symm)
  rw [TuplePoint.family, affineFamily_comp (forget hP) _ _ _ h]
  refine areNaturallyEquivalentOver_affineFamily _ (crystal_proj hP) h (crystalIso hP c) ?_
  ext z : 2
  obtain ⟨e, he⟩ := crystalIso_proj hP c z
  rw [Functor.whiskerRight_app, eqToHom_app]
  exact he

end DTuplePoint

end SatakeTheory.RankOne.DerivedGeometry

end
