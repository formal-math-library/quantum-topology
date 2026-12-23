import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.LanglandsSpectral.HK.HeckeModification
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.IndProjectivePoints
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationIndProjective
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose
import Canon.LanglandsStatement.Hecke.Projections

/-!
# The points of the Hecke stack over a bundle with a tuple

Fix a bundle `b` on `X_R` and a tuple `x` of `R`-points.  The points of the Hecke stack with a
morphism from `b` to their modified bundle under which their tuple is the image of `x` form a
prestack over the points of `R`.  It is the prestack of the classes of modifications of `b`, so
its de Rham map to the points of `R` is universally left adjointable when `R` is reduced of finite
type, and its points over reduced algebras come from algebras of finite type.

## Main definitions

* `SatakeTheory.Hecke.targetSlice b x`, with `SatakeTheory.Hecke.targetSlicePoints b x`.

## Main results

* `SatakeTheory.Hecke.existsUnique_hom_of_isPush`
* `SatakeTheory.Hecke.isUniversallyLeftAdjointable_targetSlicePoints_and_descended`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral
open DerivedGeometry
open Modification (IsPush)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace SatakeTheory.Hecke

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] (b : BunPoint X G)
  (x : ι → ((algSpec (CommRingCat.of k)).obj (op b.algebra) ⟶ X))

/-- The morphisms from `b` to the modified bundle of a point that carry `x` to its tuple. -/
def targetLifts : (heckeStack X G ι).obj ⥤ Type u where
  obj (h : HeckePoint X G ι) :=
    {m : BunPoint.Hom b ⟨h.algebra, h.target⟩ // h.points = paramTuple x m.map.hom}
  map {h h'} (χ : HeckePoint.Hom h h') := ↾fun m =>
    ⟨(show b ⟶ _ from m.1) ≫ (heckeModified X G ι).map χ, funext fun i =>
      (χ.points_eq i).trans ((congrArg (_ ≫ ·) (congrFun m.2 i)).trans
        (paramTuple_comp (x := x) (g := χ.map.hom) rfl i).symm)⟩
  map_id h := by
    ext m
    exact (congrArg ((show b ⟶ _ from m.1) ≫ ·)
      ((heckeModified X G ι).map_id h)).trans (Category.comp_id (show b ⟶ _ from m.1))
  map_comp χ χ' := by
    ext m
    exact (congrArg ((show b ⟶ _ from m.1) ≫ ·)
      ((heckeModified X G ι).map_comp χ χ')).trans
        (Category.assoc (show b ⟶ _ from m.1) _ _).symm

/-- The points of the Hecke stack under `b` and `x`, as a prestack in groupoids. -/
abbrev targetSlice : ClassicalPrestack k :=
  ClassicalPrestack.elementsPrestack (heckeStack X G ι) (targetLifts b x)

variable {b x}

/-- The point of the Hecke stack under a point. -/
abbrev heckePt (y : (targetSlice b x).obj) : HeckePoint X G ι := y.1

/-- The morphism from the bundle of a point. -/
abbrev bundleHom (y : (targetSlice b x).obj) :
    BunPoint.Hom b ⟨(heckePt y).algebra, (heckePt y).target⟩ := y.2.1

/-- The algebra map of a point. -/
abbrev paramHom (y : (targetSlice b x).obj) : b.algebra ⟶ (heckePt y).algebra :=
  (bundleHom y).map

/-- The modification of a point. -/
def modification (y : (targetSlice b x).obj) :
    Modification (heckePt y).algebra x b.torsor :=
  modificationOf (heckePt y) (paramHom y).hom y.2.2 (bundleHom y).torsor

/-- The point of a modification. -/
def sliceOf {A : CommAlgCat.{u} k} (M : Modification A x b.torsor) : (targetSlice b x).obj :=
  ⟨heckePointOf M, ⟨⟨CommAlgCat.ofHom M.map, MapOver.ofPullback b.torsor _⟩, rfl⟩⟩

/-- A morphism of points respects the morphisms from the bundle. -/
theorem bundleHom_comp {y y' : (targetSlice b x).obj} (φ : y ⟶ y') :
    (show b ⟶ _ from bundleHom y) ≫ (heckeModified X G ι).map φ.1 = bundleHom y' :=
  congrArg Subtype.val φ.2

/-- A morphism of points gives an inverse image of their modifications. -/
theorem isPush_modification {y y' : (targetSlice b x).obj} (φ : y ⟶ y') :
    IsPush (show HeckePoint.Hom _ _ from φ.1).map.hom (modification y) (modification y') := by
  have h := bundleHom_comp φ
  refine LanglandsSpectral.isPush_modificationOf (show HeckePoint.Hom _ _ from φ.1) ?_ _ _ _ _ ?_
  · exact congrArg CommAlgCat.Hom.hom (congrArg BunPoint.Hom.map h)
  · exact congrArg (fun m : BunPoint.Hom b _ => m.torsor.hom) h

/-- The map to the points of the parameters. -/
def targetSlicePoints (b : BunPoint X G)
    (x : ι → ((algSpec (CommRingCat.of k)).obj (op b.algebra) ⟶ X)) :
    (targetSlice b x).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor (coyoneda.obj (op b.algebra))).toBasedCategory :=
  ClassicalPrestack.toFunctor (W := targetSlice b x) (F := coyoneda.obj (op b.algebra))
    (fun y => paramHom y) fun φ => congrArg BunPoint.Hom.map (bundleHom_comp φ)

end SatakeTheory.Hecke

namespace SatakeTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {x : ι → ((algSpec (CommRingCat.of k)).obj (op b.algebra) ⟶ X)}

/-- **An inverse image of modifications comes from exactly one morphism of points.** -/
theorem existsUnique_hom_of_isPush {y y' : (targetSlice b x).obj}
    (g : (heckePt y).algebra ⟶ (heckePt y').algebra)
    (h : IsPush g.hom (modification y) (modification y')) :
    ∃! φ : y ⟶ y', (show HeckePoint.Hom _ _ from φ.1).map = g := by
  let M := modification y
  obtain ⟨m₁, ⟨hm₁, ht₁⟩, -⟩ :=
    existsUnique_heckePointOf_hom (M := M) (h := heckePt y) (f := (paramHom y).hom)
      (hx := y.2.2) (e := (bundleHom y).torsor) (𝟙 _) (IsPush.refl _)
  obtain ⟨n, ⟨hn, htn⟩, -⟩ :=
    existsUnique_heckePointOf_hom (M := M) (h := heckePt y') (f := (paramHom y').hom)
      (hx := y'.2.2) (e := (bundleHom y').torsor) g h
  obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := ClassicalPrestack.existsUnique_factor (heckeStack X _ ι)
    (a := heckePointOf M) (b := heckePt y) (m₁ : heckePointOf M ⟶ heckePt y)
    (c := heckePt y') (n : heckePointOf M ⟶ heckePt y') g
    ((congrArg (· ≫ g) hm₁).trans ((Category.id_comp _).trans hn.symm))
  let χ' : HeckePoint.Hom (heckePt y) (heckePt y') := χ
  have hg : (paramHom y) ≫ g = paramHom y' :=
    CommAlgCat.hom_ext h.1
  have he : χ'.target.hom ≫ (bundleHom y).torsor.hom = (bundleHom y').torsor.hom := by
    rw [← ht₁, ← htn, ← Category.assoc]
    exact congrArg (· ≫ _) (congrArg (fun m : HeckePoint.Hom _ _ => m.target.hom) hc)
  refine ⟨CategoryOfElements.homMk _ _ χ (Subtype.ext ?_), hχ, fun ψ hψ => ?_⟩
  · exact BunPoint.Hom.ext ((congrArg (paramHom y ≫ ·) (show χ'.map = g from hχ)).trans hg) he
  · refine CategoryOfElements.ext _ _ _ ?_
    have hψt : (show HeckePoint.Hom _ _ from ψ.1).target.hom ≫ (bundleHom y).torsor.hom =
        (bundleHom y').torsor.hom :=
      congrArg (fun m : BunPoint.Hom b _ => m.torsor.hom) (bundleHom_comp ψ)
    have hmap : (show HeckePoint.Hom _ _ from ψ.1).map = χ'.map :=
      hψ.trans (show χ'.map = g from hχ).symm
    change (show HeckePoint.Hom (heckePt y) (heckePt y') from ψ.1) = χ'
    generalize (show HeckePoint.Hom (heckePt y) (heckePt y') from ψ.1) = m at hψt hmap ⊢
    obtain ⟨g', hp', s', t', comm'⟩ := m
    obtain rfl : g' = χ'.map := hmap
    exact heckePointHom_ext rfl (congrArg MapOver.hom
      (MapOver.hom_ext_of_comp (bundleHom y).torsor (hψt.trans he.symm)))

variable (b x) in
/-- The classes of modifications, at the points of the slice. -/
def sliceClass (y : (targetSlice b x).obj) :
    (modificationClasses x b.torsor).obj (heckePt y).algebra :=
  Quotient.mk _ (modification y)

omit [IsAlgClosed k] in
/-- Classes are natural in the points. -/
theorem map_sliceClass {y y' : (targetSlice b x).obj} (φ : y ⟶ y') :
    (modificationClasses x b.torsor).map ((targetSlice b x).p.map φ) (sliceClass b x y) =
      sliceClass b x y' :=
  modificationClasses_map_mk_eq_iff.2 (isPush_modification φ)

omit [IsAlgClosed k] in
/-- The class of the point of a modification is its class. -/
theorem sliceClass_sliceOf {A : CommAlgCat.{u} k} (M : Modification A x b.torsor) :
    sliceClass b x (sliceOf M) = (Quotient.mk _ M : (modificationClasses x b.torsor).obj A) :=
  Quotient.sound (Modification.IsPush.symm (isPush_modificationOf_heckePointOf M))

/-- **A class over the points of the slice descends.** -/
theorem exists_sliceOf_hom {y : (targetSlice b x).obj} {A : CommAlgCat.{u} k}
    (g : A ⟶ (heckePt y).algebra) (M : Modification A x b.torsor)
    (h : (modificationClasses x b.torsor).map g (Quotient.mk _ M) = sliceClass b x y) :
    Nonempty (sliceOf M ⟶ y) := by
  have h' : (modificationClasses x b.torsor).map g (sliceClass b x (sliceOf M)) =
      sliceClass b x y := (congrArg _ (sliceClass_sliceOf M)).trans h
  obtain ⟨φ, -, -⟩ :=
    existsUnique_hom_of_isPush (y := sliceOf M) (y' := y) g
      (modificationClasses_map_mk_eq_iff.1 h')
  exact ⟨φ⟩

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The slice is ind-proper over its parameters**: its de Rham map to them is universally left
adjointable, and its points over reduced algebras come from algebras of finite type. -/
theorem isUniversallyLeftAdjointable_targetSlicePoints_and_descended
    (hG : HopfAlgebra.IsReductive k H) (hb : Algebra.FiniteType k b.algebra)
    (hb' : IsReduced b.algebra) :
    Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (targetSlicePoints b x)) ∧
      ∀ y : (targetSlice b x).obj, IsReduced ((targetSlice b x).p.obj y) →
        ∃ w : (targetSlice b x).obj, Nonempty (w ⟶ y) ∧
          Algebra.FiniteType k ((targetSlice b x).p.obj w) ∧
            IsReduced ((targetSlice b x).p.obj w) := by
  obtain ⟨K⟩ := hG.nonempty_matrixModel
  obtain ⟨C, π, θ, hnat, hπ, hU, hdesc⟩ := exists_points_of_isIndProjectiveOnAlgebras hb hb' _
    (isIndProjectiveOnAlgebras_modificationClassesProj x b.torsor K.isComatrix K.adjoin_eq_top
      K.isIntegral)
  refine ⟨?_, fun y hy => ?_⟩
  · let Ψ : (targetSlice b x).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor C).toBasedCategory :=
      ClassicalPrestack.toFunctor (W := targetSlice b x)
        (fun y => θ _ (sliceClass b x y)) fun φ =>
          (hnat _ _).symm.trans (congrArg (θ _) (map_sliceClass φ))
    have hΨ : ∀ R : CommAlgCat.{u} k, (Functor.Fiber.inducedFunctor
        (ClassicalPrestack.fiberInclusion_comp_eq Ψ R)).IsEquivalence := fun R => by
      set E := Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq Ψ R)
      have key : ∀ {y y' : (targetSlice b x).obj} (g : (heckePt y).algebra ⟶ (heckePt y').algebra),
          C.map g (θ _ (sliceClass b x y)) = θ _ (sliceClass b x y') →
            ∃! φ : y ⟶ y', (show HeckePoint.Hom _ _ from φ.1).map = g := fun {y y'} g h =>
        existsUnique_hom_of_isPush g (modificationClasses_map_mk_eq_iff.1
          ((θ _).injective ((hnat g _).trans h)))
      have : E.Faithful := ⟨fun {a a'} m n e => by
        have e' : (show HeckePoint.Hom _ _ from m.1.1).map =
            (show HeckePoint.Hom _ _ from n.1.1).map :=
          congrArg Subtype.val (congrArg Subtype.val e)
        exact Subtype.ext ((key _ (Ψ.map m.1).2).unique rfl e'.symm)⟩
      have : E.Full := ⟨fun {a a'} η => by
        obtain ⟨φ, hφ, -⟩ := key (show (heckePt a.1).algebra ⟶ (heckePt a'.1).algebra from η.1.1)
          η.1.2
        refine ⟨⟨φ, IsHomLift.of_fac' (targetSlice b x).p (𝟙 R) φ a.2 a'.2 ?_⟩,
          Subtype.ext (CategoryOfElements.ext _ _ _ hφ)⟩
        exact hφ.trans (@IsHomLift.fac' _ _ _ _ (ClassicalPrestack.ofFunctor C).p _ _ _ _
          (𝟙 R) η.1 η.2)⟩
      have : E.EssSurj := ⟨fun z => by
        obtain ⟨⟨A, c⟩, hA⟩ := z
        obtain ⟨M, hM⟩ := Quotient.exists_rep ((θ A).symm c)
        have e : θ A (sliceClass b x (sliceOf M)) = c :=
          (congrArg (θ A) ((sliceClass_sliceOf M).trans hM)).trans ((θ A).apply_symm_apply c)
        exact ⟨⟨sliceOf M, hA⟩, ⟨eqToIso (Subtype.ext (congrArg (Sigma.mk A) e))⟩⟩⟩
      exact { }
    have := quasicategory_dgAlgebra k
    have : SSet.InnerFibration (moduleFamilyProj k) :=
      (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    have e : targetSlicePoints b x = Ψ.comp (ClassicalPrestack.ofFunctorMap π) := by
      refine ClassicalPrestack.ext_of_valueAt fun y => ?_
      refine (ClassicalPrestack.valueAt_toFunctor (F := coyoneda.obj (op b.algebra))
        (W := targetSlice b x) (fun y => paramHom y)
        (fun φ => congrArg BunPoint.Hom.map (bundleHom_comp φ)) y).trans ?_
      change _ = (coyoneda.obj (op b.algebra)).map (𝟙 _)
        (π.app _ (θ _ (sliceClass b x y)))
      rw [CategoryTheory.Functor.map_id]
      refine Eq.trans ?_ (hπ _ _).symm
      exact ((coyonedaIsoSchemePoints b.algebra).hom_inv_id_app_apply _ _).symm
    rw [e, LanglandsSpectral.deRhamMap_comp']
    exact IsUniversallyLeftAdjointable.of_pointwiseEquivalence_comp
      (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap Ψ fun R _ => hΨ R) hU
  · obtain ⟨B, g, c, hB, hB', hc⟩ := hdesc _ hy (sliceClass b x y)
    obtain ⟨M, rfl⟩ := Quotient.exists_rep c
    exact ⟨sliceOf M, exists_sliceOf_hom g M hc, hB, hB'⟩

end SatakeTheory.Hecke
