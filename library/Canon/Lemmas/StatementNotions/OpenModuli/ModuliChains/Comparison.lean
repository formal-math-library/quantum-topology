/-
Field theories on the chains on moduli spaces and on the chains on classes of families.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Zigzag
import Canon.StatementNotions.OpenModuli.ModuliUnion

/-!
# Chains on moduli spaces and chains on classes

The category of chains on the moduli spaces of surfaces is isomorphic to the category of chains on
the oriented simplicial sets of classes of families, so both have the same field theories.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.ofClasses`: the functor, with its `splitting`.

## Main results

* `StatementNotions.OpenModuli.ModuliChains.isHomotopyEquivalent_orientationTheory`
-/

open CategoryTheory ChainFactorization ChainDGCategory DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceChains OrientedCategory

/-- A bijective map of oriented simplicial sets is bijective on chains. -/
theorem OrientedSimplicialSet.Hom.bijective_mapChains {X Y : OrientedSimplicialSet.{u}}
    (φ : X.Hom Y) (h : ∀ n, Function.Bijective (φ.toFun n)) {K : Type u} [CommRing K] {d : ℤ} :
    Function.Bijective (φ.mapChains K d) := by
  let e n := Equiv.ofBijective _ (h n)
  have he : ∀ {n} y, φ.toFun n ((e n).symm y) = y := fun {n} => (e n).apply_symm_apply
  let ψ : Y.Hom X :=
    { toFun := fun n => (e n).symm
      map_toFun := fun θ y => (h _).1 (by rw [← φ.map_toFun, he, he])
      reverse_toFun := fun n y => (h _).1 (by rw [← φ.reverse_toFun, he, he])
      degree_toFun := fun n y => by rw [← φ.degree_toFun, he] }
  refine Function.bijective_iff_has_inverse.2 ⟨ψ.mapChains K d, fun x => ?_, fun y => ?_⟩
  · exact LinearMap.congr_fun (f := ψ.mapChains K d ∘ₗ φ.mapChains K d) (g := .id)
      (OrientedSimplicialSet.chains_ext fun {n} x => by
        rw [LinearMap.comp_apply, φ.mapChains_chain, ψ.mapChains_chain]
        exact congrArg _ ((e n).symm_apply_apply x)) x
  · exact LinearMap.congr_fun (f := φ.mapChains K d ∘ₗ ψ.mapChains K d) (g := .id)
      (OrientedSimplicialSet.chains_ext fun {n} y => by
        rw [LinearMap.comp_apply, ψ.mapChains_chain, φ.mapChains_chain]
        exact congrArg _ (he y)) y

/-- A map of categories that is bijective on oriented simplices is so on chains. -/
theorem OrientedCategory.Hom.isQuasiFullyFaithful_of_bijective {L : Type u}
    {S T : OrientedCategory L} (F : S.Hom T)
    (h : ∀ α β n, Function.Bijective ((F.map α β).toFun n)) {K : Type u} [CommRing K] {d : ℤ} :
    IsQuasiFullyFaithful (F.chainFunctor K d) := fun X Y =>
  .of_bijective (LinearMap.ext fun f => ((F.map X.boundary Y.boundary).boundary_mapChains f).symm)
    ((F.map X.boundary Y.boundary).bijective_mapChains (h _ _))

section Orientations

open SurfaceFamily

variable {L : Type u} {α α' α'' β β' β'' : OpenClosedBoundary L} {m n : ℕ}
  {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily α'' β'' n}

theorem SurfaceFamily.isCarried_of_eq {o o' : X.DetOrientation} (h : o = o') :
    SurfaceFamily.IsCarried (fun _ x => x) o o' :=
  h ▸ (detOrientationTheory L).carries_refl o

theorem SurfaceFamily.isCarried_toPair {φ : ExtendedSimplex n → X.carrier → Y.carrier}
    {o : X.Orientation} {o' : Y.Orientation} :
    SurfaceFamily.IsCarried φ o.toPair o'.toPair ↔ Carries φ o o' := by
  rw [isCarried_iff, detEquiv_toPair, detEquiv_toPair]

theorem SurfaceFamily.IsPieces.isGlued_toPair {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : IsPieces i j) {o : X.Orientation}
    {o' : Y.Orientation} {o'' : Z.Orientation} :
    SurfaceFamily.IsGlued i j o.toPair o'.toPair o''.toPair ↔ Glues i j o o' o'' := by
  rw [h.isGlued_iff, detEquiv_toPair, detEquiv_toPair, detEquiv_toPair]

theorem SurfaceFamily.comap_toPair (θ : Fin (m + 1) → Fin (n + 1)) (o : X.Orientation) :
    DetOrientation.comap θ (X := X) o.toPair = (comapOrientation θ o).toPair :=
  (detEquiv _).injective (by rw [detEquiv_comap, detEquiv_toPair, detEquiv_toPair])

variable (L) in
/-- Orientations of the complexes of functions on points and paths as orientations in terms of
bases of cohomology. -/
def orientedFamilyMap : (orientedSystem (orientationTheory L)).FamilyMap (surfaceSystem L) where
  map x := ⟨x.1, x.2.toPair⟩
  map_iso := fun ⟨φ, h, ho⟩ => ⟨φ, h, isCarried_toPair.2 ho⟩
  map_pull θ x := ⟨_, .refl _, isCarried_of_eq (comap_toPair θ.toOrderHom x.2)⟩
  map_reverse x := ⟨_, .refl _, isCarried_of_eq (Orientation.toPair_neg x.2).symm⟩
  degree_map _ := rfl
  map_isStrip := fun ⟨h, e⟩ => ⟨h, congrArg Orientation.toPair e⟩
  map_isComposite := fun ⟨i, j, h, g⟩ => ⟨i, j, h, h.isPieces.isGlued_toPair.2 g⟩
  map_isUnion := fun ⟨i, j, h, g⟩ => ⟨i, j, h, h.isPieces.isGlued_toPair.2 g⟩

theorem bijective_classMap_orientedFamilyMap (α β : OpenBoundary L) (n : ℕ) : Function.Bijective
    ((orientedFamilyMap L).classMap (α := α) (β := β) (n := n)) := by
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · obtain ⟨x, rfl⟩ := GluingSystem.cls_surjective _ a
    obtain ⟨y, rfl⟩ := GluingSystem.cls_surjective _ b
    rw [GluingSystem.FamilyMap.classMap_cls, GluingSystem.FamilyMap.classMap_cls,
      GluingSystem.cls_eq_cls] at h
    obtain ⟨φ, h, ho⟩ := h
    exact (GluingSystem.cls_eq_cls _).2 ⟨φ, h, isCarried_toPair.1 ho⟩
  · obtain ⟨y, rfl⟩ := (surfaceSystem L).cls_surjective b
    refine ⟨(orientedSystem (orientationTheory L)).cls (n := n) ⟨y.1, y.1.detEquiv y.2⟩, ?_⟩
    refine ((orientedFamilyMap L).classMap_cls _).trans ((surfaceSystem L).cls_eq_cls.2 ?_)
    exact ⟨_, .refl _, isCarried_of_eq (toPair_detEquiv y.2)⟩

end Orientations

namespace SurfaceChains

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} {α α' β β' γ : OpenBoundary L}

theorem equiv_symm_cross_comp (g : ((surfaceCategory L).hom β γ).Chains K d)
    (f : ((surfaceCategory L).hom α β).Chains K d) :
    (equiv K d α γ).symm (((surfaceCategory L).comp α β γ).cross K d g f) =
      comp K d α β γ ((equiv K d β γ).symm g) ((equiv K d α β).symm f) := by
  rw [LinearEquiv.symm_apply_eq, equiv_comp, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem equiv_symm_cross_union (f : ((surfaceCategory L).hom α α').Chains K d)
    (g : ((surfaceCategory L).hom β β').Chains K d) :
    (equiv K d (α.union β) (α'.union β')).symm
        (((surfaceCategory L).union α α' β β').cross K d f g) =
      union K d α α' β β' ((equiv K d α α').symm f) ((equiv K d β β').symm g) := by
  rw [LinearEquiv.symm_apply_eq, equiv_union, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

theorem equiv_symm_tensorHom {X X' Y Y' : ChainCategory (surfaceCategory L) K d} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    (equiv K d (tensorObj (R := K) X Y).boundary (tensorObj (R := K) X' Y').boundary).symm
        (tensorHom (R := K) f g) = union K d X.boundary X'.boundary Y.boundary Y'.boundary
      ((equiv K d X.boundary X'.boundary).symm f) ((equiv K d Y.boundary Y'.boundary).symm g) :=
  (congrArg (fun e => LinearEquiv.symm e _) (show equiv K d (tensorObj (R := K) X Y).boundary
    (tensorObj (R := K) X' Y').boundary = equiv K d (X.boundary.union Y.boundary)
      (X'.boundary.union Y'.boundary) from rfl)).trans (equiv_symm_cross_union f g)

variable (K d) in
theorem equiv_symm_stripChain (α β : OpenBoundary L) (e : BoundaryIso α.1 β.1) :
    (equiv K d α β).symm ((surfaceCategory L).stripChain K d e) = strips K d e :=
  (LinearEquiv.symm_apply_eq _).2 (equiv_strips e).symm

theorem equiv_symm_boundary (x : ((surfaceCategory L).hom α β).Chains K d) :
    (equiv K d α β).symm (OrientedSimplicialSet.boundary K d _ x) =
      boundary (det K d α β) ((equiv K d α β).symm x) := by
  rw [LinearEquiv.symm_apply_eq, equiv_boundary, LinearEquiv.apply_symm_apply]

end SurfaceChains

namespace ModuliChains

theorem tensorHom_id_comp_eq {K : Type*} [CommRing K] {C : Type*} [Category* C] [Preadditive C]
    [Linear K C] [ChainDGCategory K C] [DGSymmetricMonoidalCategory K C] (X Y Z : C)
    {f g : tensorObj (R := K) (tensorObj (R := K) X Y) Z ⟶
      tensorObj (R := K) X (tensorObj (R := K) Y Z)} (h : f = g) :
    tensorHom (R := K) (𝟙 (tensorObj (R := K) X Y)) (𝟙 Z) ≫ 𝟙 _ ≫ f =
      g ≫ tensorHom (R := K) (𝟙 X) (𝟙 (tensorObj (R := K) Y Z)) ≫ 𝟙 _ := by
  rw [tensorHom_id, tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id,
    Category.comp_id, h]

theorem comp_id_eq_id_comp {C : Type*} [Category* C] (X Y : C) {f g : X ⟶ Y} (h : f = g) :
    g ≫ 𝟙 Y = 𝟙 X ≫ f := by
  rw [Category.id_comp, Category.comp_id, h]

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

theorem equiv_symm_associator (X Y Z : ChainCategory (surfaceCategory L) K d) :
    (equiv K d (tensorObj (R := K) (tensorObj (R := K) X Y) Z).boundary
        (tensorObj (R := K) X (tensorObj (R := K) Y Z)).boundary).symm
      (associator (R := K) X Y Z).hom =
    (associator (R := K) (⟨X.boundary⟩ : ModuliChains K d L) ⟨Y.boundary⟩ ⟨Z.boundary⟩).hom :=
  equiv_symm_stripChain K d (tensorObj (R := K) (tensorObj (R := K) X Y) Z).boundary
    (tensorObj (R := K) X (tensorObj (R := K) Y Z)).boundary (.assoc _ _ _)

theorem equiv_symm_braiding (X Y : ChainCategory (surfaceCategory L) K d) :
    (equiv K d (tensorObj (R := K) X Y).boundary (tensorObj (R := K) Y X).boundary).symm
      (braiding (R := K) X Y).hom =
    (braiding (R := K) (⟨X.boundary⟩ : ModuliChains K d L) ⟨Y.boundary⟩).hom :=
  equiv_symm_stripChain K d (tensorObj (R := K) X Y).boundary (tensorObj (R := K) Y X).boundary
    (.swap _ _)

/-- The functor from the chains on classes of families to the chains on moduli spaces. -/
def ofClasses : DGSymmetricMonoidalFunctor K (ChainCategory (surfaceCategory L) K d)
    (ModuliChains K d L) where
  obj X := ⟨X.boundary⟩
  map {X Y} := (equiv K d X.boundary Y.boundary).symm
  map_id X := equiv_symm_stripChain K d X.boundary X.boundary (.refl _)
  map_comp {X Y Z} f g := equiv_symm_cross_comp (α := X.boundary) (β := Y.boundary)
    (γ := Z.boundary) g f
  map_add {X Y} := map_add (equiv K d X.boundary Y.boundary).symm
  map_smul {X Y} := map_smul (equiv K d X.boundary Y.boundary).symm
  map_mem hf := mem_ofDegree_iff.2 (by rwa [LinearEquiv.apply_symm_apply])
  map_d {X Y} f := equiv_symm_boundary (α := X.boundary) (β := Y.boundary) f
  μ X Y := 𝟙 (⟨X.boundary.union Y.boundary⟩ : ModuliChains K d L)
  μ_mem X Y := (closedDegZero (R := K) (ModuliChains K d L)).id_mem _
  μ_natural {X X' Y Y'} f g := comp_id_eq_id_comp (C := ModuliChains K d L)
    ⟨X.boundary.union Y.boundary⟩ ⟨X'.boundary.union Y'.boundary⟩ (equiv_symm_tensorHom f g)
  associativity X Y Z := tensorHom_id_comp_eq (C := ModuliChains K d L) ⟨X.boundary⟩ ⟨Y.boundary⟩
    ⟨Z.boundary⟩ (equiv_symm_associator K d L X Y Z)
  symmetry X Y := comp_id_eq_id_comp (C := ModuliChains K d L) ⟨X.boundary.union Y.boundary⟩
    ⟨Y.boundary.union X.boundary⟩ (equiv_symm_braiding K d L X Y)

/-- The comparison maps of the functor are identities. -/
def splitting : DerivedExtension.Splitting (ofClasses K d L) where
  ν X Y := 𝟙 (⟨X.boundary.union Y.boundary⟩ : ModuliChains K d L)
  ν_mem _ _ := (closedDegZero (R := K) (ModuliChains K d L)).id_mem _
  μ_ν _ _ := Category.comp_id _
  ν_μ _ _ := Category.comp_id _

theorem isQuasiFullyFaithful_ofClasses : IsQuasiFullyFaithful (ofClasses K d L) := fun X Y =>
  IsHomologyIso.of_bijective (LinearMap.ext fun f => equiv_symm_boundary f)
    (equiv K d X.boundary Y.boundary).symm.bijective

/-- The chains on moduli spaces have the field theories of the chains on classes of families. -/
theorem isHomotopyEquivalent_classes :
    IsHomotopyEquivalent (theoryQuasiIso.{u, u, u, u} K (ChainCategory (surfaceCategory L) K d))
      (theoryQuasiIso.{u, u, u, u} K (ModuliChains K d L)) :=
  isHomotopyEquivalent_of_isQuasiFullyFaithful (splitting K d L) (fun X => ⟨⟨X.boundary⟩, rfl⟩)
    (isQuasiFullyFaithful_ofClasses K d L)

/-- The chains on moduli spaces have the field theories of the chains on classes of families with
orientations of complexes of functions on points and paths. -/
theorem isHomotopyEquivalent_orientationTheory :
    IsHomotopyEquivalent
      (theoryQuasiIso.{u, u, u, u} K (ChainCategory
        (orientedSystem (SurfaceFamily.orientationTheory L)).category K d))
      (theoryQuasiIso.{u, u, u, u} K (ModuliChains K d L)) :=
  let F := (orientedFamilyMap L).functor
  IsHomotopyEquivalent.trans
    (isHomotopyEquivalent_of_isQuasiFullyFaithful F.splitting F.surjective_obj
      (F.isQuasiFullyFaithful_of_bijective bijective_classMap_orientedFamilyMap))
    (isHomotopyEquivalent_classes K d L)

end ModuliChains

end StatementNotions.OpenModuli
