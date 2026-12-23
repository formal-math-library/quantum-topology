/-
String nets with objects on the boundary circles, piecewise linear and topological.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.CirclesInsertion
import Canon.Lemmas.Published5.StringNet.BoxProduct

/-!
# The two string-net spaces with objects on the boundary circles

The string nets of a surface whose boundary circles carry objects of the completed category of
boundary values are defined twice, as pairs of a string net and of morphisms from its boundary
values to these objects. An isomorphism of the string-net spaces with fixed boundary values that
carries insertions on the collars to insertions gives one of these spaces.

## Main definitions and results

* `Links5.StringNet.completionFunctor`: the completed categories of boundary values.
* `Links5.StringNet.nonempty_boundarySpace_equiv`: the two spaces are isomorphic.
-/

open CategoryTheory MonoidalCategory Set TensorCat Idempotents
open BordismPresentation.StringNet (SurfaceOrientation)
open BordismPresentation.StringNets (mapData IsUnitCentral)
open FurtherTheorems.AnnularNets (Cylinder)
open Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w s t v u

attribute [local instance] PivotalCategoryB.toOther

section Completion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

variable (C) in
/-- The functor between the two completed categories of boundary values on the circle. -/
def completionFunctor :
    Canon.StringNet.BoundaryCategory k C ⥤ Karoubi (Mat_ (CircleCat k C)) :=
  (functorExtension₂ _ _).obj (matrixFunctor (circleFunctor k C))

variable (C) in
/-- The functor of the completed categories extends that of the boundary values. -/
def completionIso : Canon.StringNet.CircleObject.inclusion ⋙ completionFunctor k C ≅
    circleFunctor k C ⋙ circleEmbedding k C :=
  Functor.isoWhiskerLeft (Mat_.embedding (Canon.StringNet.CircleObject k C))
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app (matrixFunctor (circleFunctor k C)))

instance : (completionFunctor k C).Full :=
  have := isEquivalence_matrixFunctor (circleFunctor k C)
  functorExtension₂_obj_full _

instance : (completionFunctor k C).Faithful :=
  have := isEquivalence_matrixFunctor (circleFunctor k C)
  functorExtension₂_obj_faithful _

theorem completionFunctor_map_add {Y Y' : Canon.StringNet.BoundaryCategory k C} (f g : Y ⟶ Y') :
    (completionFunctor k C).map (f + g) =
      (completionFunctor k C).map f + (completionFunctor k C).map g :=
  Karoubi.hom_ext _ _ ((matrixFunctor (circleFunctor k C)).map_add
    (f := Karoubi.Hom.f f) (g := Karoubi.Hom.f g))

theorem completionFunctor_map_smul {Y Y' : Canon.StringNet.BoundaryCategory k C} (r : k)
    (f : Y ⟶ Y') : (completionFunctor k C).map (r • f) = r • (completionFunctor k C).map f :=
  Karoubi.hom_ext _ _ (funext fun i => funext fun j =>
    map_smul (annulusEquiv k (isUnitCentral_of_isFusion k C)
      (exists_isListed _).choose_spec (exists_isListed _).choose_spec) r (Karoubi.Hom.f f i j))

/-- String nets on the plane annulus as piecewise-linear ones. -/
def listedEquiv (V V' : Canon.StringNet.BoundaryValue Circle C) :
    Canon.StringNet.AnnulusSpace k V V' ≃ₗ[k] AnnulusSpace k (listed V) (listed V') :=
  annulusEquiv k (isUnitCentral_of_isFusion k C) (exists_isListed V).choose_spec
    (exists_isListed V').choose_spec

/-- Morphisms from a boundary value to an object of the completion. -/
def valueHom (V : Canon.StringNet.BoundaryValue Circle C)
    (Y : Canon.StringNet.BoundaryCategory k C) : (Canon.StringNet.boundaryObject k V ⟶ Y) →ₗ[k]
      ((circleEmbedding k C).obj (CircleCat.obj k (listed V)) ⟶ (completionFunctor k C).obj Y) where
  toFun φ := (completionIso k C).inv.app ⟨V⟩ ≫ (completionFunctor k C).map φ
  map_add' φ ψ := (congrArg _ (completionFunctor_map_add k φ ψ)).trans (Preadditive.comp_add ..)
  map_smul' r φ := (congrArg _ (completionFunctor_map_smul k r φ)).trans (Linear.comp_smul ..)

variable {k} {V V' : Canon.StringNet.BoundaryValue Circle C}
  {Y : Canon.StringNet.BoundaryCategory k C}

theorem valueHom_comp (f : (⟨V⟩ : Canon.StringNet.CircleObject k C) ⟶ ⟨V'⟩)
    (φ : Canon.StringNet.boundaryObject k V' ⟶ Y) :
    valueHom k V Y (Canon.StringNet.CircleObject.inclusion.map f ≫ φ) =
      (circleEmbedding k C).map ((circleFunctor k C).map f) ≫ valueHom k V' Y φ := by
  change (completionIso k C).inv.app ⟨V⟩ ≫ (completionFunctor k C).map _ =
    _ ≫ (completionIso k C).inv.app ⟨V'⟩ ≫ (completionFunctor k C).map φ
  rw [Functor.map_comp]
  exact ((completionIso k C).inv.naturality_assoc f _).symm

variable (k Y) in
/-- Every object of the completion is a retract of a boundary value. -/
theorem exists_boundaryObject_retract : ∃ (B : Canon.StringNet.BoundaryValue Circle C)
    (i : Y ⟶ Canon.StringNet.boundaryObject k B) (r : Canon.StringNet.boundaryObject k B ⟶ Y),
    i ≫ r = 𝟙 Y := by
  obtain ⟨W, i, r, h⟩ := exists_retract k ((completionFunctor k C).obj Y)
  obtain ⟨⟨B⟩, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := circleFunctor k C) (CircleCat.obj k W)
  obtain ⟨i', r', h'⟩ : ∃ (i : (completionFunctor k C).obj Y ⟶
      (completionFunctor k C).obj (Canon.StringNet.boundaryObject k B)) (r : _ ⟶ _),
        i ≫ r = 𝟙 ((completionFunctor k C).obj Y) :=
    have e' := (completionIso k C).app ⟨B⟩ ≪≫ (circleEmbedding k C).mapIso e
    ⟨i ≫ e'.inv, e'.hom ≫ r,
      (Category.assoc ..).trans ((congrArg _ (e'.inv_hom_id_assoc r)).trans h)⟩
  refine ⟨B, (completionFunctor k C).preimage i', (completionFunctor k C).preimage r',
    (completionFunctor k C).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, h',
    CategoryTheory.Functor.map_id]

end Completion

section Topological

open TensorProduct
open scoped DirectSum

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {T : Type t}
  [TopologicalSpace T] [T2Space T] {o : Canon.SurfaceOrientation T} {A : Type} [Fintype A]
  {c : Collars σ A} {d : Canon.StringNet.DiscFamily o A} {f : S → T} (k : Type w) [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsFusion k C] {Y : A → Canon.StringNet.BoundaryCategory k C}

open Classical in
/-- The class of a pair, linear in the string net. -/
def classMap {V : A → Canon.StringNet.BoundaryValue Circle C}
    (φ : ∀ a, Canon.StringNet.boundaryObject k (V a) ⟶ Y a) :
    Canon.StringNet.Space k o d.holed (d.circlesValue V) →ₗ[k]
      Canon.StringNet.BoundarySpace k d Y :=
  (Canon.StringNet.collarSubspace k d Y).mkQ ∘ₗ DirectSum.lof k _
    (fun V => Canon.StringNet.Space k o d.holed (d.circlesValue V) ⊗[k]
      (⨂[k] a, (Canon.StringNet.boundaryObject k (V a) ⟶ Y a))) V ∘ₗ
    (TensorProduct.mk k _ _).flip (PiTensorProduct.tprod k φ)

/-- String nets on annuli pass from the string nets of a surface to the morphisms. -/
theorem classMap_insertSpace (h : IsHoled c d f) {V W : A → Canon.StringNet.BoundaryValue Circle C}
    (g : ∀ a, Canon.StringNet.AnnulusSpace k (V a) (W a))
    (φ : ∀ a, Canon.StringNet.boundaryObject k (W a) ⟶ Y a)
    (z : SpaceWithLegs k σ c.interior (c.value fun a => listed (V a))) :
    classMap k φ (circlesEquiv k (isUnitCentral_of_isFusion k C) h W
      (c.insertSpace k (fun a => listedEquiv k (V a) (W a) (g a)) z)) =
      classMap k (fun a => Canon.StringNet.CircleObject.inclusion.map (X := ⟨V a⟩) (Y := ⟨W a⟩)
        (g a) ≫ φ a) (circlesEquiv k (isUnitCentral_of_isFusion k C) h V z) := by
  choose _ F _ hF using fun a => exists_shows_eq k (V a) (W a) (g a)
  obtain rfl : (fun a => Canon.StringNet.toSpace k _ _ _ (F a)) = g := funext hF
  obtain ⟨x, rfl⟩ := (circlesEquiv k (isUnitCentral_of_isFusion k C) h V).symm.surjective z
  have key : classMap k φ ∘ₗ (circlesEquiv k (isUnitCentral_of_isFusion k C) h W).toLinearMap ∘ₗ
      (c.insertSpace k fun a =>
        listedEquiv k (V a) (W a) (Canon.StringNet.toSpace k _ _ _ (F a))) ∘ₗ
          (circlesEquiv k (isUnitCentral_of_isFusion k C) h V).symm.toLinearMap =
      classMap k fun a => Canon.StringNet.CircleObject.inclusion.map (X := ⟨V a⟩) (Y := ⟨W a⟩)
        (Canon.StringNet.toSpace k _ _ _ (F a)) ≫ φ a := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
    exact (congrArg (classMap k φ) (circlesEquiv_insertion k h V W G F (insertedGraph G F) rfl _
      (LinearEquiv.apply_symm_apply _ _))).trans
        ((Submodule.Quotient.eq (Canon.StringNet.collarSubspace k d Y)).2
          (Submodule.subset_span ⟨V, W, G, F, insertedGraph G F, φ, rfl, rfl⟩))
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun key x

/-- The piecewise-linear string net of a topological one, with the morphisms. -/
def toOfficialPair (h : IsHoled c d f) (V : A → Canon.StringNet.BoundaryValue Circle C) :
    MultilinearMap k (fun a => Canon.StringNet.boundaryObject k (V a) ⟶ Y a)
      (Canon.StringNet.Space k o d.holed (d.circlesValue V) →ₗ[k]
        BoundarySpace k c (boxProduct k fun a => (completionFunctor k C).obj (Y a))) :=
  (LinearMap.lcomp k _ (circlesEquiv k (isUnitCentral_of_isFusion k C) h V).symm.toLinearMap ∘ₗ
    BoundarySpace.pair k fun a => listed (V a)).compMultilinearMap
      ((boxInMap k _ fun a => listed (V a)).compLinearMap fun a => valueHom k (V a) (Y a))

variable (Y) in
open Classical in
/-- The piecewise-linear string nets of formal sums of pairs. -/
def ofPairs (h : IsHoled c d f) : Canon.StringNet.BoundaryPairs k d Y →ₗ[k]
    BoundarySpace k c (boxProduct k fun a => (completionFunctor k C).obj (Y a)) :=
  DirectSum.toModule k _ _ fun V =>
    TensorProduct.lift (PiTensorProduct.lift (toOfficialPair k h V)).flip

theorem ofPairs_boundaryPair (h : IsHoled c d f) {V : A → Canon.StringNet.BoundaryValue Circle C}
    (x : Canon.StringNet.Space k o d.holed (d.circlesValue V))
    (φ : ∀ a, Canon.StringNet.boundaryObject k (V a) ⟶ Y a) :
    ofPairs k Y h (Canon.StringNet.boundaryPair k d Y V x φ) =
      BoundarySpace.pair k _ (boxIn k fun a => valueHom k (V a) (Y a) (φ a))
        ((circlesEquiv k (isUnitCentral_of_isFusion k C) h V).symm x) := by
  classical
  refine (DirectSum.toModule_lof k V _).trans ((TensorProduct.lift.tmul _ _).trans ?_)
  rw [LinearMap.flip_apply, PiTensorProduct.lift.tprod]
  rfl


variable (Y) in
/-- Topological string nets with objects on the boundary circles as piecewise-linear ones. -/
def toOfficial (h : IsHoled c d f) : Canon.StringNet.BoundarySpace k d Y →ₗ[k]
    BoundarySpace k c (boxProduct k fun a => (completionFunctor k C).obj (Y a)) :=
  Submodule.liftQ _ (ofPairs k Y h) (Submodule.span_le.2 <| by
    rintro _ ⟨V, W, G, F, G', φ, hG', rfl⟩
    have key := (LinearEquiv.eq_symm_apply _).2
      (circlesEquiv_insertion k h V W G F G' hG' _ (LinearEquiv.apply_symm_apply _ _))
    refine LinearMap.mem_ker.2 ((map_sub _ _ _).trans (sub_eq_zero.2 ?_))
    rw [ofPairs_boundaryPair, ofPairs_boundaryPair, ← key]
    exact (pair_boxIn_insertSpace k _ (fun a => (circleFunctor k C).map (X := ⟨V a⟩) (Y := ⟨W a⟩)
      (Canon.StringNet.toSpace k _ _ _ (F a))) _).trans
        (congrArg (fun φ => BoundarySpace.pair k _ (boxIn k φ) _)
          (funext fun a => (valueHom_comp _ (φ a)).symm)))

theorem toOfficial_classMap (h : IsHoled c d f) {V : A → Canon.StringNet.BoundaryValue Circle C}
    (φ : ∀ a, Canon.StringNet.boundaryObject k (V a) ⟶ Y a)
    (x : Canon.StringNet.Space k o d.holed (d.circlesValue V)) :
    toOfficial k Y h (classMap k φ x) =
      BoundarySpace.pair k _ (boxIn k fun a => valueHom k (V a) (Y a) (φ a))
        ((circlesEquiv k (isUnitCentral_of_isFusion k C) h V).symm x) :=
  (Submodule.liftQ_apply _ _ _).trans (ofPairs_boundaryPair k h x φ)

omit [T2Space T] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- Linear maps on the topological space are equal if they are equal on the classes of pairs. -/
theorem boundarySpace_hom_ext {N : Type*} [AddCommGroup N] [Module k N]
    {g g' : Canon.StringNet.BoundarySpace k d Y →ₗ[k] N}
    (h : ∀ (V : A → Canon.StringNet.BoundaryValue Circle C)
      (φ : ∀ a, Canon.StringNet.boundaryObject k (V a) ⟶ Y a) x,
      g (classMap k φ x) = g' (classMap k φ x)) : g = g' := by
  classical
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext k fun V =>
    TensorProduct.ext (LinearMap.ext fun x => PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_)))
  exact h V φ x

/-- **The two string-net spaces with objects on the boundary circles.** -/
theorem nonempty_boundarySpace_equiv (h : IsHoled c d f)
    (Y : A → Canon.StringNet.BoundaryCategory k C) :
    Nonempty (Canon.StringNet.BoundarySpace k d Y ≃ₗ[k]
      BoundarySpace k c (boxProduct k fun a => (completionFunctor k C).obj (Y a))) := by
  have hC := isUnitCentral_of_isFusion k C
  choose B i r hir using fun a => exists_boundaryObject_retract k (Y a)
  let i' : ∀ a, (completionFunctor k C).obj (Y a) ⟶
      (circleEmbedding k C).obj (CircleCat.obj k (listed (B a))) := fun a =>
    (completionFunctor k C).map (i a) ≫ (completionIso k C).hom.app ⟨B a⟩
  let L : BoundarySpace k c (boxProduct k fun a => (completionFunctor k C).obj (Y a)) →ₗ[k]
      Canon.StringNet.BoundarySpace k d Y :=
    classMap k r ∘ₗ (circlesEquiv k hC h B).toLinearMap ∘ₗ
      (BoundarySpace.valueEquiv k fun a => listed (B a)).toLinearMap ∘ₗ
        BoundarySpace.map k (boxOut k i')
  refine ⟨.ofLinearMap (toOfficial k Y h) L (LinearMap.ext fun z => ?_)
    (boundarySpace_hom_ext k fun V φ x => ?_)⟩
  · have key : ∀ a, i' a ≫ valueHom k (B a) (Y a) (r a) = 𝟙 _ := fun a => by
      refine (Category.assoc ..).trans
        ((congrArg _ ((completionIso k C).hom_inv_id_app_assoc ⟨B a⟩ _)).trans ?_)
      exact ((completionFunctor k C).map_comp _ _).symm.trans
        ((congrArg _ (hir a)).trans ((completionFunctor k C).map_id _))
    refine (toOfficial_classMap k h r _).trans ?_
    refine (congrArg _ (LinearEquiv.symm_apply_apply _ _)).trans ?_
    refine (BoundarySpace.pair_valueEquiv k _ _).trans ?_
    rw [BoundarySpace.map_map, boxOut_comp_boxIn k key, BoundarySpace.map_id, LinearMap.id_apply]
  · have : (Canon.StringNet.CircleObject.inclusion (k := k) (C := C)).Full :=
      inferInstanceAs (Mat_.embedding (Canon.StringNet.CircleObject k C) ⋙ toKaroubi _).Full
    choose g hg using fun a => Canon.StringNet.CircleObject.inclusion.map_surjective
      (X := (⟨V a⟩ : Canon.StringNet.CircleObject k C)) (Y := ⟨B a⟩) (φ a ≫ i a)
    have key : ∀ a, valueHom k (V a) (Y a) (φ a) ≫ i' a =
        (circleEmbedding k C).map ((circleFunctor k C).map (g a)) := fun a => by
      refine (Category.assoc ..).trans ((Iso.inv_comp_eq ((completionIso k C).app ⟨V a⟩)).2 ?_)
      refine Eq.trans ?_ ((completionIso k C).hom.naturality (g a))
      exact (Category.assoc ..).symm.trans (congrArg (· ≫ (completionIso k C).hom.app ⟨B a⟩)
        (((completionFunctor k C).map_comp _ _).symm.trans (congrArg _ (hg a).symm)))
    rw [LinearMap.comp_apply, toOfficial_classMap]
    refine (congrArg (fun y => classMap k r (circlesEquiv k hC h B
      (BoundarySpace.valueEquiv k (fun a => listed (B a)) y)))
        ((BoundarySpace.map_pair k _ _ _).trans
          (congrArg (fun ψ => BoundarySpace.pair k _ ψ _) (boxIn_comp_boxOut k key)))).trans ?_
    refine (congrArg (fun y => classMap k r (circlesEquiv k hC h B y))
      ((BoundarySpace.valueEquiv_pair k _ _).trans
        (LinearMap.congr_fun (c.act_tprod k _) _))).trans ?_
    refine (classMap_insertSpace k h g r _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    simp only [hg, Category.assoc, hir, Category.comp_id]
    rfl

end Topological

end Links5.StringNet

end
