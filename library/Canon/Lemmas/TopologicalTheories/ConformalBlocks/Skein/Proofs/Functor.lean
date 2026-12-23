/-
The functor of labelled marked surfaces of a graph functor, with its disjoint unions.
-/
import Canon.Lemmas.Bordism.LabeledOperations
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.Union
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The functor and the union isomorphisms of Turaev's construction

A graph functor with finite-dimensional spaces gives a functor on labelled marked surfaces: a
surface goes to the space of its decorated surface and a morphism `(f, s)` to the map of a
mapping cylinder of weight `-s`.  The product of the graph functor makes the isomorphisms of
disjoint unions, natural and associative, and the space of an empty surface is a line.

## Main definitions

* `FarTopology.ConformalBlocks.morphismFunctor`: the functor.
* `FarTopology.ConformalBlocks.unionEquiv`: the isomorphism of a disjoint union.

## Main results

* `FarTopology.ConformalBlocks.exists_map_morphismFunctor_eq`,
  `FarTopology.ConformalBlocks.exists_unionEquiv_symm_eq`: both are given by the cobordisms of
  Turaev's construction.
* `FarTopology.ConformalBlocks.unionEquiv_map`, `FarTopology.ConformalBlocks.unionEquiv_assoc`,
  `FarTopology.ConformalBlocks.finrank_morphismFunctor_of_isEmpty`: the laws.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {Λ : Type}
  {δ : ∀ S, SurfaceDecoration S} {col : Λ → C} {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)
  (hfin : ∀ X : Labeled Λ, Module.Finite ℂ (obj (decorationOf δ col X)))

/-- **The functor of a graph functor on labelled marked surfaces**: the space of the decorated
surface and the map of a cobordism of the morphism. -/
def morphismFunctor : Labeled Λ ⥤ FGModuleCat.{0} ℂ where
  obj X := ⟨obj (decorationOf δ col X), hfin X⟩
  map f := ObjectProperty.homMk (map (exists_isMorphismCobordism (δ := δ) (col := col) f).choose)
  map_id X := ObjectProperty.hom_ext _
    (map_eq_id_of_isMorphismCobordism hZ (exists_isMorphismCobordism (𝟙 X)).choose_spec)
  map_comp f g := ObjectProperty.hom_ext _
    (map_comp_of_isMorphismCobordism hZ (exists_isMorphismCobordism f).choose_spec
      (exists_isMorphismCobordism g).choose_spec
      (exists_isMorphismCobordism (f ≫ g)).choose_spec).symm

/-- Every cobordism of a morphism has the map of the functor. -/
theorem hom_map_morphismFunctor {X Y : Labeled Λ} {f : X ⟶ Y}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    (hM : IsMorphismCobordism δ col f M) : ((morphismFunctor hZ hfin).map f).hom = map M :=
  map_eq_of_isMorphismCobordism hZ (exists_isMorphismCobordism f).choose_spec hM

/-- **A morphism acts as one of its cobordisms.** -/
theorem exists_map_morphismFunctor_eq {X Y : Labeled Λ} (f : X ⟶ Y) :
    ∃ M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y),
      IsMorphismCobordism δ col f M ∧
        ∀ x, (morphismFunctor hZ hfin).map f x = (map M).hom x := by
  obtain ⟨M, hM⟩ := exists_isMorphismCobordism (δ := δ) (col := col) f
  exact ⟨M, hM, fun x => congrArg (fun a => a.hom x) (hom_map_morphismFunctor hZ hfin hM)⟩

/-- The product of the theory followed by the cylinder of a disjoint union. -/
def unionProductIso (X Y : Labeled Λ) :
    obj (decorationOf δ col X) ⊗ obj (decorationOf δ col Y) ≅
      obj (decorationOf δ col (X.sum Y)) :=
  haveI := isIso_map_unionCylinder hZ
    (exists_unionCylinder (δ := δ) (col := col) X Y).choose_spec
  μ _ _ ≪≫ asIso (map (exists_unionCylinder (δ := δ) (col := col) X Y).choose)

/-- **The isomorphism of a disjoint union**: the inverse of the product of the theory. -/
def unionEquiv (X Y : Labeled Λ) :
    (morphismFunctor hZ hfin).obj (X.sum Y) ≃ₗ[ℂ]
      (morphismFunctor hZ hfin).obj X ⊗[ℂ] (morphismFunctor hZ hfin).obj Y :=
  (unionProductIso hZ X Y).symm.toLinearEquiv

/-- **The inverse is the product of the theory** followed by a cylinder of the identity. -/
theorem exists_unionEquiv_symm_eq (X Y : Labeled Λ) :
    ∃ M : DecoratedCobordism ((decorationOf δ col X).sum (decorationOf δ col Y))
        (decorationOf δ col (X.sum Y)),
      M.IsMappingCylinder (Diffeomorph.refl _ (X.sum Y).toMarkedSurface.surface.carrier _) ∧
      ∀ (x : (morphismFunctor hZ hfin).obj X) (y : (morphismFunctor hZ hfin).obj Y),
        (unionEquiv hZ hfin X Y).symm (x ⊗ₜ y) =
          (map M).hom ((μ (decorationOf δ col X) (decorationOf δ col Y)).hom.hom (x ⊗ₜ y)) :=
  ⟨(exists_unionCylinder (δ := δ) (col := col) X Y).choose,
    (exists_unionCylinder (δ := δ) (col := col) X Y).choose_spec, fun _ _ => rfl⟩

/-- **The isomorphisms of disjoint unions are natural.** -/
theorem unionEquiv_map {X X' Y Y' : Labeled Λ} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : X.sum Y ⟶ X'.sum Y')
    (hh : h.toMorphism = Morphism.sum f.toMorphism g.toMorphism)
    (x : (morphismFunctor hZ hfin).obj (X.sum Y)) :
    unionEquiv hZ hfin X' Y' ((morphismFunctor hZ hfin).map h x) =
      TensorProduct.map ((morphismFunctor hZ hfin).map f).hom.hom
        ((morphismFunctor hZ hfin).map g).hom.hom (unionEquiv hZ hfin X Y x) := by
  have key : (((morphismFunctor hZ hfin).map f).hom ⊗ₘ ((morphismFunctor hZ hfin).map g).hom) ≫
      (unionProductIso hZ X' Y').hom =
      (unionProductIso hZ X Y).hom ≫ ((morphismFunctor hZ hfin).map h).hom := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact map_unionCylinder_natural hZ hh (exists_isMorphismCobordism f).choose_spec
      (exists_isMorphismCobordism g).choose_spec (exists_isMorphismCobordism h).choose_spec
      (exists_unionCylinder X Y).choose_spec (exists_unionCylinder X' Y').choose_spec
  obtain ⟨t, rfl⟩ := (unionEquiv hZ hfin X Y).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  refine (unionEquiv hZ hfin X' Y').symm.injective ?_
  rw [LinearEquiv.symm_apply_apply]
  exact (congrArg (fun a => a.hom t) key).symm

/-- **The isomorphisms of disjoint unions are associative.** -/
theorem unionEquiv_assoc (X Y Z : Labeled Λ)
    (x : (morphismFunctor hZ hfin).obj ((X.sum Y).sum Z)) :
    TensorProduct.assoc ℂ ((morphismFunctor hZ hfin).obj X) ((morphismFunctor hZ hfin).obj Y)
        ((morphismFunctor hZ hfin).obj Z)
        (TensorProduct.map (unionEquiv hZ hfin X Y).toLinearMap LinearMap.id
          (unionEquiv hZ hfin (X.sum Y) Z x)) =
      TensorProduct.map LinearMap.id (unionEquiv hZ hfin Y Z).toLinearMap
        (unionEquiv hZ hfin X (Y.sum Z)
          ((morphismFunctor hZ hfin).map (Labeled.sumAssoc X Y Z) x)) := by
  have key : ((unionProductIso hZ X Y).hom ▷ obj (decorationOf δ col Z)) ≫
      (unionProductIso hZ (X.sum Y) Z).hom ≫
        ((morphismFunctor hZ hfin).map (Labeled.sumAssoc X Y Z)).hom =
      (α_ _ _ _).hom ≫ (obj (decorationOf δ col X) ◁ (unionProductIso hZ Y Z).hom) ≫
        (unionProductIso hZ X (Y.sum Z)).hom := by
    simp only [unionProductIso, Iso.trans_hom, asIso_hom]
    exact map_unionCylinder_assoc hZ (exists_isMorphismCobordism _).choose_spec
      (exists_unionCylinder X Y).choose_spec (exists_unionCylinder (X.sum Y) Z).choose_spec
      (exists_unionCylinder Y Z).choose_spec (exists_unionCylinder X (Y.sum Z)).choose_spec
  obtain ⟨t, rfl⟩ := (unionEquiv hZ hfin (X.sum Y) Z).symm.surjective x
  obtain ⟨s, rfl⟩ := (TensorProduct.congr (unionEquiv hZ hfin X Y).symm
    (LinearEquiv.refl ℂ ((morphismFunctor hZ hfin).obj Z))).surjective t
  rw [LinearEquiv.apply_symm_apply]
  have hs : TensorProduct.map (unionEquiv hZ hfin X Y).toLinearMap LinearMap.id
      (TensorProduct.congr (unionEquiv hZ hfin X Y).symm (LinearEquiv.refl ℂ _) s) = s := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  rw [hs]
  have h := congrArg (fun a => a.hom s) key
  refine Eq.trans ?_ (congrArg (fun v => TensorProduct.map LinearMap.id
    (unionEquiv hZ hfin Y Z).toLinearMap (unionEquiv hZ hfin X (Y.sum Z) v)) h.symm)
  refine Eq.trans ?_ (congrArg (TensorProduct.map LinearMap.id
    (unionEquiv hZ hfin Y Z).toLinearMap)
    ((unionEquiv hZ hfin X (Y.sum Z)).apply_symm_apply _).symm)
  have hw : ∀ v : (morphismFunctor hZ hfin).obj X ⊗[ℂ]
      ((morphismFunctor hZ hfin).obj Y ⊗[ℂ] (morphismFunctor hZ hfin).obj Z),
      TensorProduct.map LinearMap.id (unionEquiv hZ hfin Y Z).toLinearMap
        (TensorProduct.map LinearMap.id (unionEquiv hZ hfin Y Z).symm.toLinearMap v) = v := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  exact (hw _).symm

/-- **The space of an empty surface is a line.** -/
theorem finrank_morphismFunctor_of_isEmpty (X : Labeled Λ)
    [IsEmpty X.toMarkedSurface.surface.carrier] :
    Module.finrank ℂ ((morphismFunctor hZ hfin).obj X) = 1 := by
  have : IsEmpty (decorationOf δ col X).surface.carrier := ‹_›
  let e : (decorationOf δ col X).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (DecoratedSurface.empty (C := C)).surface.carrier :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun a => isEmptyElim a
      contMDiff_invFun := fun a => isEmptyElim a }
  have hr : SameRays (MarkedPoint.map e '' (decorationOf δ col X).marks)
      (DecoratedSurface.empty (C := C)).marks :=
    ⟨fun p _ => isEmptyElim p.pt, fun p _ => isEmptyElim p.pt⟩
  have hr' : SameRays (MarkedPoint.map e.symm '' (DecoratedSurface.empty (C := C)).marks)
      (decorationOf δ col X).marks :=
    ⟨fun p _ => isEmptyElim p.pt, fun p _ => isEmptyElim p.pt⟩
  obtain ⟨A, hA⟩ := exists_cylinder_of_preserves e (fun a => isEmptyElim a) hr
  obtain ⟨B, hB⟩ := exists_cylinder_of_preserves e.symm (fun a => isEmptyElim a) hr'
  have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
    (X := (DecoratedSurface.empty (C := C)).surface.carrier) 1
  have := subsingleton_singularCohomology_of_isEmpty (R := ℝ) (A := ℝ)
    (X := (decorationOf δ col X).surface.carrier) 1
  obtain ⟨I, hI, eI⟩ := comp_of_sameRays (R := decorationOf δ col X)
    (T := decorationOf δ col X) (fun a => isEmptyElim a) (Subsingleton.elim _ _) hr' hZ
    ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  obtain ⟨J, hJ, eJ⟩ := comp_of_sameRays (R := DecoratedSurface.empty (C := C))
    (T := DecoratedSurface.empty (C := C)) (fun a => isEmptyElim a) (Subsingleton.elim _ _) hr hZ
    ⟨B, hB, rfl⟩ ⟨A, hA, rfl⟩
  have hI' : e.trans e.symm = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun a => isEmptyElim a
  have hJ' : e.symm.trans e = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun a => isEmptyElim a
  let i : obj (decorationOf δ col X) ≅ 𝟙_ (ModuleCat.{0} ℂ) :=
    (⟨map A, map B, eI.symm.trans (hZ.map_id _ I (hI' ▸ hI)),
      eJ.symm.trans (hZ.map_id _ J (hJ' ▸ hJ))⟩ : obj (decorationOf δ col X) ≅
        obj DecoratedSurface.empty) ≪≫ ε.symm
  exact i.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

end FarTopology.ConformalBlocks

end
