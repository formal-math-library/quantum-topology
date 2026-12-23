import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GeneratingMap

/-!
# Products of crystals with inverse images of modules over the operators

A module over the differential operators of a smooth algebra is a crystal on the affine scheme.  If
a prestack maps to this scheme, then the cohomology modules of the products of its crystals with the
inverse image of the module are, on smooth charts, products of modules, naturally in the module.

## Main definitions and results

* `SatakeTheory.Transforms.moduleCrystal`: the crystals of modules.
* `SatakeTheory.Transforms.exists_moduleProducts`: the products.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (singleFunctor)
open SmoothCrystals (functionsModule)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (S : CommAlgCat.{u} k) [Algebra.Smooth k S]

/-- The crystals of modules over the operators. -/
def moduleCrystal : ModuleCat.{u} (differentialOperators k S) ⥤ Crystals (affinePoints S) :=
  singleFunctor (ModuleCat.{u} (differentialOperators k S)) 0 ⋙ crystal k S ⋙
    Crystals.ofStable (affinePoints S)

/-- On the universal chart the crystal of a module is the module. -/
theorem nonempty_chartComplex_moduleCrystal :
    Nonempty (moduleCrystal S ⋙ Crystals.toStable (affinePoints S) ⋙
      chartComplex (universalPoint S) ≅
        singleFunctor (ModuleCat.{u} (differentialOperators k S)) 0) := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
    StableHomotopy (DerivedGeometry.Prestack.isStableCategory_qcoh (affinePoints S).deRham) :=
      crystal k S
  have : E.IsEquivalence := isEquivalence_crystal k S
  obtain ⟨i⟩ := nonempty_chartComplex_universalPoint S
  exact ⟨Functor.isoWhiskerLeft (moduleCrystal S) i ≪≫
    Functor.isoWhiskerLeft (singleFunctor _ 0 ⋙ E) (Functor.isoWhiskerRight
      (Crystals.ofStable (affinePoints S)).asEquivalence.unitIso.symm E.inv) ≪≫
    Functor.isoWhiskerLeft (singleFunctor _ 0) E.asEquivalence.unitIso.symm⟩

variable {S} {X : ClassicalPrestack k}
  (t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory) {w : X.obj}
  [Algebra.Smooth k (X.p.obj w)] (ht : (affineImage t w).hom.toRingHom.Smooth) {m : ℕ}
  (e : CoordinateSystem k (X.p.obj w) (Fin m)) (i : ℤ)

variable (S) in
/-- The modules over the operators that are projective over the functions. -/
abbrev flatModules : ObjectProperty (ModuleCat.{u} (differentialOperators k S)) :=
  fun M => @Module.Projective S _ M _ (functionsModule M)

include ht e in
/-- **Cohomology of products with inverse images of modules**. -/
theorem exists_moduleProducts :
    ∃ τ : ∀ (M : (flatModules S).FullSubcategory) (F : Crystals X), (pointCohomology w i).obj F →+
        M.obj →+ (pointCohomology w i).obj
          ((Crystals.pull t).obj ((moduleCrystal S).obj M.obj) ⊗ F),
      (∀ {M M' : (flatModules S).FullSubcategory} (f : M.obj ⟶ M'.obj) {F F' : Crystals X}
          (g : F ⟶ F') x y,
        (pointCohomology w i).map ((Crystals.pull t).map ((moduleCrystal S).map f) ⊗ₘ g)
          (τ M F x y) = τ M' F' ((pointCohomology w i).map g x) (f y)) ∧
      ∀ M F, IsRelativeProduct (affineImage t w).hom (τ M F) := by
  refine (nonempty_chartComplex_moduleCrystal S).elim fun β => ?_
  let J := (flatModules S).FullSubcategory
  let μ : J ⥤ ModuleCat.{u} (differentialOperators k S) := (flatModules S).ι
  refine (exists_pullProducts t (universalHom (t.obj w)) ht (M := μ ⋙ moduleCrystal S) (μ := μ)
    (Functor.isoWhiskerLeft μ β) e (add_zero i) fun M => M.property).elim fun ℓ h =>
      ⟨ℓ, fun {_ _} f {_ _} g x y => ?_, h.2⟩
  exact h.1 (ObjectProperty.homMk f) g x y

/-- A homomorphism whose values include generators is surjective. -/
theorem _root_.AddMonoidHom.surjective_of_closure {M N T T' : Type*} [AddGroup T] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup T'] {τ : M →+ N →+ T'} {g : T →+ T'}
    (h : AddSubgroup.closure (⋃ x, Set.range (τ x)) = ⊤) (hg : ∀ x y, ∃ z, g z = τ x y) :
    Function.Surjective g := by
  refine AddMonoidHom.range_eq_top.1 (top_unique (h.ge.trans ((AddSubgroup.closure_le _).2
    (Set.iUnion_subset fun x => ?_))))
  rintro _ ⟨y, rfl⟩
  exact hg x y

/-- Values of a functor on maps of one factor. -/
theorem map_whiskerRight_eq {C R : Type*} [Category* C] [MonoidalCategory C] [Ring R]
    {H : C ⥤ ModuleCat R} {K K' F : C} {a : K ⟶ K'} {G : H.obj F → H.obj (K' ⊗ F)}
    {z : H.obj (K ⊗ F)} {x : H.obj F} (h : H.map (a ⊗ₘ 𝟙 F) z = G (H.map (𝟙 F) x)) :
    H.map (a ▷ F) z = G x := by
  rwa [tensorHom_id, H.map_id] at h

include ht e in
/-- Surjective maps of modules are surjective on the cohomology of such products. -/
theorem surjective_map_moduleCrystal {M M' : (flatModules S).FullSubcategory} {f : M.obj ⟶ M'.obj}
    (hf : Function.Surjective f) (F : Crystals X) : Function.Surjective
      ((pointCohomology w i).map ((Crystals.pull t).map ((moduleCrystal S).map f) ▷ F)) := by
  refine (exists_moduleProducts t ht e i).elim fun τ hτ => ?_
  let H := pointCohomology w i
  let a := (Crystals.pull t).map ((moduleCrystal S).map f)
  refine AddMonoidHom.surjective_of_closure (g := (H.map (a ▷ F)).hom.toAddMonoidHom)
    (hτ.2 M' F).closure_eq_top fun x y => ?_
  obtain ⟨y, rfl⟩ := hf y
  exact ⟨τ M F x y, map_whiskerRight_eq (H := H) (G := fun x => τ M' F x (f y))
    (hτ.1 f (𝟙 F) x y)⟩

end SatakeTheory.Transforms

end
