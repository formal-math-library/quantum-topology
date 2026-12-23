import Canon.LanglandsStatement.SatakeTorus.Convolution
import Canon.Lemmas.StatementNotions.SatakeTorus.ConstantCrystal
import Canon.Lemmas.StatementNotions.SatakeTorus.ConvolutionUnique
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# De Rham cohomology is the direct image to the point

Crystals on the point are vector spaces.  The inverse image of such a crystal along the map from the
affine Grassmannian of a torus to the point is a constant crystal, and the maps to it from an
equivariant D-module `A` are the linear maps out of the sum of the values of `A` at the rational
points.  So this sum, the de Rham cohomology of `A`, is its direct image to the point.

## Main results

* `RefinedNotions.TorusDModule.pointCrystals`: crystals on the point are vector spaces.
* `RefinedNotions.TorusDModule.deRhamDirectImage`: de Rham cohomology is the direct image.
* `RefinedNotions.TorusDModule.deltaCorepresents`: a delta module represents the value at its point.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement Opposite
open StatementNotions.SatakeTorus

namespace RefinedNotions.TorusDModule

open scoped Classical

section Point

variable (k : Type u) [Field k]

/-- The point, as a functor of points. -/
abbrev point : CommAlgCat.{u} k ⥤ Type w := (Functor.const _).obj PUnit

/-- The value over `k` of a crystal on the point. -/
def pointValue : Crystal (point.{u, w} k) ⥤ ModuleCat.{u} k where
  obj W := W.value (CommAlgCat.of k k) PUnit.unit
  map φ := Crystal.valueMap φ (CommAlgCat.of k k) PUnit.unit

variable {k}

/-- The map between the values of a crystal on the point along a map of algebras. -/
abbrev pointTransition (W : Crystal (point.{u, w} k)) {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    W.value R PUnit.unit →ₛₗ[f.hom.toRingHom] W.value S PUnit.unit :=
  W.transition f rfl

instance : (pointValue.{u, w} k).Faithful where
  map_injective {W W'} φ ψ h := Crystal.hom_ext fun R y => ModuleCat.hom_ext <|
    W.ext_transition (scalarMap R) (y := PUnit.unit) rfl fun v => by
      rw [Crystal.valueMap_transition, Crystal.valueMap_transition]
      exact congrArg (fun g => W'.transition (scalarMap R) rfl (g.hom v)) h

/-- The map at all algebras of a linear map of values over `k`. -/
def pointMapAt {W W' : Crystal (point.{u, w} k)} (g : (pointValue k).obj W ⟶ (pointValue k).obj W')
    (R : CommAlgCat.{u} k) : W.value R PUnit.unit →ₗ[R] W'.value R PUnit.unit :=
  W.desc (scalarMap R) rfl ((pointTransition W' (scalarMap R)).comp g.hom)

theorem pointMapAt_transition {W W' : Crystal (point.{u, w} k)}
    (g : (pointValue k).obj W ⟶ (pointValue k).obj W') (R : CommAlgCat.{u} k)
    (v : W.value (CommAlgCat.of k k) PUnit.unit) :
    pointMapAt g R (pointTransition W (scalarMap R) v) =
      pointTransition W' (scalarMap R) (g.hom v) :=
  W.desc_transition (scalarMap R) rfl _ v

/-- Semilinear maps out of a value of a crystal on the point agree when they do on the values over
`k`. -/
theorem pointValue_ext (W : Crystal (point.{u, w} k)) {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    {P : Type u} [AddCommGroup P] [Module S P]
    {L L' : W.value R PUnit.unit →ₛₗ[f.hom.toRingHom] P}
    (h : ∀ v, L (pointTransition W (scalarMap R) v) = L' (pointTransition W (scalarMap R) v)) :
    L = L' := by
  let _ : Module R P := Module.compHom P f.hom.toRingHom
  let D (L : W.value R PUnit.unit →ₛₗ[f.hom.toRingHom] P) : W.value R PUnit.unit →ₗ[R] P :=
    { toFun := L
      map_add' := map_add L
      map_smul' := L.map_smulₛₗ }
  exact LinearMap.ext fun x => LinearMap.congr_fun
    (W.ext_transition (scalarMap R) rfl h : D L = D L') x

/-- The values over `k` go to one another along the maps of algebras. -/
theorem pointTransition_scalarMap (W : Crystal (point.{u, w} k)) {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (v : W.value (CommAlgCat.of k k) PUnit.unit) :
    pointTransition W f (pointTransition W (scalarMap R) v) = pointTransition W (scalarMap S) v :=
  have h : scalarMap R ≫ f = scalarMap S := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  (W.transition_comp (scalarMap R) f rfl rfl rfl v).symm.trans (W.transition_congr h rfl rfl v)

/-- The maps at all algebras commute with the maps of algebras. -/
theorem pointMapAt_comp {W W' : Crystal (point.{u, w} k)}
    (g : (pointValue k).obj W ⟶ (pointValue k).obj W') {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (v : W.value R PUnit.unit) :
    pointMapAt g S (pointTransition W f v) = pointTransition W' f (pointMapAt g R v) :=
  LinearMap.congr_fun (pointValue_ext W f (L := (pointMapAt g S).comp (pointTransition W f))
    (L' := (pointTransition W' f).comp (pointMapAt g R)) fun v => by
      change pointMapAt g S (pointTransition W f (pointTransition W (scalarMap R) v)) =
        pointTransition W' f (pointMapAt g R (pointTransition W (scalarMap R) v))
      rw [pointTransition_scalarMap, pointMapAt_transition, pointMapAt_transition]
      exact (pointTransition_scalarMap W' f _).symm) v

instance : (pointValue.{u, w} k).Full where
  map_surjective {W W'} g :=
    ⟨Crystal.homMk (fun R _ => ModuleCat.ofHom (pointMapAt g R)) fun f _ _ _ v =>
        pointMapAt_comp g f v, ModuleCat.hom_ext <| LinearMap.ext fun v => by
      have h (W : Crystal (point.{u, w} k)) (v : W.value (CommAlgCat.of k k) PUnit.unit) :
          pointTransition W (scalarMap (CommAlgCat.of k k)) v = v :=
        have h : scalarMap (CommAlgCat.of k k) = 𝟙 _ :=
          CommAlgCat.hom_ext (Subsingleton.elim _ _)
        (W.transition_congr h rfl rfl v).trans (W.transition_id rfl v)
      exact (congrArg (pointMapAt g _) (h W v)).symm.trans
        ((pointMapAt_transition g (CommAlgCat.of k k) v).trans (h W' _))⟩

instance : (pointValue.{u, w} k).EssSurj where
  mem_essImage V := ⟨constantCrystal (point k) (Module.Basis.ofVectorSpaceIndex k V),
    ⟨(Module.Basis.ofVectorSpace k V).repr.symm.toModuleIso⟩⟩

instance : (pointValue.{u, w} k).IsEquivalence where

variable (k) in
/-- **Crystals on the point are vector spaces.** -/
def pointCrystals : Crystal (point.{u, w} k) ≌ ModuleCat.{u} k :=
  (pointValue k).asEquivalence

variable (k) in
/-- The crystal of a vector space is left adjoint to taking the value over `k`. -/
def pointAdjunction : (pointCrystals.{u, w} k).inverse ⊣ pointValue k :=
  (pointCrystals k).symm.toAdjunction

/-- The map from a functor of points to the point. -/
def toPoint (F : CommAlgCat.{u} k ⥤ Type w) : F ⟶ point.{u, w} k where
  app _ := ↾fun _ => PUnit.unit

end Point

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- A map from a crystal to the inverse image of a crystal on the point is a family of linear maps
out of the values at the rational points. -/
def homInverseImageEquiv (A : Crystal (loopQuotient k (AddMonoidAlgebra k M)))
    (W : Crystal (point k)) :
    (A ⟶ (Crystal.inverseImage (toPoint _)).obj W) ≃
      ∀ y : TorusGrassmannianPoints k M, rationalValue A y ⟶ (pointValue k).obj W where
  toFun φ y := Crystal.valueMap φ (CommAlgCat.of k k) (constPoint _ y)
  invFun f := crystalMap (B := (Crystal.inverseImage (toPoint _)).obj W) f
  left_inv _ := crystalHom_ext _ fun y => valueMap_crystalMap _ y
  right_inv f := funext fun y =>
    valueMap_crystalMap (B := (Crystal.inverseImage (toPoint _)).obj W) f y

/-- The linear map out of a line that takes a generator to a given element. -/
def lineMap {L V : ModuleCat.{u} k} (e : k ≃ₗ[k] L) (v : V) : L ⟶ V :=
  ModuleCat.ofHom ((LinearMap.toSpanSingleton k V v).comp e.symm.toLinearMap)

theorem lineMap_apply {L V : ModuleCat.{u} k} (e : k ≃ₗ[k] L) (v : V) : lineMap e v (e 1) = v := by
  change e.symm (e 1) • v = v
  rw [LinearEquiv.symm_apply_apply, one_smul]

variable [IsAlgClosed k] [CharZero k]

/-- A linear map out of the de Rham cohomology is a family of linear maps out of the values at the
rational points. -/
def deRhamHomEquiv (A : TorusDModule k M) (V : ModuleCat.{u} k) :
    ((deRhamCohomology k M).obj A ⟶ V) ≃
      ∀ y : TorusGrassmannianPoints k M, rationalValue A.crystal y ⟶ V where
  toFun f y := Sigma.ι (fun y => (TorusDModule.fibre y).obj A) y ≫ f
  invFun f := Sigma.desc f
  left_inv _ := Sigma.hom_ext _ _ fun y => Sigma.ι_desc _ y
  right_inv _ := funext fun y => Sigma.ι_desc _ y

/-- Maps from the crystal on the point given by the de Rham cohomology are maps from the D-module to
inverse images. -/
def directImageEquiv (A : TorusDModule k M) (W : Crystal (point k)) :
    ((pointCrystals k).inverse.obj ((deRhamCohomology k M).obj A) ⟶ W) ≃
      (A.crystal ⟶ (Crystal.inverseImage (toPoint _)).obj W) :=
  ((pointAdjunction k).homEquiv _ W).trans
    ((deRhamHomEquiv A _).trans (homInverseImageEquiv A.crystal W).symm)

/-- The map at a rational point is the restriction to the summand of that point. -/
theorem valueMap_directImageEquiv (A : TorusDModule k M) {W : Crystal (point k)}
    (f : (pointCrystals k).inverse.obj ((deRhamCohomology k M).obj A) ⟶ W) :
    homInverseImageEquiv A.crystal W (directImageEquiv A W f) =
      deRhamHomEquiv A _ ((pointAdjunction k).homEquiv _ W f) :=
  (homInverseImageEquiv A.crystal W).apply_symm_apply _

/-- **De Rham cohomology is the direct image to the point**: maps from the crystal on the point that
it gives are maps from the D-module to inverse images. -/
def deRhamDirectImage (A : TorusDModule k M) :
    (Crystal.inverseImage (toPoint (loopQuotient k (AddMonoidAlgebra k M))) ⋙
      coyoneda.obj (op A.crystal)).CorepresentableBy
        ((pointCrystals k).inverse.obj ((deRhamCohomology k M).obj A)) where
  homEquiv {W} := directImageEquiv A W
  homEquiv_comp {_ W'} g f := (homInverseImageEquiv A.crystal W').injective <|
    ((valueMap_directImageEquiv A (f ≫ g)).trans (congrArg (deRhamHomEquiv A _)
      ((pointAdjunction k).homEquiv_naturality_right f g))).trans <| funext fun y =>
        (Category.assoc _ _ _).symm.trans <| congrArg (· ≫ (pointValue k).map g)
          (congrFun (valueMap_directImageEquiv A f) y).symm

/-- **De Rham cohomology of maps is their direct image.** -/
theorem deRhamDirectImage_naturality {A B : TorusDModule k M} (φ : A ⟶ B) {W : Crystal (point k)}
    (f : (pointCrystals k).inverse.obj ((deRhamCohomology k M).obj B) ⟶ W) :
    (deRhamDirectImage A).homEquiv
        ((pointCrystals k).inverse.map ((deRhamCohomology k M).map φ) ≫ f) =
      φ.1 ≫ (deRhamDirectImage B).homEquiv f :=
  (homInverseImageEquiv A.crystal W).injective <|
    ((valueMap_directImageEquiv A _).trans (congrArg (deRhamHomEquiv A _)
      ((pointAdjunction k).homEquiv_naturality_left _ f))).trans <| funext fun y =>
        (Limits.Sigma.ι_map_assoc (fun y => (TorusDModule.fibre y).map φ) y _).trans <|
          congrArg ((TorusDModule.fibre y).map φ ≫ ·)
            (congrFun (valueMap_directImageEquiv B f) y).symm

/-- A family of linear maps between the values at the rational points is a map of D-modules. -/
def homOfValues {A B : TorusDModule k M}
    (f : ∀ y, rationalValue A.crystal y ⟶ rationalValue B.crystal y) : A ⟶ B :=
  ⟨crystalMap f, A.equivariance.valueMap_comm B.equivariance _⟩

theorem map_homOfValues {A B : TorusDModule k M}
    (f : ∀ y, rationalValue A.crystal y ⟶ rationalValue B.crystal y)
    (y : TorusGrassmannianPoints k M) : (TorusDModule.fibre y).map (homOfValues f) = f y :=
  valueMap_crystalMap f y

/-! ### Delta modules -/

variable (y : TorusGrassmannianPoints k M)

/-- The family of values of a delta module. -/
abbrev deltaFamily : GradedObject (TorusGrassmannianPoints k M) (ModuleCat.{u} k) :=
  (GradedObject.single y).obj (𝟙_ (ModuleCat.{u} k))

/-- The value of the delta module at its point is the field. -/
def deltaValueEquiv : k ≃ₗ[k] rationalValue (delta y).crystal y :=
  (GradedObject.singleObjApplyIso y (𝟙_ (ModuleCat.{u} k))).symm.toLinearEquiv.trans
    (familyValueEquiv (deltaFamily y) y)

/-- The delta module is zero at the other points. -/
theorem subsingleton_delta {y z : TorusGrassmannianPoints k M} (h : z ≠ y) :
    Subsingleton (rationalValue (delta y).crystal z) := by
  have h₀ : IsZero (deltaFamily y z) := (isZero_zero _).of_iso <|
    (GradedObject.isInitialSingleObjApply y (𝟙_ (ModuleCat.{u} k)) z h).uniqueUpToIso
      (isZero_zero _).isInitial
  have : Subsingleton (deltaFamily y z) := ModuleCat.subsingleton_of_isZero h₀
  exact (familyValueEquiv (deltaFamily y) z).symm.toEquiv.subsingleton

variable {y} {A : TorusDModule k M}

/-- A map from a delta module is determined by the image of the generator. -/
theorem delta_hom_ext {φ ψ : delta y ⟶ A}
    (h : (TorusDModule.fibre y).map φ (deltaValueEquiv y 1) =
      (TorusDModule.fibre y).map ψ (deltaValueEquiv y 1)) : φ = ψ :=
  Subtype.ext <| crystalHom_ext _ fun z => ModuleCat.hom_ext <| LinearMap.ext fun v => by
    rcases eq_or_ne z y with rfl | hz
    · obtain ⟨c, rfl⟩ := (deltaValueEquiv z).surjective v
      rw [← mul_one c, ← smul_eq_mul, map_smul, map_smul, map_smul]
      exact congrArg (c • ·) h
    · have := subsingleton_delta hz
      rw [Subsingleton.elim v 0, map_zero, map_zero]

/-- The maps between the values at the rational points that take the generator to a given
element. -/
def deltaValueMaps (a : rationalValue A.crystal y) :
    ∀ z, rationalValue (delta y).crystal z ⟶ rationalValue A.crystal z :=
  Function.update (fun _ => 0) y (lineMap (deltaValueEquiv y) a)

/-- The map from a delta module that takes the generator to a given element. -/
def deltaDesc (a : rationalValue A.crystal y) : delta y ⟶ A :=
  homOfValues (deltaValueMaps a)

theorem map_deltaDesc (a : rationalValue A.crystal y) :
    (TorusDModule.fibre y).map (deltaDesc a) (deltaValueEquiv y 1) = a := by
  have h : (TorusDModule.fibre y).map (deltaDesc a) = lineMap (deltaValueEquiv y) a :=
    (map_homOfValues (deltaValueMaps a) y).trans (Function.update_self ..)
  exact (congrArg (fun f => f.hom (deltaValueEquiv y 1)) h).trans (lineMap_apply _ a)

variable (y) in
/-- **The delta module at `y` represents the value at `y`**: maps from it to `A` are the elements of
the value of `A` at `y`, naturally in `A`. -/
def deltaCorepresents :
    (TorusDModule.fibre y ⋙ forget (ModuleCat.{u} k)).CorepresentableBy (delta y) where
  homEquiv :=
    { toFun := fun φ => (TorusDModule.fibre y).map φ (deltaValueEquiv y 1)
      invFun := fun a => deltaDesc a
      left_inv := fun _ => delta_hom_ext (map_deltaDesc _)
      right_inv := fun a => map_deltaDesc a }
  homEquiv_comp _ _ := rfl

end RefinedNotions.TorusDModule

end
