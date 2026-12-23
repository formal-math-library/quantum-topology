/-
The values of a surface followed by another, and the whiskering of state-sum values.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.ColourDescent
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.GluedValues

/-!
# Surfaces followed by a surface, and whiskering

Let `h` be a surface from `m` circles to `n`, and let a state of a triangulation `U` of `f ≫ h`
be given, linearly, by a state of a triangulation `T` of `f` and a morphism from the colours of
the outer circles to the value of `h` at those of the middle ones, naturally in the outer colours
and dinaturally in the middle ones.  Then values on `T` give values on `U`, bijective when the
simple colours of the middle circles identify the sums of the pairs with the states of `U`.  If
the rule commutes with the state sums of a cobordism and of its whiskering by `h`, the value of
the whiskered class is that of `h` applied to the value of the class.

## Main definitions

* `ShortProofs.TuraevViroExtended.whiskerObjectIso`: the value of `f ≫ h` is that of `h` at the
  value of `f`.

## Main results

* `ShortProofs.TuraevViroExtended.generatesSummands_dualColours`,
  `ShortProofs.TuraevViroExtended.mem_span_dualColourHom`: the dualised colours and their
  morphisms generate.
* `ShortProofs.TuraevViroExtended.cobordismValue_whiskerRight`: the value of a whiskered class.
* `ShortProofs.TuraevViroExtended.exists_glued_values`: the values on `U`.
* `ShortProofs.TuraevViroExtended.value_glued`: whiskering.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod TensorProduct DirectSum

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) {m n : ℕ}
  (h : TuraevViro.circles m ⟶ TuraevViro.circles n)

/-- The linear functor that the homomorphism assigns to a surface between circles. -/
abbrev middleMap : V.imageObj Z (TuraevViro.circles m) ⟶ V.imageObj Z (TuraevViro.circles n) :=
  Z.map h

/-- The value of a surface followed by `h` is that of `h` at the value of the surface. -/
def whiskerObjectIso (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m) :
    surfaceObject Z (f ≫ h) ≅ (middleMap Z h).functor.obj (surfaceObject Z f) :=
  FinSemisimpleLinCat.appIso (C := V.imageObj Z (BordismBicat 1).monoidal.tensorUnit.unit)
    (D := V.imageObj Z (TuraevViro.circles n)) (Z.mapComp f h)
    ((unitMap Z).functor.obj V.unitObj)

/-- The value of a whiskered class is the functor of the surface at the value of the class. -/
theorem cobordismValue_whiskerRight
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m} (η : f ⟶ f') :
    cobordismValue Z (η ▷ h) = (whiskerObjectIso Z h f).hom ≫
      (middleMap Z h).functor.map (cobordismValue Z η) ≫ (whiskerObjectIso Z h f').inv := by
  unfold cobordismValue
  rw [Pseudofunctor.map₂_whisker_right]
  rfl

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [IsAlgClosed k] in
/-- The objects of dualised colours generate the category of `m` circles. -/
theorem generatesSummands_dualColours (m : ℕ) : GeneratesSummands
    fun i : Fin m → DrinfeldCenter C => (circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ) := by
  have hu := isEquivalence_unitMap Z
  exact generatesSummands_colourObject (unitMap Z)
    (fun l => tensorMap Z TuraevViro.circleObj (TuraevViro.circles l))
    (generatesSummands_dual Z e) hu.essSurj (fun l => (isEquivalence_tensorMap Z _ _).essSurj) m

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] [IsAlgClosed k] in
/-- The morphisms of dualised colours span the morphisms between their objects. -/
theorem mem_span_dualColourHom {m : ℕ} (i i' : Fin m → DrinfeldCenter C)
    (φ : (circleProduct Z m).obj (fun j => e.functor.obj ((i j)ᘁ)) ⟶
      (circleProduct Z m).obj (fun j => e.functor.obj ((i' j)ᘁ))) :
    φ ∈ Submodule.span k (Set.range fun g : ∀ j, i' j ⟶ i j =>
      (circleProduct Z m).map fun j => e.functor.map ((g j)ᘁ)) := by
  have hu := isEquivalence_unitMap Z
  have hspan := mem_span_colourHom (unitMap Z)
    (fun l => tensorMap Z TuraevViro.circleObj (TuraevViro.circles l)) hu.full
    (fun l => (isEquivalence_tensorMap Z _ _).full) m
    (x := fun j => e.functor.obj ((i j)ᘁ)) (y := fun j => e.functor.obj ((i' j)ᘁ))
  refine Submodule.span_mono ?_ (hspan φ)
  rintro _ ⟨q, rfl⟩
  have hq : ∀ j, ∃ g : i' j ⟶ i j, e.functor.map (gᘁ) = q j := fun j => by
    obtain ⟨q', hq'⟩ := e.functor.map_surjective (q j)
    obtain ⟨g, hg⟩ := rightAdjointMate_surjective q'
    exact ⟨g, hg ▸ hq'⟩
  choose g hg using hq
  obtain rfl : (fun j => e.functor.map ((g j)ᘁ)) = q := funext hg
  exact ⟨g, rfl⟩

variable
  {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles m}
  {T : SurfaceTriangulation false f (markedPoint m)}
  {T' : SurfaceTriangulation false f' (markedPoint m)}
  {U : SurfaceTriangulation false (f ≫ h) (markedPoint n)}
  {U' : SurfaceTriangulation false (f' ≫ h) (markedPoint n)}

/-- **Values on a surface followed by `h`.**  A rule `J` which is natural in the outer colours,
dinatural in the middle ones and identifies the sum over a generating family of middle colours
with the states of `U` turns natural values on `T` into natural values on `U`. -/
theorem exists_glued_values {I : Type t} [DecidableEq I] (S : I → Fin m → DrinfeldCenter C)
    (hS : GeneratesSummands fun l => (circleProduct Z m).obj fun j => e.functor.obj ((S l j)ᘁ))
    (J : ∀ (Y : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C),
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
          (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩) →ₗ[k]
          LinearMap.range (U.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩))
    (hdin : ∀ (Y : Fin n → DrinfeldCenter C) (i i' : Fin m → DrinfeldCenter C)
      (g : ∀ j, i j ⟶ i' j) (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
        (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i' j)ᘁ)))
      (a : LinearMap.range (T.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩))
      (b : LinearMap.range (T.closure.projector k (fun j => (i' j : Center C)) ⟨r.1, r.2.1⟩)),
      b.1 = T.closure.colourMap k (fun j => g j) a.1 →
        J Y i' H b = J Y i (H ≫ (middleMap Z h).functor.map
          ((circleProduct Z m).map fun j => e.functor.map ((g j)ᘁ))) a)
    (hnatJ : ∀ (Y Y' : Fin n → DrinfeldCenter C) (i : Fin m → DrinfeldCenter C)
      (g : ∀ j, Y j ⟶ Y' j) (H : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
        (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ)))
      (a : LinearMap.range (T.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩)),
      (J Y' i ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ H) a).1 =
        U.closure.colourMap k (fun j => g j) (J Y i H a).1)
    (hbij : ∀ Y : Fin n → DrinfeldCenter C, Function.Bijective (DirectSum.toModule k I _ fun l =>
      TensorProduct.lift (J Y (S l))))
    (Φ : ∀ i : Fin m → DrinfeldCenter C,
      ((circleProduct Z m).obj (fun j => e.functor.obj ((i j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩))
    (hnat : ∀ (i i' : Fin m → DrinfeldCenter C) (g : ∀ j, i j ⟶ i' j)
      (x : (circleProduct Z m).obj (fun j => e.functor.obj ((i j)ᘁ)) ⟶ surfaceObject Z f),
      (Φ i' ((circleProduct Z m).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x)).1 =
        T.closure.colourMap k (fun j => g j) (Φ i x).1) :
    ∃ Ψ : ∀ Y : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (f ≫ h)) ≃ₗ[k]
          LinearMap.range (U.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩),
      (∀ Y i H x, Ψ Y (H ≫ (middleMap Z h).functor.map x ≫ (whiskerObjectIso Z h f).inv) =
        J Y i H (Φ i x)) ∧
      ∀ (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (y : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (f ≫ h)),
        (Ψ Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ y)).1 =
          U.closure.colourMap k (fun j => g j) (Ψ Y y).1 := by
  have hG := generatesSummands_dualColours Z e m
  choose Ψ hΨ using fun Y : Fin n → DrinfeldCenter C =>
    exists_linearEquiv_map_comp (F := (middleMap Z h).functor) hG hS (whiskerObjectIso Z h f)
      Φ (J Y) _ (mem_span_dualColourHom Z e) fun i i' φ hφ H x => by
        obtain ⟨g, rfl⟩ := hφ
        exact hdin Y i' i g H (Φ i' x) (Φ i _) (hnat i' i g x)
  refine ⟨fun Y => Ψ Y (hbij Y), fun Y => hΨ Y (hbij Y), fun Y Y' g y => ?_⟩
  refine LinearMap.congr_fun (map_comp_hom_ext (F := (middleMap Z h).functor) hG
    (whiskerObjectIso Z h f)
    (L := (Submodule.subtype _ ∘ₗ (Ψ Y' (hbij Y')).toLinearMap) ∘ₗ
      Linear.leftComp k _ ((circleProduct Z n).map fun j => e.functor.map ((g j)ᘁ)))
    (L' := U.closure.colourMap k (fun j => g j) ∘ₗ
      Submodule.subtype _ ∘ₗ (Ψ Y (hbij Y)).toLinearMap) fun i H x => ?_) y
  exact ((congrArg (fun z => (Ψ Y' (hbij Y') z).1) (Category.assoc _ _ _).symm).trans
    (congrArg Subtype.val (hΨ Y' (hbij Y') i _ x))).trans ((hnatJ Y Y' i g H (Φ i x)).trans
    (congrArg (fun z => U.closure.colourMap k (fun j => g j) z.1) (hΨ Y (hbij Y) i H x)).symm)

variable (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **Whiskering.**  When rules for `(T, U)` and `(T', U')` commute with the state sums of
triangulations `K` and `K'` of a class and of its whiskering, and `t` is the value of `K` under
the values on `T` and `T'`, the value of `K'` under the glued values is the functor of `h` at
`t`. -/
theorem value_glued {W : TwoBordism f f'} {W' : TwoBordism (f ≫ h) (f' ≫ h)}
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' U U')
    {t : surfaceObject Z f ⟶ surfaceObject Z f'}
    {Φ : ∀ i : Fin m → DrinfeldCenter C,
      ((circleProduct Z m).obj (fun j => e.functor.obj ((i j)ᘁ)) ⟶ surfaceObject Z f) →ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩)}
    {Φ' : ∀ i : Fin m → DrinfeldCenter C,
      ((circleProduct Z m).obj (fun j => e.functor.obj ((i j)ᘁ)) ⟶ surfaceObject Z f') →ₗ[k]
        LinearMap.range (T'.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩)}
    (hΦ : ∀ i x, K.value k (fun j => (i j : Center C)) r D (Φ i x).1 = (Φ' i (x ≫ t)).1)
    {Y : Fin n → DrinfeldCenter C}
    {J : ∀ i : Fin m → DrinfeldCenter C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
          (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩) →ₗ[k]
          LinearMap.range (U.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}
    {J' : ∀ i : Fin m → DrinfeldCenter C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶
          (middleMap Z h).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj ((i j)ᘁ))) →ₗ[k]
        LinearMap.range (T'.closure.projector k (fun j => (i j : Center C)) ⟨r.1, r.2.1⟩) →ₗ[k]
          LinearMap.range (U'.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}
    (hJ : ∀ i H a b, K.value k (fun j => (i j : Center C)) r D a.1 = b.1 →
      K'.value k (fun j => (Y j : Center C)) r D (J i H a).1 = (J' i H b).1)
    {Ψ : ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (f ≫ h)) →ₗ[k]
      LinearMap.range (U.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}
    {Ψ' : ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (f' ≫ h)) →ₗ[k]
      LinearMap.range (U'.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}
    (hΨ : ∀ i H x, Ψ (H ≫ (middleMap Z h).functor.map x ≫ (whiskerObjectIso Z h f).inv) =
      J i H (Φ i x))
    (hΨ' : ∀ i H x, Ψ' (H ≫ (middleMap Z h).functor.map x ≫ (whiskerObjectIso Z h f').inv) =
      J' i H (Φ' i x))
    (y : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z (f ≫ h)) :
    K'.value k (fun j => (Y j : Center C)) r D (Ψ y).1 =
      (Ψ' (y ≫ (whiskerObjectIso Z h f).hom ≫ (middleMap Z h).functor.map t ≫
        (whiskerObjectIso Z h f').inv)).1 := by
  refine LinearMap.congr_fun (map_comp_hom_ext (F := (middleMap Z h).functor)
    (generatesSummands_dualColours Z e m) (whiskerObjectIso Z h f)
    (L := K'.value k (fun j => (Y j : Center C)) r D ∘ₗ Submodule.subtype _ ∘ₗ Ψ)
    (L' := Submodule.subtype _ ∘ₗ Ψ' ∘ₗ Linear.rightComp k _ ((whiskerObjectIso Z h f).hom ≫
      (middleMap Z h).functor.map t ≫ (whiskerObjectIso Z h f').inv)) fun i H x => ?_) y
  refine (congrArg (fun z => K'.value k (fun j => (Y j : Center C)) r D z.1) (hΨ i H x)).trans
    ((hJ i H _ _ (hΦ i x)).trans (congrArg Subtype.val ((hΨ' i H (x ≫ t)).symm.trans
      (congrArg Ψ' ?_))))
  simp [Functor.map_comp]

end ShortProofs.TuraevViroExtended

end
