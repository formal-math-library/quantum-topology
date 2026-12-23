/-
Averaging a morphism between the underlying objects of two objects of a Drinfeld centre along
a monoidal functor, over an averaging datum of its source.
-/
import Canon.Lemmas.Center.Averaging
import Canon.Lemmas.TensorCat.Dual.Averaging
import Canon.Lemmas.TensorCat.Dual.AveragingRestrict
import Canon.TensorCat.DrinfeldCenter

/-!
# Averaging into a Drinfeld centre along a monoidal functor

Let `T : 𝒞 ⥤ E` be a monoidal functor and `D` an averaging datum of `𝒞`
(`TensorCat.AveragingDatum`): the coend `∫^Z Z' ⊗ Z` with its half-braiding, its counit and a
central section of the counit, presented on one object `gen` with right dual `gen'`. The
section and the evaluation give morphisms `𝟙 ⟶ T gen' ⊗ T gen ⟶ 𝟙` of `E` that compose to the
identity (`TensorCat.DrinfeldCenter.coendUnit`, `coendCounit`, `coendUnit_counit`).

For objects `X`, `Y` of the Drinfeld centre of `E` and a morphism `f` of `E` between their
underlying objects, `TensorCat.DrinfeldCenter.coendAverage T X Y D f` is the morphism

`X ⟶ X ⊗ (T gen' ⊗ T gen) ≅ (X ⊗ T gen') ⊗ T gen ⟶ (Y ⊗ T gen') ⊗ T gen ≅ Y ⊗ (T gen' ⊗ T gen) ⟶ Y`

whose middle arrow is the conjugate of `f` by the half-braidings at `T gen'`
(`CenterAveraging.conj`), whiskered by `T gen`.

* `coendAverage_map`, `coendAverage_comp`: the average of the underlying morphism of a morphism
  of the centre is that morphism, and averaging commutes with composition with morphisms of the
  centre on both sides.
* `coendAverage_comm`: if the coend of `D` stays universal after `T` followed by any additive
  endofunctor of `E`, the average commutes with the half-braidings at the objects `T U`, for
  `U` with a right dual.
* `exists_comp_comp_eq_of_averagingDatum_functor`: if moreover every object of `E` is a retract
  of an object `T c` and the morphisms of `E` are von Neumann regular (`f ≫ g ≫ f = f` for some
  `g`), then the morphisms of the Drinfeld centre of `E` are von Neumann regular in the centre.

The conjugates of `f` at the objects `T c`, whiskered by an object `n`, form a family natural
in `c` and `n` (`conjFamily`), for the action of `𝒞` on `E` through `T`, and the average of
this family in the sense of `TensorCat.ActionFamily.avg` is `coendAverage T X Y D f ▷ n`
(`conjFamily_avg`), a coherence identity. The family shifted by `U` is the family whiskered by
`T U` and moved across `T U` by the half-braidings (`conjFamily_shift`), by the hexagon; so
`TensorCat.ActionFamily.avg_shift`, which expresses that the section of the counit is central,
gives `coendAverage_comm`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

universe v u v₁ u₁ v₂ u₂ v₃ u₃

noncomputable section

namespace ActionFamily

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {N : Type u₁} [Category.{v₁} N] [MonoidalLeftAction 𝒞 N]
variable {L : Type u₂} [Category.{v₂} L] {L' : Type u₃} [Category.{v₃} L']
variable {Φ Γ : N ⥤ L}

/-- A family followed by a functor `K`: the images of its morphisms under `K`. -/
@[simps]
def mapFunctor (t : ActionFamily 𝒞 Φ Γ) (K : L ⥤ L') : ActionFamily 𝒞 (Φ ⋙ K) (Γ ⋙ K) where
  app c n := K.map (t.app c n)
  naturality_left g n := by
    simp only [Functor.comp_map, ← K.map_comp, t.naturality_left]
  naturality_right c _ _ h := by
    simp only [Functor.comp_map, ← K.map_comp, t.naturality_right]

/-- Averaging commutes with applying a functor. -/
theorem avg_mapFunctor (t : ActionFamily 𝒞 Φ Γ) (K : L ⥤ L') (D : AveragingDatum 𝒞) (n : N) :
    (t.mapFunctor K).avg D n = K.map (t.avg D n) := by
  simp only [avg, theta, conj, mapFunctor_app, Functor.comp_map, Functor.map_comp]

end ActionFamily

namespace DrinfeldCenter

open CenterAveraging Functor.LaxMonoidal Functor.OplaxMonoidal

section ConjAt

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] (X Y : DrinfeldCenter E)

/-- The conjugate of `f` by the half-braidings at `V`, whiskered by `n`:
`X ⊗ (V ⊗ n) ≅ (X ⊗ V) ⊗ n ⟶ (Y ⊗ V) ⊗ n ≅ Y ⊗ (V ⊗ n)`. -/
def conjAt (f : (forget E).obj X ⟶ (forget E).obj Y) (V n : E) :
    (forget E).obj X ⊗ (V ⊗ n) ⟶ (forget E).obj Y ⊗ (V ⊗ n) :=
  (α_ ((forget E).obj X) V n).inv ≫ conj X Y f V ▷ n ≫ (α_ ((forget E).obj Y) V n).hom

/-- The whiskered conjugates of `f` are natural in the object at which `f` is conjugated. -/
theorem conjAt_natural_left (f : (forget E).obj X ⟶ (forget E).obj Y) {V V' : E} (g : V ⟶ V')
    (n : E) :
    (forget E).obj X ◁ (g ▷ n) ≫ conjAt X Y f V' n =
      conjAt X Y f V n ≫ (forget E).obj Y ◁ (g ▷ n) := by
  dsimp only [conjAt]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, conj_natural,
    comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The whiskered conjugates of `f` are natural in the whiskering object. -/
theorem conjAt_natural_right (f : (forget E).obj X ⟶ (forget E).obj Y) (V : E) {n n' : E}
    (h : n ⟶ n') :
    (forget E).obj X ◁ (V ◁ h) ≫ conjAt X Y f V n' =
      conjAt X Y f V n ≫ (forget E).obj Y ◁ (V ◁ h) := by
  dsimp only [conjAt]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

/-- The whiskered conjugate of `f` at a tensor product `U ⊗ V` is the whiskered conjugate at
`V`, whiskered by `U` and conjugated by the half-braidings at `U`. -/
theorem conjAt_tensor (f : (forget E).obj X ⟶ (forget E).obj Y) (U V n : E) :
    (forget E).obj X ◁ (α_ U V n).inv ≫ conjAt X Y f (U ⊗ V) n ≫
        (forget E).obj Y ◁ (α_ U V n).hom =
      (α_ ((forget E).obj X) U (V ⊗ n)).inv ≫ (halfBraiding X U).hom ▷ (V ⊗ n) ≫
        (α_ U ((forget E).obj X) (V ⊗ n)).hom ≫ U ◁ conjAt X Y f V n ≫
          (α_ U ((forget E).obj Y) (V ⊗ n)).inv ≫ (halfBraiding Y U).inv ▷ (V ⊗ n) ≫
            (α_ ((forget E).obj Y) U (V ⊗ n)).hom := by
  have h := conj_tensor X Y f U V
  have h' : conj X Y f (U ⊗ V) = (α_ ((forget E).obj X) U V).inv ≫
      ((halfBraiding X U).hom ▷ V ≫ (α_ U ((forget E).obj X) V).hom ≫ U ◁ conj X Y f V ≫
        (α_ U ((forget E).obj Y) V).inv ≫ (halfBraiding Y U).inv ▷ V) ≫
          (α_ ((forget E).obj Y) U V).hom := by
    rw [← h]
    simp
  dsimp only [conjAt]
  rw [h']
  monoidal

/-- Moving the underlying object of an object `X` of the centre across `V`: the natural
transformation `X ⊗ (V ⊗ m) ≅ (X ⊗ V) ⊗ m ⟶ (V ⊗ X) ⊗ m ≅ V ⊗ (X ⊗ m)` given by the
half-braiding of `X` at `V`. -/
def braidNat (V : E) :
    tensorLeft V ⋙ tensorLeft ((forget E).obj X) ⟶
      tensorLeft ((forget E).obj X) ⋙ tensorLeft V where
  app m := (α_ ((forget E).obj X) V m).inv ≫ (halfBraiding X V).hom ▷ m ≫
    (α_ V ((forget E).obj X) m).hom
  naturality m m' h := by
    change (forget E).obj X ◁ (V ◁ h) ≫ _ = _ ≫ V ◁ ((forget E).obj X ◁ h)
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
    simp only [Category.assoc]

/-- Moving the underlying object of an object `X` of the centre back across `V`: the natural
transformation `V ⊗ (X ⊗ m) ⟶ X ⊗ (V ⊗ m)` given by the inverse of the half-braiding of `X`
at `V`. -/
def braidNatInv (V : E) :
    tensorLeft ((forget E).obj X) ⋙ tensorLeft V ⟶
      tensorLeft V ⋙ tensorLeft ((forget E).obj X) where
  app m := (α_ V ((forget E).obj X) m).inv ≫ (halfBraiding X V).inv ▷ m ≫
    (α_ ((forget E).obj X) V m).hom
  naturality m m' h := by
    change V ◁ ((forget E).obj X ◁ h) ≫ _ = _ ≫ (forget E).obj X ◁ (V ◁ h)
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
    simp only [Category.assoc]

/-- A morphism `a` that commutes with two isomorphisms `x ⊗ V ≅ V ⊗ x` and `y ⊗ V ≅ V ⊗ y`
after whiskering with the unit object commutes with them. -/
theorem comm_of_whiskerRight_unit {x y V : E} (a : x ⟶ y) (σx : x ⊗ V ≅ V ⊗ x)
    (σy : y ⊗ V ≅ V ⊗ y)
    (h : ((α_ x V (𝟙_ E)).inv ≫ σx.hom ▷ 𝟙_ E ≫ (α_ V x (𝟙_ E)).hom) ≫ V ◁ (a ▷ 𝟙_ E) ≫
        ((α_ V y (𝟙_ E)).inv ≫ σy.inv ▷ 𝟙_ E ≫ (α_ y V (𝟙_ E)).hom) = a ▷ (V ⊗ 𝟙_ E)) :
    a ▷ V ≫ σy.hom = σx.hom ≫ V ◁ a := by
  have h1 : a ▷ V = x ◁ (ρ_ V).inv ≫ a ▷ (V ⊗ 𝟙_ E) ≫ y ◁ (ρ_ V).hom := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h2 : x ◁ (ρ_ V).inv ≫ (((α_ x V (𝟙_ E)).inv ≫ σx.hom ▷ 𝟙_ E ≫ (α_ V x (𝟙_ E)).hom) ≫
      V ◁ (a ▷ 𝟙_ E) ≫ ((α_ V y (𝟙_ E)).inv ≫ σy.inv ▷ 𝟙_ E ≫ (α_ y V (𝟙_ E)).hom)) ≫
        y ◁ (ρ_ V).hom = σx.hom ≫ V ◁ a ≫ σy.inv := by
    monoidal
  rw [h1, ← h, h2, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ConjAt

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞]
variable {E : Type u} [Category.{v} E] [MonoidalCategory E] (T : 𝒞 ⥤ E) [T.Monoidal]
variable (X Y : DrinfeldCenter E)

section Family

/-- The functor `x ⊗ -` on the category `E` acted on by `𝒞` through `T`. -/
abbrev restrictTensorLeft (x : E) : RestrictAlong T E ⥤ E := (tensorLeft x : E ⥤ E)

/-- An object of `E`, as an object of the category `E` acted on by `𝒞` through `T`. -/
def toRestrictObj (n : E) : RestrictAlong T E := n

/-- The family of the conjugates of `f` at the objects `T c`, whiskered by the objects `n` of
`E`: morphisms `X ⊗ (T c ⊗ n) ⟶ Y ⊗ (T c ⊗ n)`, natural in `c` and `n`, for the action of
`𝒞` on `E` through `T`. -/
def conjFamily (f : (forget E).obj X ⟶ (forget E).obj Y) :
    ActionFamily 𝒞 (restrictTensorLeft T ((forget E).obj X))
      (restrictTensorLeft T ((forget E).obj Y)) where
  app c n := conjAt X Y f (T.obj c) (n : E)
  naturality_left g n := conjAt_natural_left X Y f (T.map g) (n : E)
  naturality_right c _ _ h := conjAt_natural_right X Y f (T.obj c) h

/-- The transformation `braidNat` at an object `T U`, between functors on the category `E`
acted on by `𝒞` through `T`. -/
def restrictBraidNat (U : 𝒞) :
    MonoidalLeftAction.actionLeft (RestrictAlong T E) U ⋙
        restrictTensorLeft T ((forget E).obj X) ⟶
      restrictTensorLeft T ((forget E).obj X) ⋙ tensorLeft (T.obj U) :=
  braidNat X (T.obj U)

/-- The transformation `braidNatInv` at an object `T U`, between functors on the category `E`
acted on by `𝒞` through `T`. -/
def restrictBraidNatInv (U : 𝒞) :
    restrictTensorLeft T ((forget E).obj X) ⋙ tensorLeft (T.obj U) ⟶
      MonoidalLeftAction.actionLeft (RestrictAlong T E) U ⋙
        restrictTensorLeft T ((forget E).obj X) :=
  braidNatInv X (T.obj U)

/-- The whiskered conjugate of `f` at `T (U ⊗ d)` is the whiskered conjugate at `T d`,
whiskered by `T U` and moved across `T U`; the tensorator of `T` is absorbed into the
associators. -/
theorem conjAt_shift (f : (forget E).obj X ⟶ (forget E).obj Y) (U d : 𝒞) (n : E) :
    (forget E).obj X ◁ ((α_ (T.obj U) (T.obj d) n).inv ≫ μ T U d ▷ n) ≫
        conjAt X Y f (T.obj (U ⊗ d)) n ≫
          (forget E).obj Y ◁ (δ T U d ▷ n ≫ (α_ (T.obj U) (T.obj d) n).hom) =
      (braidNat X (T.obj U)).app (T.obj d ⊗ n) ≫ T.obj U ◁ conjAt X Y f (T.obj d) n ≫
        (braidNatInv Y (T.obj U)).app (T.obj d ⊗ n) := by
  have h1 := conjAt_natural_left X Y f (μ T U d) n
  have h2 := conjAt_tensor X Y f (T.obj U) (T.obj d) n
  have h3 : (forget E).obj Y ◁ (μ T U d ▷ n) ≫ (forget E).obj Y ◁ (δ T U d ▷ n) = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, Functor.Monoidal.μ_δ,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  dsimp only [braidNat, braidNatInv]
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% h1, reassoc_of% h3]
  simpa only [Category.assoc] using h2

/-- The family of conjugates shifted by `U` is the family whiskered by `T U` and moved across
`T U` by the half-braidings. -/
theorem conjFamily_shift (f : (forget E).obj X ⟶ (forget E).obj Y) (U : 𝒞) :
    (conjFamily T X Y f).shift U =
      (((conjFamily T X Y f).mapFunctor (tensorLeft (T.obj U))).precomp
        (restrictBraidNat T X U)).postcomp (restrictBraidNatInv T Y U) := by
  ext d n
  exact (conjAt_shift T X Y f U d n).trans (Category.assoc _ _ _).symm

end Family

variable (D : AveragingDatum 𝒞)

section Average

/-- The morphism `𝟙 ⟶ T gen' ⊗ T gen` of `E` given by the section of the counit of the coend
of an averaging datum of `𝒞`, restricted to the part `gen' ⊗ gen` of the coend. -/
def coendUnit : 𝟙_ E ⟶ T.obj D.gen' ⊗ T.obj D.gen :=
  ε T ≫ T.map (D.s ≫ D.π) ≫ δ T D.gen' D.gen

/-- The morphism `T gen' ⊗ T gen ⟶ 𝟙` of `E` given by the evaluation of `gen`. -/
def coendCounit : T.obj D.gen' ⊗ T.obj D.gen ⟶ 𝟙_ E :=
  μ T D.gen' D.gen ≫ T.map (ε_ D.gen D.gen') ≫ η T

/-- The morphisms `𝟙 ⟶ T gen' ⊗ T gen ⟶ 𝟙` compose to the identity: the section of the counit
is a section. -/
theorem coendUnit_counit : coendUnit T D ≫ coendCounit T D = 𝟙 (𝟙_ E) := by
  have h1 : (D.s ≫ D.π) ≫ ε_ D.gen D.gen' = 𝟙 (𝟙_ 𝒞) := by
    rw [Category.assoc, ← D.ι_ε D.gen D.gen', D.π_ι_assoc, D.s_ε]
  dsimp only [coendUnit, coendCounit]
  simp only [Category.assoc]
  rw [Functor.Monoidal.δ_μ_assoc, ← T.map_comp_assoc, h1, T.map_id, Category.id_comp,
    Functor.Monoidal.ε_η]

/-- The average of a morphism `f` of `E` between the underlying objects of two objects of the
centre, along the monoidal functor `T` and over the averaging datum `D` of its source: insert
`T gen' ⊗ T gen` by the section of the counit, conjugate `f` by the half-braidings at
`T gen'`, and evaluate. -/
def coendAverage (f : (forget E).obj X ⟶ (forget E).obj Y) :
    (forget E).obj X ⟶ (forget E).obj Y :=
  (ρ_ _).inv ≫ (forget E).obj X ◁ coendUnit T D ≫ (α_ _ _ _).inv ≫
    conj X Y f (T.obj D.gen') ▷ T.obj D.gen ≫ (α_ _ _ _).hom ≫
      (forget E).obj Y ◁ coendCounit T D ≫ (ρ_ _).hom

/-- The average of the family of conjugates at an object `n`, written out in `E`, is the
average of `f` whiskered by `n`. -/
theorem coendAverage_whiskerRight (f : (forget E).obj X ⟶ (forget E).obj Y) (n : E) :
    (forget E).obj X ◁ (((λ_ n).inv ≫ ε T ▷ n) ≫ T.map D.s ▷ n) ≫
      ((forget E).obj X ◁ (T.map D.π ▷ n) ≫
        ((forget E).obj X ◁ (δ T D.gen' D.gen ▷ n ≫ (α_ _ _ _).hom) ≫
          conjAt X Y f (T.obj D.gen') (T.obj D.gen ⊗ n) ≫
            (forget E).obj Y ◁ (((α_ _ _ _).inv ≫ μ T D.gen' D.gen ▷ n) ≫
              T.map (ε_ D.gen D.gen') ▷ n ≫ η T ▷ n ≫ (λ_ n).hom))) =
      coendAverage T X Y D f ▷ n := by
  dsimp only [coendAverage, coendUnit, coendCounit, conjAt]
  simp only [Functor.map_comp]
  monoidal

/-- The average of the family of conjugates of `f` at an object `n` is the average of `f`,
whiskered by `n`. -/
theorem conjFamily_avg (f : (forget E).obj X ⟶ (forget E).obj Y) (n : RestrictAlong T E) :
    (conjFamily T X Y f).avg D n = coendAverage T X Y D f ▷ (n : E) :=
  coendAverage_whiskerRight T X Y D f n

/-- The average of the underlying morphism of a morphism of the centre is that morphism. -/
theorem coendAverage_map (φ : X ⟶ Y) :
    coendAverage T X Y D ((forget E).map φ) = (forget E).map φ := by
  have e1 : (α_ _ _ _).inv ≫ ((forget E).map φ ▷ T.obj D.gen') ▷ T.obj D.gen ≫
      (α_ _ _ _).hom = (forget E).map φ ▷ (T.obj D.gen' ⊗ T.obj D.gen) :=
    (whiskerRight_tensor _ _ _).symm
  dsimp only [coendAverage]
  rw [conj_map, reassoc_of% e1, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, coendUnit_counit,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
    Iso.inv_hom_id_assoc]

variable {X Y} in
/-- The average is compatible with composition with morphisms of the centre on both sides. -/
theorem coendAverage_comp {X' Y' : DrinfeldCenter E} (a : X' ⟶ X)
    (f : (forget E).obj X ⟶ (forget E).obj Y) (c : Y ⟶ Y') :
    coendAverage T X' Y' D ((forget E).map a ≫ f ≫ (forget E).map c) =
      (forget E).map a ≫ coendAverage T X Y D f ≫ (forget E).map c := by
  have hl : (ρ_ _).inv ≫ (forget E).obj X' ◁ coendUnit T D ≫ (α_ _ _ _).inv ≫
      ((forget E).map a ▷ T.obj D.gen') ▷ T.obj D.gen =
      (forget E).map a ≫ (ρ_ _).inv ≫ (forget E).obj X ◁ coendUnit T D ≫ (α_ _ _ _).inv := by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  have hr : ((forget E).map c ▷ T.obj D.gen') ▷ T.obj D.gen ≫ (α_ _ _ _).hom ≫
      (forget E).obj Y' ◁ coendCounit T D ≫ (ρ_ _).hom =
      (α_ _ _ _).hom ≫ (forget E).obj Y ◁ coendCounit T D ≫ (ρ_ _).hom ≫ (forget E).map c := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  dsimp only [coendAverage]
  rw [conj_comp, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% hl, hr]

end Average

section Central

variable [Preadditive E] [MonoidalPreadditive E]

/-- The average of `f` whiskered by `T U ⊗ n` is the average whiskered by `n`, whiskered by
`T U` and moved across `T U` by the half-braidings, when the coend of the averaging datum is
universal after `T` followed by any additive endofunctor of `E` and `U` has a right dual. -/
theorem coendAverage_whiskerRight_tensor
    (hD : ∀ (G : E ⥤ E) [G.Additive], D.IsUniversalFor (T ⋙ G))
    (f : (forget E).obj X ⟶ (forget E).obj Y) (U U' : 𝒞) [ExactPairing U U'] (n : E) :
    ((braidNat X (T.obj U)).app n ≫ T.obj U ◁ (coendAverage T X Y D f ▷ n)) ≫
        (braidNatInv Y (T.obj U)).app n =
      coendAverage T X Y D f ▷ (T.obj U ⊗ n) := by
  have h := (conjFamily T X Y f).avg_shift D U U' (toRestrictObj T n)
    (hD (tensorRight (T.obj U ⊗ n) ⋙ tensorLeft ((forget E).obj X)))
    (hD (tensorRight n ⋙ tensorLeft (T.obj U) ⋙ tensorLeft ((forget E).obj X)))
  rw [conjFamily_shift, ActionFamily.avg_postcomp, ActionFamily.avg_precomp,
    ActionFamily.avg_mapFunctor, conjFamily_avg, conjFamily_avg] at h
  exact h

/-- The average commutes with the half-braidings at the objects `T U`, for `U` with a right
dual, when the coend of the averaging datum is universal after `T` followed by any additive
endofunctor of `E`. -/
theorem coendAverage_comm (hD : ∀ (G : E ⥤ E) [G.Additive], D.IsUniversalFor (T ⋙ G))
    (f : (forget E).obj X ⟶ (forget E).obj Y) (U U' : 𝒞) [ExactPairing U U'] :
    coendAverage T X Y D f ▷ T.obj U ≫ (halfBraiding Y (T.obj U)).hom =
      (halfBraiding X (T.obj U)).hom ≫ T.obj U ◁ coendAverage T X Y D f :=
  comm_of_whiskerRight_unit (coendAverage T X Y D f) (halfBraiding X (T.obj U))
    (halfBraiding Y (T.obj U))
    ((Category.assoc _ _ _).symm.trans
      (coendAverage_whiskerRight_tensor T X Y D hD f U U' (𝟙_ E)))

variable {X Y} in
/-- **Regularity of the centre by averaging along a monoidal functor.** Let `T : 𝒞 ⥤ E` be a
monoidal functor into a monoidal preadditive category such that every object of `𝒞` has a
right dual, every object of `E` is a retract of an object `T c`, and `𝒞` has an averaging
datum whose coend is universal after `T` followed by any additive endofunctor of `E`. If every
morphism `f` of `E` has a `g` with `f ≫ g ≫ f = f`, then so does every morphism of the
Drinfeld centre of `E`, with `g` in the centre. -/
theorem exists_comp_comp_eq_of_averagingDatum_functor
    (hdual : ∀ U : 𝒞, ∃ U' : 𝒞, Nonempty (ExactPairing U U'))
    (hD : ∀ (G : E ⥤ E) [G.Additive], D.IsUniversalFor (T ⋙ G))
    (hgen : ∀ e : E, ∃ (c : 𝒞) (s : e ⟶ T.obj c) (r : T.obj c ⟶ e), s ≫ r = 𝟙 e)
    (hreg : ∀ {A B : E} (f : A ⟶ B), ∃ g : B ⟶ A, f ≫ g ≫ f = f)
    (φ : X ⟶ Y) : ∃ ψ : Y ⟶ X, φ ≫ ψ ≫ φ = φ := by
  obtain ⟨g, hg⟩ := hreg ((forget E).map φ)
  have hcomm : ∀ e : E, coendAverage T Y X D g ▷ e ≫ (halfBraiding X e).hom =
      (halfBraiding Y e).hom ≫ e ◁ coendAverage T Y X D g := by
    intro e
    obtain ⟨c, s, r, hsr⟩ := hgen e
    obtain ⟨c', ⟨_⟩⟩ := hdual c
    have h := coendAverage_comm T Y X D hD g c c'
    calc coendAverage T Y X D g ▷ e ≫ (halfBraiding X e).hom
        = coendAverage T Y X D g ▷ e ≫ (forget E).obj X ◁ s ≫ (forget E).obj X ◁ r ≫
            (halfBraiding X e).hom := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, hsr, MonoidalCategory.whiskerLeft_id,
            Category.id_comp]
      _ = (forget E).obj Y ◁ s ≫ (coendAverage T Y X D g ▷ T.obj c ≫
            (halfBraiding X (T.obj c)).hom) ≫ r ▷ (forget E).obj X := by
          rw [halfBraiding_naturality, ← whisker_exchange_assoc, Category.assoc]
      _ = (forget E).obj Y ◁ s ≫ (halfBraiding Y (T.obj c)).hom ≫
            r ▷ (forget E).obj Y ≫ e ◁ coendAverage T Y X D g := by
          rw [h, Category.assoc, whisker_exchange]
      _ = (halfBraiding Y e).hom ≫ e ◁ coendAverage T Y X D g := by
          rw [← halfBraiding_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hsr,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
  refine ⟨homMk (coendAverage T Y X D g) hcomm, hom_ext ?_⟩
  rw [Functor.map_comp, Functor.map_comp, forget_map_homMk, ← coendAverage_comp, hg,
    coendAverage_map]

end Central

end DrinfeldCenter

end

end TensorCat
