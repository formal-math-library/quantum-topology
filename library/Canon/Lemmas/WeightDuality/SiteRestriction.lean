import Canon.Lemmas.EtaleDuality.Basic
import Mathlib.CategoryTheory.Sites.Point.Over

/-!
# Restriction of sheaves to a flat site over an object

Let `u` be a flat functor from a site `C` to the objects over an object `X` of a site `D` with
enough points. The restriction of a skyscraper sheaf on `D` to `C` is a product of skyscraper
sheaves. So the restriction keeps enough injective sheaves, and its left adjoint preserves
monomorphisms.

## Main results

* `WeightDuality.injective_restriction_skyscraper`: restrictions of injective skyscraper sheaves.
* `WeightDuality.preservesMonomorphisms_sheafPullback`: the left adjoint preserves monomorphisms.
-/

universe w v

open CategoryTheory Limits Opposite GrothendieckTopology

noncomputable section

namespace WeightDuality

/-- A left adjoint preserves monomorphisms, if its right adjoint preserves injective objects. -/
theorem preservesMonomorphisms_of_adjunction {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B}
    {G : B ⥤ A} (adj : L ⊣ G) [EnoughInjectives B] [G.PreservesInjectiveObjects] :
    L.PreservesMonomorphisms where
  preserves {X Y} i _ := by
    have := G.injective_obj (Injective.under (L.obj X))
    obtain ⟨h, hh⟩ := Injective.factors (adj.homEquiv _ _ (Injective.ι (L.obj X))) i
    have h' : L.map i ≫ (adj.homEquiv _ _).symm h = Injective.ι (L.obj X) := by
      rw [← adj.homEquiv_naturality_left_symm, hh, Equiv.symm_apply_apply]
    exact mono_of_mono_fac h'

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} (Φ : Point.{w} J) {A : Type*}
  [Category.{v} A] [HasProducts.{w} A]

theorem skyscraperPresheaf_map_π (E : A) {X Y : Cᵒᵖ} (f : X ⟶ Y) (y : Φ.fiber.obj Y.unop) :
    (Φ.skyscraperPresheaf E).map f ≫ Pi.π (fun _ : Φ.fiber.obj Y.unop ↦ E) y =
      Pi.π (fun _ : Φ.fiber.obj X.unop ↦ E) (Φ.fiber.map f.unop y) :=
  (Pi.map'_comp_π _ _ _).trans (Category.comp_id _)

end

section

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} [LocallySmall.{w} D] {X : D} (u : C ⥤ Over X) [RepresentablyFlat u]
  (hu : CoverPreserving J (K.over X) u) [(u ⋙ Over.forget X).IsContinuous J K] (Φ : Point.{w} K)
  [∀ x : Φ.fiber.obj X, InitiallySmall.{w} (u ⋙ (Φ.over x).fiber).Elements]
  {A : Type*} [Category.{v} A] [HasProducts.{w} A]

/-- The projections of the restriction of a skyscraper sheaf to the skyscraper sheaves at the points
over the given one. -/
def skyscraperProj (E : A) (x : Φ.fiber.obj X) :
    ((u ⋙ Over.forget X).sheafPushforwardContinuous A J K).obj (Φ.skyscraperSheaf E) ⟶
      ((Φ.over x).comap u hu).skyscraperSheaf E :=
  ⟨{ app c := Pi.lift fun y ↦ Pi.π (fun _ : Φ.fiber.obj (u.obj c.unop).left ↦ E) y.1
     naturality c c' f := by
       refine Pi.hom_ext _ _ fun y ↦ ?_
       refine (Category.assoc _ _ _).trans ?_
       refine Eq.trans ?_ (Category.assoc _ _ _).symm
       refine (congrArg (_ ≫ ·) (Pi.lift_π _ y)).trans ?_
       refine (skyscraperPresheaf_map_π Φ E ((u ⋙ Over.forget X).op.map f) y.1).trans ?_
       refine Eq.trans ?_ (congrArg (_ ≫ ·)
         (skyscraperPresheaf_map_π ((Φ.over x).comap u hu) E f y)).symm
       exact (Pi.lift_π (fun y : ((Φ.over x).comap u hu).fiber.obj c.unop ↦
         Pi.π (fun _ : Φ.fiber.obj (u.obj c.unop).left ↦ E) y.1)
           (((Φ.over x).comap u hu).fiber.map f.unop y)).symm }⟩

/-- An element of the fibre over the image of an object of `C`, as an element over its image in the
fibre over `X`. -/
def overFiber {c : C} (y : Φ.fiber.obj (u.obj c).left) :
    (u ⋙ (Φ.over (Φ.fiber.map (u.obj c).hom y)).fiber).obj c :=
  ⟨y, (FunctorToTypes.mem_fromOverSubfunctor_iff ..).2 rfl⟩

variable {u Φ} in
theorem comp_skyscraperProj_π {V : Sheaf J A} {E : A}
    (f : V ⟶ ((u ⋙ Over.forget X).sheafPushforwardContinuous A J K).obj (Φ.skyscraperSheaf E))
    (x : Φ.fiber.obj X) (c : Cᵒᵖ) (y : ((Φ.over x).comap u hu).fiber.obj c.unop) :
    (f ≫ skyscraperProj u hu Φ E x).hom.app c ≫ Pi.π (fun _ ↦ E) y =
      f.hom.app c ≫ Pi.π (fun _ : Φ.fiber.obj (u.obj c.unop).left ↦ E) y.1 :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ y))

variable {u Φ} in
theorem skyscraperProj_ext {V : Sheaf J A} {E : A}
    {f g : V ⟶ ((u ⋙ Over.forget X).sheafPushforwardContinuous A J K).obj (Φ.skyscraperSheaf E)}
    (h : ∀ x, f ≫ skyscraperProj u hu Φ E x = g ≫ skyscraperProj u hu Φ E x) : f = g := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c ↦ Pi.hom_ext _ _ fun y ↦ ?_))
  have h₁ := congr(($(h (Φ.fiber.map (u.obj c.unop).hom y))).hom.app c ≫
    Pi.π (fun _ ↦ E) (overFiber u Φ y))
  exact (comp_skyscraperProj_π hu f _ c (overFiber u Φ y)).symm.trans
    (h₁.trans (comp_skyscraperProj_π hu g _ c (overFiber u Φ y)))

variable {u Φ} in
/-- Maps to all the skyscraper sheaves give a map to the restriction of a skyscraper sheaf. -/
theorem exists_comp_skyscraperProj {V : Sheaf J A} {E : A}
    (f : ∀ x, V ⟶ ((Φ.over x).comap u hu).skyscraperSheaf E) :
    ∃ g : V ⟶ ((u ⋙ Over.forget X).sheafPushforwardContinuous A J K).obj (Φ.skyscraperSheaf E),
      ∀ x, g ≫ skyscraperProj u hu Φ E x = f x := by
  let φ (c : Cᵒᵖ) (y : Φ.fiber.obj (u.obj c.unop).left) : V.obj.obj c ⟶ E :=
    (f (Φ.fiber.map (u.obj c.unop).hom y)).hom.app c ≫ Pi.π (fun _ ↦ E) (overFiber u Φ y)
  have hφ (c : Cᵒᵖ) (x) (y : ((Φ.over x).comap u hu).fiber.obj c.unop) :
      φ c y.1 = (f x).hom.app c ≫ Pi.π (fun _ ↦ E) y := by
    obtain ⟨y, rfl⟩ := y
    rfl
  refine ⟨⟨{ app c := Pi.lift (φ c)
             naturality c c' a := Pi.hom_ext _ _ fun y ↦ ?_ }⟩, fun x ↦ ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (congrArg (_ ≫ ·) (Pi.lift_π _ y)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (skyscraperPresheaf_map_π Φ E ((u ⋙ Over.forget X).op.map a) y)).symm
    refine Eq.trans ?_ (Pi.lift_π (φ c) _).symm
    let y' := overFiber u Φ y
    refine Eq.trans ?_ (hφ c _ (((Φ.over (Φ.fiber.map (u.obj c'.unop).hom y)).comap u hu).fiber.map
      a.unop y')).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((f _).hom.naturality a)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact skyscraperPresheaf_map_π ((Φ.over _).comap u hu) E a y'
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun c ↦ Pi.hom_ext _ _ fun y ↦ ?_))
    refine (comp_skyscraperProj_π hu _ x c y).trans ((Pi.lift_π (φ c) y.1).trans (hφ c x y))

variable [LocallySmall.{w} C] [HasColimitsOfSize.{w, w} A] [HasFiniteLimits A] [AB5OfSize.{w, w} A]

include hu in
/-- The restriction of a skyscraper sheaf with an injective value is injective. -/
theorem injective_restriction_skyscraper (E : A) [Injective E] :
    Injective (((u ⋙ Over.forget X).sheafPushforwardContinuous A J K).obj
      (Φ.skyscraperSheaf E)) where
  factors {V W} f i _ := by
    have (x : Φ.fiber.obj X) : Injective (((Φ.over x).comap u hu).skyscraperSheaf E) :=
      Injective.injective_of_adjoint ((Φ.over x).comap u hu).skyscraperSheafAdjunction E
    choose g hg using fun x ↦ Injective.factors (f ≫ skyscraperProj u hu Φ E x) i
    obtain ⟨h, hh⟩ := exists_comp_skyscraperProj hu g
    exact ⟨h, skyscraperProj_ext hu fun x ↦ by rw [Category.assoc, hh, hg]⟩

end

section

variable {C D : Type*} [Category.{w} C] [Category.{w} D] [EssentiallySmall.{w} C]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {X : D} (u : C ⥤ Over X)
  [RepresentablyFlat u] (hu : CoverPreserving J (K.over X) u)
  [(u ⋙ Over.forget X).IsContinuous J K] {R : Type w} [Ring R]
  {P : ObjectProperty (Point.{w} K)} (hP : P.IsConservativeFamilyOfPoints)
  [K.HasSheafCompose (forget (ModuleCat.{w} R))]
  [((u ⋙ Over.forget X).sheafPushforwardContinuous (ModuleCat.{w} R) J K).IsRightAdjoint]

include hu hP

/-- The left adjoint of the restriction preserves monomorphisms. -/
theorem preservesMonomorphisms_sheafPullback :
    ((u ⋙ Over.forget X).sheafPullback (ModuleCat.{w} R) J K).PreservesMonomorphisms where
  preserves {V W} i _ := by
    rw [(hP.jointlyReflectMonomorphisms (ModuleCat.{w} R)).mono_iff]
    intro Φ
    have (x : Φ.obj.fiber.obj X) : InitiallySmall.{w} (u ⋙ (Φ.obj.over x).fiber).Elements :=
      initiallySmall_of_essentiallySmall _
    have : (Φ.obj.skyscraperSheafFunctor ⋙ (u ⋙ Over.forget X).sheafPushforwardContinuous
        (ModuleCat.{w} R) J K).PreservesInjectiveObjects :=
      ⟨fun {E} _ ↦ injective_restriction_skyscraper u hu Φ.obj E⟩
    have := preservesMonomorphisms_of_adjunction
      (((u ⋙ Over.forget X).sheafAdjunctionContinuous (ModuleCat.{w} R) J K).comp
        Φ.obj.skyscraperSheafAdjunction)
    exact ((u ⋙ Over.forget X).sheafPullback (ModuleCat.{w} R) J K ⋙ Φ.obj.sheafFiber).map_mono i

end

end WeightDuality
